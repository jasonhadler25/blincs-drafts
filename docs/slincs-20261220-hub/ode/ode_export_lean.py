#!/usr/bin/env python3
"""ode_export_lean.py — Prototype of `ode export-lean <obj.o>` (samshackleton-tech/ode#7).

Audits an Ode 2.0 ELF64 `.o` binary with `--verifier both` (Lean 4 `odeverify` + Rust
`ode-verify2`), parses its embedded canonical `.accord` OCL AST via `ode_canon.parse_ocl`,
verifies `BLAKE3(contract)` matches, and emits a deterministic, Mathlib-free Lean 4.36.0
module (`Accord_<name>.lean`) pinned to `contract_b32` and `binary_b32`.
"""
import argparse
import os
from pathlib import Path
import sys

ODE_ROOT = Path(os.environ.get("BLINCS_ODE_ROOT", str(Path(__file__).resolve().parent / "ode")))
sys.path.insert(0, str(ODE_ROOT / "lang"))
import ode_audit
import ode_canon


def ocl_type(ty_ref) -> str:
    """Return canonical internal type tag: 'u8' | 'u32' | 'u64' | 'nat' | 'list:T'."""
    t = ty_ref.base if isinstance(ty_ref, ode_canon.TypeRef) else ty_ref
    if isinstance(t, ode_canon.RefType):
        t = t.inner.base if isinstance(t.inner, ode_canon.TypeRef) else t.inner
    if isinstance(t, ode_canon.IntType):
        return t.name
    if isinstance(t, ode_canon.PrimType):
        return t.name
    if isinstance(t, ode_canon.ArrayType):
        return "list:" + ocl_type(t.elem)
    if isinstance(t, ode_canon.SliceType):
        return "list:" + ocl_type(t.elem)
    raise ValueError(f"unsupported OCL type: {t!r}")


def lean_type(tag: str) -> str:
    if tag == "u8": return "UInt8"
    if tag == "u32": return "UInt32"
    if tag == "u64": return "UInt64"
    if tag == "nat": return "Nat"
    if tag == "bool": return "Bool"
    if tag.startswith("list:"):
        return f"List {lean_type(tag[5:])}"
    raise ValueError(f"unknown tag: {tag}")


def coerce(code: str, got: str, want: str) -> str:
    if got == want or want == "any":
        return code
    if want == "u64":
        if got == "u8": return f"({code}).toUInt64"
        if got == "u32": return f"({code}).toUInt64"
        if got == "nat": return f"UInt64.ofNat ({code})"
    if want == "u32":
        if got == "u8": return f"({code}).toUInt32"
        if got == "u64": return f"({code}).toUInt32"
        if got == "nat": return f"UInt32.ofNat ({code})"
    if want == "u8":
        if got == "u32": return f"({code}).toUInt8"
        if got == "u64": return f"({code}).toUInt8"
        if got == "nat": return f"UInt8.ofNat ({code})"
    if want == "nat":
        if got == "u8": return f"({code}).toNat"
        if got == "u32": return f"({code}).toNat"
        if got == "u64": return f"({code}).toNat"
    if want == "list:u32" and got == "list:nat":
        return f"(({code}).map UInt32.ofNat)"
    if want == "list:u64" and got == "list:nat":
        return f"(({code}).map UInt64.ofNat)"
    if want == "list:u8" and got == "list:nat":
        return f"(({code}).map UInt8.ofNat)"
    raise ValueError(f"cannot coerce {got} -> {want} for {code}")


def common_num(t1: str, t2: str, hint: str) -> str:
    if t1 == t2:
        return t1
    if "u64" in (t1, t2): return "u64"
    if "u32" in (t1, t2): return "u32"
    if "nat" in (t1, t2): return "nat" if hint == "nat" else ("u64" if hint == "u64" else "nat")
    return hint if hint in ("u8", "u32", "u64", "nat") else "u64"


class Emitter:
    def __init__(self, fn_sigs: dict[str, tuple[list[str], str]]):
        self.fn_sigs = fn_sigs

    def emit_expr(self, e, env: dict[str, str], hint: str = "any") -> tuple[str, str]:
        if isinstance(e, ode_canon.IntLit):
            t = hint if hint in ("u8", "u32", "u64", "nat") else "nat"
            if t == "nat": return (str(e.value), "nat")
            return (f"({e.value} : {lean_type(t)})", t)

        if isinstance(e, ode_canon.IdentExpr):
            if e.name not in env:
                raise KeyError(f"unbound ident {e.name}")
            return (e.name, env[e.name])

        if isinstance(e, ode_canon.Block):
            env2 = dict(env)
            lets = []
            for st in e.stmts:
                assert isinstance(st, ode_canon.LetStmt), f"unexpected stmt: {st}"
                s_hint = ocl_type(st.ty) if st.ty is not None else "any"
                rhs_code, rhs_ty = self.emit_expr(st.expr, env2, s_hint)
                if s_hint != "any":
                    rhs_code = coerce(rhs_code, rhs_ty, s_hint)
                    rhs_ty = s_hint
                env2[st.name] = rhs_ty
                lets.append(f"let {st.name} : {lean_type(rhs_ty)} := {rhs_code}")
            tail_code, tail_ty = self.emit_expr(e.tail_expr, env2, hint)
            if not lets:
                return (tail_code, tail_ty)
            body = "\n  ".join(lets + [tail_code])
            return (f"(\n  {body}\n)", tail_ty)

        if isinstance(e, ode_canon.IfExpr):
            c_code, c_ty = self.emit_expr(e.cond, env, "bool")
            assert c_ty == "bool", f"cond type {c_ty}"
            t_code, t_ty = self.emit_expr(e.then_blk, env, hint)
            e_code, e_ty = self.emit_expr(e.else_blk, env, hint if hint != "any" else t_ty)
            out_ty = hint if hint != "any" else common_num(t_ty, e_ty, t_ty)
            t_code = coerce(t_code, t_ty, out_ty)
            e_code = coerce(e_code, e_ty, out_ty)
            return (f"(if {c_code} then {t_code} else {e_code})", out_ty)

        if isinstance(e, ode_canon.ListExpr):
            elem_hint = hint[5:] if hint.startswith("list:") else "any"
            items = []
            inferred = elem_hint
            for el in e.elems:
                ec, et = self.emit_expr(el, env, inferred)
                if inferred == "any":
                    inferred = et
                items.append((ec, et))
            if inferred == "any":
                inferred = "u32"
            parts = [coerce(ec, et, inferred) for ec, et in items]
            return ("[" + ", ".join(parts) + "]", "list:" + inferred)

        if isinstance(e, ode_canon.CompExpr):
            elem_hint = hint[5:] if hint.startswith("list:") else "any"
            lo_c, lo_t = self.emit_expr(e.lo, env, "nat")
            hi_c, hi_t = self.emit_expr(e.hi, env, "nat")
            lo_c = coerce(lo_c, lo_t, "nat")
            hi_c = coerce(hi_c, hi_t, "nat")
            env2 = dict(env)
            env2[e.var] = "nat"
            b_c, b_t = self.emit_expr(e.body, env2, elem_hint)
            if elem_hint != "any":
                b_c = coerce(b_c, b_t, elem_hint)
                b_t = elem_hint
            used = (e.var in b_c)
            binder = e.var if used else "_"
            if lo_c == "0":
                return (f"((List.range ({hi_c})).map (fun {binder} => {b_c}))", "list:" + b_t)
            if not used:
                return (f"((List.range (({hi_c}) - ({lo_c}))).map (fun _ => {b_c}))", "list:" + b_t)
            return (f"((List.range (({hi_c}) - ({lo_c}))).map (fun _k => let {e.var} := ({lo_c}) + _k; {b_c}))", "list:" + b_t)

        if isinstance(e, ode_canon.FieldExpr):
            bc, bt = self.emit_expr(e.base, env, "any")
            if e.field == "len":
                return (f"({bc}).length", "nat")
            raise ValueError(f"unsupported field {e.field} on {bt}")

        if isinstance(e, ode_canon.IndexExpr):
            bc, bt = self.emit_expr(e.base, env, "any")
            assert bt.startswith("list:"), f"index non-list: {bt}"
            et = bt[5:]
            ic, it = self.emit_expr(e.idx, env, "nat")
            ic = coerce(ic, it, "nat")
            getter = {"u8": "Accord.getU8", "u32": "Accord.getU32", "u64": "Accord.getU64"}[et]
            return (f"({getter} {bc} ({ic}))", et)

        if isinstance(e, ode_canon.CallExpr):
            assert isinstance(e.callee, ode_canon.IdentExpr)
            nm = e.callee.name
            if nm == "words":
                ac, at = self.emit_expr(e.args[0], env, "list:u8")
                return (f"(Accord.words {coerce(ac, at, 'list:u8')})", "list:u32")
            if nm == "bytes_of":
                ac, at = self.emit_expr(e.args[0], env, "list:u32")
                return (f"(Accord.bytes_of {coerce(ac, at, 'list:u32')})", "list:u8")
            if nm == "le_bytes":
                wc, wt = self.emit_expr(e.args[0], env, "nat")
                xc, xt = self.emit_expr(e.args[1], env, "list:u64")
                return (f"(Accord.le_bytes ({coerce(wc, wt, 'nat')}) ({coerce(xc, xt, 'list:u64')}))", "list:u8")
            if nm == "u8":
                ac, at = self.emit_expr(e.args[0], env, "any")
                return (coerce(ac, at, "u8"), "u8")
            if nm == "u32":
                ac, at = self.emit_expr(e.args[0], env, "any")
                return (coerce(ac, at, "u32"), "u32")
            if nm == "lo":
                ac, at = self.emit_expr(e.args[0], env, "u64")
                return (f"(Accord.lo64 ({coerce(ac, at, 'u64')}))", "u32")
            if nm == "hi":
                ac, at = self.emit_expr(e.args[0], env, "u64")
                return (f"(Accord.hi64 ({coerce(ac, at, 'u64')}))", "u32")
            if nm == "counter":
                ac, at = self.emit_expr(e.args[0], env, "u64")
                return (coerce(ac, at, "u64"), "u64")
            p_tys, r_ty = self.fn_sigs[nm]
            a_codes = []
            for a, pt in zip(e.args, p_tys):
                ac, at = self.emit_expr(a, env, pt)
                a_codes.append(f"({coerce(ac, at, pt)})")
            return (f"({nm} {' '.join(a_codes)})", r_ty)

        if isinstance(e, ode_canon.BinExpr):
            op = e.op
            if op in ("&&", "||"):
                lc, lt = self.emit_expr(e.lhs, env, "bool")
                rc, rt = self.emit_expr(e.rhs, env, "bool")
                return (f"({lc} {op} {rc})", "bool")
            if op in ("==", "!=", "<", "<=", ">", ">="):
                # Peek non-literal side to infer width
                if isinstance(e.lhs, ode_canon.IntLit) and not isinstance(e.rhs, ode_canon.IntLit):
                    rc, rt = self.emit_expr(e.rhs, env, "any")
                    lc, lt = self.emit_expr(e.lhs, env, rt)
                else:
                    lc, lt = self.emit_expr(e.lhs, env, "any")
                    rc, rt = self.emit_expr(e.rhs, env, lt)
                ct = common_num(lt, rt, lt)
                lc = coerce(lc, lt, ct)
                rc = coerce(rc, rt, ct)
                if op == "==":
                    return (f"(decide ({lc} = {rc}))", "bool")
                if op == "!=":
                    return (f"(decide ({lc} ≠ {rc}))", "bool")
                return (f"(decide ({lc} {op} {rc}))", "bool")
            if op == ">>>":
                lc, lt = self.emit_expr(e.lhs, env, "u32")
                rc, rt = self.emit_expr(e.rhs, env, "nat")
                return (f"(Accord.rotr32 ({coerce(lc, lt, 'u32')}) ({coerce(rc, rt, 'nat')}))", "u32")
            if op in ("<<", ">>"):
                # Determine target width: promote u8 shifts into u64 when hinted u64 or shift >= 8
                l_hint = hint if hint in ("u32", "u64") else "any"
                lc, lt = self.emit_expr(e.lhs, env, l_hint)
                rc, rt = self.emit_expr(e.rhs, env, "nat")
                out_ty = "u64" if (lt == "u8" and (hint == "u64" or (isinstance(e.rhs, ode_canon.IntLit) and e.rhs.value >= 8))) else (hint if hint in ("u32", "u64") and lt == "u8" else lt)
                if out_ty == "nat":
                    out_ty = "u64" if hint == "u64" else "nat"
                lc = coerce(lc, lt, out_ty)
                rc = coerce(rc, rt, out_ty)
                lean_op = "<<<" if op == "<<" else ">>>"
                return (f"({lc} {lean_op} {rc})", out_ty)
            if op in ("&", "|", "^"):
                l_hint = hint if hint in ("u8", "u32", "u64") else "any"
                lc, lt = self.emit_expr(e.lhs, env, l_hint)
                rc, rt = self.emit_expr(e.rhs, env, lt if lt != "nat" else l_hint)
                out_ty = common_num(lt, rt, l_hint if l_hint != "any" else "u64")
                if out_ty == "u8" and hint == "u64":
                    out_ty = "u64"
                lc = coerce(lc, lt, out_ty)
                rc = coerce(rc, rt, out_ty)
                lean_op = {"&": "&&&", "|": "|||", "^": "^^^"}[op]
                return (f"({lc} {lean_op} {rc})", out_ty)
            if op in ("+", "+%", "-", "-%", "*", "/", "%"):
                if isinstance(e.lhs, ode_canon.IntLit) and not isinstance(e.rhs, ode_canon.IntLit):
                    rc, rt = self.emit_expr(e.rhs, env, hint)
                    lc, lt = self.emit_expr(e.lhs, env, rt)
                else:
                    lc, lt = self.emit_expr(e.lhs, env, hint)
                    rc, rt = self.emit_expr(e.rhs, env, lt if lt != "u8" else hint)
                out_ty = common_num(lt, rt, hint if hint in ("u32", "u64", "nat") else lt)
                if out_ty == "u8" and hint in ("u32", "u64", "nat"):
                    out_ty = hint
                lc = coerce(lc, lt, out_ty)
                rc = coerce(rc, rt, out_ty)
                lean_op = {"+": "+", "+%": "+", "-": "-", "-%": "-", "*": "*", "/": "/", "%": "%"}[op]
                return (f"({lc} {lean_op} {rc})", out_ty)

        raise ValueError(f"unsupported expr: {type(e).__name__}: {e!r}")


def default_val(tag: str) -> str:
    if tag in ("u8", "u32", "u64"): return f"(0 : {lean_type(tag)})"
    if tag == "nat": return "0"
    if tag == "bool": return "false"
    if tag.startswith("list:"): return "[]"
    raise ValueError(f"no default for {tag}")


def export_object(obj_path: Path, mod_name: str, out_path: Path, *, verify: bool = True) -> dict:
    r = ode_audit.audit_binary(str(obj_path), verifier="both" if verify else "odeverify")
    assert r["verdict"] == "shown", f"audit failed for {obj_path}: {r}"
    ast = ode_canon.parse_ocl(r["canonical_ocl"])

    const_decls = [it for it in ast.items if isinstance(it, ode_canon.ConstDecl)]
    spec_fns = [it for it in ast.items if isinstance(it, ode_canon.SpecFnDecl)]
    contracts = [it for it in ast.items if isinstance(it, ode_canon.ContractDecl)]
    assert len(contracts) == 1

    fn_sigs: dict[str, tuple[list[str], str]] = {}
    for sf in spec_fns:
        fn_sigs[sf.name] = ([ocl_type(p.ty) for p in sf.params], ocl_type(sf.ret_ty))

    em = Emitter(fn_sigs)
    lines = [
        "/-",
        f"  AUTO-GENERATED BY ode_export_lean.py (DO NOT HAND-EDIT!)",
        f"  Source ELF64 object : {obj_path.name}",
        f"  Target              : {r['target']} ({r['abi']})",
        f"  BLAKE3(binary)      : {r['binary_b32']}",
        f"  BLAKE3(contract)    : {r['contract_b32']}",
        f"  Dual verifier       : {r['verifier_output']}",
        "-/",
        "import AccordPrelude",
        "",
        f"namespace Accord.{mod_name}",
        "",
        f'def contract_b32 : String := "{r["contract_b32"]}"',
        f'def binary_b32   : String := "{r["binary_b32"]}"',
        "",
    ]

    const_env: dict[str, str] = {}
    for cd in const_decls:
        ct = ocl_type(cd.ty)
        cc, cgot = em.emit_expr(cd.expr, const_env, ct)
        cc = coerce(cc, cgot, ct)
        const_env[cd.name] = ct
        lines.append(f"def {cd.name} : {lean_type(ct)} := {cc}")
    if const_decls:
        lines.append("")

    for sf in spec_fns:
        p_tags = [ocl_type(p.ty) for p in sf.params]
        r_tag = ocl_type(sf.ret_ty)
        env = dict(const_env)
        for p, t in zip(sf.params, p_tags):
            env[p.name] = t
        params_s = " ".join(f"({p.name} : {lean_type(t)})" for p, t in zip(sf.params, p_tags))
        body_c, body_t = em.emit_expr(sf.body, env, r_tag)
        body_c = coerce(body_c, body_t, r_tag)
        if sf.decreases is not None and sf.requires:
            req_cs = []
            for rq in sf.requires:
                rc, rt = em.emit_expr(rq, env, "bool")
                req_cs.append(rc)
            guard = " && ".join(req_cs)
            body_c = f"(if {guard} then {body_c} else {default_val(r_tag)})"
        lines.append(f"def {sf.name} {params_s} : {lean_type(r_tag)} :=")
        lines.append(f"  {body_c}")
        if sf.decreases is not None:
            dc, dt = em.emit_expr(sf.decreases, env, "nat")
            lines.append(f"termination_by {coerce(dc, dt, 'nat')}")
            lines.append("decreasing_by all_goals (simp_all; omega)")
        lines.append("")

    # Emit top-level `contract_eval` helper matching the `ensures` clause(s)
    lines.append(f"end Accord.{mod_name}")
    lines.append("")
    out_path.write_text("\n".join(lines))
    return r


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("obj", type=Path)
    ap.add_argument("--mod", required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    r = export_object(args.obj, args.mod, args.out)
    print(f"Exported {args.mod} ({r['contract_b32']}) -> {args.out}")


if __name__ == "__main__":
    main()
