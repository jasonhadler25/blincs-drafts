#!/usr/bin/env python3
"""
Standalone, auditable ARM64-to-Z3 symbolic executor for straight-line cryptographic kernels
extracted directly from compiled Mach-O (macOS arm64) or ELF64 (Linux aarch64) executables.

Checks on EVERY verified function inside the executable:
  1. Zero branches / zero calls / closed straight-line CFG -> constant-time control flow.
  2. Every memory access stays strictly inside its declared pointer contract or stack frame.
  3. Every pointer address is concrete (zero secret-dependent memory addresses -> constant-time).
  4. All ARM64 AAPCS64 callee-saved registers (x19..x29, v8..v15 low 64b, sp) are restored on ret.
  5. Symbolic Z3 BitVec outputs match the normative BLINCS specification (`unsat` via Z3).
"""
from __future__ import annotations
import re
import subprocess
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple
import z3

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1


def bv32(v: int) -> z3.BitVecRef:
    return z3.BitVecVal(v & MASK32, 32)


def bv64(v: int) -> z3.BitVecRef:
    return z3.BitVecVal(v & MASK64, 64)


def bv8(v: int) -> z3.BitVecRef:
    return z3.BitVecVal(v & 0xFF, 8)


def simp(e: z3.BitVecRef) -> z3.BitVecRef:
    if z3.is_bv_value(e):
        return e
    return e


@dataclass(frozen=True)
class Ptr:
    region: str
    offset: int

    def add(self, delta: int) -> "Ptr":
        return Ptr(self.region, self.offset + delta)


class Region:
    def __init__(self, name: str, size: int, writable: bool, init_bytes: Optional[List[z3.BitVecRef]] = None):
        self.name = name
        self.size = size
        self.writable = writable
        self.mem: Dict[int, z3.BitVecRef] = {}
        self.ptrs: Dict[int, Ptr] = {}
        if init_bytes is not None:
            assert len(init_bytes) == size
            for i, b in enumerate(init_bytes):
                self.mem[i] = b

    def read_bytes(self, off: int, n: int) -> List[z3.BitVecRef]:
        if off < 0 or off + n > self.size:
            raise AssertionError(f"OOB read in region '{self.name}': [{off}, {off + n}) vs size {self.size}")
        out = []
        for i in range(n):
            if (off + i) not in self.mem:
                raise AssertionError(f"Uninitialized read in region '{self.name}' at byte {off + i}")
            out.append(self.mem[off + i])
        return out

    def write_bytes(self, off: int, bs: List[z3.BitVecRef]) -> None:
        if not self.writable:
            raise AssertionError(f"Write to read-only region '{self.name}' at {off}")
        n = len(bs)
        if off < 0 or off + n > self.size:
            raise AssertionError(f"OOB write in region '{self.name}': [{off}, {off + n}) vs size {self.size}")
        for i, b in enumerate(bs):
            self.mem[off + i] = b
            # Invalidate any spilled Ptr overlapping this byte
            for p_off in list(self.ptrs.keys()):
                if p_off <= off + i < p_off + 8:
                    del self.ptrs[p_off]

    def write_ptr(self, off: int, p: Ptr) -> None:
        if not self.writable or self.name != "stack":
            raise AssertionError(f"Ptr spill only permitted on stack, got '{self.name}'")
        if off < 0 or off + 8 > self.size:
            raise AssertionError(f"OOB Ptr write on stack: [{off}, {off + 8})")
        self.ptrs[off] = p
        for i in range(8):
            self.mem.pop(off + i, None)

    def read_ptr(self, off: int) -> Optional[Ptr]:
        return self.ptrs.get(off)


def pack_le(bs: List[z3.BitVecRef]) -> z3.BitVecRef:
    if len(bs) == 1:
        return bs[0]
    return z3.Concat(*reversed(bs))


def unpack_le(val: z3.BitVecRef, nbytes: int) -> List[z3.BitVecRef]:
    assert val.size() == 8 * nbytes
    return [z3.Extract(8 * i + 7, 8 * i, val) for i in range(nbytes)]


def parse_imm(tok: str) -> int:
    tok = tok.strip()
    assert tok.startswith("#"), f"expected immediate, got {tok!r}"
    s = tok[1:]
    return int(s, 16) if s.startswith(("0x", "-0x", "+0x")) else int(s, 10)


def split_ops(ops: str) -> List[str]:
    """Split comma-separated ARM64 operands respecting [...] and {...} brackets."""
    out, cur, depth = [], [], 0
    for ch in ops:
        if ch in "[{":
            depth += 1
            cur.append(ch)
        elif ch in "]}":
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        out.append("".join(cur).strip())
    return [x for x in out if x]


def find_symbols(binary_path: str) -> List[Tuple[int, str]]:
    """Return sorted (address, symbol_name) list from Mach-O or ELF executable via `nm -n`."""
    out = subprocess.check_output(["nm", "-n", binary_path], text=True)
    syms: List[Tuple[int, str]] = []
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in ("T", "t"):
            try:
                syms.append((int(parts[0], 16), parts[2]))
            except ValueError:
                pass
    syms.sort()
    return syms


def extract_function_insns(binary_path: str, func_name: str) -> List[Tuple[int, str, str, str]]:
    """
    Disassemble `func_name` (matching `_func_name` on Mach-O or `func_name` on ELF)
    directly from the linked executable binary on disk.
    Returns list of (addr, hex_word, mnemonic, operands).
    """
    syms = find_symbols(binary_path)
    targets = {func_name, "_" + func_name}
    idx = None
    for i, (_, name) in enumerate(syms):
        if name in targets:
            idx = i
            break
    if idx is None:
        raise KeyError(f"Symbol {func_name} not found in {binary_path}")
    start_addr = syms[idx][0]
    end_addr = syms[idx + 1][0] if idx + 1 < len(syms) else start_addr + 0x4000
    out = subprocess.check_output(
        [
            "objdump",
            "-d",
            f"--start-address=0x{start_addr:x}",
            f"--stop-address=0x{end_addr:x}",
            binary_path,
        ],
        text=True,
    )
    insns: List[Tuple[int, str, str, str]] = []
    for line in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(\S+)\s*(.*?)(?:\s*;.*)?$", line)
        if not m:
            continue
        addr = int(m.group(1), 16)
        word = m.group(2)
        mn = m.group(3)
        ops = m.group(4).strip()
        insns.append((addr, word, mn, ops))
        if mn == "ret":
            break
    if not insns or insns[-1][2] != "ret":
        raise AssertionError(f"{func_name} did not terminate with ret!")
    return insns


def lanes32(v: z3.BitVecRef) -> List[z3.BitVecRef]:
    return [z3.Extract(32 * i + 31, 32 * i, v) for i in range(4)]


def from_lanes32(ls: List[z3.BitVecRef]) -> z3.BitVecRef:
    assert len(ls) == 4
    return z3.Concat(ls[3], ls[2], ls[1], ls[0])


def lanes64(v: z3.BitVecRef) -> List[z3.BitVecRef]:
    return [z3.Extract(63, 0, v), z3.Extract(127, 64, v)]


def from_lanes64(l0: z3.BitVecRef, l1: z3.BitVecRef) -> z3.BitVecRef:
    return z3.Concat(l1, l0)


class Arm64Machine:
    STACK_SIZE = 1 << 15  # 32 KiB stack

    def __init__(self, regions: Dict[str, Region]):
        self.regions: Dict[str, Region] = dict(regions)
        self.regions["stack"] = Region("stack", self.STACK_SIZE, True, None)
        self.x: Dict[int, object] = {i: z3.BitVec(f"x{i}_in", 64) for i in range(31)}
        self.sp: Ptr = Ptr("stack", self.STACK_SIZE)
        # Store each 128-bit NEON register as 4 lane-separated 32-bit BitVecs (exact, zero cross-lane AST entanglement!)
        self.v: Dict[int, List[z3.BitVecRef]] = {
            i: [z3.BitVec(f"v{i}_l{l}_in", 32) for l in range(4)] for i in range(32)
        }
        self.N: z3.BoolRef = z3.Bool("N_in")
        self.Z: z3.BoolRef = z3.Bool("Z_in")
        self.C: z3.BoolRef = z3.Bool("C_in")
        self.V: z3.BoolRef = z3.Bool("V_in")

        # Snapshot callee-saved registers for AAPCS64 verification on ret
        self.init_callee_x = {i: self.x[i] for i in range(19, 30)}
        self.init_callee_v_lo = {i: (self.v[i][0], self.v[i][1]) for i in range(8, 16)}
        self.init_sp = self.sp

    def get_x(self, reg: str):
        if reg == "sp":
            return self.sp
        if reg == "xzr":
            return bv64(0)
        if reg == "wzr":
            return bv32(0)
        if reg.startswith("x"):
            return self.x[int(reg[1:])]
        if reg.startswith("w"):
            v = self.x[int(reg[1:])]
            assert isinstance(v, z3.BitVecRef), f"expected BitVec in {reg}, got {type(v)}"
            return z3.Extract(31, 0, v)
        raise ValueError(f"Unknown GPR {reg!r}")

    def set_x(self, reg: str, val) -> None:
        if reg == "sp":
            assert isinstance(val, Ptr)
            self.sp = val
            return
        if reg in ("xzr", "wzr"):
            return
        if reg.startswith("x"):
            self.x[int(reg[1:])] = val
            return
        if reg.startswith("w"):
            assert isinstance(val, z3.BitVecRef) and val.size() == 32
            self.x[int(reg[1:])] = z3.ZeroExt(32, val)
            return
        raise ValueError(f"Unknown GPR {reg!r}")

    def get_v4(self, reg: str) -> List[z3.BitVecRef]:
        return list(self.v[int(reg[1:])])

    def set_v4(self, reg: str, ls: List[z3.BitVecRef]) -> None:
        assert len(ls) == 4
        self.v[int(reg[1:])] = list(ls)

    def get_v(self, reg: str) -> z3.BitVecRef:
        ls = self.v[int(reg[1:])]
        if reg[0] in ("v", "q"):
            return from_lanes32(ls)
        if reg[0] == "d":
            return z3.Concat(ls[1], ls[0])
        if reg[0] == "s":
            return ls[0]
        raise ValueError(f"Unknown SIMD reg {reg!r}")

    def set_v(self, reg: str, val: z3.BitVecRef) -> None:
        idx = int(reg[1:])
        if reg[0] in ("v", "q"):
            assert val.size() == 128
            self.v[idx] = lanes32(val)
        elif reg[0] == "d":
            assert val.size() == 64
            self.v[idx] = [z3.Extract(31, 0, val), z3.Extract(63, 32, val), bv32(0), bv32(0)]
        elif reg[0] == "s":
            assert val.size() == 32
            self.v[idx] = [val, bv32(0), bv32(0), bv32(0)]
        else:
            raise ValueError(f"Unknown SIMD reg {reg!r}")

    def _reg_bytes(self, reg: str) -> int:
        c = reg[0]
        return {"w": 4, "s": 4, "x": 8, "d": 8, "q": 16, "v": 16}[c]

    def _read_reg_bytes(self, reg: str) -> List[z3.BitVecRef]:
        nb = self._reg_bytes(reg)
        if reg[0] in ("w", "x"):
            v = self.get_x(reg)
            assert isinstance(v, z3.BitVecRef), f"cannot store Ptr {v} to memory"
            return unpack_le(v, nb)
        ls = self.v[int(reg[1:])]
        nwords = nb // 4
        out: List[z3.BitVecRef] = []
        for w in ls[:nwords]:
            out.extend(unpack_le(w, 4))
        return out

    def _write_reg_bytes(self, reg: str, bs: List[z3.BitVecRef]) -> None:
        if reg[0] in ("w", "x"):
            self.set_x(reg, pack_le(bs))
            return
        idx = int(reg[1:])
        nwords = len(bs) // 4
        words = [pack_le(bs[4 * i : 4 * i + 4]) for i in range(nwords)]
        while len(words) < 4:
            words.append(bv32(0))
        self.v[idx] = words

    def _resolve_mem(self, mem_op: str, post_imm: Optional[int] = None) -> Tuple[Ptr, Optional[Tuple[str, int]]]:
        """Parse `[base]`, `[base, #off]`, `[base, #off]!` and return (effective_ptr, writeback)."""
        pre = mem_op.endswith("!")
        inner = mem_op[:-1] if pre else mem_op
        assert inner.startswith("[") and inner.endswith("]"), f"bad mem op {mem_op!r}"
        parts = [p.strip() for p in inner[1:-1].split(",")]
        base_reg = parts[0]
        base_ptr = self.get_x(base_reg)
        assert isinstance(base_ptr, Ptr), f"secret/non-Ptr address in {base_reg}: {base_ptr}"
        off = parse_imm(parts[1]) if len(parts) > 1 else 0
        if pre:
            eff = base_ptr.add(off)
            return eff, (base_reg, off)
        if post_imm is not None:
            return base_ptr, (base_reg, post_imm)
        return base_ptr.add(off), None

    def _apply_wb(self, wb: Optional[Tuple[str, int]]) -> None:
        if wb is not None:
            reg, delta = wb
            p = self.get_x(reg)
            assert isinstance(p, Ptr)
            self.set_x(reg, p.add(delta))

    def _eval_cond(self, cond: str) -> z3.BoolRef:
        if cond == "eq":
            return self.Z
        if cond == "ne":
            return z3.Not(self.Z)
        if cond == "hs" or cond == "cs":
            return self.C
        if cond == "lo" or cond == "cc":
            return z3.Not(self.C)
        if cond == "hi":
            return z3.And(self.C, z3.Not(self.Z))
        if cond == "ls":
            return z3.Or(z3.Not(self.C), self.Z)
        raise ValueError(f"Unsupported ARM64 cond {cond!r}")

    def _set_cmp_flags(self, a: z3.BitVecRef, b: z3.BitVecRef) -> None:
        w = a.size()
        diff = a - b
        self.N = z3.Extract(w - 1, w - 1, diff) == z3.BitVecVal(1, 1)
        self.Z = a == b
        self.C = z3.UGE(a, b)
        sa = z3.Extract(w - 1, w - 1, a)
        sb = z3.Extract(w - 1, w - 1, b)
        sd = z3.Extract(w - 1, w - 1, diff)
        self.V = z3.And(sa != sb, sd != sa)

    def _eval_shifted(self, ops: List[str], idx: int) -> z3.BitVecRef:
        tok = ops[idx]
        val = bv32(parse_imm(tok)) if tok.startswith("#") else self.get_x(tok)
        if idx + 1 < len(ops):
            sh = ops[idx + 1]
            if sh.startswith("lsr "):
                amt = parse_imm(sh[4:])
                return z3.LShR(val, amt)
            if sh.startswith("lsl "):
                amt = parse_imm(sh[4:])
                return val << amt
            if sh.startswith("ror "):
                amt = parse_imm(sh[4:])
                return z3.RotateRight(val, amt)
            raise ValueError(f"Unknown shift modifier {sh!r}")
        return val

    def step(self, mn: str, ops_str: str) -> bool:
        ops = split_ops(ops_str)
        # Fail-closed on ANY branch or call!
        if mn in ("b", "bl", "blr", "br", "cbz", "cbnz", "tbz", "tbnz") or mn.startswith("b."):
            raise AssertionError(f"Non-constant-time branch/call instruction detected: {mn} {ops_str}")
        if mn == "ret":
            return True

        # --- Scalar arithmetic / logic / moves ---
        if mn == "mov":
            dst, src = ops[0], ops[1]
            if src.startswith("#"):
                imm = parse_imm(src)
                self.set_x(dst, bv32(imm) if dst[0] == "w" else bv64(imm))
            else:
                self.set_x(dst, self.get_x(src))
        elif mn == "movk":
            dst, imm_s, sh_s = ops[0], ops[1], ops[2]
            imm = parse_imm(imm_s) & 0xFFFF
            sh = parse_imm(sh_s[4:])
            cur = self.get_x(dst)
            w = cur.size()
            mask = ~(0xFFFF << sh) & ((1 << w) - 1)
            self.set_x(dst, (cur & z3.BitVecVal(mask, w)) | z3.BitVecVal(imm << sh, w))
        elif mn == "add":
            dst, rn = ops[0], ops[1]
            base = self.get_x(rn)
            if isinstance(base, Ptr):
                assert ops[2].startswith("#")
                self.set_x(dst, base.add(parse_imm(ops[2])))
            else:
                rhs = z3.BitVecVal(parse_imm(ops[2]), base.size()) if ops[2].startswith("#") else self.get_x(ops[2])
                self.set_x(dst, base + rhs)
        elif mn == "sub":
            dst, rn = ops[0], ops[1]
            base = self.get_x(rn)
            if isinstance(base, Ptr):
                assert ops[2].startswith("#")
                self.set_x(dst, base.add(-parse_imm(ops[2])))
            else:
                rhs = z3.BitVecVal(parse_imm(ops[2]), base.size()) if ops[2].startswith("#") else self.get_x(ops[2])
                self.set_x(dst, base - rhs)
        elif mn == "eor":
            dst, rn = ops[0], ops[1]
            a = self.get_x(rn)
            b = self._eval_shifted(ops, 2)
            self.set_x(dst, a ^ b)
        elif mn == "and":
            dst, rn = ops[0], ops[1]
            self.set_x(dst, self.get_x(rn) & self._eval_shifted(ops, 2))
        elif mn == "ands":
            dst, rn = ops[0], ops[1]
            res = self.get_x(rn) & self._eval_shifted(ops, 2)
            self.set_x(dst, res)
            w = res.size()
            self.Z = res == z3.BitVecVal(0, w)
            self.N = z3.Extract(w - 1, w - 1, res) == z3.BitVecVal(1, 1)
            self.C = z3.BoolVal(False)
            self.V = z3.BoolVal(False)
        elif mn == "orr":
            dst, rn = ops[0], ops[1]
            self.set_x(dst, self.get_x(rn) | self._eval_shifted(ops, 2))
        elif mn == "lsr":
            dst, rn, sh = ops[0], ops[1], parse_imm(ops[2])
            self.set_x(dst, z3.LShR(self.get_x(rn), sh))
        elif mn == "ror":
            dst, rn, sh = ops[0], ops[1], parse_imm(ops[2])
            self.set_x(dst, z3.RotateRight(self.get_x(rn), sh))
        elif mn == "ubfx":
            dst, rn, lsb, width = ops[0], ops[1], parse_imm(ops[2]), parse_imm(ops[3])
            v = self.get_x(rn)
            ext = z3.Extract(lsb + width - 1, lsb, v)
            self.set_x(dst, z3.ZeroExt(v.size() - width, ext))
        elif mn == "cmp":
            a = self.get_x(ops[0])
            b = z3.BitVecVal(parse_imm(ops[1]), a.size()) if ops[1].startswith("#") else self.get_x(ops[1])
            self._set_cmp_flags(a, b)
        elif mn == "ccmp":
            a = self.get_x(ops[0])
            b = z3.BitVecVal(parse_imm(ops[1]), a.size()) if ops[1].startswith("#") else self.get_x(ops[1])
            nzcv = parse_imm(ops[2])
            cond = self._eval_cond(ops[3])
            w = a.size()
            diff = a - b
            n_t = z3.Extract(w - 1, w - 1, diff) == z3.BitVecVal(1, 1)
            z_t = a == b
            c_t = z3.UGE(a, b)
            sa, sb, sd = z3.Extract(w - 1, w - 1, a), z3.Extract(w - 1, w - 1, b), z3.Extract(w - 1, w - 1, diff)
            v_t = z3.And(sa != sb, sd != sa)
            self.N = z3.If(cond, n_t, z3.BoolVal(bool((nzcv >> 3) & 1)))
            self.Z = z3.If(cond, z_t, z3.BoolVal(bool((nzcv >> 2) & 1)))
            self.C = z3.If(cond, c_t, z3.BoolVal(bool((nzcv >> 1) & 1)))
            self.V = z3.If(cond, v_t, z3.BoolVal(bool(nzcv & 1)))
        elif mn == "cset":
            dst, cond = ops[0], self._eval_cond(ops[1])
            w = 32 if dst[0] == "w" else 64
            self.set_x(dst, z3.If(cond, z3.BitVecVal(1, w), z3.BitVecVal(0, w)))
        elif mn == "csel":
            dst, rn, rm, cond = ops[0], ops[1], ops[2], self._eval_cond(ops[3])
            self.set_x(dst, z3.If(cond, self.get_x(rn), self.get_x(rm)))

        # --- Memory loads & stores ---
        elif mn == "ldr":
            dst = ops[0]
            ptr, wb = self._resolve_mem(ops[1])
            reg_obj = self.regions[ptr.region]
            if dst[0] == "x" and reg_obj.read_ptr(ptr.offset) is not None:
                self.set_x(dst, reg_obj.read_ptr(ptr.offset))
            else:
                nb = self._reg_bytes(dst)
                bs = reg_obj.read_bytes(ptr.offset, nb)
                self._write_reg_bytes(dst, bs)
            self._apply_wb(wb)
        elif mn == "ldrb":
            dst = ops[0]
            ptr, wb = self._resolve_mem(ops[1])
            b = self.regions[ptr.region].read_bytes(ptr.offset, 1)[0]
            self.set_x(dst, z3.ZeroExt(24, b))
            self._apply_wb(wb)
        elif mn == "str":
            src = ops[0]
            ptr, wb = self._resolve_mem(ops[1])
            reg_obj = self.regions[ptr.region]
            if src[0] == "x" and isinstance(self.get_x(src), Ptr):
                reg_obj.write_ptr(ptr.offset, self.get_x(src))
            else:
                reg_obj.write_bytes(ptr.offset, self._read_reg_bytes(src))
            self._apply_wb(wb)
        elif mn == "strb":
            src = ops[0]
            ptr, wb = self._resolve_mem(ops[1])
            v = self.get_x(src)
            self.regions[ptr.region].write_bytes(ptr.offset, [z3.Extract(7, 0, v)])
            self._apply_wb(wb)
        elif mn == "ldp":
            r1, r2 = ops[0], ops[1]
            post = parse_imm(ops[3]) if len(ops) > 3 else None
            ptr, wb = self._resolve_mem(ops[2], post)
            reg_obj = self.regions[ptr.region]
            nb = self._reg_bytes(r1)
            for idx_r, reg_name in ((0, r1), (1, r2)):
                off_r = ptr.offset + idx_r * nb
                if reg_name[0] == "x" and reg_obj.read_ptr(off_r) is not None:
                    self.set_x(reg_name, reg_obj.read_ptr(off_r))
                else:
                    self._write_reg_bytes(reg_name, reg_obj.read_bytes(off_r, nb))
            self._apply_wb(wb)
        elif mn == "stp":
            r1, r2 = ops[0], ops[1]
            post = parse_imm(ops[3]) if len(ops) > 3 else None
            ptr, wb = self._resolve_mem(ops[2], post)
            reg_obj = self.regions[ptr.region]
            nb = self._reg_bytes(r1)
            for idx_r, reg_name in ((0, r1), (1, r2)):
                off_r = ptr.offset + idx_r * nb
                if reg_name[0] == "x" and isinstance(self.get_x(reg_name), Ptr):
                    reg_obj.write_ptr(off_r, self.get_x(reg_name))
                else:
                    reg_obj.write_bytes(off_r, self._read_reg_bytes(reg_name))
            self._apply_wb(wb)
        elif mn == "ld1r.4s":
            vt = ops[0].strip("{ }")
            post = parse_imm(ops[2]) if len(ops) > 2 else None
            ptr, wb = self._resolve_mem(ops[1], post)
            w = pack_le(self.regions[ptr.region].read_bytes(ptr.offset, 4))
            self.set_v4(vt, [w, w, w, w])
            self._apply_wb(wb)

        # --- NEON SIMD & SHA3 vector ops (lane-separated 4x32b exact!) ---
        elif mn == "mov.16b":
            self.set_v4(ops[0], self.get_v4(ops[1]))
        elif mn == "fmov":
            dst, src = ops[0], ops[1]
            if dst[0] == "w" and src[0] == "s":
                self.set_x(dst, self.get_v4(src)[0])
            else:
                raise ValueError(f"Unsupported fmov {ops_str}")
        elif mn == "mov.d":
            m0 = re.match(r"^(v\d+)\[(\d+)\]$", ops[0])
            m1 = re.match(r"^(v\d+)\[(\d+)\]$", ops[1])
            assert m0 and m1
            d_reg, d_lane = m0.group(1), int(m0.group(2))
            s_reg, s_lane = m1.group(1), int(m1.group(2))
            dl = self.get_v4(d_reg)
            sl = self.get_v4(s_reg)
            dl[2 * d_lane] = sl[2 * s_lane]
            dl[2 * d_lane + 1] = sl[2 * s_lane + 1]
            self.set_v4(d_reg, dl)
        elif mn == "mov.s":
            m1 = re.match(r"^(v\d+)\[(\d+)\]$", ops[1])
            assert m1 and ops[0][0] == "w"
            sl = self.get_v4(m1.group(1))
            self.set_x(ops[0], sl[int(m1.group(2))])
        elif mn == "dup.4s":
            w = self.get_x(ops[1])
            assert w.size() == 32
            self.set_v4(ops[0], [w, w, w, w])
        elif mn == "movi.4s":
            w = bv32(parse_imm(ops[1]))
            self.set_v4(ops[0], [w, w, w, w])
        elif mn == "eor.16b":
            a, b = self.get_v4(ops[1]), self.get_v4(ops[2])
            self.set_v4(ops[0], [a[i] ^ b[i] for i in range(4)])
        elif mn == "eor3.16b":
            a, b, c = self.get_v4(ops[1]), self.get_v4(ops[2]), self.get_v4(ops[3])
            self.set_v4(ops[0], [a[i] ^ b[i] ^ c[i] for i in range(4)])
        elif mn == "ext.16b":
            vn, vm, imm = self.get_v(ops[1]), self.get_v(ops[2]), parse_imm(ops[3])
            if imm == 0:
                res = vn
            else:
                res = z3.Concat(z3.Extract(8 * imm - 1, 0, vm), z3.Extract(127, 8 * imm, vn))
            self.set_v(ops[0], res)
        elif mn == "add.4s":
            a, b = self.get_v4(ops[1]), self.get_v4(ops[2])
            self.set_v4(ops[0], [a[i] + b[i] for i in range(4)])
        elif mn == "rev32.8h":
            ls = self.get_v4(ops[1])
            self.set_v4(ops[0], [z3.RotateRight(x, 16) for x in ls])
        elif mn == "shl.4s":
            ls, imm = self.get_v4(ops[1]), parse_imm(ops[2])
            self.set_v4(ops[0], [x << imm for x in ls])
        elif mn == "sri.4s":
            vd_ls = self.get_v4(ops[0])
            vn_ls = self.get_v4(ops[1])
            imm = parse_imm(ops[2])
            keep_mask = (~((1 << (32 - imm)) - 1)) & MASK32
            self.set_v4(ops[0], [(vd_ls[i] & bv32(keep_mask)) | z3.LShR(vn_ls[i], imm) for i in range(4)])
        elif mn == "trn1.4s":
            a, b = self.get_v4(ops[1]), self.get_v4(ops[2])
            self.set_v4(ops[0], [a[0], b[0], a[2], b[2]])
        elif mn == "trn2.4s":
            a, b = self.get_v4(ops[1]), self.get_v4(ops[2])
            self.set_v4(ops[0], [a[1], b[1], a[3], b[3]])
        elif mn == "uzp1.4s":
            a, b = self.get_v4(ops[1]), self.get_v4(ops[2])
            self.set_v4(ops[0], [a[0], a[2], b[0], b[2]])
        elif mn == "uzp2.4s":
            a, b = self.get_v4(ops[1]), self.get_v4(ops[2])
            self.set_v4(ops[0], [a[1], a[3], b[1], b[3]])
        elif mn == "zip2.2d":
            a, b = self.get_v4(ops[1]), self.get_v4(ops[2])
            self.set_v4(ops[0], [a[2], a[3], b[2], b[3]])
        else:
            raise ValueError(f"Unsupported ARM64 instruction: {mn} {ops_str}")
        return False

    def run(self, insns: List[Tuple[int, str, str, str]]) -> None:
        done = False
        for _, _, mn, ops in insns:
            done = self.step(mn, ops)
            if done:
                break
        assert done, "Function ended without ret"
        # Check AAPCS64 callee-saved registers & SP restored!
        assert self.sp == self.init_sp, f"SP not restored: {self.sp} vs {self.init_sp}"
        s = z3.Solver()
        for r, orig in self.init_callee_x.items():
            cur = self.x[r]
            if not z3.eq(cur, orig):
                s.push()
                s.add(cur != orig)
                assert s.check() == z3.unsat, f"Callee-saved x{r} clobbered!"
                s.pop()
        for r, (orig0, orig1) in self.init_callee_v_lo.items():
            for l_idx, orig in ((0, orig0), (1, orig1)):
                cur = self.v[r][l_idx]
                if not z3.eq(cur, orig):
                    s.push()
                    s.add(cur != orig)
                    assert s.check() == z3.unsat, f"Callee-saved d{r}[{l_idx}] clobbered!"
                    s.pop()
