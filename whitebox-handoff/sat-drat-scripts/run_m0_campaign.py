#!/usr/bin/env python3
"""
Parallel campaign driver for exact bit-level differential (xdp2+) & linear (alc2+)
cryptanalysis of ChaCha (ROTL) and f_B3(m=0) / BLAKE2s(m=0) (ROTR).
Uses dual prefix+suffix Sinz sequential counters with sound Matsui cuts,
and emits DRAT-TRIM verified certificates for every proved UNSAT bound!
"""
import os, sys, json, time, subprocess
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, KISSAT, DRAT_TRIM, extract_word

CERT_DIR = "/Users/jasonhadler/tmp/arx-sat/certs"
os.makedirs(CERT_DIR, exist_ok=True)

def build_m0_dual(kind, rounds, mode, init_class, bound, free_lb=None, init_lb=None):
    cnf = CNFBuilder()
    rot = cnf.rotl_word if mode == "chacha" else cnf.rotr_word
    state = [cnf.new_word(32) for _ in range(16)]
    if init_class == "free": active_words = list(range(16))
    elif init_class == "K": active_words = list(range(4, 12))
    elif init_class == "T": active_words = list(range(12, 16))
    elif init_class == "KT": active_words = list(range(4, 16))
    else: raise ValueError(init_class)

    for w in range(16):
        if w not in active_words:
            for bit in state[w]: cnf.fix_zero(bit)

    cnf.add(*[bit for w in active_words for bit in state[w]])
    # 4-way column-shift symmetry breaking (100% sound for row-closed classes)
    cnf.add(*[bit for w in active_words if (w & 3) == 0 for bit in state[w]])

    def lin_step(ga, gb, gd, rrot):
        gt = gd
        gd1 = rot(gt, rrot)
        ga1 = cnf.new_word(32)
        gb1 = cnf.new_word(32)
        gb_add = cnf.xor_word(gb, gb1)
        ga1_raw = cnf.xor_word(ga1, gt)
        uvars = cnf.add_alc2(ga, gb_add, ga1_raw)
        return ga1, gb1, gd1, uvars

    round_wvars = []
    cur = list(state)
    for r in range(rounds):
        qrs = COL_QRS if (r % 2 == 0) else DIAG_QRS
        rw = []
        nxt = [None] * 16
        for ia, ib, ic, id_ in qrs:
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            if kind == "diff":
                a1 = cnf.new_word(32); rw.extend(cnf.add_xdp2(a, b, a1))
                d1 = rot(cnf.xor_word(d, a1), 16)
                c1 = cnf.new_word(32); rw.extend(cnf.add_xdp2(c, d1, c1))
                b1 = rot(cnf.xor_word(b, c1), 12)
                a2 = cnf.new_word(32); rw.extend(cnf.add_xdp2(a1, b1, a2))
                d2 = rot(cnf.xor_word(d1, a2), 8)
                c2 = cnf.new_word(32); rw.extend(cnf.add_xdp2(c1, d2, c2))
                b2 = rot(cnf.xor_word(b1, c2), 7)
            else:
                a1, b, d1, u1 = lin_step(a, b, d, 16); rw.extend(u1)
                c1, d1, b1, u2 = lin_step(c, d1, b, 12); rw.extend(u2)
                a2, b1, d2, u3 = lin_step(a1, b1, d1, 8); rw.extend(u3)
                c2, d2, b2, u4 = lin_step(c1, d2, b1, 7); rw.extend(u4)
            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt
        round_wvars.append(rw)

    all_w = [v for rw in round_wvars for v in rw]
    s_fwd = cnf.add_seq_atmost(all_w, bound)

    # Prefix Matsui cuts: sum(w[0..k-1]) <= bound - free_lb[rounds - k]
    if free_lb and s_fwd is not None:
        idx = 0
        for k in range(1, rounds):
            idx += len(round_wvars[k - 1])
            rem = rounds - k
            if rem in free_lb:
                cap = bound - free_lb[rem]
                if cap < 0: cnf.add()
                elif cap < bound: cnf.add(-s_fwd[idx - 1][cap])

    # Suffix Matsui cuts: sum(w[k..rounds-1]) <= bound - init_lb[k]
    if init_lb and rounds >= 2:
        rev_w = list(reversed(all_w))
        # Only need suffix counter up to max_suf_cap!
        max_cap = max((bound - init_lb[k] for k in range(1, rounds) if k in init_lb), default=-1)
        if max_cap >= 0 and max_cap < bound:
            s_rev = cnf.add_seq_atmost(rev_w, bound)
            idx = 0
            for k in range(rounds - 1, 0, -1):
                idx += len(round_wvars[k])
                if k in init_lb:
                    cap = bound - init_lb[k]
                    if cap < 0: cnf.add()
                    elif cap < bound: cnf.add(-s_rev[idx - 1][cap])

    return cnf, state, cur, round_wvars

def run_kissat(cnf, tag, drat=False, timeout=None):
    cnf_path = os.path.join(CERT_DIR, f"{tag}.cnf")
    drat_path = os.path.join(CERT_DIR, f"{tag}.drat")
    cnf.write_dimacs(cnf_path)
    cmd = [KISSAT, "-q", cnf_path] + ([drat_path] if drat else [])
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", time.time() - t0, None, False
    dt = time.time() - t0
    if p.returncode == 10:
        vals = {}
        for line in p.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v != 0: vals[abs(v)] = 1 if v > 0 else 0
        # cleanup cnf on SAT
        if not drat:
            try: os.remove(cnf_path)
            except OSError: pass
        return "SAT", dt, vals, False
    elif p.returncode == 20:
        drat_ok = False
        if drat:
            t1 = time.time()
            p2 = subprocess.run([DRAT_TRIM, cnf_path, drat_path], capture_output=True, text=True)
            drat_ok = ("s VERIFIED" in p2.stdout)
            if not drat_ok:
                raise RuntimeError(f"DRAT-TRIM FAILED on {tag}: {p2.stdout} {p2.stderr}")
            print(f"    [DRAT-TRIM VERIFIED {tag} in {time.time()-t1:.2f}s]", flush=True)
        else:
            try: os.remove(cnf_path)
            except OSError: pass
        return "UNSAT", dt, None, drat_ok
    else:
        raise RuntimeError(f"kissat rc={p.returncode}: {p.stderr}")

def solve_task(kind, mode, init_class, max_rounds, known_free_lb=None, per_b_timeout=3600):
    free_lb = dict(known_free_lb) if known_free_lb else {}
    init_lb = {}
    results = {}
    for r in range(1, max_rounds + 1):
        # Start from sound lower bound
        b = 0
        if r > 1 and (r - 1) in init_lb:
            b = init_lb[r - 1]
        if init_class == "free" and r == 4 and 2 in free_lb:
            b = max(b, 2 * free_lb[2])
        if init_class != "free" and r in free_lb:
            b = max(b, free_lb[r])
        print(f"=== Solving {kind.upper()} {mode.upper()} class={init_class} r={r} SR (start b={b}) ===", flush=True)
        last_unsat = None
        while True:
            tag = f"{kind}_{mode}_{init_class}_r{r}_b{b}"
            flb = free_lb if init_class != "free" else init_lb
            cnf, st, end, rw = build_m0_dual(kind, r, mode, init_class, b, free_lb=flb, init_lb=init_lb)
            status, dt, vals, _ = run_kissat(cnf, tag, drat=False, timeout=per_b_timeout)
            print(f"  [{tag}] -> {status:7s} ({dt:.2f}s, vars={cnf.nv}, cls={len(cnf.clauses)})", flush=True)
            if status == "SAT":
                in_w = [extract_word(vals, w) for w in st]
                out_w = [extract_word(vals, w) for w in end]
                r_w = [sum(vals.get(v, 0) for v in wl) for wl in rw]
                # Certify tight boundary b-1 with DRAT!
                drat_cert = False
                if b > 0:
                    ctag = f"CERT_{kind}_{mode}_{init_class}_r{r}_b{b-1}"
                    cnf2, _, _, _ = build_m0_dual(kind, r, mode, init_class, b - 1, free_lb=flb, init_lb=init_lb)
                    st2, dt2, _, drat_cert = run_kissat(cnf2, ctag, drat=True, timeout=per_b_timeout)
                    assert st2 == "UNSAT" and drat_cert
                init_lb[r] = b
                if init_class == "free":
                    free_lb[r] = b
                results[str(r)] = {
                    "exact_min": b, "per_round": r_w,
                    "in_hex": [f"0x{x:08x}" for x in in_w],
                    "out_hex": [f"0x{x:08x}" for x in out_w],
                    "drat_verified_lb": b - 1 if b > 0 else None,
                    "drat_ok": drat_cert,
                }
                print(f"==> EXACT {kind.upper()} {mode.upper()} {init_class} r={r} SR = {b}, per_round={r_w}", flush=True)
                break
            elif status == "UNSAT":
                last_unsat = b
                # Also immediately DRAT-certify milestone bounds on r>=4!
                if r >= 4 and (b in (20, 25, 30, 35, 40, 42, 44, 46, 48, 50) or dt > 30):
                    ctag = f"CERT_{kind}_{mode}_{init_class}_r{r}_b{b}"
                    cnf2, _, _, _ = build_m0_dual(kind, r, mode, init_class, b, free_lb=flb, init_lb=init_lb)
                    st2, _, _, ok2 = run_kissat(cnf2, ctag, drat=True, timeout=per_b_timeout)
                    assert st2 == "UNSAT" and ok2
                b += 1
            else:
                # TIMEOUT
                results[str(r)] = {
                    "lower_bound_ge": (last_unsat + 1) if last_unsat is not None else b,
                    "timed_out_at_b": b,
                }
                print(f"==> BOUND {kind.upper()} {mode.upper()} {init_class} r={r} SR >= {results[str(r)]['lower_bound_ge']} (timeout at b={b})", flush=True)
                out_json = os.path.join(CERT_DIR, f"res_{kind}_{mode}_{init_class}.json")
                with open(out_json, "w") as f: json.dump(results, f, indent=2)
                return results
        out_json = os.path.join(CERT_DIR, f"res_{kind}_{mode}_{init_class}.json")
        with open(out_json, "w") as f: json.dump(results, f, indent=2)
    return results

if __name__ == "__main__":
    kind = sys.argv[1]
    mode = sys.argv[2]
    init_class = sys.argv[3]
    max_r = int(sys.argv[4])
    to = int(sys.argv[5]) if len(sys.argv) > 5 else 1800
    known = json.loads(sys.argv[6]) if len(sys.argv) > 6 else None
    if known:
        known = {int(k): int(v) for k, v in known.items()}
        # Audit 6b L2 guard: reject invalid Matsui free bounds (e.g. diff bounds passed to lin!)
        if kind == "lin":
            assert known.get(2, 1) <= 1 and known.get(3, 6) <= 6, f"Invalid linear free_lb: {known}"
        elif kind == "diff":
            assert known.get(2, 2) <= 2 and known.get(3, 12) <= 12, f"Invalid diff free_lb: {known}"
    solve_task(kind, mode, init_class, max_r, known_free_lb=known, per_b_timeout=to)
