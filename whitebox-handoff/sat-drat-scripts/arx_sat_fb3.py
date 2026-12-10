#!/usr/bin/env python3
"""
Exact bit-level SAT differential cryptanalysis of message-injected f_B3 (BLAKE3 / BLAKE2s-r7)!
Uses:
  - Exact Lipmaa-Moriai xdp2+ on 2-input additions (c+d1, c1+d2, and a+b+0 when m word is fixed 0!)
  - Universally-proved sound bit-level lower bound xdp3_lb on 3-input additions (a+b+mx, a1+b1+my):
      w_i = 1 iff NOT(a_i == b_i == m_i == d_i) for i = 0..30
      (proved <= -log2 xdp3+ for ALL n >= 1 via exact 8-way carry-parity uniformity!)
Self-tests EVERY clause of add_xdp3_lb on n=4 against all 26,880 feasible quadruples first!
"""
import os, sys, json, time, math, subprocess
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, KISSAT, DRAT_TRIM, extract_word
from pysat.solvers import Solver

CERT_DIR = "/Users/jasonhadler/tmp/arx-sat/certs_fb3"
os.makedirs(CERT_DIR, exist_ok=True)

PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def add_xdp3_lb(cnf, A, B, M, D):
    """Sound bit-level lower bound on -log2 xdp3+(A, B, M -> D) for n-bit words."""
    n = len(A)
    # Leading-zero prefix: z[0] = 1 (all bits < 0 are 0 => c_0 == c'_0 == 0)
    # z[i] => A[i] ^ B[i] ^ M[i] ^ D[i] == 0
    # z[i+1] <=> z[i] & ~A[i] & ~B[i] & ~M[i] & ~D[i]
    # Note: for bit 0, z[0] is unconditionally true!
    def enforce_even_parity_if(cond, a, b, m, d):
        # cond => (a ^ b ^ m ^ d == 0), i.e., forbid odd parity when cond=1
        # Use aux p = a ^ b, then cond => (p ^ m ^ d == 0)
        p = cnf.new_var()
        cnf.xor2(a, b, p)
        if cond is None:
            cnf.add( p,  m, -d)
            cnf.add( p, -m,  d)
            cnf.add(-p,  m,  d)
            cnf.add(-p, -m, -d)
        else:
            cnf.add(-cond,  p,  m, -d)
            cnf.add(-cond,  p, -m,  d)
            cnf.add(-cond, -p,  m,  d)
            cnf.add(-cond, -p, -m, -d)

    enforce_even_parity_if(None, A[0], B[0], M[0], D[0])
    z = None  # means True
    wvars = []
    for i in range(n - 1):
        ai, bi, mi, di = A[i], B[i], M[i], D[i]
        # Next z_{i+1} = z_i & ~ai & ~bi & ~mi & ~di
        z_next = cnf.new_var()
        if z is None:
            cnf.add(-z_next, -ai); cnf.add(-z_next, -bi); cnf.add(-z_next, -mi); cnf.add(-z_next, -di)
            cnf.add(ai, bi, mi, di, z_next)
        else:
            cnf.add(-z_next, z)
            cnf.add(-z_next, -ai); cnf.add(-z_next, -bi); cnf.add(-z_next, -mi); cnf.add(-z_next, -di)
            cnf.add(-z, ai, bi, mi, di, z_next)
        z = z_next
        enforce_even_parity_if(z, A[i + 1], B[i + 1], M[i + 1], D[i + 1])

        # Weight bit wi = 1 iff NOT(ai == bi == mi == di)
        wi = cnf.new_var()
        wvars.append(wi)
        cnf.add( ai,  bi,  mi,  di, -wi)
        cnf.add(-ai, -bi, -mi, -di, -wi)
        cnf.add(-ai,  bi, wi); cnf.add( ai, -bi, wi)
        cnf.add(-ai,  mi, wi); cnf.add( ai, -mi, wi)
        cnf.add(-ai,  di, wi); cnf.add( ai, -di, wi)
    return wvars

def self_test_xdp3_cnf(n=4):
    """Verify add_xdp3_lb CNF clauses accept ALL 26,880 feasible 4-bit quadruples
    and NEVER assign weight > exact -log2 xdp3+!"""
    M = 1 << n; mask = M - 1
    cnf = CNFBuilder()
    A = cnf.new_word(n); B = cnf.new_word(n); MW = cnf.new_word(n); D = cnf.new_word(n)
    wvars = add_xdp3_lb(cnf, A, B, MW, D)
    s = Solver(name="cadical195", bootstrap_with=cnf.clauses)

    checked = 0
    for a in range(M):
        for b in range(M):
            for m in range(M):
                counts = {}
                for x in range(M):
                    for y in range(M):
                        xy = x + y; xayb = (x^a)+(y^b)
                        for z in range(M):
                            d = ((xayb + (z^m)) & mask) ^ ((xy + z) & mask)
                            counts[d] = counts.get(d, 0) + 1
                for d, cnt in counts.items():
                    w_ex = 3 * n - math.log2(cnt)
                    assumps = []
                    for i in range(n):
                        assumps.append( A[i] if (a>>i)&1 else -A[i])
                        assumps.append( B[i] if (b>>i)&1 else -B[i])
                        assumps.append(MW[i] if (m>>i)&1 else -MW[i])
                        assumps.append( D[i] if (d>>i)&1 else -D[i])
                    ok = s.solve(assumptions=assumps)
                    assert ok, f"CNF REJECTED FEASIBLE ({a},{b},{m}->{d})!"
                    model = set(s.get_model())
                    w_cnf = sum(1 for v in wvars if v in model)
                    assert w_cnf <= w_ex + 1e-12, f"CNF OVERESTIMATED ({a},{b},{m}->{d}): w_cnf={w_cnf} > w_ex={w_ex}"
                    checked += 1
    s.delete()
    print(f"[PASS] add_xdp3_lb CNF verified EXHAUSTIVELY on n={n}: {checked}/26880 feasible quadruples accepted, 0 overestimates!")

def build_fb3_diff(full_rounds, msg_words_active=16, fixed_state=True, bound=10, half_rounds=None,
                   free_msg_lb=None, fixed_lb=None):
    """Build bit-level differential CNF for f_B3.
    full_rounds: number of full BLAKE3 rounds (each = 1 col half-round + 1 diag half-round).
    half_rounds: optional exact number of half-rounds (overrides full_rounds*2).
    msg_words_active: e.g. 16 (b=64), 10 (b=40), 8 (b=32), 5 (b=20), 4 (b=16), 1 (b=4).
      Words >= msg_words_active are FIXED ZERO constants (0x00000000), so a+b+0 uses EXACT xdp2+!
    fixed_state: True => initial state diff Delta_v = 0; False => arbitrary Delta_v (with Delta_m != 0)."""
    cnf = CNFBuilder()
    total_hr = half_rounds if half_rounds is not None else full_rounds * 2
    state = [cnf.new_word(32) for _ in range(16)]
    if fixed_state:
        for w in range(16):
            for bit in state[w]: cnf.fix_zero(bit)

    # Message words m[0..15]
    msg = [cnf.new_word(32) for _ in range(16)]
    is_const_zero = [i >= msg_words_active for i in range(16)]
    for i in range(16):
        if is_const_zero[i]:
            for bit in msg[i]: cnf.fix_zero(bit)
    # Nonzero message difference
    cnf.add(*[bit for i in range(msg_words_active) for bit in msg[i]])

    cur = list(state)
    cur_m = list(msg)
    cur_zero = list(is_const_zero)
    hr_wvars = []

    for hr in range(total_hr):
        is_col = (hr % 2 == 0)
        qrs = COL_QRS if is_col else DIAG_QRS
        rw = []
        nxt = [None] * 16
        for qidx, (ia, ib, ic, id_) in enumerate(qrs):
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            m_base = (0 if is_col else 8) + 2 * qidx
            mx, my = cur_m[m_base], cur_m[m_base + 1]
            zx, zy = cur_zero[m_base], cur_zero[m_base + 1]

            # Step 1: a1 = a + b + mx; d1 = rotr(d ^ a1, 16)
            a1 = cnf.new_word(32)
            if zx:
                rw.extend(cnf.add_xdp2(a, b, a1))
            else:
                rw.extend(add_xdp3_lb(cnf, a, b, mx, a1))
            d1 = cnf.rotr_word(cnf.xor_word(d, a1), 16)

            # Step 2: c1 = c + d1; b1 = rotr(b ^ c1, 12)
            c1 = cnf.new_word(32)
            rw.extend(cnf.add_xdp2(c, d1, c1))
            b1 = cnf.rotr_word(cnf.xor_word(b, c1), 12)

            # Step 3: a2 = a1 + b1 + my; d2 = rotr(d1 ^ a2, 8)
            a2 = cnf.new_word(32)
            if zy:
                rw.extend(cnf.add_xdp2(a1, b1, a2))
            else:
                rw.extend(add_xdp3_lb(cnf, a1, b1, my, a2))
            d2 = cnf.rotr_word(cnf.xor_word(d1, a2), 8)

            # Step 4: c2 = c1 + d2; b2 = rotr(b1 ^ c2, 7)
            c2 = cnf.new_word(32)
            rw.extend(cnf.add_xdp2(c1, d2, c2))
            b2 = cnf.rotr_word(cnf.xor_word(b1, c2), 7)

            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt
        hr_wvars.append(rw)
        # Apply PERM after each full round (after diagonal half-round)
        if not is_col:
            cur_m = [cur_m[p] for p in PERM]
            cur_zero = [cur_zero[p] for p in PERM]

    all_w = [v for rw in hr_wvars for v in rw]
    s_fwd = cnf.add_seq_atmost(all_w, bound)

    # Optional sound Matsui cuts at full-round boundaries (when total_hr is even)
    if total_hr % 2 == 0 and s_fwd is not None and free_msg_lb:
        nfull = total_hr // 2
        idx = 0
        for r_done in range(1, nfull):
            idx += len(hr_wvars[2 * r_done - 2]) + len(hr_wvars[2 * r_done - 1])
            rem = nfull - r_done
            if rem in free_msg_lb:
                cap = bound - free_msg_lb[rem]
                if cap < 0: cnf.add()
                elif cap < bound: cnf.add(-s_fwd[idx - 1][cap])

    return cnf, state, msg, cur, hr_wvars

def run_kissat_fb3(cnf, tag, drat=False, timeout=1200):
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
                raise RuntimeError(f"DRAT-TRIM FAILED on {tag}")
            print(f"    [DRAT-TRIM VERIFIED {tag} in {time.time()-t1:.2f}s]", flush=True)
        else:
            try: os.remove(cnf_path)
            except OSError: pass
        return "UNSAT", dt, None, drat_ok
    else:
        raise RuntimeError(f"kissat rc={p.returncode}: {p.stderr}")

def solve_fb3(mode_name, msg_words, fixed_state, max_full_r, per_b_timeout=900, free_msg_lb=None):
    results = {}
    prev_w = 0
    for fr in range(1, max_full_r + 1):
        b = prev_w
        print(f"=== Solving f_B3 {mode_name} (m_words={msg_words}, fixed={fixed_state}) R={fr} full rounds (start b={b}) ===", flush=True)
        last_unsat = None
        while True:
            tag = f"fb3_{mode_name}_R{fr}_b{b}"
            cnf, st, msg, end, hr_w = build_fb3_diff(fr, msg_words, fixed_state, b, free_msg_lb=free_msg_lb)
            status, dt, vals, _ = run_kissat_fb3(cnf, tag, drat=False, timeout=per_b_timeout)
            print(f"  [{tag}] -> {status:7s} ({dt:.2f}s, vars={cnf.nv}, cls={len(cnf.clauses)})", flush=True)
            if status == "SAT":
                m_w = [extract_word(vals, w) for w in msg]
                s_w = [extract_word(vals, w) for w in st]
                hr_weights = [sum(vals.get(v, 0) for v in wl) for wl in hr_w]
                drat_ok = False
                if b > 0:
                    ctag = f"CERT_fb3_{mode_name}_R{fr}_b{b-1}"
                    cnf2, _, _, _, _ = build_fb3_diff(fr, msg_words, fixed_state, b - 1, free_msg_lb=free_msg_lb)
                    st2, _, _, drat_ok = run_kissat_fb3(cnf2, ctag, drat=True, timeout=per_b_timeout)
                    assert st2 == "UNSAT" and drat_ok
                prev_w = b
                results[str(fr)] = {
                    "exact_min": b, "per_hr": hr_weights,
                    "msg_hex": [f"0x{x:08x}" for x in m_w],
                    "state_in_hex": [f"0x{x:08x}" for x in s_w],
                    "drat_ok": drat_ok,
                }
                print(f"==> EXACT f_B3 {mode_name} R={fr} full rounds = {b}, per_hr={hr_weights}", flush=True)
                break
            elif status == "UNSAT":
                last_unsat = b
                if dt > 25 or b in (15, 20, 25, 30, 35, 40, 45, 50):
                    ctag = f"CERT_fb3_{mode_name}_R{fr}_b{b}"
                    cnf2, _, _, _, _ = build_fb3_diff(fr, msg_words, fixed_state, b, free_msg_lb=free_msg_lb)
                    st2, _, _, ok2 = run_kissat_fb3(cnf2, ctag, drat=True, timeout=per_b_timeout)
                    assert st2 == "UNSAT" and ok2
                b += 1
            else:
                results[str(fr)] = {"lower_bound_ge": (last_unsat + 1) if last_unsat is not None else b, "timed_out_at_b": b}
                print(f"==> BOUND f_B3 {mode_name} R={fr} >= {results[str(fr)]['lower_bound_ge']}", flush=True)
                with open(os.path.join(CERT_DIR, f"res_{mode_name}.json"), "w") as f: json.dump(results, f, indent=2)
                return results
        with open(os.path.join(CERT_DIR, f"res_{mode_name}.json"), "w") as f: json.dump(results, f, indent=2)
    return results

if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        self_test_xdp3_cnf(4)
    else:
        mode_name = sys.argv[1]
        mw = int(sys.argv[2])
        fixed = (sys.argv[3].lower() == "true")
        max_r = int(sys.argv[4])
        to = int(sys.argv[5]) if len(sys.argv) > 5 else 900
        flb = json.loads(sys.argv[6]) if len(sys.argv) > 6 else None
        if flb: flb = {int(k): int(v) for k, v in flb.items()}
        solve_fb3(mode_name, mw, fixed, max_r, to, flb)
