#!/usr/bin/env python3
"""SLINCS vNext Pre-Freeze Reference Spec v2 (post Opus+Neon audit) & deterministic KAT generator.

Changes vs v1 (fixing all blind adversarial pre-freeze catches):
  - Canonical non-redundant 32-bit LE header: ver(4b) | secCode(2b) | H-14(5b) | primId(8b) | mode(1b) | reserved=0(12b)
  - Fixed global LSB-first 54-bit tweak offsets for 0x4..0xB (all <= 52 b, independent of H/N/g)
  - Internal-only 1-indexed binary heaps: 0x6 in [1, 2^a-1], 0xB in [1, 2^h_l-1] (0 invalid, root=1)
  - Explicit carry-greedy (hashed || carried) vs eager-remainder schedules + 72-leaf WOTS KATs
  - Mix64' strictly on 0x5-0x7, 0x9-0xB (0x8 excluded!); explicit rotl128 byte-index law verified
  - 0xD (SK_PROFILE_KDF) + 0xE (PK_PROFILE_KDF) + B = PK.root || hdr(4B) || 0^(28-n) in 0x1
  - g = floor(min(L_prim, W - 2N) / N) with explicit SHAKE128@N>=144 rejection
  - Exact X -> (J, fidx_0..k-1) LE bit-stream extraction (unused upper bits ignored)
"""
import hashlib, json
from pathlib import Path

MASK128 = (1 << 128) - 1
MASK54 = (1 << 54) - 1

PRIM_TABLE = {
    0: ("BLAKE3",            512,  256, None),
    1: ("BLAKE2s",           512,  256, None),
    2: ("SHA-512/256",       512,  256, None),
    3: ("Dual-pipe-SHA-256", 512,  256, None),
    4: ("SHAKE256",         1600, 1088,  512),
    5: ("SHAKE128",         1600, 1344,  256),
}
SEC_TABLE = {0: (128, 16, 16, 11, 64, 89), 1: (144, 18, 18, 11, 72, 99), 2: (160, 20, 18, 12, 81, 105)}

def rotl128(x: int, r: int) -> int:
    r %= 128
    return ((x << r) | (x >> (128 - r))) & MASK128

def mix64_prime(b: bytes) -> bytes:
    assert len(b) == 64
    c0, c1, c2, c3 = (int.from_bytes(b[16*i:16*(i+1)], "little") for i in range(4))
    a2 = c2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    a3 = c3 ^ rotl128(c0, 64) ^ c1
    a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a3, 8)
    a1 = c1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)
    return b"".join((x & MASK128).to_bytes(16, "little") for x in (a0, a1, a2, a3))

def inv_mix64_prime(b: bytes) -> bytes:
    assert len(b) == 64
    a0, a1, a2, a3 = (int.from_bytes(b[16*i:16*(i+1)], "little") for i in range(4))
    c0 = a0 ^ rotl128(a2, 32) ^ rotl128(a3, 8)
    c1 = a1 ^ rotl128(a2, 8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)
    c2 = a2 ^ c0 ^ rotl128(c1, 32) ^ rotl128(c1, 8)
    c3 = a3 ^ rotl128(c0, 64) ^ c1
    return b"".join((x & MASK128).to_bytes(16, "little") for x in (c0, c1, c2, c3))

def group_width(prim_id: int, sec_code: int) -> int:
    _, W, Lprim, cap = PRIM_TABLE[prim_id]
    N = SEC_TABLE[sec_code][0]
    if cap is not None and cap < 2 * N:
        raise ValueError(f"primitive {prim_id} fails sponge capacity c={cap} < 2N={2*N}")
    L_eff = min(Lprim, W - 2 * N)
    g = L_eff // N
    assert g >= 1
    return g

def derive_heights(H: int) -> list[int]:
    assert 14 <= H <= 35
    if H == 14: return [14]
    if H <= 22: return [H - 14, 14]
    return [H - 22, 8, 14]

def pack_canon_header32(ver: int, sec_code: int, H: int, prim_id: int, mode: int) -> bytes:
    assert 0 <= ver < 16 and sec_code in SEC_TABLE and 14 <= H <= 35
    assert prim_id in PRIM_TABLE and mode in (0, 1)
    _ = group_width(prim_id, sec_code)  # MUST-reject (SHAKE128, N >= 144)
    val = ver + 16 * (sec_code + 4 * ((H - 14) + 32 * (prim_id + 256 * mode)))
    assert 0 <= val < (1 << 20)
    return val.to_bytes(4, "little")

def pad32_with_hdr(root: bytes, hdr4: bytes) -> bytes:
    assert len(root) in (16, 18, 20) and len(hdr4) == 4
    return root + hdr4 + b"\x00" * (32 - len(root) - len(hdr4))

def mk_tweak58(dom: int, payload: int) -> int:
    assert 0 <= dom < 16 and 0 <= payload <= MASK54
    return (dom << 54) | payload

# Fixed global LSB-first tweak encoders (independent of N, H, g; all <= 52 b)
def tw_0x4(J, i, b):
    assert 0 <= J < (1<<35) and 0 <= i < 32 and 0 <= b < 4096
    return mk_tweak58(0x4, (J << 17) | (i << 12) | b)

def tw_0x5(J, i, idx):
    assert 0 <= J < (1<<35) and 0 <= i < 32 and 0 <= idx < 4096
    return mk_tweak58(0x5, (J << 17) | (i << 12) | idx)

def tw_0x6(J, i, heap, a):
    assert 0 <= J < (1<<35) and 0 <= i < 32 and 1 <= heap < (1 << a)  # internal-only!
    return mk_tweak58(0x6, (J << 17) | (i << 12) | heap)

def tw_0x7(J, step):
    assert 0 <= J < (1<<35) and 0 <= step < 16
    return mk_tweak58(0x7, (J << 4) | step)

def tw_0x8(l, tree, leaf, b):
    assert 0 <= l < 4 and 0 <= tree < (1<<22) and 0 <= leaf < (1<<14) and 0 <= b < 128
    return mk_tweak58(0x8, (l << 43) | (tree << 21) | (leaf << 7) | b)

def tw_0x9(l, tree, leaf, c, s):
    assert 0 <= l < 4 and 0 <= tree < (1<<22) and 0 <= leaf < (1<<14) and 0 <= c < 128 and 0 <= s < 4
    return mk_tweak58(0x9, (l << 45) | (tree << 23) | (leaf << 9) | (c << 2) | s)

def tw_0xA(l, tree, leaf, step):
    assert 0 <= l < 4 and 0 <= tree < (1<<22) and 0 <= leaf < (1<<14) and 0 <= step < 64
    return mk_tweak58(0xA, (l << 42) | (tree << 20) | (leaf << 6) | step)

def tw_0xB(l, tree, heap, h_l):
    assert 0 <= l < 4 and 0 <= tree < (1<<22) and 1 <= heap < (1 << h_l)  # internal-only!
    return mk_tweak58(0xB, (l << 36) | (tree << 14) | heap)

def parse_X_indices(X: bytes, H: int, k: int, a: int) -> tuple[int, list[int]]:
    """Canonical LE bit-stream: J (low H bits) first, then fidx_0..k-1 (a bits each); upper bits ignored."""
    assert len(X) == 32 and H + k * a <= 256
    v = int.from_bytes(X, "little")
    J = v & ((1 << H) - 1)
    v >>= H
    fidx = []
    for _ in range(k):
        fidx.append(v & ((1 << a) - 1))
        v >>= a
    return J, fidx

def fold_carry(comp, k: int, xs: list[bytes]) -> tuple[bytes, int, list[tuple[int,int,int]]]:
    cur, step, sched = list(xs), 0, []
    while len(cur) > 1:
        if len(cur) < k:
            sched.append((len(cur), 1, 0))
            return comp(step, cur), step + 1, sched
        full, rem = divmod(len(cur), k)
        sched.append((len(cur), full, rem))
        nxt = [comp(step + j, cur[j*k:(j+1)*k]) for j in range(full)]
        step += full
        nxt.extend(cur[full*k:])  # leftovers appended at end, in order
        cur = nxt
    return cur[0], step, sched

def fold_eager(comp, k: int, xs: list[bytes]) -> tuple[bytes, int, list[tuple[int,int,int]]]:
    cur, step, sched = list(xs), 0, []
    while len(cur) > 1:
        full, rem = divmod(len(cur), k)
        nxt = [comp(step + j, cur[j*k:(j+1)*k]) for j in range(full)]
        step += full
        if rem >= 2:
            nxt.append(comp(step, cur[full*k:]))
            step += 1
            sched.append((len(cur), full + 1, 0))
        elif rem == 1:
            nxt.append(cur[-1])
            sched.append((len(cur), full, 1))
        else:
            sched.append((len(cur), full, 0))
        cur = nxt
    return cur[0], step, sched

def toy_thf(K: bytes, blk: bytes, tw: int, out_n: int) -> bytes:
    return hashlib.shake_256(K + tw.to_bytes(8, "little") + blk).digest(out_n)

def run_all() -> dict:
    # 1. Verify rotl128 byte-index law explicitly
    b0 = bytes(range(16))
    x0 = int.from_bytes(b0, "little")
    for s in (1, 4, 5, 8):
        assert rotl128(x0, 8*s).to_bytes(16, "little") == bytes(b0[(j - s) % 16] for j in range(16))

    # 2. Verify SHAKE128 @ N=144,160 is rejected
    for sc in (1, 2):
        try:
            pack_canon_header32(1, sc, 30, 5, 0)
            raise AssertionError("should have rejected SHAKE128")
        except ValueError:
            pass

    # 3. Verify m=72, k=3 carry vs eager KATs produce DIFFERENT roots with SAME 36 calls
    K = bytes(range(0x20, 0x40))
    leaves72 = [hashlib.shake_256(f"L72:{i}".encode()).digest(18) for i in range(72)]
    pad64 = lambda grp: b"".join(grp) + b"\x00" * (64 - 18 * len(grp))
    comp = lambda st, grp: toy_thf(K, mix64_prime(pad64(grp)), tw_0xA(0, 0, 0, st), 18)
    rc, cc, sc = fold_carry(comp, 3, leaves72)
    re_, ce, se = fold_eager(comp, 3, leaves72)
    assert cc == 36 and ce == 36 and rc != re_

    # 4. Canonical header + 0x1 pad32WithHdr + X parsing
    hdr_b3 = pack_canon_header32(1, 0, 30, 0, 0)
    hdr_sk = pack_canon_header32(1, 0, 30, 4, 0)
    hdr_160 = pack_canon_header32(1, 2, 35, 0, 0)
    assert len({hdr_b3, hdr_sk, hdr_160}) == 3
    root16 = bytes(range(0x50, 0x60))
    B0x1 = pad32_with_hdr(root16, hdr_b3)
    assert len(B0x1) == 32 and B0x1[:16] == root16 and B0x1[16:20] == hdr_b3
    X = bytes((i * 13 + 5) & 0xFF for i in range(32))
    J, fidx = parse_X_indices(X, 35, 18, 12)  # worst case: 251/256 bits
    assert 0 <= J < (1 << 35) and len(fidx) == 18 and all(0 <= f < 4096 for f in fidx)

    # 5. Verify Mix64' roundtrip on 1/2/3/4-child zero-padded blocks
    for raw_len in (16, 18, 20, 32, 36, 40, 54, 60, 64):
        raw = bytes((i * 11 + 3) & 0xFF for i in range(raw_len)) + b"\x00" * (64 - raw_len)
        assert inv_mix64_prime(mix64_prime(raw)) == raw

    out = {
        "spec_version": "vnext-prefreeze-v2",
        "canon_headers_hex": {"b3_128_h30": hdr_b3.hex(), "shake256_128_h30": hdr_sk.hex(), "b3_160_h35": hdr_160.hex()},
        "n144_wots_72_fold_kats": {
            "carry_greedy": {"calls": cc, "passes": len(sc), "schedule": sc, "root_hex": rc.hex()},
            "eager_rem":    {"calls": ce, "passes": len(se), "schedule": se, "root_hex": re_.hex()},
        },
        "tweak_examples_hex": {
            "0x6_max_128_h35": f"0x{tw_0x6((1<<35)-1, 15, (1<<11)-1, 11):015x}",
            "0x6_max_160_h35": f"0x{tw_0x6((1<<35)-1, 17, (1<<12)-1, 12):015x}",
            "0x9_max":         f"0x{tw_0x9(2, (1<<22)-1, (1<<14)-1, 80, 3):015x}",
            "0xB_max":         f"0x{tw_0xB(2, (1<<22)-1, (1<<14)-1, 14):015x}",
        },
        "dom0x1_B_hex": B0x1.hex(),
        "parse_X_160_h35": {"J": J, "fidx_first4": fidx[:4], "bits_used": 251},
    }
    p = Path(__file__).parent / "slincs_vnext_kats_v2.json"
    p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"WROTE {p} ({p.stat().st_size} B)")
    print(f"  carry72: {cc} calls, {len(sc)} passes, root={rc.hex()[:16]}...")
    print(f"  eager72: {ce} calls, {len(se)} passes, root={re_.hex()[:16]}...  (distinct={rc != re_})")
    print("PREFREEZE_REF_V2_OK")
    return out

if __name__ == "__main__":
    run_all()
