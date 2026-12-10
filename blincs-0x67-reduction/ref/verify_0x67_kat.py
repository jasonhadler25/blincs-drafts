#!/usr/bin/env python3
"""Independent pure-Python verifier + b3sum cross-check + 26-case negative tamper suite for BLINCS := SLINCS-128[BLAKE3f, BLAKE3] (PID = 0x67)."""
import json, struct, subprocess, sys, hashlib
from pathlib import Path

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
F_START, F_END, F_PARENT, F_ROOT, F_KEYED = 1, 2, 4, 8, 16
M32 = 0xFFFFFFFF

def rotr(x, n): return ((x >> n) | ((x << (32 - n)) & M32)) & M32

def g(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & M32; s[d] = rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32;      s[b] = rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & M32; s[d] = rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32;      s[b] = rotr(s[b] ^ s[c], 7)

def compress(cv, blk64, counter, blen, flags):
    m = list(struct.unpack("<16I", blk64))
    s = list(cv) + IV[:4] + [counter & M32, (counter >> 32) & M32, blen, flags]
    for r in range(7):
        g(s, 0, 4, 8, 12, m[0], m[1]);  g(s, 1, 5, 9, 13, m[2], m[3])
        g(s, 2, 6, 10, 14, m[4], m[5]); g(s, 3, 7, 11, 15, m[6], m[7])
        g(s, 0, 5, 10, 15, m[8], m[9]); g(s, 1, 6, 11, 12, m[10], m[11])
        g(s, 2, 7, 8, 13, m[12], m[13]); g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[i] for i in PERM]
    return [(s[i] ^ s[i + 8]) & M32 for i in range(8)]

def b3_keyed_hash(key32: bytes, data: bytes, out_len: int = 32) -> bytes:
    kw = list(struct.unpack("<8I", key32))
    if len(data) <= 64:
        blk = data + b"\x00" * (64 - len(data))
        cv = compress(kw, blk, 0, len(data), F_KEYED | F_START | F_END | F_ROOT)
        return struct.pack("<8I", *cv)[:out_len]
    stack = []
    chunk_idx = 0
    pos = 0
    while pos < len(data):
        chunk = data[pos:pos + 1024]
        cv = list(kw)
        cpos = 0
        while cpos < len(chunk):
            part = chunk[cpos:cpos + 64]
            blk = part + b"\x00" * (64 - len(part))
            fl = F_KEYED
            if cpos == 0: fl |= F_START
            if cpos + len(part) == len(chunk):
                fl |= F_END
                if chunk_idx == 0 and pos + len(chunk) == len(data): fl |= F_ROOT
            cv = compress(cv, blk, chunk_idx, len(part), fl)
            cpos += len(part)
        pos += len(chunk)
        if pos == len(data) and not stack:
            return struct.pack("<8I", *cv)[:out_len]
        total = chunk_idx + 1
        while (total & 1) == 0 and pos < len(data):
            left = stack.pop()
            cv = compress(kw, struct.pack("<16I", *(left + cv)), 0, 64, F_KEYED | F_PARENT)
            total >>= 1
        if pos < len(data):
            stack.append(cv)
            chunk_idx += 1
        else:
            while stack:
                left = stack.pop()
                fl = F_KEYED | F_PARENT | (F_ROOT if not stack else 0)
                cv = compress(kw, struct.pack("<16I", *(left + cv)), 0, 64, fl)
            return struct.pack("<8I", *cv)[:out_len]
    raise AssertionError("unreachable")

def b3sum_keyed_check(key32: bytes, data: bytes):
    res = subprocess.run(["b3sum", "--keyed", "--raw"], input=key32 + data,
                         capture_output=True, check=True)
    # Note: b3sum --keyed reads 32-byte key from stdin? Check b3sum CLI!
    return res.stdout

PID, N, K, A, H, D, L = 0x67, 16, 15, 10, 34, 4, 68
LAYERS = [7, 7, 8, 12]

def pack_simple(dom, sub=0): return struct.pack("<Q", (PID << 56) | (dom << 52) | sub)
def pack_fors(dom, leaf, r, idx): return struct.pack("<Q", (PID << 56) | (dom << 52) | (leaf << 16) | (r << 12) | idx)
def pack_wots(dom, layer, gkp, chain, step): return struct.pack("<Q", (PID << 56) | (dom << 52) | (layer << 50) | (gkp << 12) | (chain << 4) | step)
def pack_wots_otk(layer, gkp, lv, grp): return struct.pack("<Q", (PID << 56) | (0xA << 52) | (layer << 50) | (gkp << 12) | (lv << 8) | grp)
def pack_ht_node(layer, tree, hid): return struct.pack("<Q", (PID << 56) | (0xB << 52) | (layer << 50) | (tree << 16) | hid)
def heap_id(h_max, h, u): return (1 << (h_max - h)) + u

def read_bits_le(buf, off, nbits):
    v = 0
    for i in range(nbits):
        p = off + i
        v |= ((buf[p >> 3] >> (p & 7)) & 1) << i
    return v

def wots_digits(msg16):
    d = [(msg16[i >> 2] >> (2 * (i & 3))) & 3 for i in range(64)]
    csum = sum(3 - x for x in d)
    for j in range(4): d.append((csum >> (2 * j)) & 3)
    return d

def bin_fold(P, nodes, addr_fn, cnt):
    cur = list(nodes)
    lv = 0
    while len(cur) > 1:
        nxt = []
        grp = 0
        i = 0
        while i + 1 < len(cur):
            nxt.append(b3_keyed_hash(P, cur[i] + cur[i + 1] + addr_fn(lv, grp), N))
            cnt[0] += 1
            grp += 1
            i += 2
        if len(cur) & 1:
            nxt.append(cur[-1])
        cur = nxt
        lv += 1
    return cur[0]

def h_msg(P, R, msg):
    k_msg = b3_keyed_hash(P, R + pack_simple(0x3, 0), 32)
    h1 = b3_keyed_hash(k_msg, msg, 32)
    return b3_keyed_hash(P, h1 + pack_simple(0x2, 0), 32)

def verify_128f(vk: bytes, msg: bytes, sig: bytes):
    if len(vk) != 64 or len(sig) != 7632: return False, 0
    P, root32 = vk[:32], vk[32:]
    cnt = [3]
    off = 0
    R = sig[off:off+32]; off += 32
    ckpts = [sig[off+i*N:off+(i+1)*N] for i in range(D)]; off += D * N
    fors_sk = [sig[off+i*N:off+(i+1)*N] for i in range(K)]; off += K * N
    fors_auth = [[sig[off+(h*K+r)*N:off+(h*K+r+1)*N] for r in range(K)] for h in range(A)]; off += A * K * N
    wots = []
    ht_auth = []
    for hl in LAYERS:
        wots.append([sig[off+c*N:off+(c+1)*N] for c in range(L)]); off += L * N
        ht_auth.extend([sig[off+h*N:off+(h+1)*N] for h in range(hl)]); off += hl * N
    assert off == len(sig)

    digest = h_msg(P, R, msg)
    leaf = read_bits_le(digest, 0, H)
    fidx = [read_bits_le(digest, H + r * A, A) for r in range(K)]

    fors_roots = []
    for r in range(K):
        node = b3_keyed_hash(P, fors_sk[r] + pack_fors(0x5, leaf, r, fidx[r]), N); cnt[0] += 1
        idx = fidx[r]
        for h in range(1, A + 1):
            u = idx >> 1
            hid = heap_id(A, h, u)
            sib = fors_auth[h - 1][r]
            pair = (node + sib) if (idx & 1) == 0 else (sib + node)
            node = b3_keyed_hash(P, pair + pack_fors(0x6, leaf, r, hid), N); cnt[0] += 1
            idx = u
        fors_roots.append(node)
    if bin_fold(P, fors_roots, lambda lv, grp: pack_fors(0x7, leaf, lv, grp), cnt) != ckpts[0]:
        return False, cnt[0]

    gkp = leaf
    aoff = 0
    for l, hl in enumerate(LAYERS):
        idx = gkp & ((1 << hl) - 1)
        tree = gkp >> hl
        digs = wots_digits(ckpts[l])
        ends = []
        for c in range(L):
            x = wots[l][c]
            for s in range(digs[c], 3):
                x = b3_keyed_hash(P, x + pack_wots(0x9, l, gkp, c, s), N); cnt[0] += 1
            ends.append(x)
        node = bin_fold(P, ends, lambda lv, grp, ll=l, gg=gkp: pack_wots_otk(ll, gg, lv, grp), cnt)
        for h in range(1, hl + 1):
            u = idx >> 1
            hid = heap_id(hl, h, u)
            sib = ht_auth[aoff]; aoff += 1
            pair = (node + sib) if (idx & 1) == 0 else (sib + node)
            if l == D - 1 and h == hl:
                got32 = b3_keyed_hash(P, pair + pack_simple(0xC, 0), 32); cnt[0] += 1
                if got32 != root32: return False, cnt[0]
            else:
                node = b3_keyed_hash(P, pair + pack_ht_node(l, tree, hid), N); cnt[0] += 1
            idx = u
        if l < D - 1 and node != ckpts[l + 1]:
            return False, cnt[0]
        gkp = tree
    return True, cnt[0]

def main():
    kat_path = Path(__file__).parent / "blincs_0x67_kat.json"
    kat = json.loads(kat_path.read_text())
    sk = bytes.fromhex(kat["sk_seed"])
    P = bytes.fromhex(kat["pk_seed"])
    vk = bytes.fromhex(kat["vk"])
    sk_prf = bytes.fromhex(kat["sk_prf"])

    # 1. Cross-check pure-Python BLAKE3 against external b3sum binary (--keyed uses key from stdin via --keyed? check!)
    # b3sum --keyed reads 32-byte key from stdin, data from a file! Test via /dev/stdin + temp file:
    import tempfile
    for mlen in [0, 8, 24, 40, 64, 65, 1024, 2049]:
        msg = bytes((i * 19 + 7) & 0xFF for i in range(mlen))
        with tempfile.NamedTemporaryFile() as tf:
            tf.write(msg); tf.flush()
            out = subprocess.run(["b3sum", "--keyed", "--raw", tf.name],
                                 input=P, capture_output=True, check=True).stdout
            assert out == b3_keyed_hash(P, msg, 32), f"b3sum mismatch at len={mlen}"
    print("[PASS] Pure-Python BLAKE3 keyed_hash matches external b3sum bit-for-bit across lengths 0..2049 B!")

    # 2. Check SK_prf
    assert b3_keyed_hash(sk, pack_simple(0x0, 0), 32) == sk_prf
    print("[PASS] SK_prf (domain 0x0) matches bit-for-bit!")

    # 3. Independently verify all 3 E2E KATs + exact verify_pi_calls
    for vec in kat["vectors"]:
        msg = bytes.fromhex(vec["msg"])
        sig = bytes.fromhex(vec["sig"])
        opt_rand = bytes.fromhex(vec["opt_rand"])
        ok, cnt = verify_128f(vk, msg, sig)
        assert ok, f"Vec {vec['id']} failed verify!"
        assert cnt == vec["verify_pi_calls"], f"Vec {vec['id']} cnt {cnt} != {vec['verify_pi_calls']}"
        # Also verify R derivation from sk_prf + opt_rand + msg
        R_exp = b3_keyed_hash(sk_prf, opt_rand + msg, 32)
        assert sig[:32] == R_exp, f"Vec {vec['id']} R mismatch!"
        print(f"[PASS] Vec {vec['id']} (len={len(msg):4d} B): verified OK, Pi calls={cnt}, R matches!")

    # 4. Canonical 26-case negative / tamper suite on Vec 0 (matches Doc 1 §6.2.3 & slincs-verified-kat)
    v0 = kat["vectors"][0]
    m0 = bytes.fromhex(v0["msg"])
    s0 = bytes.fromhex(v0["sig"])
    # 19 signature bit-flip offsets covering every section: R, ckpts[0..3], fors_sk, fors_auth, wots[0..3], ht_auth[0..3]
    tamper_offsets = [0, 31, 32, 48, 64, 80, 96, 300, 500, 2700, 2736, 3824, 3936, 5024, 5136, 6224, 6352, 7440, 7631]
    for off in tamper_offsets:
        bad = bytearray(s0); bad[off] ^= 1
        ok, _ = verify_128f(vk, m0, bytes(bad))
        assert not ok, f"Tampered sig at offset {off} was accepted!"
    assert not verify_128f(vk, b"\x00", s0)[0]
    bad_vk = bytearray(vk); bad_vk[0] ^= 1
    assert not verify_128f(bytes(bad_vk), m0, s0)[0]
    bad_vk2 = bytearray(vk); bad_vk2[63] ^= 1
    assert not verify_128f(bytes(bad_vk2), m0, s0)[0]
    assert not verify_128f(vk, m0, s0[:-1])[0]
    assert not verify_128f(vk, m0, s0 + b"\x00")[0]
    assert not verify_128f(vk[:-1], m0, s0)[0]
    assert not verify_128f(vk + b"\x00", m0, s0)[0]
    print(f"[PASS] All {len(tamper_offsets) + 7} negative/tamper checks rejected cleanly!")

    # 5. Full independent FORS + Layer 0 + Layer 1 + Layer 2 active leaf + sib-0 rebuild on Vec 0
    digest = h_msg(P, s0[:32], m0)
    leaf = read_bits_le(digest, 0, H)
    fidx = [read_bits_le(digest, H + r * A, A) for r in range(K)]
    # Rebuild all 14 FORS trees from scratch & compare ckpts[0], fors_sk, fors_auth
    f_roots = []
    for r in range(K):
        heap = [None] * (2 * (1 << A))
        for p in range(1 << (A - 1)):
            pair = b3_keyed_hash(sk, pack_fors(0x4, leaf, r, p), 32)
            for k2 in (0, 1):
                idx = 2 * p + k2
                sk_l = pair[k2*N:(k2+1)*N]
                if idx == fidx[r]:
                    assert sk_l == s0[32 + D*N + r*N : 32 + D*N + (r+1)*N]
                heap[(1 << A) + idx] = b3_keyed_hash(P, sk_l + pack_fors(0x5, leaf, r, idx), N)
        for h in range(1, A + 1):
            for u in range(1 << (A - h)):
                hid = heap_id(A, h, u)
                heap[hid] = b3_keyed_hash(P, heap[2*hid] + heap[2*hid+1] + pack_fors(0x6, leaf, r, hid), N)
        f_roots.append(heap[1])
        pos = (1 << A) + fidx[r]
        for h in range(A):
            sib = heap[pos ^ 1]
            off_fa = 32 + (D + K + h * K + r) * N
            assert sib == s0[off_fa : off_fa + N]
            pos >>= 1
    assert bin_fold(P, f_roots, lambda lv, grp: pack_fors(0x7, leaf, lv, grp), [0]) == s0[32 : 32 + N]
    # Rebuild Layer 0 & Layer 1 full subtrees + Layer 2 active leaf & its immediate sibling (ht_auth[16])
    def wots_pk(layer, gkp):
        ends = []
        for p in range(L // 2):
            pair = b3_keyed_hash(sk, pack_wots(0x8, layer, gkp, p, 0), 32)
            for k2 in (0, 1):
                c = 2 * p + k2
                x = pair[k2*N:(k2+1)*N]
                for s in range(3): x = b3_keyed_hash(P, x + pack_wots(0x9, layer, gkp, c, s), N)
                ends.append(x)
        return bin_fold(P, ends, lambda lv, grp: pack_wots_otk(layer, gkp, lv, grp), [0])
    gkp = leaf
    ht_base = 32 + (D + K + A * K) * N
    for l in (0, 1, 2):
        hl = LAYERS[l]
        idx_l = gkp & ((1 << hl) - 1)
        tree_l = gkp >> hl
        heap = [None] * (2 << hl)
        for u in range(1 << hl):
            heap[(1 << hl) + u] = wots_pk(l, (tree_l << hl) | u)
        for h in range(1, hl + 1):
            for u in range(1 << (hl - h)):
                hid = heap_id(hl, h, u)
                heap[hid] = b3_keyed_hash(P, heap[2*hid] + heap[2*hid+1] + pack_ht_node(l, tree_l, hid), N)
        assert heap[1] == s0[32 + (l + 1) * N : 32 + (l + 2) * N]
        pos = (1 << hl) + idx_l
        layer_auth_off = ht_base + (l * L + sum(LAYERS[:l]) + L) * N
        for h in range(hl):
            sib = heap[pos ^ 1]
            off_ha = layer_auth_off + h * N
            assert sib == s0[off_ha : off_ha + N]
            pos >>= 1
        gkp = tree_l
    # Layer 3 immediate sibling check (ht_auth[3][0], right after wots[3])
    l3_sib_leaf = wots_pk(3, gkp ^ 1)
    off_l3_sib0 = ht_base + (3 * L + sum(LAYERS[:3]) + L) * N
    assert l3_sib_leaf == s0[off_l3_sib0 : off_l3_sib0 + N]
    print("[PASS] Independent Python rebuild of FORS + L0 + L1 + L2 + L3_sib0 matches Vec 0 bit-for-bit!")

    raw = kat_path.read_bytes()
    print(f"KAT SHA-256: {hashlib.sha256(raw).hexdigest()}")
    b3_kat = subprocess.run(["b3sum", "--no-names", str(kat_path)], capture_output=True, text=True, check=True).stdout.strip()
    print(f"KAT BLAKE3:  {b3_kat}")

if __name__ == "__main__":
    main()
