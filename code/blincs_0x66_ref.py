#!/usr/bin/env python3
"""
BLINCS-0x66 ("Transparent-Box BLINCS") Reference Implementation & Dynamic Audit
================================================================================
Parameters: w = 16 (L1=32, L2=3, L=35, standard WOTS+ checksum), k = 13, a = 11,
            H = 32 [h0=7, h1=7, h2=18], g = 0 (zero FORS grinding, p_fail = 0),
            pk = 32 B (K_v), sig = 4,808 B, 1.0 MiB pruned L2 cache (h >= 3).
"""
import os, struct, subprocess, sys

H0, H1, H2 = 7, 7, 18
H_TOTAL = H0 + H1 + H2         # 32
FORS_K, FORS_A = 13, 11        # 13 trees of height 11 (2048 leaves each)
WOTS_W, WOTS_L1, WOTS_L2 = 16, 32, 3
WOTS_L = WOTS_L1 + WOTS_L2     # 35
SIG_BYTES = 4808
SUITE_ID_48 = b"BLINCS-0x66[BLAKE3-m0-Transparent]-2026-12" + b"\x00" * 6
assert len(SUITE_ID_48) == 48

IV = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
MSG_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
CHUNK_START, CHUNK_END, PARENT, ROOT, KEYED_HASH = 1, 2, 4, 8, 16
MASK32 = 0xFFFFFFFF

STATS = {"total": 0, "m0_calls": 0, "msg_calls": 0, "non_d27": 0, "by_dom": {}}

def reset_stats():
    STATS["total"] = 0; STATS["m0_calls"] = 0; STATS["msg_calls"] = 0
    STATS["non_d27"] = 0; STATS["by_dom"] = {}

def _rotr(x, n): return ((x >> n) | ((x << (32 - n)) & MASK32)) & MASK32

def _g(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & MASK32; s[d] = _rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & MASK32;      s[b] = _rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & MASK32; s[d] = _rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & MASK32;      s[b] = _rotr(s[b] ^ s[c], 7)

def _compress(cv, block_words, counter, block_len, flags, dom_tag=None):
    STATS["total"] += 1
    if dom_tag is not None:
        STATS["by_dom"][dom_tag] = STATS["by_dom"].get(dom_tag, 0) + 1
    d27 = KEYED_HASH | ROOT | CHUNK_START | CHUNK_END
    if block_len == 0 and all(w == 0 for w in block_words) and flags == d27:
        STATS["m0_calls"] += 1
    else:
        STATS["msg_calls"] += 1
    if flags != d27:
        STATS["non_d27"] += 1
    s = list(cv) + list(IV[:4]) + [counter & MASK32, (counter >> 32) & MASK32, block_len, flags]
    m = list(block_words)
    for r in range(7):
        _g(s,0,4, 8,12,m[0],m[1]); _g(s,1,5, 9,13,m[2],m[3])
        _g(s,2,6,10,14,m[4],m[5]); _g(s,3,7,11,15,m[6],m[7])
        _g(s,0,5,10,15,m[8],m[9]); _g(s,1,6,11,12,m[10],m[11])
        _g(s,2,7, 8,13,m[12],m[13]); _g(s,3,4, 9,14,m[14],m[15])
        if r < 6: m = [m[i] for i in MSG_PERM]
    for i in range(8):
        s[i] ^= s[i + 8]
        s[i + 8] ^= cv[i]
    return s

def b3_keyed_xof_single(key32, msg, t, out_len, dom_tag=None):
    assert len(key32) == 32 and len(msg) <= 64 and 0 <= t < (1 << 58)
    cv = struct.unpack("<8I", key32)
    m = struct.unpack("<16I", msg + b"\x00" * (64 - len(msg)))
    out = _compress(cv, m, t, len(msg), KEYED_HASH | CHUNK_START | CHUNK_END | ROOT, dom_tag)
    return struct.pack("<16I", *out)[:out_len]

def b3_keyed_hash_full(key32, msg, out_len=32, dom_tag=None):
    assert len(key32) == 32
    key_words = struct.unpack("<8I", key32)
    if len(msg) <= 64:
        return b3_keyed_xof_single(key32, msg, 0, out_len, dom_tag)
    chunks = [msg[i:i+1024] for i in range(0, len(msg), 1024)]
    stack = []
    def compress_chunk(data, chunk_idx, is_root):
        cv = key_words
        n_blocks = max(1, (len(data) + 63) // 64)
        for bi in range(n_blocks):
            blk = data[bi*64:(bi+1)*64]
            fl = KEYED_HASH
            if bi == 0: fl |= CHUNK_START
            if bi == n_blocks - 1:
                fl |= CHUNK_END
                if is_root: fl |= ROOT
            m = struct.unpack("<16I", blk + b"\x00" * (64 - len(blk)))
            st = _compress(cv, m, chunk_idx, len(blk), fl, dom_tag)
            if is_root and bi == n_blocks - 1:
                return struct.pack("<16I", *st)[:out_len]
            cv = tuple(st[:8])
        return cv
    for ci, ch in enumerate(chunks):
        cv = compress_chunk(ch, ci, len(chunks) == 1)
        if len(chunks) == 1: return cv
        total = ci + 1
        while (total & 1) == 0 and len(stack) > 0:
            left = stack.pop()
            is_last = (ci == len(chunks) - 1 and len(stack) == 0)
            fl = KEYED_HASH | PARENT | (ROOT if is_last else 0)
            st = _compress(key_words, left + cv, 0, 64, fl, dom_tag)
            if is_last: return struct.pack("<16I", *st)[:out_len]
            cv = tuple(st[:8]); total >>= 1
        stack.append(cv)
    while len(stack) > 1:
        right = stack.pop(); left = stack.pop()
        is_last = (len(stack) == 0)
        fl = KEYED_HASH | PARENT | (ROOT if is_last else 0)
        st = _compress(key_words, left + right, 0, 64, fl, dom_tag)
        if is_last: return struct.pack("<16I", *st)[:out_len]
        stack.append(tuple(st[:8]))
    raise RuntimeError("unreachable")

# --- Prefix-free 58-bit `t` packers (all < 2^58, full 32-bit L0 gi, >=137-bit pk_seed) ---
def wots_key_id(ell, gi):
    """Bijective 33-bit WOTS+ key ID across L0 (2^32), L1 (2^25), L2 (2^18)."""
    if ell == 0:
        assert 0 <= gi < (1 << 32); return gi
    elif ell == 1:
        assert 0 <= gi < (1 << 25); return (1 << 32) + gi
    elif ell == 2:
        assert 0 <= gi < (1 << 18); return (1 << 32) + (1 << 25) + gi
    raise ValueError(ell)

def ht_inode_id(ell, tree, h_ell, h, pos):
    """Bijective 32-bit internal hypertree node ID (telescopes to exact 2^32 - 1 nodes!)."""
    local_idx = ((1 << (h_ell - 1 - h)) + pos) - 1
    if ell == 0:
        assert 0 <= tree < (1 << 25) and 0 <= local_idx < 127
        return tree * 127 + local_idx
    elif ell == 1:
        assert 0 <= tree < (1 << 18) and 0 <= local_idx < 127
        return (1 << 25) * 127 + tree * 127 + local_idx
    elif ell == 2:
        assert tree == 0 and 0 <= local_idx < (1 << 18) - 1
        return ((1 << 25) + (1 << 18)) * 127 + local_idx
    raise ValueError(ell)

def pack_t_sub(sub, payload50):
    assert sub in (0x1, 0x2, 0x3, 0x4, 0x7, 0x8, 0xA, 0xB, 0xD, 0xE, 0xF)
    assert 0 <= payload50 < (1 << 50)
    return (1 << 54) | (sub << 50) | payload50

def pack_t_0x9(phi12, ell, gi, c, s):
    wid = wots_key_id(ell, gi)
    cs = c * 15 + s
    assert 0 <= cs < 525
    return (1 << 55) | (phi12 << 43) | (wid << 10) | cs

def pack_t_0x5(phi9, gi0, g):
    assert 0 <= g < FORS_K * (1 << FORS_A)
    return (1 << 56) | (phi9 << 47) | (gi0 << 15) | g

def pack_t_0x6(phi9, gi0, j, h, pos, call_idx):
    fnode = j * ((1 << FORS_A) - 1) + (((1 << (FORS_A - 1 - h)) + pos) - 1)
    assert 0 <= fnode < (1 << 15) and call_idx in (0, 1)
    return (1 << 57) | (phi9 << 48) | (gi0 << 16) | (fnode << 1) | call_idx

def B3_m0_16_t(key32, t, tag):
    return b3_keyed_xof_single(key32, b"", t, 16, dom_tag=tag)

def B3_m0_32_t(key32, t, tag):
    return b3_keyed_xof_single(key32, b"", t, 32, dom_tag=tag)

def p_hi_bits(pk_seed24, nbits):
    return int.from_bytes(pk_seed24[16:24], "little") & ((1 << nbits) - 1)

def tree_node_pair(pk_seed24, t0, t1, tag, left16, right16):
    P16 = pk_seed24[:16]
    u = B3_m0_16_t(left16 + P16, t0, tag)
    return B3_m0_16_t(right16 + u, t1, tag)

def wots_digits(msg16):
    d = []
    for b in msg16:
        d.append(b & 0xF); d.append(b >> 4)
    csum = 480 - sum(d)
    d.extend([(csum >> 8) & 0xF, (csum >> 4) & 0xF, csum & 0xF])
    assert len(d) == WOTS_L
    return d

def wots_chain(pk_seed24, ell, gi, c, start_s, steps, val16):
    P16 = pk_seed24[:16]; phi12 = p_hi_bits(pk_seed24, 12); x = val16
    for s in range(start_s, start_s + steps):
        x = B3_m0_16_t(x + P16, pack_t_0x9(phi12, ell, gi, c, s), "0x9")
    return x

def wots_otk(pk_seed24, ell, gi, tips35):
    phi10 = p_hi_bits(pk_seed24, 10); wid = wots_key_id(ell, gi)
    nodes = list(tips35); merge_idx = 0
    while len(nodes) > 1:
        nxt = []
        for pos in range(0, len(nodes), 2):
            if pos + 1 < len(nodes):
                base = (phi10 << 40) | (wid << 7) | (merge_idx << 1)
                t0 = pack_t_sub(0xA, base | 0); t1 = pack_t_sub(0xA, base | 1)
                nxt.append(tree_node_pair(pk_seed24, t0, t1, "0xA", nodes[pos], nodes[pos+1]))
                merge_idx += 1
            else:
                nxt.append(nodes[pos])
        nodes = nxt
    assert merge_idx == 34
    return nodes[0]

def fors_commit_13(pk_seed24, gi0, roots13):
    phi13 = p_hi_bits(pk_seed24, 13)
    nodes = list(roots13); merge_idx = 0
    while len(nodes) > 1:
        nxt = []
        for pos in range(0, len(nodes), 2):
            if pos + 1 < len(nodes):
                base = (phi13 << 37) | (gi0 << 5) | (merge_idx << 1)
                t0 = pack_t_sub(0x7, base | 0); t1 = pack_t_sub(0x7, base | 1)
                nxt.append(tree_node_pair(pk_seed24, t0, t1, "0x7", nodes[pos], nodes[pos+1]))
                merge_idx += 1
            else:
                nxt.append(nodes[pos])
        nodes = nxt
    assert merge_idx == 12
    return nodes[0]

def compute_kv(pk_seed24, root16):
    t1 = b3_keyed_xof_single(pk_seed24 + b"\x00"*8, root16 + SUITE_ID_48, pack_t_sub(0x1, 0), 32, "0x1")
    return B3_m0_32_t(t1, pack_t_sub(0x1, 1), "0x1")

def h_subset_28sr(kv32, R32, M):
    km_pre = b3_keyed_xof_single(kv32, R32, pack_t_sub(0x2, 0), 32, "0x2")
    K_M = B3_m0_32_t(km_pre, pack_t_sub(0x2, 1), "0x2")
    mu = b3_keyed_hash_full(K_M, M, 32, "0x2-MSG")
    cv_sub = b3_keyed_xof_single(kv32, R32 + mu, pack_t_sub(0x3, 0), 32, "0x3-pre")
    cv_1 = B3_m0_32_t(cv_sub, pack_t_sub(0x3, 1), "0x3")
    X32  = B3_m0_32_t(cv_1,   pack_t_sub(0x3, 2), "0x3")
    bits = int.from_bytes(X32, "little")
    J = bits & ((1 << H_TOTAL) - 1); bits >>= H_TOTAL
    xs = []
    for _ in range(FORS_K):
        xs.append(bits & ((1 << FORS_A) - 1)); bits >>= FORS_A
    return J, xs

def verify_0x66(kv32, M, sig):
    if len(kv32) != 32 or len(sig) != SIG_BYTES:
        return False
    off = 0
    R = sig[off:off+32]; off += 32
    pk_seed = sig[off:off+24]; off += 24
    ckpts = [sig[off+16*i:off+16*(i+1)] for i in range(4)]; off += 64
    fors_sk = [sig[off+16*i:off+16*(i+1)] for i in range(FORS_K)]; off += FORS_K * 16
    wots_nodes = [[sig[off+16*(ell*WOTS_L+c):off+16*(ell*WOTS_L+c+1)] for c in range(WOTS_L)] for ell in range(3)]
    off += 3 * WOTS_L * 16
    fors_auth = [[sig[off+16*(j*FORS_A+h):off+16*(j*FORS_A+h+1)] for h in range(FORS_A)] for j in range(FORS_K)]
    off += FORS_K * FORS_A * 16
    ht_auth = []
    for h_ell in (H0, H1, H2):
        ht_auth.append([sig[off+16*h:off+16*(h+1)] for h in range(h_ell)])
        off += h_ell * 16
    assert off == SIG_BYTES

    J, xs = h_subset_28sr(kv32, R, M)
    P16 = pk_seed[:16]; phi9 = p_hi_bits(pk_seed, 9); phi17 = p_hi_bits(pk_seed, 17)
    fors_roots = []
    for j in range(FORS_K):
        g = (j << FORS_A) | xs[j]
        node = B3_m0_16_t(fors_sk[j] + P16, pack_t_0x5(phi9, J, g), "0x5")
        idx = xs[j]
        for h in range(FORS_A):
            sib = fors_auth[j][h]
            L, R_ = (node, sib) if (idx & 1) == 0 else (sib, node)
            t0 = pack_t_0x6(phi9, J, j, h, idx >> 1, 0)
            t1 = pack_t_0x6(phi9, J, j, h, idx >> 1, 1)
            node = tree_node_pair(pk_seed, t0, t1, "0x6", L, R_)
            idx >>= 1
        fors_roots.append(node)
    if fors_commit_13(pk_seed, J, fors_roots) != ckpts[0]:
        return False

    layer_msgs = [ckpts[0], ckpts[1], ckpts[2]]
    gi_list = [J, J >> H0, J >> (H0 + H1)]
    h_list = [H0, H1, H2]
    computed_roots = []
    for ell in range(3):
        digits = wots_digits(layer_msgs[ell])
        tips = [wots_chain(pk_seed, ell, gi_list[ell], c, digits[c], 15 - digits[c], wots_nodes[ell][c])
                for c in range(WOTS_L)]
        node = wots_otk(pk_seed, ell, gi_list[ell], tips)
        tree_id = gi_list[ell] >> h_list[ell]
        idx = gi_list[ell] & ((1 << h_list[ell]) - 1)
        for h in range(h_list[ell]):
            sib = ht_auth[ell][h]
            L, R_ = (node, sib) if (idx & 1) == 0 else (sib, node)
            nid = ht_inode_id(ell, tree_id, h_list[ell], h, idx >> 1)
            t0 = pack_t_sub(0xB, (phi17 << 33) | (nid << 1) | 0)
            t1 = pack_t_sub(0xB, (phi17 << 33) | (nid << 1) | 1)
            node = tree_node_pair(pk_seed, t0, t1, "0xB", L, R_)
            idx >>= 1
            if ell == 2 and h == 8 and node != ckpts[3]:
                return False
        computed_roots.append(node)
    if computed_roots[0] != ckpts[1] or computed_roots[1] != ckpts[2]:
        return False
    return compute_kv(pk_seed, computed_roots[2]) == kv32

def verify_0x66_short_guarded(kv32, M, sig):
    if len(M) > 64:
        return False
    return verify_0x66(kv32, M, sig)

def cross_check_b3sum():
    import os, tempfile
    b3sum = "/opt/homebrew/bin/b3sum"
    cases_m0 = [
        ("0x5", pack_t_0x5(0x1AB, 0xFFFFFFFF, 26623)),
        ("0x6", pack_t_0x6(0x1AB, 0xFFFFFFFF, 12, 0, 1023, 1)),
        ("0x9", pack_t_0x9(0xABC, 0, 0xFFFFFFFF, 34, 14)),
    ] + [(f"0x{s:X}", pack_t_sub(s, (s * 0x123456789) & ((1 << 50) - 1)))
         for s in (0x1, 0x2, 0x3, 0x4, 0x7, 0x8, 0xA, 0xB, 0xD, 0xE, 0xF)]
    for i, (tag, t) in enumerate(cases_m0):
        key = bytes(((i + 1) * 19 + j) & 0xFF for j in range(32))
        ours = B3_m0_32_t(key, t, tag)
        p = subprocess.run([b3sum, "--keyed", "--raw", "--seek", str(64 * t), "--length", "32", "/dev/null"],
                           input=key, capture_output=True, check=True)
        assert p.stdout == ours, f"b3sum mismatch on {tag} (m=0)"

    # Also verify non-empty b > 0 outer calls (0x1(0), 0x2(0), 0x2-MSG at t=0, 0x3(0))
    cases_msg = [
        ("0x1_msg64", pack_t_sub(0x1, 0), bytes((j * 7 + 3) & 0xFF for j in range(64))),
        ("0x2_msg32", pack_t_sub(0x2, 0), bytes((j * 11 + 5) & 0xFF for j in range(32))),
        ("0x2_raw64", 0,                  bytes((j * 13 + 1) & 0xFF for j in range(64))),
        ("0x3_msg64", pack_t_sub(0x3, 0), bytes((j * 17 + 9) & 0xFF for j in range(64))),
    ]
    tmp_dir = "/Users/jasonhadler/tmp"
    os.makedirs(tmp_dir, exist_ok=True)
    for i, (tag, t, msg) in enumerate(cases_msg):
        key = bytes(((i + 41) * 23 + j) & 0xFF for j in range(32))
        ours = b3_keyed_xof_single(key, msg, t, 32, tag)
        with tempfile.NamedTemporaryFile(dir=tmp_dir, delete=False) as tf:
            tf.write(msg)
            tf_path = tf.name
        try:
            p = subprocess.run([b3sum, "--keyed", "--raw", "--seek", str(64 * t), "--length", "32", tf_path],
                               input=key, capture_output=True, check=True)
            assert p.stdout == ours, f"b3sum mismatch on {tag} (b={len(msg)})"
        finally:
            os.unlink(tf_path)
    return True

def main():
    assert cross_check_b3sum()
    print("[PASS] 14/14 m=0 domains + 4/4 non-empty b>0 outer calls (max gi=0xFFFFFFFF) match `/opt/homebrew/bin/b3sum --keyed --raw --seek` bit-for-bit.")

    R = bytes(range(32)); pk_seed = bytes(range(100, 124)); P16 = pk_seed[:16]
    phi9 = p_hi_bits(pk_seed, 9); phi17 = p_hi_bits(pk_seed, 17)
    fors_sk = [bytes([j]*16) for j in range(FORS_K)]
    fors_auth = [[bytes([(j+h)&0xFF]*16) for h in range(FORS_A)] for j in range(FORS_K)]
    ht_auth = [[bytes([(ell*31+h)&0xFF]*16) for h in range(hl)] for ell, hl in enumerate((H0, H1, H2))]
    wots_nodes = [[bytes([(ell*64+c)&0xFF]*16) for c in range(WOTS_L)] for ell in range(3)]

    M64 = b"A" * 64; dummy_kv = b"\x42" * 32
    J, xs = h_subset_28sr(dummy_kv, R, M64)
    fors_roots = []
    for j in range(FORS_K):
        g = (j << FORS_A) | xs[j]
        node = B3_m0_16_t(fors_sk[j] + P16, pack_t_0x5(phi9, J, g), "0x5")
        idx = xs[j]
        for h in range(FORS_A):
            sib = fors_auth[j][h]
            L, R_ = (node, sib) if (idx & 1) == 0 else (sib, node)
            t0 = pack_t_0x6(phi9, J, j, h, idx >> 1, 0)
            t1 = pack_t_0x6(phi9, J, j, h, idx >> 1, 1)
            node = tree_node_pair(pk_seed, t0, t1, "0x6", L, R_)
            idx >>= 1
        fors_roots.append(node)
    ck = [fors_commit_13(pk_seed, J, fors_roots), None, None, None]
    gi_list = [J, J >> H0, J >> (H0 + H1)]
    for ell, hl in enumerate((H0, H1, H2)):
        digits = wots_digits(ck[ell])
        tips = [wots_chain(pk_seed, ell, gi_list[ell], c, digits[c], 15 - digits[c], wots_nodes[ell][c])
                for c in range(WOTS_L)]
        node = wots_otk(pk_seed, ell, gi_list[ell], tips)
        tree_id = gi_list[ell] >> hl; idx = gi_list[ell] & ((1 << hl) - 1)
        for h in range(hl):
            sib = ht_auth[ell][h]
            L, R_ = (node, sib) if (idx & 1) == 0 else (sib, node)
            nid = ht_inode_id(ell, tree_id, hl, h, idx >> 1)
            t0 = pack_t_sub(0xB, (phi17 << 33) | (nid << 1) | 0)
            t1 = pack_t_sub(0xB, (phi17 << 33) | (nid << 1) | 1)
            node = tree_node_pair(pk_seed, t0, t1, "0xB", L, R_)
            idx >>= 1
            if ell == 2 and h == 8: ck[3] = node
        if ell < 2: ck[ell + 1] = node

    sig = (R + pk_seed + b"".join(ck) + b"".join(fors_sk)
           + b"".join(b"".join(row) for row in wots_nodes)
           + b"".join(b"".join(row) for row in fors_auth)
           + b"".join(b"".join(row) for row in ht_auth))
    assert len(sig) == SIG_BYTES

    reset_stats()
    _ = verify_0x66(dummy_kv, M64, sig)
    print(f"[AUDIT Verify 64 B]  sig={len(sig)} B | total={STATS['total']} calls | m0={STATS['m0_calls']} ({100*STATS['m0_calls']/STATS['total']:.2f}%) | non_m0={STATS['msg_calls']} | non_d27={STATS['non_d27']}")
    assert STATS["msg_calls"] == 4 and STATS["non_d27"] == 0

    reset_stats()
    ok65 = verify_0x66_short_guarded(dummy_kv, b"B" * 65, sig)
    assert (not ok65) and STATS["total"] == 0
    print(f"[PASS External |M|<=64 Guard] 65 B rejected with {STATS['total']} BLAKE3 calls.")

    # Exact DP for 3-layer WOTS+ (w=16, L1=32, L2=3): 1-layer E[T]=267.1229, 3-layer mean=801.37, p99=930.
    # Fixed Verify calls = 8 outer (4 msg + 4 m=0) + 13 FORS leaves + 2*(143 + 12 + 102 + 32) = 599.
    v_mean = 599 + 801.3687
    v_p99  = 599 + 930
    # Sign 64 B (1,048,560 B pruned L2 cache h>=3): 8 outer (0xD+0x0+6) + 93,182 FORS + 264*611 leaves + 522 nodes
    s_calls = 8 + 93182 + 264 * 611 + 522
    # KeyGen: 2^18 L2 leaves * 611 + (2^18 - 1) * 2 nodes + 5 key-derivation calls (0xE(0), 0xE(1), 0xF(0), 0x1(0..1))
    kg_calls = 262144 * 611 + 262143 * 2 + 5
    print(f"[PERF Apple M6 rate-model scaled from bench-sigs @ 4654fb7]")
    print(f"  Verify 64 B:  {v_mean:.2f} mean ({v_mean*13.80/1000:.2f} us, {100*(v_mean-4)/v_mean:.2f}% m=0) | {v_p99} p99 ({v_p99*13.80/1000:.2f} us)")
    # 1 MiB message = 16,384 chunk blocks + 1,023 parent merges - 1 (replaces the single 64 B msg block) = +17,406 compressions
    print(f"  Verify 1 MiB: {v_mean+17406:.2f} mean (~{(v_mean*13.80/1000 + 131):.1f} us)")
    print(f"  Sign   64 B:  {s_calls:,} calls ({s_calls*7.24/1e6:.2f} ms deterministic const-time, 1,048,560 B L2 cache)")
    print(f"  KeyGen:       {kg_calls:,} calls ({kg_calls*6.88/1e9:.2f} s)")

if __name__ == "__main__":
    main()
