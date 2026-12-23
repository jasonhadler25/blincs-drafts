#!/usr/bin/env python3
"""
Clean-room reference implementation, exact compression counter, and KAT verifier for BLINCS
(SLINCS-128[BLAKE3], normative revision 2026-12-23):
  - Keyed BLAKE3 (`keyed_hash`, `thash_block_raw`, `thash_block` with `Mix64* {7, 12}`)
  - Locked `k = 16, a = 8` `4q` pure 4-ary FORS (4 4-ary levels = 208 B/tree, 3,328 B total)
  - Table-free WOTS-MT (`w = 5, L = 64`, (23,14,12,9,6), S = 89) + chained 4-lane `WOTS_FOLD` (33 calls)
  - Core default `[9, 10, 14]` (`shape4 = 268a0300`, 32 B master_seed, 52 B VK, 6,960 B sig)
  - Optional Annex A (`shape4` budgets), Annex B (`Epoch-Pinned [19, 14]`), Annex C (`AuditKey`)
"""

from __future__ import annotations
from dataclasses import dataclass
import hashlib
import hmac
import json
import struct
import sys
from typing import Dict, List, Optional, Sequence, Tuple

IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
MSG_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
CHUNK_START = 1 << 0
CHUNK_END = 1 << 1
PARENT = 1 << 2
ROOT = 1 << 3
KEYED_HASH = 1 << 4
MASK32 = 0xFFFFFFFF

COMP_COUNT = 0


def reset_comp_count() -> None:
    global COMP_COUNT
    COMP_COUNT = 0


def get_comp_count() -> int:
    return COMP_COUNT


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & MASK32)) & MASK32


def _g(s: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & MASK32
    s[d] = _rotr32(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & MASK32
    s[b] = _rotr32(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & MASK32
    s[d] = _rotr32(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & MASK32
    s[b] = _rotr32(s[b] ^ s[c], 7)


def blake3_compress_words(
    cv: Sequence[int], block64: bytes, counter: int, block_len: int, flags: int
) -> Tuple[int, ...]:
    global COMP_COUNT
    COMP_COUNT += 1
    if len(block64) != 64:
        raise ValueError("block64 must be 64 bytes")
    m = list(struct.unpack("<16I", block64))
    s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV[0], IV[1], IV[2], IV[3],
        counter & MASK32, (counter >> 32) & MASK32, block_len, flags,
    ]
    for r in range(7):
        _g(s, 0, 4, 8, 12, m[0], m[1])
        _g(s, 1, 5, 9, 13, m[2], m[3])
        _g(s, 2, 6, 10, 14, m[4], m[5])
        _g(s, 3, 7, 11, 15, m[6], m[7])
        _g(s, 0, 5, 10, 15, m[8], m[9])
        _g(s, 1, 6, 11, 12, m[10], m[11])
        _g(s, 2, 7, 8, 13, m[12], m[13])
        _g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[i] for i in MSG_PERM]
    return tuple(s[i] ^ s[i + 8] for i in range(8))


def _blake3_tree(key_words: Tuple[int, ...], msg: bytes, base_flag: int) -> bytes:
    if len(msg) <= 64:
        blk = msg + b"\x00" * (64 - len(msg))
        out = blake3_compress_words(
            key_words, blk, 0, len(msg), base_flag | CHUNK_START | CHUNK_END | ROOT
        )
        return struct.pack("<8I", *out)
    cv_stack: List[Tuple[int, ...]] = []
    pos = 0
    chunk_counter = 0
    total = len(msg)
    while pos < total:
        chunk = msg[pos : pos + 1024]
        pos += len(chunk)
        is_last = pos == total
        is_single = chunk_counter == 0 and is_last
        cv = key_words
        cpos = 0
        blocks = max(1, (len(chunk) + 63) // 64)
        for bi in range(blocks):
            b = chunk[cpos : cpos + 64]
            cpos += len(b)
            blk = b + b"\x00" * (64 - len(b))
            fl = base_flag
            if bi == 0:
                fl |= CHUNK_START
            if bi == blocks - 1:
                fl |= CHUNK_END
                if is_single:
                    fl |= ROOT
            cv = blake3_compress_words(cv, blk, chunk_counter, len(b), fl)
        if is_single:
            return struct.pack("<8I", *cv)
        chunk_counter += 1
        tc = chunk_counter
        if not is_last:
            while (tc & 1) == 0:
                left = cv_stack.pop()
                pblk = struct.pack("<8I", *left) + struct.pack("<8I", *cv)
                cv = blake3_compress_words(key_words, pblk, 0, 64, base_flag | PARENT)
                tc >>= 1
            cv_stack.append(cv)
        else:
            while len(cv_stack) > 1:
                left = cv_stack.pop()
                pblk = struct.pack("<8I", *left) + struct.pack("<8I", *cv)
                cv = blake3_compress_words(key_words, pblk, 0, 64, base_flag | PARENT)
            left = cv_stack.pop()
            pblk = struct.pack("<8I", *left) + struct.pack("<8I", *cv)
            out = blake3_compress_words(key_words, pblk, 0, 64, base_flag | PARENT | ROOT)
            return struct.pack("<8I", *out)
    raise AssertionError("unreachable")


def blake3_hash(msg: bytes) -> bytes:
    return _blake3_tree(IV, msg, 0)


def keyed_hash(key32: bytes, msg: bytes) -> bytes:
    if len(key32) != 32:
        raise ValueError("key32 must be 32 bytes")
    return _blake3_tree(struct.unpack("<8I", key32), msg, KEYED_HASH)


def _rotl128_bytes(lane: bytes, s: int) -> bytes:
    s %= 16
    return lane if s == 0 else lane[16 - s :] + lane[: 16 - s]


def _xor16(*lanes: bytes) -> bytes:
    out = bytearray(lanes[0])
    for ln in lanes[1:]:
        for i in range(16):
            out[i] ^= ln[i]
    return bytes(out)


def mix64_star(blk64: bytes) -> bytes:
    if len(blk64) != 64:
        raise ValueError("blk64 must be 64 bytes")
    c0, c1, c2, c3 = blk64[0:16], blk64[16:32], blk64[32:48], blk64[48:64]
    a2 = _xor16(c2, c0, _rotl128_bytes(c1, 4), _rotl128_bytes(c1, 1))
    a3 = _xor16(c3, _rotl128_bytes(c0, 8), c1)
    a0 = _xor16(
        c0,
        _rotl128_bytes(a2, 6), _rotl128_bytes(a2, 13), _rotl128_bytes(a2, 15),
        _rotl128_bytes(a3, 7), _rotl128_bytes(a3, 11), _rotl128_bytes(a3, 15),
    )
    a1 = _xor16(
        c1,
        _rotl128_bytes(a2, 7), _rotl128_bytes(a2, 12),
        _rotl128_bytes(a3, 1), _rotl128_bytes(a3, 5), _rotl128_bytes(a3, 10),
    )
    return a0 + a1 + a2 + a3


def thash_block_raw(key32: bytes, data: bytes, tweak: int, out_len: int) -> bytes:
    if len(key32) != 32 or len(data) > 64 or not (0 <= tweak < (1 << 58)) or out_len not in (16, 32):
        raise ValueError("invalid thash_block_raw arguments")
    key_words = struct.unpack("<8I", key32)
    blk = data + b"\x00" * (64 - len(data))
    out = blake3_compress_words(
        key_words, blk, tweak, len(data), KEYED_HASH | CHUNK_START | CHUNK_END | ROOT
    )
    return struct.pack("<8I", *out)[:out_len]


def thash_block(key32: bytes, data: bytes, tweak: int, out_len: int) -> bytes:
    if len(data) > 64:
        raise ValueError("thash_block data > 64 bytes")
    return thash_block_raw(key32, mix64_star(data + b"\x00" * (64 - len(data))), tweak, out_len)

# ---------------------------------------------------------------------------
# 3. Shape4 (hypertree geometry; a = 8, 4q locked) & 58-bit tweaks
# ---------------------------------------------------------------------------

FORS_K = 16
FORS_A = 8
FORS_LEAVES = 256
FORS_Q_LEVELS = 4
FORS_TREE_BYTES = 208
FORS_TOTAL_BYTES = 3328
VK_BYTES = 52
MAX_CTX_LEN = 255


@dataclass(frozen=True)
class VKShape:
    heights: Tuple[int, ...]

    @property
    def d(self) -> int:
        return len(self.heights)

    @property
    def H(self) -> int:
        return sum(self.heights)

    def validate(self) -> None:
        if not (1 <= self.d <= 4):
            raise ValueError(f"invalid d={self.d}")
        for h in self.heights:
            if not (1 <= h <= 40):
                raise ValueError(f"invalid layer height {h}")
        if not (8 <= self.H <= 40):
            raise ValueError(f"invalid H={self.H}")

    def pack_u32(self) -> int:
        self.validate()
        hs = list(self.heights) + [0] * (4 - self.d)
        v = (self.d - 1) | (hs[0] << 2) | (hs[1] << 8) | (hs[2] << 14) | (hs[3] << 20)
        return v

    def pack_bytes(self) -> bytes:
        return struct.pack("<I", self.pack_u32())

    @classmethod
    def unpack_bytes(cls, b4: bytes) -> "VKShape":
        if len(b4) != 4:
            raise ValueError("shape4 must be 4 bytes")
        v = struct.unpack("<I", b4)[0]
        if (v >> 26) != 0:
            raise ValueError("reserved bits [31:26] nonzero")
        d = (v & 3) + 1
        hs = [(v >> (2 + 6 * i)) & 0x3F for i in range(4)]
        for i in range(d, 4):
            if hs[i] != 0:
                raise ValueError("unused layer height nonzero")
        sh = cls(tuple(hs[:d]))
        sh.validate()
        return sh

    def sig_bytes(self) -> int:
        self.validate()
        return 32 + FORS_TOTAL_BYTES + 16 * (64 * self.d + self.H)


CORE_SHAPE = VKShape((9, 10, 14))
CORE_SHAPE4 = CORE_SHAPE.pack_bytes()   # b"\x26\x8a\x03\x00"


def t_wots_chain(l: int, pos: int, c: int, step: int) -> int:
    return (1 << 54) | (0 << 51) | (l << 49) | (pos << 9) | (c << 2) | step


def t_wots_prf(l: int, pos: int, pair: int) -> int:
    return (1 << 54) | (1 << 51) | (l << 49) | (pos << 7) | pair


def t_wots_fold(l: int, pos: int, st: int) -> int:
    return (1 << 54) | (2 << 51) | (l << 49) | (pos << 6) | st


def t_fors_fold(J: int, st: int) -> int:
    return (1 << 54) | (3 << 51) | (J << 4) | st


def t_ht_node(l: int, tree: int, hl: int, h: int, u: int) -> int:
    heap_slot = (1 << (hl - h)) | u
    return (1 << 54) | (4 << 51) | (l << 40) | ((tree << hl) | heap_slot)


def t_kdf(dom: int, tag: int = 0) -> int:
    return (1 << 54) | (5 << 51) | (dom << 47) | tag


def t_fors_prf(J: int, i: int, pair: int) -> int:
    return (1 << 56) | (J << 15) | (i << 11) | pair


def t_fors_leaf(J: int, i: int, g: int) -> int:
    return (2 << 56) | (J << 15) | (i << 11) | g


def t_fors_node(J: int, i: int, h: int, u: int) -> int:
    return (3 << 56) | (J << 16) | (i << 12) | (h << 9) | u


# ---------------------------------------------------------------------------
# 4. Table-free WOTS-MT (w=5, L=64, (23,14,12,9,6), S=89) & QuadFold
# ---------------------------------------------------------------------------

def comb(x: int, m: int) -> int:
    if m > x:
        return 0
    mp = min(m, x - m)
    res = 1
    for i in range(1, mp + 1):
        res = (res * (x - mp + i)) // i
    return res


def unrank_comb(n: int, k: int, r: int) -> List[int]:
    top = n - 1
    out = [0] * k
    for j in range(k - 1, -1, -1):
        m = j + 1
        x = top
        c = comb(x, m)
        while c > r:
            c = (c * (x - m)) // x
            x -= 1
        out[j] = x
        r -= c
        if j > 0:
            top = x - 1
    return out


def wots_mt_unrank(dig16: bytes) -> List[int]:
    if len(dig16) != 16:
        raise ValueError("dig16 must be 16 bytes")
    lo, hi = struct.unpack("<2Q", dig16)
    r0 = lo & ((1 << 57) - 1)
    r1 = ((lo >> 57) | (hi << 7)) & ((1 << 35) - 1)
    r2 = (hi >> 28) & ((1 << 24) - 1)
    r3 = (hi >> 52) & ((1 << 12) - 1)
    avail = list(range(64))
    v = [4] * 64
    for b, (k, r) in enumerate(((23, r0), (14, r1), (12, r2), (9, r3))):
        picks = unrank_comb(len(avail), k, r)
        pick_set = set(picks)
        for p in picks:
            v[avail[p]] = b
        avail = [avail[i] for i in range(len(avail)) if i not in pick_set]
    return v


def quad_fold16(P: bytes, roots: Sequence[bytes], J: int) -> bytes:
    a = [
        thash_block(P, b"".join(roots[4 * q : 4 * q + 4]), t_fors_fold(J, q), 16)
        for q in range(4)
    ]
    return thash_block(P, b"".join(a), t_fors_fold(J, 4), 16)


def wots_fold(P: bytes, ys: Sequence[bytes], l: int, pos: int) -> bytes:
    """Chained 4-lane WOTS_FOLD: 4 parallel lanes x 8 steps (2 endpoints + acc) + 1 tip fold (33 calls)."""
    tips: List[bytes] = []
    for p in range(4):
        acc = b"\x00" * 16
        base = 16 * p
        for s in range(8):
            blk = ys[base + 2 * s] + ys[base + 2 * s + 1] + acc
            acc = thash_block(P, blk, t_wots_fold(l, pos, 8 * p + s), 16)
        tips.append(acc)
    return thash_block(P, b"".join(tips), t_wots_fold(l, pos, 32), 16)


def wots_pk(sk_tree: bytes, P: bytes, l: int, pos: int) -> bytes:
    ys: List[bytes] = []
    for pair in range(32):
        q = thash_block_raw(sk_tree, b"", t_wots_prf(l, pos, pair), 32)
        for r in range(2):
            c = 2 * pair + r
            x = q[16 * r : 16 * (r + 1)]
            for step in range(4):
                x = thash_block(P, x, t_wots_chain(l, pos, c, step), 16)
            ys.append(x)
    return wots_fold(P, ys, l, pos)


def wots_sign(sk_tree: bytes, P: bytes, dig16: bytes, l: int, pos: int) -> bytes:
    v = wots_mt_unrank(dig16)
    sig_parts: List[bytes] = []
    for pair in range(32):
        q = thash_block_raw(sk_tree, b"", t_wots_prf(l, pos, pair), 32)
        for r in range(2):
            c = 2 * pair + r
            x = q[16 * r : 16 * (r + 1)]
            cut = 4 - v[c]
            for step in range(cut):
                x = thash_block(P, x, t_wots_chain(l, pos, c, step), 16)
            sig_parts.append(x)
    return b"".join(sig_parts)


def wots_sign_capture(
    sk_tree: bytes, P: bytes, dig16: bytes, l: int, pos: int
) -> Tuple[bytes, bytes]:
    v = wots_mt_unrank(dig16)
    sig_parts: List[bytes] = []
    ys: List[bytes] = []
    for pair in range(32):
        q = thash_block_raw(sk_tree, b"", t_wots_prf(l, pos, pair), 32)
        for r in range(2):
            c = 2 * pair + r
            x = q[16 * r : 16 * (r + 1)]
            cut = 4 - v[c]
            cap = b""
            for step in range(4):
                if step == cut:
                    cap = x
                x = thash_block(P, x, t_wots_chain(l, pos, c, step), 16)
            if cut == 4:
                cap = x
            sig_parts.append(cap)
            ys.append(x)
    return wots_fold(P, ys, l, pos), b"".join(sig_parts)


def wots_verify_pk(P: bytes, dig16: bytes, sig1024: bytes, l: int, pos: int) -> bytes:
    v = wots_mt_unrank(dig16)
    ys: List[bytes] = []
    for c in range(64):
        x = sig1024[16 * c : 16 * (c + 1)]
        for step in range(4 - v[c], 4):
            x = thash_block(P, x, t_wots_chain(l, pos, c, step), 16)
        ys.append(x)
    return wots_fold(P, ys, l, pos)

# ---------------------------------------------------------------------------
# 5. Subkeys, ctxFrame, HPRF, H_MSG, AuditKey (Annex C), 4q FORS, Hypertree
# ---------------------------------------------------------------------------

def derive_shape_keys(master_seed32: bytes, shape: VKShape) -> Tuple[bytes, bytes, bytes]:
    if len(master_seed32) != 32:
        raise ValueError("master_seed must be 32 bytes")
    s4 = shape.pack_bytes()
    P = thash_block(master_seed32, s4, t_kdf(0xE, 4), 32)
    sk_tree = thash_block(master_seed32, P + s4, t_kdf(0xE, 1), 32)
    sk_prf = thash_block(master_seed32, P + s4, t_kdf(0xE, 0), 32)
    return P, sk_tree, sk_prf


def ctx_frame(ctx: bytes, msg: bytes) -> bytes:
    if len(ctx) > MAX_CTX_LEN:
        raise ValueError("ctx length must be <= 255")
    if len(msg) + len(ctx) + 10 >= (1 << 64):
        raise ValueError("framed message length exceeds 2^64 - 1")
    return bytes([0x00, len(ctx)]) + ctx + msg


def derive_audit_key(sk_prf: bytes) -> bytes:
    if len(sk_prf) != 32:
        raise ValueError("sk_prf must be 32 bytes")
    return thash_block(sk_prf, b"", t_kdf(0xE, 2), 32)


def ak_mask8(ak: bytes, nonce20: bytes) -> bytes:
    if len(ak) != 32 or len(nonce20) != 20:
        raise ValueError("invalid ak_mask8 arguments")
    return thash_block(ak, nonce20, t_kdf(0xE, 3), 32)[:8]


def pack_audit_meta(device_id: int, count: int) -> bytes:
    if not (1 <= device_id < (1 << 24)):
        raise ValueError("audited device_id must be in [1, 2^24 - 1]")
    if not (0 <= count < (1 << 40) - 1):
        raise ValueError("audited count must be in [0, 2^40 - 2]")
    return struct.pack("<Q", (device_id << 40) | count)


def unpack_audit_meta(meta8: bytes) -> Tuple[int, int]:
    if len(meta8) != 8:
        raise ValueError("meta8 must be 8 bytes")
    v = struct.unpack("<Q", meta8)[0]
    return (v >> 40) & 0xFFFFFF, v & ((1 << 40) - 1)


def audit_decrypt_r(ak: bytes, r32: bytes) -> Tuple[int, int]:
    if len(r32) != 32:
        raise ValueError("r32 must be 32 bytes")
    mask = ak_mask8(ak, r32[0:20])
    pt = bytes(a ^ b for a, b in zip(r32[20:28], mask))
    return unpack_audit_meta(pt)


def classify_audit(prev: Optional[Tuple[int, int]], cur_dev: int, cur_cnt: int) -> str:
    """Annex C auditor classification for signatures from keys enrolled in AuditKey mode."""
    if cur_dev == 0:
        return "invalidDevice"
    if prev is None:
        return "firstObserved"
    prev_dev, prev_cnt = prev
    if cur_dev != prev_dev:
        return "otherDevice"
    if cur_cnt <= prev_cnt:
        return "localRollback"
    if cur_cnt == prev_cnt + 1:
        return "monotonicNext"
    return "unobservedGap"


def hedged_prf(sk_prf: bytes, opt_rand32: bytes, payload: bytes) -> Tuple[bytes, bytes, bytes]:
    if len(sk_prf) != 32 or len(opt_rand32) != 32:
        raise ValueError("invalid hedged_prf key/opt_rand")
    k_in = thash_block(sk_prf, opt_rand32, t_kdf(0x3, 0), 32)
    d_salt = keyed_hash(k_in, payload)
    out32 = thash_block(sk_prf, d_salt + opt_rand32, t_kdf(0x2, 0), 32)
    return k_in, d_salt, out32


def h_msg_prepare(
    P: bytes, root16: bytes, shape: VKShape, r_msg28: bytes, ctx: bytes, msg: bytes
) -> Tuple[bytes, bytes]:
    if len(P) != 32 or len(root16) != 16 or len(r_msg28) != 28:
        raise ValueError("invalid h_msg_prepare arguments")
    k_msg = thash_block(P, r_msg28 + shape.pack_bytes() + root16, t_kdf(0xC, 0), 32)
    d32 = keyed_hash(k_msg, ctx_frame(ctx, msg))
    return k_msg, d32


def h_msg_finalize(P: bytes, d32: bytes, r32: bytes) -> bytes:
    if len(P) != 32 or len(d32) != 32 or len(r32) != 32:
        raise ValueError("invalid h_msg_finalize arguments")
    return thash_block(P, d32 + r32, t_kdf(0x1, 0), 32)


def parse_digest(shape: VKShape, x32: bytes) -> Tuple[List[int], int]:
    fidx = list(x32[:FORS_K])
    J = int.from_bytes(x32[16:24], "little") & ((1 << shape.H) - 1)
    return fidx, J


def _build_merkle(leaves: List[bytes], P: bytes, l: int, tree: int, hl: int) -> List[List[bytes]]:
    levels = [leaves]
    for h in range(1, hl + 1):
        cur = levels[-1]
        levels.append([
            thash_block(P, cur[2 * u] + cur[2 * u + 1], t_ht_node(l, tree, hl, h, u), 16)
            for u in range(len(cur) // 2)
        ])
    return levels


def _auth_path(levels: List[List[bytes]], idx: int) -> bytes:
    out = []
    cur = idx
    for h in range(len(levels) - 1):
        out.append(levels[h][cur ^ 1])
        cur >>= 1
    return b"".join(out)


def _fors_sign_tree(sk_tree: bytes, P: bytes, J: int, i: int, target: int) -> Tuple[bytes, bytes]:
    secrets: List[bytes] = []
    for pair in range(FORS_LEAVES // 2):
        q = thash_block_raw(sk_tree, b"", t_fors_prf(J, i, pair), 32)
        secrets.append(q[0:16])
        secrets.append(q[16:32])
    leaves = [thash_block(P, secrets[g], t_fors_leaf(J, i, g), 16) for g in range(FORS_LEAVES)]
    levels: List[List[bytes]] = [leaves]
    for h in range(1, FORS_Q_LEVELS + 1):
        prev = levels[-1]
        levels.append([
            thash_block(
                P,
                prev[4 * u] + prev[4 * u + 1] + prev[4 * u + 2] + prev[4 * u + 3],
                t_fors_node(J, i, h, u),
                16,
            )
            for u in range(len(prev) // 4)
        ])
    rec: List[bytes] = [secrets[target]]
    cur = target
    for h in range(1, FORS_Q_LEVELS + 1):
        prev = levels[h - 1]
        base = cur & ~3
        pos = cur & 3
        for c in range(4):
            if c != pos:
                rec.append(prev[base + c])
        cur >>= 2
    wire = b"".join(rec)
    if len(wire) != FORS_TREE_BYTES:
        raise AssertionError("FORS tree wire length mismatch")
    return levels[-1][0], wire


@dataclass
class SubtreeCache:
    top_levels: List[List[bytes]]
    h_min: int = 0
    active_epoch: Optional[int] = None
    epoch_levels: Optional[List[List[bytes]]] = None


class SlotFilter:
    """Single-threaded conformance fixture helper for Appendix B SlotFilter tests.
    Production Epoch-Pinned signers MUST enforce atomic check-and-set, 50%-fill
    epoch rotation, and fork/owner_pid wipe-and-resample (Appendix B rules 1-3)."""
    def __init__(self, n_slots: int) -> None:
        self.n_slots = n_slots
        self.bits = bytearray((n_slots + 7) // 8)

    def is_used(self, slot: int) -> bool:
        return bool((self.bits[slot >> 3] >> (slot & 7)) & 1)

    def mark_used(self, slot: int) -> None:
        self.bits[slot >> 3] |= 1 << (slot & 7)


def keygen(master_seed32: bytes, shape: VKShape = CORE_SHAPE) -> Tuple[bytes, SubtreeCache]:
    shape.validate()
    P, sk_tree, _ = derive_shape_keys(master_seed32, shape)
    top_l = shape.d - 1
    h_top = shape.heights[top_l]
    leaves = [wots_pk(sk_tree, P, top_l, leaf) for leaf in range(1 << h_top)]
    levels = _build_merkle(leaves, P, top_l, 0, h_top)
    vk = P + levels[-1][0] + shape.pack_bytes()
    return vk, SubtreeCache(top_levels=levels, h_min=0)


def _verify_ht_path(
    P: bytes,
    node: bytes,
    auth: bytes,
    l: int,
    tree: int,
    hl: int,
    leaf: int,
    h_start: int,
) -> bytes:
    """Hash a Merkle authentication path from height h_start up to height hl."""
    y = node
    idx = leaf >> h_start
    off = 0
    for h in range(h_start + 1, hl + 1):
        sib = auth[off : off + 16]
        off += 16
        bit = idx & 1
        idx >>= 1
        blk = (sib + y) if bit else (y + sib)
        y = thash_block(P, blk, t_ht_node(l, tree, hl, h, idx), 16)
    return y


def sign_with_trace(
    master_seed32: bytes,
    vk: bytes,
    opt_rand32: bytes,
    ctx: bytes,
    msg: bytes,
    cache: Optional[SubtreeCache] = None,
    slot_filter: Optional[SlotFilter] = None,
    device_id: int = 0,
    count: int = 0,
    max_tries: Optional[int] = None,
    cached_keys: Optional[Tuple[bytes, bytes, bytes]] = None,
    verify_c3: bool = True,
) -> Tuple[bytes, int, Dict[str, object]]:
    if len(master_seed32) != 32 or len(opt_rand32) != 32 or len(vk) != VK_BYTES:
        raise ValueError("invalid seed/opt_rand/vk length")
    if len(ctx) > MAX_CTX_LEN:
        raise ValueError("ctx length > 255")
    if len(msg) + len(ctx) + 10 >= (1 << 64):
        raise ValueError("framed message length overflow")
    if device_id == 0 and count != 0:
        raise ValueError("device_id=0 with nonzero count is invalid")
    shape = VKShape.unpack_bytes(vk[48:52])
    if cached_keys is not None:
        P, sk_tree, sk_prf = cached_keys
    else:
        P, sk_tree, sk_prf = derive_shape_keys(master_seed32, shape)
    if vk[:32] != P:
        raise ValueError("VK public seed mismatch")
    root16 = vk[32:48]
    top_hl = shape.heights[shape.d - 1]
    if cache is not None and cache.top_levels is not None:
        if len(cache.top_levels) != top_hl + 1:
            raise ValueError("invalid top_levels cache height")
        if not (0 <= cache.h_min <= top_hl):
            raise ValueError("invalid cache h_min")
        if not hmac.compare_digest(cache.top_levels[-1][0], root16):
            raise ValueError("C1 cache root mismatch")
    if cache is not None and cache.active_epoch is not None:
        if shape.d != 2:
            raise ValueError("Epoch-Pinned mode requires d = 2")
        if not (0 <= cache.active_epoch < (1 << shape.heights[1])):
            raise ValueError("active_epoch out of range")
        if slot_filter is not None and slot_filter.n_slots != (1 << shape.heights[0]):
            raise ValueError("SlotFilter size mismatch")
        if cache.epoch_levels is not None and len(cache.epoch_levels) != shape.heights[0] + 1:
            raise ValueError("invalid epoch_levels cache height")
    if max_tries is None:
        if shape.d == 2:
            max_tries = min(1 << (shape.heights[1] + 8), (1 << 32) - 1)
        else:
            max_tries = 1 << 20
    if max_tries <= 0 or max_tries >= (1 << 32):
        raise ValueError("max_tries out of range")

    meta8 = pack_audit_meta(device_id, count) if device_id != 0 else b"\x00" * 8
    cf = ctx_frame(ctx, msg)
    k_in, d_salt, out32 = hedged_prf(sk_prf, opt_rand32, meta8 + cf)
    r0 = struct.unpack("<I", out32[28:32])[0]
    if device_id != 0:
        ak = derive_audit_key(sk_prf)
        mask8 = ak_mask8(ak, out32[0:20])
        r_msg28 = out32[0:20] + bytes(a ^ b for a, b in zip(meta8, mask8))
    else:
        r_msg28 = out32[0:28]

    k_msg, d32 = h_msg_prepare(P, root16, shape, r_msg28, ctx, msg)
    ctr = 0
    while True:
        r32 = r_msg28 + struct.pack("<I", r0 ^ ctr)
        x32 = h_msg_finalize(P, d32, r32)
        fidx, J = parse_digest(shape, x32)
        if cache is not None and cache.active_epoch is not None:
            h0 = shape.heights[0]
            epoch = J >> h0
            slot = J & ((1 << h0) - 1)
            if epoch == cache.active_epoch and (slot_filter is None or not slot_filter.is_used(slot)):
                if slot_filter is not None:
                    slot_filter.mark_used(slot)
                break
            ctr += 1
            if ctr >= max_tries:
                raise RuntimeError("EpochExhausted: max_tries reached")
        else:
            break

    sig_parts: List[bytes] = [r32]
    fors_roots: List[bytes] = []
    for i in range(FORS_K):
        rt, rec = _fors_sign_tree(sk_tree, P, J, i, fidx[i])
        fors_roots.append(rt)
        sig_parts.append(rec)
    val0 = quad_fold16(P, fors_roots, J)
    vals = [val0]
    cur = val0

    rem = J
    for l in range(shape.d):
        hl = shape.heights[l]
        leaf = rem & ((1 << hl) - 1)
        tree = rem >> hl
        pos = (tree << hl) | leaf
        if l == shape.d - 1 and cache is not None and cache.top_levels is not None:
            h_min = cache.h_min
            if h_min == 0:
                wsig = wots_sign(sk_tree, P, cur, l, pos)
                auth = _auth_path(cache.top_levels, leaf)
                if verify_c3:
                    chk = _verify_ht_path(P, cache.top_levels[0][leaf], auth, l, 0, hl, leaf, 0)
                    if not hmac.compare_digest(chk, root16):
                        raise ValueError("C3 top-tree path integrity failure")
            else:
                # Rebuild 2^{h_min}-leaf pruned subtree and verify C2 + C3
                sub_start = (leaf >> h_min) << h_min
                sub_leaves: List[bytes] = []
                wsig = b""
                for idx in range(sub_start, sub_start + (1 << h_min)):
                    if idx == leaf:
                        wpk, wsig = wots_sign_capture(sk_tree, P, cur, l, idx)
                        sub_leaves.append(wpk)
                    else:
                        sub_leaves.append(wots_pk(sk_tree, P, l, idx))
                sub_lvls = [sub_leaves]
                for hh in range(1, h_min + 1):
                    prev = sub_lvls[-1]
                    u_base = (leaf >> h_min) << (h_min - hh)
                    sub_lvls.append([
                        thash_block(P, prev[2 * u] + prev[2 * u + 1], t_ht_node(l, 0, hl, hh, u_base + u), 16)
                        for u in range(len(prev) // 2)
                    ])
                c2_node = sub_lvls[-1][0]
                if not hmac.compare_digest(c2_node, cache.top_levels[h_min][leaf >> h_min]):
                    raise ValueError("C2 pruned subtree mismatch")
                low_auth = _auth_path(sub_lvls, leaf & ((1 << h_min) - 1))
                high_auth = b"".join(
                    cache.top_levels[hh][(leaf >> hh) ^ 1] for hh in range(h_min, hl)
                )
                if verify_c3:
                    chk = _verify_ht_path(P, c2_node, high_auth, l, 0, hl, leaf, h_min)
                    if not hmac.compare_digest(chk, root16):
                        raise ValueError("C3 top-tree path integrity failure")
                auth = low_auth + high_auth
            sig_parts.append(wsig + auth)
            cur = cache.top_levels[-1][0]
        elif l == 0 and shape.d == 2 and cache is not None and cache.active_epoch == tree and cache.epoch_levels is not None:
            wsig = wots_sign(sk_tree, P, cur, l, pos)
            auth = _auth_path(cache.epoch_levels, leaf)
            if verify_c3:
                chk = _verify_ht_path(P, cache.epoch_levels[0][leaf], auth, l, tree, hl, leaf, 0)
                if not hmac.compare_digest(chk, cache.epoch_levels[-1][0]):
                    raise ValueError("C3 epoch-cache path integrity failure")
            sig_parts.append(wsig + auth)
            cur = cache.epoch_levels[-1][0]
        else:
            leaves: List[bytes] = []
            wsig = b""
            for idx in range(1 << hl):
                p_idx = (tree << hl) | idx
                if idx == leaf:
                    wpk, wsig = wots_sign_capture(sk_tree, P, cur, l, p_idx)
                    leaves.append(wpk)
                else:
                    leaves.append(wots_pk(sk_tree, P, l, p_idx))
            levels = _build_merkle(leaves, P, l, tree, hl)
            sig_parts.append(wsig + _auth_path(levels, leaf))
            cur = levels[-1][0]
        if l + 1 < shape.d:
            vals.append(cur)
        rem = tree

    if not hmac.compare_digest(cur, root16):
        raise ValueError("root mismatch")
    sig = b"".join(sig_parts)
    trace = {
        "k_in": k_in.hex(),
        "d_salt": d_salt.hex(),
        "out32": out32.hex(),
        "R": r32.hex(),
        "k_msg": k_msg.hex(),
        "D": d32.hex(),
        "X": x32.hex(),
        "J": J,
        "x": fidx,
        "fors_root_0": fors_roots[0].hex(),
        "vals": [v.hex() for v in vals],
    }
    return sig, ctr, trace


def verify_core(vk: bytes, x32: bytes, sig: bytes, allow_custom_shapes: bool = False) -> bool:
    if len(vk) != VK_BYTES or len(x32) != 32:
        return False
    P, root16 = vk[:32], vk[32:48]
    try:
        shape = VKShape.unpack_bytes(vk[48:52])
    except ValueError:
        return False
    if not allow_custom_shapes and shape != CORE_SHAPE:
        return False
    if len(sig) != shape.sig_bytes():
        return False
    fidx, J = parse_digest(shape, x32)
    off = 32
    fors_roots: List[bytes] = []
    for i in range(FORS_K):
        sec = sig[off : off + 16]
        off += 16
        idx = fidx[i]
        y = thash_block(P, sec, t_fors_leaf(J, i, idx), 16)
        for h in range(1, FORS_Q_LEVELS + 1):
            pos = idx & 3
            s0, s1, s2 = sig[off : off + 16], sig[off + 16 : off + 32], sig[off + 32 : off + 48]
            off += 48
            if pos == 0:
                blk = y + s0 + s1 + s2
            elif pos == 1:
                blk = s0 + y + s1 + s2
            elif pos == 2:
                blk = s0 + s1 + y + s2
            else:
                blk = s0 + s1 + s2 + y
            idx >>= 2
            y = thash_block(P, blk, t_fors_node(J, i, h, idx), 16)
        fors_roots.append(y)
    cur = quad_fold16(P, fors_roots, J)
    rem = J
    for l in range(shape.d):
        hl = shape.heights[l]
        leaf = rem & ((1 << hl) - 1)
        tree = rem >> hl
        pos = (tree << hl) | leaf
        wsig = sig[off : off + 1024]
        off += 1024
        y = wots_verify_pk(P, cur, wsig, l, pos)
        idx = leaf
        for h in range(1, hl + 1):
            sib = sig[off : off + 16]
            off += 16
            bit = idx & 1
            idx >>= 1
            blk = (sib + y) if bit else (y + sib)
            y = thash_block(P, blk, t_ht_node(l, tree, hl, h, idx), 16)
        cur = y
        rem = tree
    return off == len(sig) and hmac.compare_digest(cur, root16)


def verify(vk: bytes, ctx: bytes, msg: bytes, sig: bytes, allow_custom_shapes: bool = False) -> bool:
    if len(vk) != VK_BYTES or len(ctx) > MAX_CTX_LEN:
        return False
    if len(msg) + len(ctx) + 10 >= (1 << 64):
        return False
    P, root16 = vk[:32], vk[32:48]
    try:
        shape = VKShape.unpack_bytes(vk[48:52])
    except ValueError:
        return False
    if not allow_custom_shapes and shape != CORE_SHAPE:
        return False
    if len(sig) != shape.sig_bytes():
        return False
    _, d32 = h_msg_prepare(P, root16, shape, sig[0:28], ctx, msg)
    x32 = h_msg_finalize(P, d32, sig[0:32])
    return verify_core(vk, x32, sig, allow_custom_shapes=allow_custom_shapes)


def _require(cond: bool, msg: str) -> None:
    """Fail-closed check (never stripped under python3 -O)."""
    if not cond:
        raise ValueError(f"KAT verification failed: {msg}")


def _run_negative_suite(vk: bytes, ctx: bytes, msg: bytes, sig: bytes) -> int:
    """Run all 34 negative checks for one Core E2E vector; return count checked."""
    checked = 0
    for bad_vk in (vk[:-1], vk + b"\x00"):
        _require(not verify(bad_vk, ctx, msg, sig), "accepted bad VK len")
        checked += 1
    for bad_sig in (sig[:-1], sig + b"\x00"):
        _require(not verify(vk, ctx, msg, bad_sig), "accepted bad sig len")
        checked += 1
    sig_offsets = (
        0, 15, 31, 32, 47, 48, 191, 192, 239, 240, 1600, 3359,
        3360, 4383, 4384, 4527, 4528, 5551, 5552, 5711, 5712, 6735, 6736, 6959,
    )
    for off in sig_offsets:
        mut = bytearray(sig)
        mut[off] ^= 0x01
        _require(not verify(vk, ctx, msg, bytes(mut)), f"accepted sig flip @{off}")
        checked += 1
    for vk_off in (0, 32, 48):
        mut_vk = bytearray(vk)
        mut_vk[vk_off] ^= 0x01
        _require(not verify(bytes(mut_vk), ctx, msg, sig), f"accepted VK flip @{vk_off}")
        checked += 1
    bad_msg = (bytes([msg[0] ^ 0x01]) + msg[1:]) if msg else b"\x00"
    _require(not verify(vk, ctx, bad_msg, sig), "accepted mutated msg")
    checked += 1
    _require(not verify(vk, ctx + b"x", msg, sig), "accepted mutated ctx")
    checked += 1
    _require(not verify(vk, b"A" * 256, msg, sig), "accepted 256B ctx")
    checked += 1
    _require(checked == 34, f"expected 34 negatives, ran {checked}")
    return checked


def verify_kat_file(kat_path: str) -> None:
    """Verify every KAT, compression count, cache cutoff, C3 abort, and 102 negatives."""
    with open(kat_path, "r", encoding="utf-8") as fh:
        kat = json.load(fh)
    _require(kat["suite"] == "SLINCS-128[BLAKE3]" and kat["revision"] == "2026-12-23", "suite/revision mismatch")

    # 1. Mix64* KATs (3)
    expected_mix_inputs = {
        "sequential_00_3f": bytes(range(64)),
        "unpatterned_sha256": hashlib.sha256(b"blincs-mix64star-0").digest() + hashlib.sha256(b"blincs-mix64star-1").digest(),
        "padded_16B": bytes(range(0x10, 0x20)) + bytes(48),
    }
    _require(len(kat["mix64_star_kats"]) == 3, "expected 3 Mix64* KATs")
    seen_mix = set()
    for m in kat["mix64_star_kats"]:
        _require(m["name"] in expected_mix_inputs, f"unexpected Mix64* KAT {m['name']}")
        seen_mix.add(m["name"])
        inp64 = bytes.fromhex(m["in64"])
        _require(inp64 == expected_mix_inputs[m["name"]], f"Mix64* input mismatch on {m['name']}")
        got = mix64_star(inp64).hex()
        _require(got == m["out64"], f"Mix64* mismatch on {m['name']}")
    _require(seen_mix == set(expected_mix_inputs), "missing Mix64* KATs")

    # 2. Domain KATs (20) — recompute every structured tweak from constructors
    k_dom = bytes(range(32))
    k_msg = bytes(range(0x80, 0xA0))
    m3 = bytes([0x00, 0x80, 0xFF])
    in_map = {
        0: b"",
        4: bytes(range(0x04, 0x08)),
        16: bytes(range(0x10, 0x20)),
        20: bytes(range(0x14, 0x28)),
        32: bytes(range(0x20, 0x40)),
        36: bytes(range(0x24, 0x48)),
        48: bytes(range(0x30, 0x60)),
        64: bytes(range(0x40, 0x80)),
    }
    expected_tweaks = {
        "WOTS_CHAIN": t_wots_chain(1, (1000 << 8) | 123, 42, 2),
        "WOTS_PRF": t_wots_prf(1, (1000 << 8) | 123, 23),
        "WOTS_FOLD (lane)": t_wots_fold(1, (1000 << 8) | 123, 8 * 2 + 3),
        "WOTS_FOLD (tip)": t_wots_fold(1, (1000 << 8) | 123, 32),
        "FORS_FOLD": t_fors_fold(0x12345678, 2),
        "HT_NODE": t_ht_node(2, 0, 14, 4, 500),
        "0x1:0 H_MSG_X": t_kdf(0x1, 0),
        "0x2:0 H_SALT_OUT": t_kdf(0x2, 0),
        "0x3:0 H_SALT_IN": t_kdf(0x3, 0),
        "0xC:0 K_MSG": t_kdf(0xC, 0),
        "0xE:0 SK_PRF": t_kdf(0xE, 0),
        "0xE:1 SK_TREE": t_kdf(0xE, 1),
        "0xE:2 AK (Annex C)": t_kdf(0xE, 2),
        "0xE:3 AK_MASK (Annex C)": t_kdf(0xE, 3),
        "0xE:4 PK_SEED": t_kdf(0xE, 4),
        "FORS_PRF": t_fors_prf(0x12345678, 5, 99),
        "FORS_LEAF": t_fors_leaf(0x12345678, 5, 200),
        "FORS_NODE (4-ary)": t_fors_node(0x12345678, 5, 2, 13),
    }
    _require(len(kat["domain_kats"]) == 20, "expected 20 domain KATs")
    seen_dom = set()
    for d in kat["domain_kats"]:
        seen_dom.add(d["name"])
        if d["name"] == "raw H_SALT":
            got = keyed_hash(k_dom, m3).hex()
        elif d["name"] == "raw H_MSG":
            got = keyed_hash(k_msg, m3).hex()
        else:
            _require(d["name"] in expected_tweaks, f"unexpected domain KAT {d['name']}")
            t_exp = expected_tweaks[d["name"]]
            _require(int(d["tweak_hex"], 16) == t_exp, f"tweak constructor mismatch on {d['name']}")
            inp = in_map[d["in_len"]]
            fn = thash_block if d["mixed"] else thash_block_raw
            got = fn(k_dom, inp, t_exp, d["out_len"]).hex()
        _require(got == d["out_hex"], f"Domain KAT mismatch on {d['name']}")
    _require(seen_dom == set(expected_tweaks) | {"raw H_SALT", "raw H_MSG"}, "missing domain KATs")

    # 3. Chunk-boundary KATs (5 exact lengths)
    _require([ck["len"] for ck in kat["chunk_kats"]] == [0, 64, 65, 1024, 1025], "unexpected chunk KAT lengths")
    for ck in kat["chunk_kats"]:
        msg_c = bytes(i % 251 for i in range(ck["len"]))
        reset_comp_count()
        got = keyed_hash(k_dom, msg_c).hex()
        _require(get_comp_count() == ck["c_M"], f"Chunk count mismatch len={ck['len']}")
        _require(got == ck["out_hex"], f"Chunk KAT mismatch len={ck['len']}")

    # 4. WOTS-MT CNS KAT
    cns = kat["wots_mt_cns_kat"]
    _require(cns["in_hex"] == "00112233445566778899aabbccddeeff", "unexpected CNS KAT input")
    _require(wots_mt_unrank(bytes.fromhex(cns["in_hex"])) == cns["digits"], "WOTS-MT CNS KAT mismatch")

    # 5. Core KeyGen + 3 E2E vectors + compression counts + 4 cache cutoffs + C3 abort + 102 negatives
    sh = kat["core_shared"]
    ms = bytes.fromhex(sh["master_seed"])
    P, sk_tree, sk_prf = derive_shape_keys(ms, CORE_SHAPE)
    _require(P.hex() == sh["P"] and sk_tree.hex() == sh["sk_tree"] and sk_prf.hex() == sh["sk_prf"], "DeriveKeys mismatch")
    reset_comp_count()
    vk, cache0 = keygen(ms, CORE_SHAPE)
    _require(get_comp_count() == sh["keygen_comps"], "KeyGen count mismatch")
    _require(vk.hex() == sh["vk"], "Core VK mismatch")
    _require(vk[32:48].hex() == sh["root"], "Core root mismatch")
    _require(vk[48:52].hex() == sh["shape4"] == CORE_SHAPE4.hex(), "Core shape4 mismatch")
    _require(cache0.top_levels is not None, "missing top_levels cache")
    _require(cache0.top_levels[0][0].hex() == sh["l2_leaf0"], "l2_leaf0 mismatch")
    _require(cache0.top_levels[0][1].hex() == sh["l2_leaf1"], "l2_leaf1 mismatch")

    msgs = {
        "vec0_empty": b"",
        "vec1_ctx": b"BLINCS reference vectors",
        "vec2_1025B": bytes([0xEE]) * 1025,
    }
    _require([v["name"] for v in kat["core_e2e_kats"]] == ["vec0_empty", "vec1_ctx", "vec2_1025B"],
             "unexpected Core E2E vector manifest")
    neg_total = 0
    saw_bit32_J = False
    for vec in kat["core_e2e_kats"]:
        ctx = vec["ctx_ascii"].encode("ascii")
        msg = msgs[vec["name"]]
        opt = bytes.fromhex(vec["opt_rand"])
        reset_comp_count()
        sig, ctr, tr = sign_with_trace(
            ms, vk, opt, ctx, msg, cache=cache0, cached_keys=(P, sk_tree, sk_prf), verify_c3=False
        )
        _require(len(sig) == vec["sig_bytes"] == CORE_SHAPE.sig_bytes(), f"{vec['name']} sig length mismatch")
        _require(get_comp_count() == vec["sign_comps_cached_keys"], f"{vec['name']} sign count mismatch")
        if vec["name"] == "vec0_empty":
            _require(get_comp_count() == sh["cache_sign_comps_vec0"]["h_min_0_cached_keys"],
                     "cache h_min_0_cached_keys mismatch")
        _require(ctr == 0, f"{vec['name']} expected ctr=0")
        reset_comp_count()
        sig_c3, _, _ = sign_with_trace(
            ms, vk, opt, ctx, msg, cache=cache0, cached_keys=(P, sk_tree, sk_prf), verify_c3=True
        )
        _require(get_comp_count() == vec["sign_comps_cached_keys"] + 14, f"{vec['name']} C3 sign count mismatch")
        _require(sig_c3 == sig, f"{vec['name']} C3 sig mismatch")
        reset_comp_count()
        _require(verify_core(vk, bytes.fromhex(vec["X"]), sig), f"{vec['name']} VerifyCore failed")
        _require(get_comp_count() == vec["verify_core_comps"], f"{vec['name']} VerifyCore count mismatch")
        reset_comp_count()
        _require(verify(vk, ctx, msg, sig), f"{vec['name']} Verify failed")
        _require(get_comp_count() == vec["verify_comps"], f"{vec['name']} Verify count mismatch")
        for k in ("k_in", "d_salt", "out32", "R", "k_msg", "D", "X", "J", "x", "fors_root_0", "vals"):
            _require(tr[k] == vec[k], f"{vec['name']} mismatch on {k}")
        if tr["J"] >= (1 << 32):
            saw_bit32_J = True
        _require(blake3_hash(sig).hex() == vec["sig_blake3"], f"{vec['name']} BLAKE3 mismatch")
        _require(hashlib.sha256(sig).hexdigest() == vec["sig_sha256"], f"{vec['name']} SHA-256 mismatch")
        neg_total += _run_negative_suite(vk, ctx, msg, sig)
    _require(neg_total == 102, f"expected 102 negatives, ran {neg_total}")
    _require(saw_bit32_J, "no Core E2E vector exercised bit 32 of J (J >= 2^32)")

    # All 4 pruned cache cutoffs on vec0 + C3 corrupted-sibling abort check
    opt0 = bytes.fromhex(kat["core_e2e_kats"][0]["opt_rand"])
    for h_min, key_name in (
        (1, "h_min_1_cached_keys"),
        (5, "h_min_5_cached_keys"),
        (7, "h_min_7_cached_keys"),
    ):
        pc = SubtreeCache(top_levels=cache0.top_levels, h_min=h_min)
        reset_comp_count()
        s_p, _, _ = sign_with_trace(ms, vk, opt0, b"", b"", cache=pc, cached_keys=(P, sk_tree, sk_prf), verify_c3=False)
        _require(get_comp_count() == sh["cache_sign_comps_vec0"][key_name], f"cache {key_name} count mismatch")
        _require(blake3_hash(s_p).hex() == kat["core_e2e_kats"][0]["sig_blake3"], f"cache {key_name} sig mismatch")
    leaf2_v0 = kat["core_e2e_kats"][0]["J"] >> 19
    sib13 = (leaf2_v0 >> 13) ^ 1
    bad_lvls = [list(lvl) for lvl in cache0.top_levels]
    bad_lvls[13][sib13] = bytes([bad_lvls[13][sib13][0] ^ 1]) + bad_lvls[13][sib13][1:]
    bad_cache = SubtreeCache(top_levels=bad_lvls, h_min=0)
    c3_aborted = False
    try:
        sign_with_trace(ms, vk, opt0, b"", b"", cache=bad_cache, cached_keys=(P, sk_tree, sk_prf), verify_c3=True)
    except ValueError as exc:
        _require("C3" in str(exc), f"unexpected C3 error: {exc}")
        c3_aborted = True
    _require(c3_aborted, "C3 failed to abort on corrupted sibling")

    # 6. Appendix A-C KATs (exact 7-vector manifest: mode, heights, epoch presence, audit presence)
    expected_annex = {
        "annexA_utxo_h8":        ("full",  [8],            False, False),
        "annexA_r1cs_7_14":      ("full",  [7, 14],        False, False),
        "annexB_epoch_6_4":      ("full",  [6, 4],         True,  False),
        "annexB_epoch_19_14":    ("grind", [19, 14],       True,  False),
        "annexC_audited_core":   ("full",  [9, 10, 14],    False, True),
        "annexBC_epoch_audited": ("full",  [6, 4],         True,  True),
        "annexA_h40_8_8_10_14":  ("full",  [8, 8, 10, 14], False, False),
    }
    _require([av["name"] for av in kat["annex_kats"]] == list(expected_annex.keys()),
             "unexpected Annex KAT manifest")
    opt1 = bytes.fromhex(kat["core_e2e_kats"][1]["opt_rand"])
    msg1 = b"BLINCS reference vectors"
    vk_cache_by_shape: Dict[Tuple[int, ...], Tuple[bytes, SubtreeCache]] = {CORE_SHAPE.heights: (vk, cache0)}
    for av in kat["annex_kats"]:
        mode, exp_heights, expect_epoch, expect_audit = expected_annex[av["name"]]
        _require(av["heights"] == exp_heights, f"{av['name']} heights mismatch")
        _require(("active_epoch" in av) == expect_epoch, f"{av['name']} active_epoch presence mismatch")
        sh_a = VKShape(tuple(exp_heights))
        ctx_a = av["ctx_ascii"].encode("ascii")
        _require(sh_a.pack_bytes().hex() == av["shape4_hex"], f"shape4 mismatch on {av['name']}")
        if sh_a.heights not in vk_cache_by_shape:
            vk_cache_by_shape[sh_a.heights] = keygen(ms, sh_a)
        vk_a, c_a = vk_cache_by_shape[sh_a.heights]
        _require(vk_a.hex() == av["vk_hex"], f"VK mismatch on {av['name']}")
        if mode == "grind":
            # annexB_epoch_19_14 grind vector (no full 2^19 subtree build)
            P_a, _, sk_prf_a = derive_shape_keys(ms, sh_a)
            _, _, out32 = hedged_prf(sk_prf_a, opt1, b"\x00" * 8 + ctx_frame(ctx_a, msg1))
            r0 = struct.unpack("<I", out32[28:32])[0]
            _, d32 = h_msg_prepare(P_a, vk_a[32:48], sh_a, out32[:28], ctx_a, msg1)
            ctr = 0
            while True:
                r32 = out32[:28] + struct.pack("<I", r0 ^ ctr)
                x32 = h_msg_finalize(P_a, d32, r32)
                _, J = parse_digest(sh_a, x32)
                if (J >> sh_a.heights[0]) == av["active_epoch"]:
                    break
                ctr += 1
            _require(ctr == av["grind_ctr"] and r32.hex() == av["R_hex"] and x32.hex() == av["X_hex"] and J == av["J"],
                     f"Epoch grind mismatch on {av['name']}")
            _require(J >= (1 << 32), f"{av['name']} expected J >= 2^32")
            continue
        _require("sig_blake3" in av and "sig_sha256" in av, f"{av['name']} missing full signature digests")
        ep_cache = SubtreeCache(top_levels=c_a.top_levels, h_min=0, active_epoch=av.get("active_epoch"))
        sig_a, ctr_a, tr_a = sign_with_trace(
            ms, vk_a, opt1, ctx_a, msg1, cache=ep_cache,
            device_id=av.get("device_id", 0), count=av.get("count", 0),
        )
        _require(len(sig_a) == av["sig_bytes"] == sh_a.sig_bytes(), f"{av['name']} sig_bytes mismatch")
        _require(ctr_a == av["grind_ctr"] and tr_a["R"] == av["R_hex"] and tr_a["X"] == av["X_hex"] and tr_a["J"] == av["J"],
                 f"Annex trace mismatch on {av['name']}")
        _require(blake3_hash(sig_a).hex() == av["sig_blake3"], f"{av['name']} BLAKE3 mismatch")
        _require(hashlib.sha256(sig_a).hexdigest() == av["sig_sha256"], f"{av['name']} SHA-256 mismatch")
        reset_comp_count()
        _require(verify(vk_a, ctx_a, msg1, sig_a, allow_custom_shapes=(sh_a != CORE_SHAPE)), f"{av['name']} Verify failed")
        _require(get_comp_count() == av["verify_comps"], f"{av['name']} verify_comps mismatch")
        if sh_a != CORE_SHAPE:
            _require(not verify(vk_a, ctx_a, msg1, sig_a, allow_custom_shapes=False), f"{av['name']} accepted without custom allowlist")
        _require(("ak_hex" in av) == expect_audit, f"{av['name']} audit metadata presence mismatch")
        if expect_audit:
            _, _, sk_prf_a = derive_shape_keys(ms, sh_a)
            ak = derive_audit_key(sk_prf_a)
            _require(ak.hex() == av["ak_hex"], f"{av['name']} AK mismatch")
            dev, cnt = audit_decrypt_r(ak, sig_a[:32])
            _require(dev == av["device_id"] and cnt == av["count"], f"{av['name']} Audit decrypt mismatch")
            _require(classify_audit(None, dev, cnt) == "firstObserved", "audit firstObserved")
            _require(classify_audit((dev, cnt), dev, cnt + 1) == "monotonicNext", "audit monotonicNext")
            _require(classify_audit((dev, cnt), dev, cnt) == "localRollback", "audit localRollback")
            _require(classify_audit((dev, cnt), dev, cnt + 5) == "unobservedGap", "audit unobservedGap")
            _require(classify_audit((dev, cnt), dev + 1, 0) == "otherDevice", "audit otherDevice")
            _require(classify_audit(None, 0, 0) == "invalidDevice", "audit invalidDevice")

    # 7. Reject shapes (exact 6 normative encodings)
    expected_rejects = {"268a0304", "1c000000", "51150000", "01080000", "a4000000", "20080000"}
    _require({rs["shape4_hex"] for rs in kat["reject_shapes"]} == expected_rejects and len(kat["reject_shapes"]) == 6,
             "unexpected reject_shapes manifest")
    for rs in kat["reject_shapes"]:
        rejected = False
        try:
            VKShape.unpack_bytes(bytes.fromhex(rs["shape4_hex"]))
        except ValueError:
            rejected = True
        _require(rejected, f"Accepted invalid shape4 {rs['shape4_hex']}")

    print(
        f"PASS blincs_ref.py --verify-kat {kat_path}: "
        f"3 Mix64*, 20 domains, 5 chunks, CNS, 3 Core E2E (+4 caches, C3 abort), "
        f"7 Annex A-C, 6 reject shapes, {neg_total} negatives"
    )


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--verify-kat":
        verify_kat_file(sys.argv[2])
    else:
        print("Usage: blincs_ref.py --verify-kat <blincs_kat.json>", file=sys.stderr)
        sys.exit(2)
