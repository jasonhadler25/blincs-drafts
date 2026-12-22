#!/usr/bin/env python3
"""
Clean-room reference implementation of locked BLINCS-128 vNext
(`blincs-128-vnext-2026-12-22-final`):
  - Two symmetric primitives (`thash_block`, `keyed_hash`) + 16-XOR `Mix64*`
  - Locked `k = 16`, `a = 11` (`2,048` leaves/tree), mandatory `4q + 3b` FORS
    (4 bottom 4-ary `QuadFold` levels + 3 top binary levels = 256 B/tree, 4,096 B total)
  - Self-describing 4 B `VK` shape header (`shape4`: `d-1 | h0..h3`, `a = 11` locked)
  - `[57:56]` 2-bit-prefix `t < 2^58` tweaks (`H <= 40`, stock `blake3::OutputReader::seek(64*t)` safe)
  - 3-call `HedgedPRF` (`HPRF`) (`0x3/0x2`) + `Mix64*` + 3-step `H_msg` (`0xC K_msg -> D -> 0x1 X`)
  - Optional Annex B `Epoch-Pinned` (`SubtreeCache` + `SlotFilter`) & Annex C `AuditKey` (`AK`, `0xE:2`/`0xE:3`)
"""

from __future__ import annotations
from dataclasses import dataclass
import struct
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# 1. Exact stock BLAKE3 (compress + keyed_hash + single-block keyed XOF at 64*t)
# ---------------------------------------------------------------------------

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
    assert len(block64) == 64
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


def keyed_hash(key32: bytes, msg: bytes) -> bytes:
    """Exact standard `blake3::keyed_hash(key32, msg)` -> 32 B."""
    assert len(key32) == 32
    key_words = struct.unpack("<8I", key32)
    if len(msg) <= 64:
        blk = msg + b"\x00" * (64 - len(msg))
        out = blake3_compress_words(
            key_words, blk, 0, len(msg), KEYED_HASH | CHUNK_START | CHUNK_END | ROOT
        )
        return struct.pack("<8I", *out)

    cv_stack: List[Tuple[int, ...]] = []
    pos = 0
    chunk_counter = 0
    total = len(msg)
    while pos < total:
        chunk = msg[pos : pos + 1024]
        pos += len(chunk)
        is_last_chunk = pos == total
        is_single_chunk = chunk_counter == 0 and is_last_chunk
        cv = key_words
        cpos = 0
        blocks = max(1, (len(chunk) + 63) // 64)
        for bi in range(blocks):
            b = chunk[cpos : cpos + 64]
            cpos += len(b)
            blk = b + b"\x00" * (64 - len(b))
            fl = KEYED_HASH
            if bi == 0:
                fl |= CHUNK_START
            if bi == blocks - 1:
                fl |= CHUNK_END
                if is_single_chunk:
                    fl |= ROOT
            cv = blake3_compress_words(cv, blk, chunk_counter, len(b), fl)
        if is_single_chunk:
            return struct.pack("<8I", *cv)
        chunk_counter += 1
        total_chunks = chunk_counter
        if not is_last_chunk:
            while (total_chunks & 1) == 0:
                left = cv_stack.pop()
                pblk = struct.pack("<8I", *left) + struct.pack("<8I", *cv)
                cv = blake3_compress_words(key_words, pblk, 0, 64, KEYED_HASH | PARENT)
                total_chunks >>= 1
            cv_stack.append(cv)
        else:
            while len(cv_stack) > 1:
                left = cv_stack.pop()
                pblk = struct.pack("<8I", *left) + struct.pack("<8I", *cv)
                cv = blake3_compress_words(key_words, pblk, 0, 64, KEYED_HASH | PARENT)
            left = cv_stack.pop()
            pblk = struct.pack("<8I", *left) + struct.pack("<8I", *cv)
            out = blake3_compress_words(key_words, pblk, 0, 64, KEYED_HASH | PARENT | ROOT)
            return struct.pack("<8I", *out)
    raise AssertionError("unreachable")


# ---------------------------------------------------------------------------
# 2. Byte-aligned GL(2, F_2) unit-det 16-XOR bijection `Mix64*`
# ---------------------------------------------------------------------------

def _rotl128_bytes(lane: bytes, s: int) -> bytes:
    """Shift 16-byte LE lane left by `s` bytes (`8*s` bits): `out[j] = in[(j - s) % 16]`."""
    s %= 16
    if s == 0:
        return lane
    return lane[16 - s :] + lane[: 16 - s]


def _xor16(*lanes: bytes) -> bytes:
    out = bytearray(lanes[0])
    for ln in lanes[1:]:
        for i in range(16):
            out[i] ^= ln[i]
    return bytes(out)


def mix64_star(blk64: bytes) -> bytes:
    assert len(blk64) == 64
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
        _rotl128_bytes(a2, 4), _rotl128_bytes(a2, 12),
        _rotl128_bytes(a3, 1), _rotl128_bytes(a3, 5), _rotl128_bytes(a3, 10),
    )
    return a0 + a1 + a2 + a3


def mix64_star_inv(blk64: bytes) -> bytes:
    assert len(blk64) == 64
    a0, a1, a2, a3 = blk64[0:16], blk64[16:32], blk64[32:48], blk64[48:64]
    c0 = _xor16(
        a0,
        _rotl128_bytes(a2, 6), _rotl128_bytes(a2, 13), _rotl128_bytes(a2, 15),
        _rotl128_bytes(a3, 7), _rotl128_bytes(a3, 11), _rotl128_bytes(a3, 15),
    )
    c1 = _xor16(
        a1,
        _rotl128_bytes(a2, 4), _rotl128_bytes(a2, 12),
        _rotl128_bytes(a3, 1), _rotl128_bytes(a3, 5), _rotl128_bytes(a3, 10),
    )
    c2 = _xor16(a2, c0, _rotl128_bytes(c1, 4), _rotl128_bytes(c1, 1))
    c3 = _xor16(a3, _rotl128_bytes(c0, 8), c1)
    return c0 + c1 + c2 + c3


def thash_block_raw(key32: bytes, data: bytes, tweak: int, out_len: int) -> bytes:
    """Single-block keyed BLAKE3 XOF at byte offset `64 * tweak` (`tweak < 2^58`)."""
    assert len(key32) == 32 and len(data) <= 64 and 0 <= tweak < (1 << 58)
    assert out_len in (16, 32)
    key_words = struct.unpack("<8I", key32)
    blk = data + b"\x00" * (64 - len(data))
    out = blake3_compress_words(
        key_words, blk, tweak, len(data), KEYED_HASH | CHUNK_START | CHUNK_END | ROOT
    )
    return struct.pack("<8I", *out)[:out_len]


def thash_block(key32: bytes, data: bytes, tweak: int, out_len: int) -> bytes:
    """Zero-pad `data` (`<= 64 B`) to 64 B, apply `Mix64*`, and run single-block `thash_block_raw` (`block_len = 64`)."""
    assert len(data) <= 64
    blk64 = mix64_star(data + b"\x00" * (64 - len(data)))
    return thash_block_raw(key32, blk64, tweak, out_len)


# ---------------------------------------------------------------------------
# 3. Self-Describing 4 B `VK` Shape Header (a = 11 locked) & `[57:56]` Tweaks
# ---------------------------------------------------------------------------

FORS_K = 16
FORS_A = 11
FORS_LEAVES = 1 << FORS_A       # 2,048
FORS_Q_LEVELS = 4               # h = 1..4 (4-ary QuadFold: 2048 -> 512 -> 128 -> 32 -> 8)
FORS_B_LEVELS = 3               # h = 5..7 (binary Merkle: 8 -> 4 -> 2 -> 1)
FORS_TREE_BYTES = 256           # 16 B secret + 4*48 B + 3*16 B = 256 B exact
FORS_TOTAL_BYTES = 4096         # 16 * 256 B = 4 KiB exact


@dataclass(frozen=True)
class VKShape:
    heights: Tuple[int, ...]  # 1..4 layers (a = 11 locked)

    @property
    def d(self) -> int:
        return len(self.heights)

    @property
    def H(self) -> int:
        return sum(self.heights)

    @property
    def a(self) -> int:
        return FORS_A

    @property
    def k(self) -> int:
        return FORS_K

    @property
    def n(self) -> int:
        return 16

    @property
    def L(self) -> int:
        return 64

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
        val = (
            (self.d - 1)
            | (hs[0] << 2)
            | (hs[1] << 8)
            | (hs[2] << 14)
            | (hs[3] << 20)
        )
        assert val < (1 << 26)
        return val

    def pack_bytes(self) -> bytes:
        return struct.pack("<I", self.pack_u32())

    @classmethod
    def unpack_bytes(cls, b4: bytes) -> "VKShape":
        if len(b4) != 4:
            raise ValueError("shape4 must be 4 bytes")
        v = struct.unpack("<I", b4)[0]
        if v >> 26 != 0:
            raise ValueError("reserved upper shape bits [31:26] nonzero")
        d = (v & 0x3) + 1
        hs = [(v >> (2 + 6 * i)) & 0x3F for i in range(4)]
        for i in range(d, 4):
            if hs[i] != 0:
                raise ValueError("unused layer height nonzero")
        shape = cls(tuple(hs[:d]))
        shape.validate()
        return shape

    def sig_bytes(self) -> int:
        self.validate()
        return 32 + FORS_TOTAL_BYTES + self.n * (self.d * self.L + self.H)


def t_wots_chain(l: int, pos: int, c: int, step: int) -> int:
    return (1 << 54) | (0 << 51) | (l << 49) | (pos << 9) | (c << 2) | step


def t_wots_prf(l: int, pos: int, grp: int) -> int:
    return (1 << 54) | (1 << 51) | (l << 49) | (pos << 7) | grp


def t_wots_fold(l: int, pos: int, st: int) -> int:
    return (1 << 54) | (2 << 51) | (l << 49) | (pos << 6) | st


def t_fors_fold(J: int, st: int) -> int:
    return (1 << 54) | (3 << 51) | (J << 4) | st


def t_ht_node(l: int, tree: int, h_layer: int, h: int, u: int) -> int:
    heap_slot = (1 << (h_layer - h)) | u
    pos_heap = (tree << h_layer) | heap_slot
    return (1 << 54) | (4 << 51) | (l << 40) | pos_heap


def t_kdf(dom: int, tag: int = 0) -> int:
    assert 0 <= dom < 16 and 0 <= tag < (1 << 47)
    return (1 << 54) | (5 << 51) | (dom << 47) | tag


def t_fors_prf(J: int, i: int, pair: int) -> int:
    assert 0 <= J < (1 << 40) and 0 <= i < 16 and 0 <= pair < 1024
    return (1 << 56) | (J << 15) | (i << 11) | pair


def t_fors_leaf(J: int, i: int, idx: int) -> int:
    assert 0 <= J < (1 << 40) and 0 <= i < 16 and 0 <= idx < 2048
    return (2 << 56) | (J << 15) | (i << 11) | idx


def t_fors_node(J: int, i: int, h: int, u: int) -> int:
    assert 0 <= J < (1 << 40) and 0 <= i < 16 and 1 <= h <= 7 and 0 <= u < 512
    return (3 << 56) | (J << 16) | (i << 12) | (h << 9) | u


# ---------------------------------------------------------------------------
# 4. Table-free WOTS-MT (w=5, L=64, (23, 14, 12, 9, 6), S=89) & QuadFold
# ---------------------------------------------------------------------------

def _comb(x: int, m: int) -> int:
    if m > x:
        return 0
    mp = min(m, x - m)
    res = 1
    for i in range(1, mp + 1):
        res = (res * (x - mp + i)) // i
    return res


def _unrank_comb(n: int, k: int, r: int) -> List[int]:
    top = n - 1
    out = [0] * k
    for j in range(k - 1, -1, -1):
        m = j + 1
        x = top
        c = _comb(x, m)
        while c > r:
            c = (c * (x - m)) // x
            x -= 1
        out[j] = x
        r -= c
        top = x - 1
    return out


def wots_mt_unrank(d16: bytes) -> List[int]:
    assert len(d16) == 16
    lo, hi = struct.unpack("<2Q", d16)
    r0 = lo & ((1 << 57) - 1)
    r1 = ((lo >> 57) | (hi << 7)) & ((1 << 35) - 1)
    r2 = (hi >> 28) & ((1 << 24) - 1)
    r3 = (hi >> 52) & ((1 << 12) - 1)
    avail = list(range(64))
    v = [4] * 64
    for b, (k, r) in enumerate(((23, r0), (14, r1), (12, r2), (9, r3))):
        picks = _unrank_comb(len(avail), k, r)
        pick_set = set(picks)
        for p in picks:
            v[avail[p]] = b
        avail = [avail[i] for i in range(len(avail)) if i not in pick_set]
    assert len(avail) == 6 and sum(v) == 89
    return v


def quad_fold16(P: bytes, roots: Sequence[bytes], J: int) -> bytes:
    assert len(roots) == 16
    a = [
        thash_block(P, b"".join(roots[4 * q : 4 * q + 4]), t_fors_fold(J, q), 16)
        for q in range(4)
    ]
    return thash_block(P, b"".join(a), t_fors_fold(J, 4), 16)


def quad_fold64(P: bytes, ys: Sequence[bytes], l: int, pos: int) -> bytes:
    assert len(ys) == 64
    b = [
        thash_block(P, b"".join(ys[4 * q : 4 * q + 4]), t_wots_fold(l, pos, q), 16)
        for q in range(16)
    ]
    e = [
        thash_block(P, b"".join(b[4 * q : 4 * q + 4]), t_wots_fold(l, pos, 16 + q), 16)
        for q in range(4)
    ]
    return thash_block(P, b"".join(e), t_wots_fold(l, pos, 20), 16)


def _wots_starts(sk_seed: bytes, l: int, pos: int) -> List[bytes]:
    starts: List[bytes] = []
    for pair in range(32):
        q = thash_block_raw(sk_seed, b"", t_wots_prf(l, pos, pair), 32)
        starts.append(q[0:16])
        starts.append(q[16:32])
    return starts


def wots_pk(sk_seed: bytes, P: bytes, l: int, pos: int) -> bytes:
    starts = _wots_starts(sk_seed, l, pos)
    ys = []
    for c, x in enumerate(starts):
        for step in range(4):
            x = thash_block(P, x, t_wots_chain(l, pos, c, step), 16)
        ys.append(x)
    return quad_fold64(P, ys, l, pos)


def wots_sign_capture(
    sk_seed: bytes, P: bytes, d16: bytes, l: int, pos: int
) -> Tuple[bytes, bytes]:
    v = wots_mt_unrank(d16)
    starts = _wots_starts(sk_seed, l, pos)
    sig_parts: List[bytes] = []
    ys: List[bytes] = []
    for c, x in enumerate(starts):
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
    return quad_fold64(P, ys, l, pos), b"".join(sig_parts)


def wots_verify_pk(P: bytes, d16: bytes, sig1024: bytes, l: int, pos: int) -> bytes:
    assert len(sig1024) == 1024
    v = wots_mt_unrank(d16)
    ys: List[bytes] = []
    for c in range(64):
        x = sig1024[16 * c : 16 * (c + 1)]
        for step in range(4 - v[c], 4):
            x = thash_block(P, x, t_wots_chain(l, pos, c, step), 16)
        ys.append(x)
    return quad_fold64(P, ys, l, pos)


# ---------------------------------------------------------------------------
# 5. Context framing, 3-call HedgedPRF (HPRF) + Mix64*, AuditKey (AK), & H_msg
# ---------------------------------------------------------------------------

def ctx_frame(ctx: bytes, msg: bytes) -> bytes:
    if len(ctx) > 255:
        raise ValueError("ctx length must be <= 255")
    return bytes([0x00, len(ctx)]) + ctx + msg


def derive_shape_keys(master_seed32: bytes, shape: VKShape) -> Tuple[bytes, bytes, bytes]:
    """Derive shape-bound `(P, sk_tree, sk_prf)` from 32 B `master_seed` via `0xE:4`, `0xE:1`, `0xE:0`.
    Guarantees distinct public seed `P`, tree seed `sk_tree`, and salt key `sk_prf` per `shape4`."""
    assert len(master_seed32) == 32
    s4 = shape.pack_bytes()
    P = thash_block(master_seed32, s4, t_kdf(0xE, 4), 32)
    sk_tree = thash_block(master_seed32, P + s4, t_kdf(0xE, 1), 32)
    sk_prf = thash_block(master_seed32, P + s4, t_kdf(0xE, 0), 32)
    return P, sk_tree, sk_prf


def derive_audit_key(sk_prf: bytes) -> bytes:
    """Annex C optional read-only viewing key `AuditKey` (`AK`, `0xE:2`, `block_len=64`)."""
    return thash_block(sk_prf, b"", t_kdf(0xE, 2), 32)


def ak_mask8(ak: bytes, nonce20: bytes) -> bytes:
    assert len(ak) == 32 and len(nonce20) == 20
    return thash_block(ak, nonce20, t_kdf(0xE, 3), 32)[:8]


def pack_audit_meta(device_id: int, count: int) -> bytes:
    if not (1 <= device_id < (1 << 24)):
        raise ValueError("audited device_id must be in [1, 2^24 - 1]")
    if not (0 <= count < (1 << 40) - 1):
        raise ValueError("audited count exhausted or out of range (must be < 2^40 - 1)")
    return struct.pack("<Q", (device_id << 40) | count)


def unpack_audit_meta(meta8: bytes) -> Tuple[int, int]:
    v = struct.unpack("<Q", meta8)[0]
    return (v >> 40) & 0xFFFFFF, v & ((1 << 40) - 1)


def audit_decrypt_r(ak: bytes, r32: bytes) -> Tuple[int, int]:
    assert len(r32) == 32
    nonce20 = r32[0:20]
    enc_meta = r32[20:28]
    mask = ak_mask8(ak, nonce20)
    pt = bytes(a ^ b for a, b in zip(enc_meta, mask))
    return unpack_audit_meta(pt)


def classify_audit(
    prev: Optional[Tuple[int, int]], cur_dev: int, cur_cnt: int
) -> str:
    """Ordered Annex C auditor classification relative to optional prior `(prev_dev, prev_cnt)`."""
    if cur_dev == 0:
        return "noAudit"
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


def hedged_prf(sk_prf: bytes, opt_rand32: bytes, payload: bytes) -> bytes:
    """3-call rekeyed, bracketed `HedgedPRF` (`HPRF`): `0x3` IN -> `keyed_hash` -> `0x2` OUT."""
    assert len(sk_prf) == 32 and len(opt_rand32) == 32
    k_in = thash_block(sk_prf, opt_rand32, t_kdf(0x3, 0), 32)
    d_salt = keyed_hash(k_in, payload)
    return thash_block(sk_prf, d_salt + opt_rand32, t_kdf(0x2, 0), 32)


def h_msg_prepare(
    P: bytes, root16: bytes, shape: VKShape, r_msg28: bytes, ctx: bytes, msg: bytes
) -> bytes:
    """Steps 1 & 2 of `H_msg`: `K_msg` (`0xC`) -> `D = keyed_hash(K_msg, ctxFrame(ctx, M))`."""
    assert len(P) == 32 and len(root16) == 16 and len(r_msg28) == 28
    k_msg = thash_block(P, r_msg28 + shape.pack_bytes() + root16, t_kdf(0xC, 0), 32)
    return keyed_hash(k_msg, ctx_frame(ctx, msg))


def h_msg_finalize(P: bytes, d32: bytes, r32: bytes) -> bytes:
    """Step 3 of `H_msg`: single-call `X = thash_block(P, Mix64*(D || R), 0x1)`."""
    assert len(P) == 32 and len(d32) == 32 and len(r32) == 32
    return thash_block(P, d32 + r32, t_kdf(0x1, 0), 32)


def parse_digest(shape: VKShape, x32: bytes) -> Tuple[List[int], int]:
    nx = int.from_bytes(x32, "little")
    fidx = [(nx >> (11 * i)) & 0x7FF for i in range(FORS_K)]
    J = (nx >> 176) & ((1 << shape.H) - 1)
    return fidx, J


# ---------------------------------------------------------------------------
# 6. 4q+3b FORS (a=11), General d-Layer Hypertree, SubtreeCache + SlotFilter
# ---------------------------------------------------------------------------

def _build_merkle(
    leaves: List[bytes], node_fn
) -> List[List[bytes]]:
    levels = [leaves]
    h = 0
    while len(levels[-1]) > 1:
        cur = levels[-1]
        h += 1
        nxt = [node_fn(h, u, cur[2 * u], cur[2 * u + 1]) for u in range(len(cur) // 2)]
        levels.append(nxt)
    return levels


def _auth_path(levels: List[List[bytes]], idx: int) -> bytes:
    out = []
    cur = idx
    for h in range(len(levels) - 1):
        out.append(levels[h][cur ^ 1])
        cur >>= 1
    return b"".join(out)


def _fors_sign_tree(
    sk_seed: bytes, P: bytes, J: int, i: int, target: int
) -> Tuple[bytes, bytes]:
    """4q+3b FORS tree (`a=11`, 2,048 leaves):
    h=1..4: 4-ary QuadFold (2048 -> 512 -> 128 -> 32 -> 8), 3 siblings/level in ascending child order.
    h=5..7: binary Merkle  (8 -> 4 -> 2 -> 1), 1 sibling/level.
    Total wire record = 16 B secret + 4*48 B + 3*16 B = 256 B exact."""
    secrets: List[bytes] = []
    for pair in range(FORS_LEAVES // 2):
        q = thash_block_raw(sk_seed, b"", t_fors_prf(J, i, pair), 32)
        secrets.append(q[0:16])
        secrets.append(q[16:32])
    leaves = [
        thash_block(P, secrets[g], t_fors_leaf(J, i, g), 16)
        for g in range(FORS_LEAVES)
    ]
    levels: List[List[bytes]] = [leaves]
    for h in range(1, FORS_Q_LEVELS + 1):
        prev = levels[-1]
        nxt = [
            thash_block(
                P,
                prev[4 * u] + prev[4 * u + 1] + prev[4 * u + 2] + prev[4 * u + 3],
                t_fors_node(J, i, h, u),
                16,
            )
            for u in range(len(prev) // 4)
        ]
        levels.append(nxt)
    for h in range(FORS_Q_LEVELS + 1, FORS_Q_LEVELS + FORS_B_LEVELS + 1):
        prev = levels[-1]
        nxt = [
            thash_block(P, prev[2 * u] + prev[2 * u + 1], t_fors_node(J, i, h, u), 16)
            for u in range(len(prev) // 2)
        ]
        levels.append(nxt)
    assert len(levels[-1]) == 1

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
    for h in range(FORS_Q_LEVELS + 1, FORS_Q_LEVELS + FORS_B_LEVELS + 1):
        prev = levels[h - 1]
        rec.append(prev[cur ^ 1])
        cur >>= 1
    wire = b"".join(rec)
    assert len(wire) == FORS_TREE_BYTES
    return levels[-1][0], wire


@dataclass
class SubtreeCache:
    """Volatile-RAM Merkle cache for top layer (and optional active epoch subtree on layer 0)."""
    top_levels: List[List[bytes]]
    active_epoch: Optional[int] = None
    epoch_levels: Optional[List[List[bytes]]] = None


class SlotFilter:
    """Volatile-RAM best-effort used-slot deduplication bitmap for `Epoch-Pinned` signing."""
    def __init__(self, n_slots: int) -> None:
        self.bits = bytearray((n_slots + 7) // 8)

    def is_used(self, slot: int) -> bool:
        return bool((self.bits[slot >> 3] >> (slot & 7)) & 1)

    def mark_used(self, slot: int) -> None:
        self.bits[slot >> 3] |= 1 << (slot & 7)


def keygen(master_seed32: bytes, shape: VKShape) -> Tuple[bytes, SubtreeCache]:
    assert len(master_seed32) == 32
    shape.validate()
    P, sk_tree, _ = derive_shape_keys(master_seed32, shape)
    top_l = shape.d - 1
    h_top = shape.heights[top_l]
    leaves = [wots_pk(sk_tree, P, top_l, leaf) for leaf in range(1 << h_top)]
    levels = _build_merkle(
        leaves, lambda h, u, l, r: thash_block(P, l + r, t_ht_node(top_l, 0, h_top, h, u), 16)
    )
    vk = P + levels[-1][0] + shape.pack_bytes()
    return vk, SubtreeCache(top_levels=levels)


def sign(
    master_seed32: bytes,
    vk: bytes,
    opt_rand32: bytes,
    ctx: bytes,
    msg: bytes,
    cache: Optional[SubtreeCache] = None,
    slot_filter: Optional[SlotFilter] = None,
    device_id: int = 0,
    count: int = 0,
    max_tries: int = 1 << 20,
) -> Tuple[bytes, int]:
    """Deterministic `Sign_internal` returning `(sig_bytes, grind_ctr)`.
    - Default Core (`device_id=0`, no `active_epoch`): ZERO `AuditKey` calls (`0xE:2`/`0xE:3` skipped!),
      `R = out32` verbatim (`r0 = u32le(out32[28:32))`, `ctr = 0`).
    - Annex B (`Epoch-Pinned`): grinds `R[28:32) = u32le(r0 ^ ctr)` up to `max_tries`.
    - Annex C (`AuditKey`, `device_id != 0`): replaces `R[20:28)` with `meta8 ^ ak_mask8(AK, out32[0:20))`."""
    assert len(master_seed32) == 32 and len(opt_rand32) == 32 and len(vk) == 52
    shape = VKShape.unpack_bytes(vk[48:52])
    P, sk_tree, sk_prf = derive_shape_keys(master_seed32, shape)
    assert vk[:32] == P
    root16 = vk[32:48]

    if device_id != 0:
        meta8 = pack_audit_meta(device_id, count)
    else:
        meta8 = b"\x00" * 8
    out32 = hedged_prf(sk_prf, opt_rand32, meta8 + ctx_frame(ctx, msg))
    r0 = struct.unpack("<I", out32[28:32])[0]
    if device_id != 0:
        ak = derive_audit_key(sk_prf)
        mask = ak_mask8(ak, out32[0:20])
        enc_meta = bytes(a ^ b for a, b in zip(meta8, mask))
        r_msg28 = out32[0:20] + enc_meta
    else:
        r_msg28 = out32[0:28]

    d32 = h_msg_prepare(P, root16, shape, r_msg28, ctx, msg)

    # R_slot grinding (1 compression per try; Core default stops immediately at ctr = 0!)
    ctr = 0
    while True:
        r_slot = struct.pack("<I", r0 ^ ctr)
        r32 = r_msg28 + r_slot
        x32 = h_msg_finalize(P, d32, r32)
        fidx, J = parse_digest(shape, x32)
        if cache is not None and cache.active_epoch is not None and shape.d == 2:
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
    cur = quad_fold16(P, fors_roots, J)

    rem = J
    for l in range(shape.d):
        hl = shape.heights[l]
        leaf = rem & ((1 << hl) - 1)
        tree = rem >> hl
        pos = (tree << hl) | leaf
        if l == shape.d - 1 and cache is not None and cache.top_levels is not None:
            wpk, wsig = wots_sign_capture(sk_tree, P, cur, l, pos)
            assert wpk == cache.top_levels[0][leaf]
            auth = _auth_path(cache.top_levels, leaf)
            sig_parts.append(wsig + auth)
            cur = cache.top_levels[-1][0]
        elif l == 0 and shape.d == 2 and cache is not None and cache.active_epoch == tree and cache.epoch_levels is not None:
            wpk, wsig = wots_sign_capture(sk_tree, P, cur, l, pos)
            assert wpk == cache.epoch_levels[0][leaf]
            auth = _auth_path(cache.epoch_levels, leaf)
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
            levels = _build_merkle(
                leaves, lambda h, u, a, b, _l=l, _t=tree, _hl=hl: thash_block(P, a + b, t_ht_node(_l, _t, _hl, h, u), 16)
            )
            sig_parts.append(wsig + _auth_path(levels, leaf))
            cur = levels[-1][0]
        rem = tree

    assert cur == root16
    sig = b"".join(sig_parts)
    assert len(sig) == shape.sig_bytes()
    return sig, ctr


def verify(vk: bytes, ctx: bytes, msg: bytes, sig: bytes) -> bool:
    if len(vk) != 52 or len(ctx) > 255:
        return False
    P, root16 = vk[:32], vk[32:48]
    try:
        shape = VKShape.unpack_bytes(vk[48:52])
    except ValueError:
        return False
    if len(sig) != shape.sig_bytes():
        return False

    r32 = sig[0:32]
    d32 = h_msg_prepare(P, root16, shape, r32[:28], ctx, msg)
    x32 = h_msg_finalize(P, d32, r32)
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
            s0 = sig[off : off + 16]
            s1 = sig[off + 16 : off + 32]
            s2 = sig[off + 32 : off + 48]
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
        for h in range(FORS_Q_LEVELS + 1, FORS_Q_LEVELS + FORS_B_LEVELS + 1):
            sib = sig[off : off + 16]
            off += 16
            blk = (sib + y) if (idx & 1) else (y + sib)
            idx >>= 1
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
            blk = (sib + y) if (idx & 1) else (y + sib)
            idx >>= 1
            y = thash_block(P, blk, t_ht_node(l, tree, hl, h, idx), 16)
        cur = y
        rem = tree

    assert off == len(sig)
    return cur == root16
