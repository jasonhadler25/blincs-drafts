use vstd::prelude::*;
use crate::spec::*;

verus! {

#[inline(always)]
pub fn rotr16(x: u32) -> (r: u32)
    ensures r == spec_rotr16(x)
{
    (x >> 16) | (x << 16)
}

#[inline(always)]
pub fn rotr12(x: u32) -> (r: u32)
    ensures r == spec_rotr12(x)
{
    (x >> 12) | (x << 20)
}

#[inline(always)]
pub fn rotr8(x: u32) -> (r: u32)
    ensures r == spec_rotr8(x)
{
    (x >> 8) | (x << 24)
}

#[inline(always)]
pub fn rotr7(x: u32) -> (r: u32)
    ensures r == spec_rotr7(x)
{
    (x >> 7) | (x << 25)
}

#[inline(always)]
pub fn wadd(a: u32, b: u32) -> (r: u32)
    ensures r == spec_wadd(a, b)
{
    a.wrapping_add(b)
}

#[inline(always)]
pub fn load_u32_le_bytes(b0: u8, b1: u8, b2: u8, b3: u8) -> (r: u32)
    ensures r == spec_u32_le(b0, b1, b2, b3)
{
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

#[inline(always)]
pub fn load_u32_le(slice: &[u8], off: usize) -> (r: u32)
    requires off + 4 <= slice.len()
    ensures r == spec_u32_le(slice[off as int], slice[off + 1], slice[off + 2], slice[off + 3])
{
    load_u32_le_bytes(slice[off], slice[off + 1], slice[off + 2], slice[off + 3])
}

#[inline(always)]
pub fn load_block_full(block: &[u8], off: usize) -> (m: [u32; 16])
    requires off + 64 <= block.len()
    ensures m@ == spec_words16_from_bytes(block@.subrange(off as int, (off + 64) as int))
{
    let m: [u32; 16] = [
        load_u32_le(block, off),
        load_u32_le(block, off + 4),
        load_u32_le(block, off + 8),
        load_u32_le(block, off + 12),
        load_u32_le(block, off + 16),
        load_u32_le(block, off + 20),
        load_u32_le(block, off + 24),
        load_u32_le(block, off + 28),
        load_u32_le(block, off + 32),
        load_u32_le(block, off + 36),
        load_u32_le(block, off + 40),
        load_u32_le(block, off + 44),
        load_u32_le(block, off + 48),
        load_u32_le(block, off + 52),
        load_u32_le(block, off + 56),
        load_u32_le(block, off + 60),
    ];
    proof {
        let sub = block@.subrange(off as int, (off + 64) as int);
        assert forall |i: int| 0 <= i < 16 implies m@[i] == spec_words16_from_bytes(sub)[i] by {
            assert(sub[4 * i] == block@[off as int + 4 * i]);
            assert(sub[4 * i + 1] == block@[off as int + 4 * i + 1]);
            assert(sub[4 * i + 2] == block@[off as int + 4 * i + 2]);
            assert(sub[4 * i + 3] == block@[off as int + 4 * i + 3]);
        }
        assert(m@ =~= spec_words16_from_bytes(sub));
    }
    m
}

pub fn load_block_partial(block: &[u8]) -> (m: [u32; 16])
    requires block.len() <= 64
    ensures m@ == spec_words16_from_bytes(block@)
{
    let mut buf = [0u8; 64];
    let n = block.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= 64,
            block.len() == n,
            forall |j: int| 0 <= j < i ==> buf@[j] == block@[j],
            forall |j: int| i <= j < 64 ==> buf@[j] == 0u8,
        decreases n - i
    {
        buf[i] = block[i];
        i += 1;
    }
    let m = load_block_full(&buf, 0);
    proof {
        let sub = buf@.subrange(0, 64);
        assert forall |k: int| 0 <= k < 64 implies sub[k] == spec_byte_at_zero_pad(block@, k) by {
            if k < n as int {
                assert(buf@[k] == block@[k]);
            } else {
                assert(buf@[k] == 0u8);
            }
        }
        assert forall |w: int| 0 <= w < 16 implies m@[w] == spec_words16_from_bytes(block@)[w] by {
            assert(sub[4 * w] == spec_byte_at_zero_pad(block@, 4 * w));
            assert(sub[4 * w + 1] == spec_byte_at_zero_pad(block@, 4 * w + 1));
            assert(sub[4 * w + 2] == spec_byte_at_zero_pad(block@, 4 * w + 2));
            assert(sub[4 * w + 3] == spec_byte_at_zero_pad(block@, 4 * w + 3));
        }
        assert(m@ =~= spec_words16_from_bytes(block@));
    }
    m
}

pub fn load_key(key: &[u8; 32]) -> (w: [u32; 8])
    ensures w@ == spec_words8_from_key(key@)
{
    let w: [u32; 8] = [
        load_u32_le(key, 0),
        load_u32_le(key, 4),
        load_u32_le(key, 8),
        load_u32_le(key, 12),
        load_u32_le(key, 16),
        load_u32_le(key, 20),
        load_u32_le(key, 24),
        load_u32_le(key, 28),
    ];
    proof {
        assert(w@ =~= spec_words8_from_key(key@));
    }
    w
}

proof fn lemma_shr0_u32(w: u32)
    ensures (w >> 0u32) == w
{
    assert((w >> 0u32) == w) by (bit_vector);
}

#[inline(always)]
pub fn store_u32_le_bytes(w: u32) -> (b: [u8; 4])
    ensures
        b[0] == ((w >> 0u32) & 0xffu32) as u8,
        b[1] == ((w >> 8u32) & 0xffu32) as u8,
        b[2] == ((w >> 16u32) & 0xffu32) as u8,
        b[3] == ((w >> 24u32) & 0xffu32) as u8,
{
    proof { lemma_shr0_u32(w); }
    #[verifier::truncate]
    let b0 = (w & 0xff) as u8;
    #[verifier::truncate]
    let b1 = ((w >> 8) & 0xff) as u8;
    #[verifier::truncate]
    let b2 = ((w >> 16) & 0xff) as u8;
    #[verifier::truncate]
    let b3 = ((w >> 24) & 0xff) as u8;
    [b0, b1, b2, b3]
}

pub fn words8_to_bytes(w: &[u32; 8]) -> (out: [u8; 32])
    ensures out@ == spec_bytes_from_words(w@)
{
    let mut out = [0u8; 32];
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            forall |k: int| 0 <= k < (i * 4) as int ==>
                out@[k] == (#[verifier::truncate] (((w@[k / 4] >> (((k % 4) * 8) as u32)) & 0xffu32) as u8)),
        decreases 8 - i
    {
        let b = store_u32_le_bytes(w[i]);
        let off = i * 4;
        out[off] = b[0];
        out[off + 1] = b[1];
        out[off + 2] = b[2];
        out[off + 3] = b[3];
        proof {
            assert forall |k: int| off as int <= k < (off + 4) as int implies
                out@[k] == (#[verifier::truncate] (((w@[k / 4] >> (((k % 4) * 8) as u32)) & 0xffu32) as u8))
            by {
                if k == off as int {
                    assert(k / 4 == i as int && ((k % 4) * 8) as u32 == 0u32);
                    assert(out@[k] == b[0]);
                } else if k == off as int + 1 {
                    assert(k / 4 == i as int && ((k % 4) * 8) as u32 == 8u32);
                    assert(out@[k] == b[1]);
                } else if k == off as int + 2 {
                    assert(k / 4 == i as int && ((k % 4) * 8) as u32 == 16u32);
                    assert(out@[k] == b[2]);
                } else {
                    assert(k / 4 == i as int && ((k % 4) * 8) as u32 == 24u32);
                    assert(out@[k] == b[3]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(out@ =~= spec_bytes_from_words(w@));
    }
    out
}

pub fn words16_to_bytes(w: &[u32; 16]) -> (out: [u8; 64])
    ensures out@ == spec_bytes_from_words(w@)
{
    let mut out = [0u8; 64];
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            forall |k: int| 0 <= k < (i * 4) as int ==>
                out@[k] == (#[verifier::truncate] (((w@[k / 4] >> (((k % 4) * 8) as u32)) & 0xffu32) as u8)),
        decreases 16 - i
    {
        let b = store_u32_le_bytes(w[i]);
        let off = i * 4;
        out[off] = b[0];
        out[off + 1] = b[1];
        out[off + 2] = b[2];
        out[off + 3] = b[3];
        proof {
            assert forall |k: int| off as int <= k < (off + 4) as int implies
                out@[k] == (#[verifier::truncate] (((w@[k / 4] >> (((k % 4) * 8) as u32)) & 0xffu32) as u8))
            by {
                if k == off as int {
                    assert(k / 4 == i as int && ((k % 4) * 8) as u32 == 0u32);
                    assert(out@[k] == b[0]);
                } else if k == off as int + 1 {
                    assert(k / 4 == i as int && ((k % 4) * 8) as u32 == 8u32);
                    assert(out@[k] == b[1]);
                } else if k == off as int + 2 {
                    assert(k / 4 == i as int && ((k % 4) * 8) as u32 == 16u32);
                    assert(out@[k] == b[2]);
                } else {
                    assert(k / 4 == i as int && ((k % 4) * 8) as u32 == 24u32);
                    assert(out@[k] == b[3]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(out@ =~= spec_bytes_from_words(w@));
    }
    out
}

// ─────────────────────────────────────────────────────────────────────────────
// Scalar BLAKE3 compression
// ─────────────────────────────────────────────────────────────────────────────

#[inline(always)]
fn g_scalar(a: u32, b: u32, c: u32, d: u32, mx: u32, my: u32) -> (res: (u32, u32, u32, u32))
    ensures res == spec_g_tuple(a, b, c, d, mx, my)
{
    let a = wadd(wadd(a, b), mx);
    let d = rotr16(d ^ a);
    let c = wadd(c, d);
    let b = rotr12(b ^ c);
    let a = wadd(wadd(a, b), my);
    let d = rotr8(d ^ a);
    let c = wadd(c, d);
    let b = rotr7(b ^ c);
    proof { reveal(spec_g_tuple); }
    (a, b, c, d)
}

#[inline(always)]
fn round_scalar(s: [u32; 16], m: [u32; 16]) -> (out: [u32; 16])
    ensures out@ == spec_round(s@, m@)
{
    let (s0, s4, s8, s12)  = g_scalar(s[0], s[4], s[8],  s[12], m[0],  m[1]);
    let (s1, s5, s9, s13)  = g_scalar(s[1], s[5], s[9],  s[13], m[2],  m[3]);
    let (s2, s6, s10, s14) = g_scalar(s[2], s[6], s[10], s[14], m[4],  m[5]);
    let (s3, s7, s11, s15) = g_scalar(s[3], s[7], s[11], s[15], m[6],  m[7]);

    let (s0, s5, s10, s15) = g_scalar(s0, s5, s10, s15, m[8],  m[9]);
    let (s1, s6, s11, s12) = g_scalar(s1, s6, s11, s12, m[10], m[11]);
    let (s2, s7, s8, s13)  = g_scalar(s2, s7, s8,  s13, m[12], m[13]);
    let (s3, s4, s9, s14)  = g_scalar(s3, s4, s9,  s14, m[14], m[15]);

    let out = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15];
    proof {
        reveal(spec_round);
        assert(out@ =~= spec_round(s@, m@));
    }
    out
}

#[inline(always)]
fn permute_scalar(m: [u32; 16]) -> (out: [u32; 16])
    ensures out@ == spec_permute(m@)
{
    let out = [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
        m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8],
    ];
    proof {
        reveal(spec_permute);
        assert(out@ =~= spec_permute(m@));
    }
    out
}

pub fn compress_scalar(
    cv: &[u32; 8],
    m: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> (out: [u32; 16])
    ensures out@ == spec_compress(cv@, m@, counter, block_len, flags)
{
    let s0 = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV0, IV1, IV2, IV3,
        counter as u32, (counter >> 32) as u32, block_len, flags,
    ];
    let m0 = *m;
    let s1 = round_scalar(s0, m0); let m1 = permute_scalar(m0);
    let s2 = round_scalar(s1, m1); let m2 = permute_scalar(m1);
    let s3 = round_scalar(s2, m2); let m3 = permute_scalar(m2);
    let s4 = round_scalar(s3, m3); let m4 = permute_scalar(m3);
    let s5 = round_scalar(s4, m4); let m5 = permute_scalar(m4);
    let s6 = round_scalar(s5, m5); let m6 = permute_scalar(m5);
    let s7 = round_scalar(s6, m6);
    let out = [
        s7[0] ^ s7[8],  s7[1] ^ s7[9],  s7[2] ^ s7[10], s7[3] ^ s7[11],
        s7[4] ^ s7[12], s7[5] ^ s7[13], s7[6] ^ s7[14], s7[7] ^ s7[15],
        s7[8] ^ cv[0],  s7[9] ^ cv[1],  s7[10] ^ cv[2], s7[11] ^ cv[3],
        s7[12] ^ cv[4], s7[13] ^ cv[5], s7[14] ^ cv[6], s7[15] ^ cv[7],
    ];
    proof {
        reveal(spec_compress);
        assert(out@ =~= spec_compress(cv@, m@, counter, block_len, flags));
    }
    out
}

pub fn compress8_scalar(
    cv: &[u32; 8],
    m: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> (out: [u32; 8])
    ensures out@ == spec_compress8(cv@, m@, counter, block_len, flags)
{
    let full = compress_scalar(cv, m, counter, block_len, flags);
    let out = [full[0], full[1], full[2], full[3], full[4], full[5], full[6], full[7]];
    proof {
        reveal(spec_compress8);
        assert(out@ =~= spec_compress8(cv@, m@, counter, block_len, flags));
    }
    out
}

} // verus!
