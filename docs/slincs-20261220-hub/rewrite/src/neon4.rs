use core::arch::aarch64::*;
use vstd::prelude::*;
use crate::spec::*;
use crate::kernels::rotr16;

verus! {

// ─────────────────────────────────────────────────────────────────────────────
// Thin single-instruction AArch64 NEON boundary (trusted hardware primitives).
// Everything above these primitives — transpose, G, round, permute, 7-round
// compression, 4-chunk & 8-chunk batching, and full Merkle tree hashing — is
// 100% proved in Verus against `spec::*`.
// ─────────────────────────────────────────────────────────────────────────────

#[verifier::external_body]
#[verifier::external_type_specification]
pub struct ExUint32x4(uint32x4_t);

#[derive(Clone, Copy)]
pub struct U32x4(pub uint32x4_t);

impl U32x4 {
    pub uninterp spec fn view(&self) -> Seq<u32>;
}

pub open spec fn n4_seq16(x: [U32x4; 16], l: int) -> Seq<u32> {
    Seq::new(16, |i: int| x[i]@[l])
}

pub open spec fn n4_seq8(x: [U32x4; 8], l: int) -> Seq<u32> {
    Seq::new(8, |i: int| x[i]@[l])
}

#[verifier::external_body]
#[inline(always)]
pub fn vdup4(x: u32) -> (r: U32x4)
    ensures
        r@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> r@[l] == x,
{
    unsafe { U32x4(vdupq_n_u32(x)) }
}

#[verifier::external_body]
#[inline(always)]
pub fn vload_slice4(data: &[u8], off: usize) -> (r: U32x4)
    requires off + 16 <= data.len()
    ensures
        r@.len() == 4,
        r@[0] == spec_u32_le(data@[off as int], data@[(off + 1) as int], data@[(off + 2) as int], data@[(off + 3) as int]),
        r@[1] == spec_u32_le(data@[(off + 4) as int], data@[(off + 5) as int], data@[(off + 6) as int], data@[(off + 7) as int]),
        r@[2] == spec_u32_le(data@[(off + 8) as int], data@[(off + 9) as int], data@[(off + 10) as int], data@[(off + 11) as int]),
        r@[3] == spec_u32_le(data@[(off + 12) as int], data@[(off + 13) as int], data@[(off + 14) as int], data@[(off + 15) as int]),
{
    unsafe {
        let p = data.as_ptr().add(off);
        U32x4(vreinterpretq_u32_u8(vld1q_u8(p)))
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn vstore_words4(v: U32x4) -> (out: [u32; 4])
    requires v@.len() == 4
    ensures out@ == v@
{
    let mut out = [0u32; 4];
    unsafe {
        vst1q_u32(out.as_mut_ptr(), v.0);
    }
    out
}

#[verifier::external_body]
#[inline(always)]
pub fn vadd4(a: U32x4, b: U32x4) -> (r: U32x4)
    requires a@.len() == 4, b@.len() == 4
    ensures
        r@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> r@[l] == spec_wadd(a@[l], b@[l]),
{
    unsafe { U32x4(vaddq_u32(a.0, b.0)) }
}

#[verifier::external_body]
#[inline(always)]
pub fn vxor4(a: U32x4, b: U32x4) -> (r: U32x4)
    requires a@.len() == 4, b@.len() == 4
    ensures
        r@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> r@[l] == (a@[l] ^ b@[l]),
{
    unsafe { U32x4(veorq_u32(a.0, b.0)) }
}

#[verifier::external_body]
#[inline(always)]
pub fn vrotr16_4(a: U32x4) -> (r: U32x4)
    requires a@.len() == 4
    ensures
        r@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> r@[l] == spec_rotr16(a@[l]),
{
    unsafe { U32x4(vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(a.0)))) }
}

#[verifier::external_body]
#[inline(always)]
pub fn vrotr8_4(a: U32x4) -> (r: U32x4)
    requires a@.len() == 4
    ensures
        r@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> r@[l] == spec_rotr8(a@[l]),
{
    const IDX: [u8; 16] = [1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12];
    unsafe {
        let tbl = vld1q_u8(IDX.as_ptr());
        U32x4(vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32(a.0), tbl)))
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn vrotr12_4(a: U32x4) -> (r: U32x4)
    requires a@.len() == 4
    ensures
        r@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> r@[l] == spec_rotr12(a@[l]),
{
    unsafe {
        U32x4(vsriq_n_u32::<12>(vshlq_n_u32::<20>(a.0), a.0))
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn vrotr7_4(a: U32x4) -> (r: U32x4)
    requires a@.len() == 4
    ensures
        r@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> r@[l] == spec_rotr7(a@[l]),
{
    unsafe {
        U32x4(vsriq_n_u32::<7>(vshlq_n_u32::<25>(a.0), a.0))
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn vtrn1_32(a: U32x4, b: U32x4) -> (r: U32x4)
    requires a@.len() == 4, b@.len() == 4
    ensures r@ == seq![a@[0], b@[0], a@[2], b@[2]]
{
    unsafe { U32x4(vtrn1q_u32(a.0, b.0)) }
}

#[verifier::external_body]
#[inline(always)]
pub fn vtrn2_32(a: U32x4, b: U32x4) -> (r: U32x4)
    requires a@.len() == 4, b@.len() == 4
    ensures r@ == seq![a@[1], b@[1], a@[3], b@[3]]
{
    unsafe { U32x4(vtrn2q_u32(a.0, b.0)) }
}

#[verifier::external_body]
#[inline(always)]
pub fn vtrn1_64(a: U32x4, b: U32x4) -> (r: U32x4)
    requires a@.len() == 4, b@.len() == 4
    ensures r@ == seq![a@[0], a@[1], b@[0], b@[1]]
{
    unsafe {
        U32x4(vreinterpretq_u32_u64(vtrn1q_u64(vreinterpretq_u64_u32(a.0), vreinterpretq_u64_u32(b.0))))
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn vtrn2_64(a: U32x4, b: U32x4) -> (r: U32x4)
    requires a@.len() == 4, b@.len() == 4
    ensures r@ == seq![a@[2], a@[3], b@[2], b@[3]]
{
    unsafe {
        U32x4(vreinterpretq_u32_u64(vtrn2q_u64(vreinterpretq_u64_u32(a.0), vreinterpretq_u64_u32(b.0))))
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn vpack4(a: u32, b: u32, c: u32, d: u32) -> (r: U32x4)
    ensures r@ == seq![a, b, c, d]
{
    let arr = [a, b, c, d];
    unsafe { U32x4(vld1q_u32(arr.as_ptr())) }
}

// ─────────────────────────────────────────────────────────────────────────────
// Proved 4x4 NEON matrix transpose, G, round, permute, compress4, hash_4/8chunks
// ─────────────────────────────────────────────────────────────────────────────

#[inline(always)]
fn transpose_4x4(r0: U32x4, r1: U32x4, r2: U32x4, r3: U32x4) -> (out: (U32x4, U32x4, U32x4, U32x4))
    requires r0@.len() == 4, r1@.len() == 4, r2@.len() == 4, r3@.len() == 4
    ensures
        out.0@ == seq![r0@[0], r1@[0], r2@[0], r3@[0]],
        out.1@ == seq![r0@[1], r1@[1], r2@[1], r3@[1]],
        out.2@ == seq![r0@[2], r1@[2], r2@[2], r3@[2]],
        out.3@ == seq![r0@[3], r1@[3], r2@[3], r3@[3]],
{
    let t0 = vtrn1_32(r0, r1);
    let t1 = vtrn2_32(r0, r1);
    let t2 = vtrn1_32(r2, r3);
    let t3 = vtrn2_32(r2, r3);
    let c0 = vtrn1_64(t0, t2);
    let c1 = vtrn1_64(t1, t3);
    let c2 = vtrn2_64(t0, t2);
    let c3 = vtrn2_64(t1, t3);
    proof {
        assert(c0@ =~= seq![r0@[0], r1@[0], r2@[0], r3@[0]]);
        assert(c1@ =~= seq![r0@[1], r1@[1], r2@[1], r3@[1]]);
        assert(c2@ =~= seq![r0@[2], r1@[2], r2@[2], r3@[2]]);
        assert(c3@ =~= seq![r0@[3], r1@[3], r2@[3], r3@[3]]);
    }
    (c0, c1, c2, c3)
}

#[inline(always)]
fn g_neon(
    a: U32x4, b: U32x4, c: U32x4, d: U32x4, mx: U32x4, my: U32x4
) -> (res: (U32x4, U32x4, U32x4, U32x4))
    requires
        a@.len() == 4, b@.len() == 4, c@.len() == 4, d@.len() == 4,
        mx@.len() == 4, my@.len() == 4,
    ensures
        res.0@.len() == 4, res.1@.len() == 4, res.2@.len() == 4, res.3@.len() == 4,
        forall |l: int| 0 <= l < 4 ==>
            (res.0@[l], res.1@[l], res.2@[l], res.3@[l]) == spec_g_tuple(a@[l], b@[l], c@[l], d@[l], mx@[l], my@[l]),
{
    let a = vadd4(vadd4(a, b), mx);
    let d = vrotr16_4(vxor4(d, a));
    let c = vadd4(c, d);
    let b = vrotr12_4(vxor4(b, c));
    let a = vadd4(vadd4(a, b), my);
    let d = vrotr8_4(vxor4(d, a));
    let c = vadd4(c, d);
    let b = vrotr7_4(vxor4(b, c));
    proof { reveal(spec_g_tuple); }
    (a, b, c, d)
}

#[inline(always)]
fn round_neon(s: [U32x4; 16], m: [U32x4; 16]) -> (out: [U32x4; 16])
    requires
        forall |i: int| 0 <= i < 16 ==> s[i]@.len() == 4,
        forall |i: int| 0 <= i < 16 ==> m[i]@.len() == 4,
    ensures
        forall |i: int| 0 <= i < 16 ==> out[i]@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> n4_seq16(out, l) == spec_round(n4_seq16(s, l), n4_seq16(m, l)),
{
    let (s0, s4, s8, s12)  = g_neon(s[0], s[4], s[8],  s[12], m[0],  m[1]);
    let (s1, s5, s9, s13)  = g_neon(s[1], s[5], s[9],  s[13], m[2],  m[3]);
    let (s2, s6, s10, s14) = g_neon(s[2], s[6], s[10], s[14], m[4],  m[5]);
    let (s3, s7, s11, s15) = g_neon(s[3], s[7], s[11], s[15], m[6],  m[7]);
    let (s0, s5, s10, s15) = g_neon(s0, s5, s10, s15, m[8],  m[9]);
    let (s1, s6, s11, s12) = g_neon(s1, s6, s11, s12, m[10], m[11]);
    let (s2, s7, s8, s13)  = g_neon(s2, s7, s8,  s13, m[12], m[13]);
    let (s3, s4, s9, s14)  = g_neon(s3, s4, s9,  s14, m[14], m[15]);
    let out = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15];
    proof {
        reveal(spec_round);
        assert forall |l: int| 0 <= l < 4 implies
            n4_seq16(out, l) == spec_round(n4_seq16(s, l), n4_seq16(m, l))
        by {
            assert(n4_seq16(out, l) =~= spec_round(n4_seq16(s, l), n4_seq16(m, l)));
        }
    }
    out
}

#[inline(always)]
fn permute_neon(m: [U32x4; 16]) -> (out: [U32x4; 16])
    requires forall |i: int| 0 <= i < 16 ==> m[i]@.len() == 4
    ensures
        forall |i: int| 0 <= i < 16 ==> out[i]@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> n4_seq16(out, l) == spec_permute(n4_seq16(m, l)),
{
    let out = [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
        m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8],
    ];
    proof {
        reveal(spec_permute);
        assert forall |l: int| 0 <= l < 4 implies
            n4_seq16(out, l) == spec_permute(n4_seq16(m, l))
        by {
            assert(n4_seq16(out, l) =~= spec_permute(n4_seq16(m, l)));
        }
    }
    out
}

proof fn lemma_pack_u64_n(lo: u32, hi: u32)
    ensures
        (((lo as u64) | ((hi as u64) << 32u64)) as u32) == lo,
        ((((lo as u64) | ((hi as u64) << 32u64)) >> 32u64) as u32) == hi,
{
    let ctr = (lo as u64) | ((hi as u64) << 32u64);
    assert((ctr as u32) == lo) by (bit_vector)
        requires ctr == (lo as u64) | ((hi as u64) << 32u64);
    assert(((ctr >> 32u64) as u32) == hi) by (bit_vector)
        requires ctr == (lo as u64) | ((hi as u64) << 32u64);
}

#[inline(always)]
pub fn compress4_neon_cv(
    cv: &[U32x4; 8],
    m: &[U32x4; 16],
    counter_lo: U32x4,
    counter_hi: U32x4,
    block_len: U32x4,
    flags: U32x4,
) -> (out: [U32x4; 8])
    requires
        forall |i: int| 0 <= i < 8 ==> cv[i]@.len() == 4,
        forall |i: int| 0 <= i < 16 ==> m[i]@.len() == 4,
        counter_lo@.len() == 4, counter_hi@.len() == 4,
        block_len@.len() == 4, flags@.len() == 4,
    ensures
        forall |i: int| 0 <= i < 8 ==> out[i]@.len() == 4,
        forall |l: int| 0 <= l < 4 ==>
            n4_seq8(out, l) == spec_compress8(
                n4_seq8(*cv, l),
                n4_seq16(*m, l),
                (counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64),
                block_len@[l],
                flags@[l],
            ),
{
    let s0: [U32x4; 16] = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        vdup4(IV0), vdup4(IV1), vdup4(IV2), vdup4(IV3),
        counter_lo, counter_hi, block_len, flags,
    ];
    let m0 = *m;
    let s1 = round_neon(s0, m0); let m1 = permute_neon(m0);
    let s2 = round_neon(s1, m1); let m2 = permute_neon(m1);
    let s3 = round_neon(s2, m2); let m3 = permute_neon(m2);
    let s4 = round_neon(s3, m3); let m4 = permute_neon(m3);
    let s5 = round_neon(s4, m4); let m5 = permute_neon(m4);
    let s6 = round_neon(s5, m5); let m6 = permute_neon(m5);
    let s7 = round_neon(s6, m6);
    let out = [
        vxor4(s7[0], s7[8]),  vxor4(s7[1], s7[9]),  vxor4(s7[2], s7[10]), vxor4(s7[3], s7[11]),
        vxor4(s7[4], s7[12]), vxor4(s7[5], s7[13]), vxor4(s7[6], s7[14]), vxor4(s7[7], s7[15]),
    ];
    proof {
        assert forall |l: int| 0 <= l < 4 implies
            n4_seq8(out, l) == spec_compress8(
                n4_seq8(*cv, l), n4_seq16(*m, l),
                (counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64),
                block_len@[l], flags@[l],
            )
        by {
            lemma_pack_u64_n(counter_lo@[l], counter_hi@[l]);
            let ctr = (counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64);
            let ss0 = seq![
                cv@[0]@[l], cv@[1]@[l], cv@[2]@[l], cv@[3]@[l],
                cv@[4]@[l], cv@[5]@[l], cv@[6]@[l], cv@[7]@[l],
                IV0, IV1, IV2, IV3,
                ctr as u32, (ctr >> 32u64) as u32, block_len@[l], flags@[l],
            ];
            assert(n4_seq16(s0, l) =~= ss0);
            assert(n4_seq16(m0, l) =~= n4_seq16(*m, l));
            let mm1 = spec_permute(n4_seq16(m0, l)); assert(n4_seq16(m1, l) == mm1);
            let ss2 = spec_round(n4_seq16(s1, l), mm1); assert(n4_seq16(s2, l) == ss2);
            let mm2 = spec_permute(mm1); assert(n4_seq16(m2, l) == mm2);
            let ss3 = spec_round(ss2, mm2); assert(n4_seq16(s3, l) == ss3);
            let mm3 = spec_permute(mm2); assert(n4_seq16(m3, l) == mm3);
            let ss4 = spec_round(ss3, mm3); assert(n4_seq16(s4, l) == ss4);
            let mm4 = spec_permute(mm3); assert(n4_seq16(m4, l) == mm4);
            let ss5 = spec_round(ss4, mm4); assert(n4_seq16(s5, l) == ss5);
            let mm5 = spec_permute(mm4); assert(n4_seq16(m5, l) == mm5);
            let ss6 = spec_round(ss5, mm5); assert(n4_seq16(s6, l) == ss6);
            let mm6 = spec_permute(mm5); assert(n4_seq16(m6, l) == mm6);
            let ss7 = spec_round(ss6, mm6); assert(n4_seq16(s7, l) == ss7);
            reveal(spec_compress);
            reveal(spec_compress8);
            assert(n4_seq8(out, l) =~= spec_compress8(
                n4_seq8(*cv, l), n4_seq16(*m, l), ctr, block_len@[l], flags@[l]
            ));
        }
    }
    out
}

#[inline(always)]
fn load_4quad_neon(data: &[u8], base_off: usize, q_off: usize) -> (q: (U32x4, U32x4, U32x4, U32x4))
    requires
        base_off + 3072 + q_off + 16 <= data.len(),
    ensures
        q.0@.len() == 4 && q.1@.len() == 4 && q.2@.len() == 4 && q.3@.len() == 4,
        forall |l: int| 0 <= l < 4 ==> (
            q.0@[l] == spec_u32_le(data@[(base_off + l * 1024 + q_off) as int], data@[(base_off + l * 1024 + q_off + 1) as int], data@[(base_off + l * 1024 + q_off + 2) as int], data@[(base_off + l * 1024 + q_off + 3) as int]) &&
            q.1@[l] == spec_u32_le(data@[(base_off + l * 1024 + q_off + 4) as int], data@[(base_off + l * 1024 + q_off + 5) as int], data@[(base_off + l * 1024 + q_off + 6) as int], data@[(base_off + l * 1024 + q_off + 7) as int]) &&
            q.2@[l] == spec_u32_le(data@[(base_off + l * 1024 + q_off + 8) as int], data@[(base_off + l * 1024 + q_off + 9) as int], data@[(base_off + l * 1024 + q_off + 10) as int], data@[(base_off + l * 1024 + q_off + 11) as int]) &&
            q.3@[l] == spec_u32_le(data@[(base_off + l * 1024 + q_off + 12) as int], data@[(base_off + l * 1024 + q_off + 13) as int], data@[(base_off + l * 1024 + q_off + 14) as int], data@[(base_off + l * 1024 + q_off + 15) as int])
        ),
{
    transpose_4x4(
        vload_slice4(data, base_off + q_off),
        vload_slice4(data, base_off + 1024 + q_off),
        vload_slice4(data, base_off + 2048 + q_off),
        vload_slice4(data, base_off + 3072 + q_off),
    )
}

#[inline(always)]
pub(crate) fn load_4blocks_neon(data: &[u8], base_off: usize, block_off: usize) -> (m: [U32x4; 16])
    requires
        base_off + 4096 <= data.len(),
        block_off + 64 <= 1024,
    ensures
        forall |i: int| 0 <= i < 16 ==> m[i]@.len() == 4,
        forall |l: int| 0 <= l < 4 ==>
            n4_seq16(m, l) == spec_words16_from_bytes(
                data@.subrange((base_off + l * 1024 + block_off) as int, (base_off + l * 1024 + block_off + 64) as int)
            ),
{
    let q0 = load_4quad_neon(data, base_off, block_off);
    let q1 = load_4quad_neon(data, base_off, block_off + 16);
    let q2 = load_4quad_neon(data, base_off, block_off + 32);
    let q3 = load_4quad_neon(data, base_off, block_off + 48);
    let m: [U32x4; 16] = [
        q0.0, q0.1, q0.2, q0.3,
        q1.0, q1.1, q1.2, q1.3,
        q2.0, q2.1, q2.2, q2.3,
        q3.0, q3.1, q3.2, q3.3,
    ];
    proof {
        assert forall |l: int| 0 <= l < 4 implies
            n4_seq16(m, l) == spec_words16_from_bytes(
                data@.subrange((base_off + l * 1024 + block_off) as int, (base_off + l * 1024 + block_off + 64) as int)
            )
        by {
            let sub = data@.subrange((base_off + l * 1024 + block_off) as int, (base_off + l * 1024 + block_off + 64) as int);
            assert(n4_seq16(m, l) =~= spec_words16_from_bytes(sub));
        }
    }
    m
}

pub fn hash_4chunks_neon(
    key: &[u32; 8],
    data: &[u8],
    base_off: usize,
    first_counter: u64,
    flags: u32,
) -> (cvs: [[u32; 8]; 4])
    requires
        base_off + 4096 <= data.len(),
        first_counter <= u64::MAX - 3,
    ensures
        forall |l: int| 0 <= l < 4 ==>
            cvs[l]@ == spec_chunk_output(
                key@,
                data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64,
                flags,
            ).cv(),
{
    let mut cv: [U32x4; 8] = [
        vdup4(key[0]), vdup4(key[1]), vdup4(key[2]), vdup4(key[3]),
        vdup4(key[4]), vdup4(key[5]), vdup4(key[6]), vdup4(key[7]),
    ];
    let c0 = first_counter;
    let c1 = first_counter + 1;
    let c2 = first_counter + 2;
    let c3 = first_counter + 3;
    #[verifier::truncate] let l0 = c0 as u32;
    #[verifier::truncate] let l1 = c1 as u32;
    #[verifier::truncate] let l2 = c2 as u32;
    #[verifier::truncate] let l3 = c3 as u32;
    let counter_lo = vpack4(l0, l1, l2, l3);
    let counter_hi = vpack4((c0 >> 32) as u32, (c1 >> 32) as u32, (c2 >> 32) as u32, (c3 >> 32) as u32);
    let blen = vdup4(64);
    proof {
        assert forall |l: int| 0 <= l < 4 implies
            ((counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64)) == (first_counter + l as u64) as u64
        by {
            let x = (first_counter + l as u64) as u64;
            assert(((x as u32) as u64) | (((x >> 32u64) as u32 as u64) << 32u64) == x) by (bit_vector);
        }
        assert forall |l: int| 0 <= l < 4 implies
            n4_seq8(cv, l) == spec_chunk_step(
                key@,
                data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64,
                flags, 0, 16,
            )
        by { assert(n4_seq8(cv, l) =~= key@); }
    }
    let mut b: usize = 0;
    while b < 15
        invariant
            0 <= b <= 15,
            base_off + 4096 <= data.len(),
            first_counter <= u64::MAX - 3,
            forall |i: int| 0 <= i < 8 ==> cv[i]@.len() == 4,
            counter_lo@.len() == 4, counter_hi@.len() == 4, blen@.len() == 4,
            forall |l: int| 0 <= l < 4 ==> blen@[l] == 64u32,
            forall |l: int| 0 <= l < 4 ==>
                ((counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64)) == (first_counter + l as u64) as u64,
            forall |l: int| 0 <= l < 4 ==>
                n4_seq8(cv, l) == spec_chunk_step(
                    key@,
                    data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                    (first_counter + l as u64) as u64,
                    flags, b as nat, 16,
                ),
        decreases 15 - b
    {
        let m = load_4blocks_neon(data, base_off, b * 64);
        let bf: u32 = flags | (if b == 0 { CHUNK_START } else { 0 });
        let fvec = vdup4(bf);
        cv = compress4_neon_cv(&cv, &m, counter_lo, counter_hi, blen, fvec);
        proof {
            assert forall |l: int| 0 <= l < 4 implies
                n4_seq8(cv, l) == spec_chunk_step(
                    key@,
                    data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                    (first_counter + l as u64) as u64,
                    flags, (b + 1) as nat, 16,
                )
            by {
                let ch = data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int);
                let blk = ch.subrange((b * 64) as int, (b * 64 + 64) as int);
                let blk_direct = data@.subrange((base_off + l * 1024 + b * 64) as int, (base_off + l * 1024 + b * 64 + 64) as int);
                assert(blk =~= blk_direct);
            }
        }
        b += 1;
    }
    let m_last = load_4blocks_neon(data, base_off, 15 * 64);
    let f_last = vdup4(flags | CHUNK_END);
    cv = compress4_neon_cv(&cv, &m_last, counter_lo, counter_hi, blen, f_last);
    let w0 = vstore_words4(cv[0]);
    let w1 = vstore_words4(cv[1]);
    let w2 = vstore_words4(cv[2]);
    let w3 = vstore_words4(cv[3]);
    let w4 = vstore_words4(cv[4]);
    let w5 = vstore_words4(cv[5]);
    let w6 = vstore_words4(cv[6]);
    let w7 = vstore_words4(cv[7]);
    let cvs: [[u32; 8]; 4] = [
        [w0[0], w1[0], w2[0], w3[0], w4[0], w5[0], w6[0], w7[0]],
        [w0[1], w1[1], w2[1], w3[1], w4[1], w5[1], w6[1], w7[1]],
        [w0[2], w1[2], w2[2], w3[2], w4[2], w5[2], w6[2], w7[2]],
        [w0[3], w1[3], w2[3], w3[3], w4[3], w5[3], w6[3], w7[3]],
    ];
    proof {
        assert forall |l: int| 0 <= l < 4 implies
            cvs[l]@ == spec_chunk_output(
                key@,
                data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64,
                flags,
            ).cv()
        by {
            let ch = data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int);
            assert(ch.len() == 1024);
            let blk = ch.subrange(15int * 64int, 1024int);
            let blk_direct = data@.subrange((base_off + l * 1024 + 15 * 64) as int, (base_off + l * 1024 + 1024) as int);
            assert(blk =~= blk_direct);
            assert((flags | 0u32 | CHUNK_END) == (flags | CHUNK_END)) by (bit_vector);
            assert(cvs[l]@ =~= n4_seq8(cv, l));
        }
    }
    cvs
}

} // verus!
