use core::arch::aarch64::*;
use vstd::prelude::*;
use crate::spec::*;
use crate::kernels::*;

verus! {

// ─────────────────────────────────────────────────────────────────────────────
// AArch64 NEON + SHA-3 `XAR` 2-chunk "dup layout" kernel (exact idea from
// blake3-servil-core's `blake3_neon_hybrid_aarch64.S`!).
// Each 32-bit word is duplicated into both halves of a 64-bit lane so a SINGLE
// `xar.2d` instruction computes `(a ^ b).rotate_right(r)` in 1 cycle!
// ─────────────────────────────────────────────────────────────────────────────

#[verifier::external_body]
#[verifier::external_type_specification]
pub struct ExUint64x2(uint64x2_t);

#[derive(Clone, Copy)]
pub struct U64x2(pub uint64x2_t);

impl U64x2 {
    pub uninterp spec fn view(&self) -> Seq<u32>; // 2 logical 32-bit lanes (each duped in 64-bit slot)
}

#[verifier::external_body]
#[inline(always)]
pub fn xdup(x: u32) -> (r: U64x2)
    ensures r@ == seq![x, x]
{
    unsafe {
        let d = (x as u64) | ((x as u64) << 32);
        U64x2(vdupq_n_u64(d))
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn xpack(a: u32, b: u32) -> (r: U64x2)
    ensures r@ == seq![a, b]
{
    let da = (a as u64) | ((a as u64) << 32);
    let db = (b as u64) | ((b as u64) << 32);
    let arr = [da, db];
    unsafe { U64x2(vld1q_u64(arr.as_ptr())) }
}

#[verifier::external_body]
#[inline(always)]
pub fn xadd(a: U64x2, b: U64x2) -> (r: U64x2)
    requires a@.len() == 2, b@.len() == 2
    ensures
        r@.len() == 2,
        r@[0] == spec_wadd(a@[0], b@[0]),
        r@[1] == spec_wadd(a@[1], b@[1]),
{
    unsafe {
        U64x2(vreinterpretq_u64_u32(vaddq_u32(vreinterpretq_u32_u64(a.0), vreinterpretq_u32_u64(b.0))))
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn xxor(a: U64x2, b: U64x2) -> (r: U64x2)
    requires a@.len() == 2, b@.len() == 2
    ensures
        r@.len() == 2,
        r@[0] == (a@[0] ^ b@[0]),
        r@[1] == (a@[1] ^ b@[1]),
{
    unsafe { U64x2(veorq_u64(a.0, b.0)) }
}

#[verifier::external_body]
#[inline(always)]
pub fn xxar16(a: U64x2, b: U64x2) -> (r: U64x2)
    requires a@.len() == 2, b@.len() == 2
    ensures
        r@.len() == 2,
        r@[0] == spec_rotr16(a@[0] ^ b@[0]),
        r@[1] == spec_rotr16(a@[1] ^ b@[1]),
{
    unsafe {
        let r: uint64x2_t;
        core::arch::asm!(
            "xar {out:v}.2d, {a:v}.2d, {b:v}.2d, #16",
            out = lateout(vreg) r,
            a = in(vreg) a.0,
            b = in(vreg) b.0,
            options(pure, nomem, nostack),
        );
        U64x2(r)
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn xxar12(a: U64x2, b: U64x2) -> (r: U64x2)
    requires a@.len() == 2, b@.len() == 2
    ensures
        r@.len() == 2,
        r@[0] == spec_rotr12(a@[0] ^ b@[0]),
        r@[1] == spec_rotr12(a@[1] ^ b@[1]),
{
    unsafe {
        let r: uint64x2_t;
        core::arch::asm!(
            "xar {out:v}.2d, {a:v}.2d, {b:v}.2d, #12",
            out = lateout(vreg) r,
            a = in(vreg) a.0,
            b = in(vreg) b.0,
            options(pure, nomem, nostack),
        );
        U64x2(r)
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn xxar8(a: U64x2, b: U64x2) -> (r: U64x2)
    requires a@.len() == 2, b@.len() == 2
    ensures
        r@.len() == 2,
        r@[0] == spec_rotr8(a@[0] ^ b@[0]),
        r@[1] == spec_rotr8(a@[1] ^ b@[1]),
{
    unsafe {
        let r: uint64x2_t;
        core::arch::asm!(
            "xar {out:v}.2d, {a:v}.2d, {b:v}.2d, #8",
            out = lateout(vreg) r,
            a = in(vreg) a.0,
            b = in(vreg) b.0,
            options(pure, nomem, nostack),
        );
        U64x2(r)
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn xxar7(a: U64x2, b: U64x2) -> (r: U64x2)
    requires a@.len() == 2, b@.len() == 2
    ensures
        r@.len() == 2,
        r@[0] == spec_rotr7(a@[0] ^ b@[0]),
        r@[1] == spec_rotr7(a@[1] ^ b@[1]),
{
    unsafe {
        let r: uint64x2_t;
        core::arch::asm!(
            "xar {out:v}.2d, {a:v}.2d, {b:v}.2d, #7",
            out = lateout(vreg) r,
            a = in(vreg) a.0,
            b = in(vreg) b.0,
            options(pure, nomem, nostack),
        );
        U64x2(r)
    }
}

#[verifier::external_body]
#[inline(always)]
pub fn xstore(v: U64x2) -> (out: [u32; 2])
    requires v@.len() == 2
    ensures out@ == v@
{
    unsafe {
        let a = vgetq_lane_u64::<0>(v.0) as u32;
        let b = vgetq_lane_u64::<1>(v.0) as u32;
        [a, b]
    }
}

#[verifier::opaque]
pub open spec fn spec_word_at(data: Seq<u8>, off: int) -> u32 {
    spec_u32_le(data[off], data[off + 1], data[off + 2], data[off + 3])
}

#[verifier::external_body]
#[inline(always)]
pub fn xload_word_pair(data: &[u8], off0: usize, off1: usize) -> (r: U64x2)
    requires off0 + 4 <= data.len(), off1 + 4 <= data.len()
    ensures
        r@.len() == 2,
        r@[0] == spec_word_at(data@, off0 as int),
        r@[1] == spec_word_at(data@, off1 as int),
{
    unsafe {
        let w0 = u32::from_le_bytes((data.as_ptr().add(off0) as *const [u8; 4]).read_unaligned());
        let w1 = u32::from_le_bytes((data.as_ptr().add(off1) as *const [u8; 4]).read_unaligned());
        let u = vsetq_lane_u32::<1>(w1, vdupq_n_u32(w0)); // [w0, w1, w1, w1] — better use zip!
        let v0 = vdupq_n_u32(w0);
        let v1 = vdupq_n_u32(w1);
        let _ = u;
        U64x2(vreinterpretq_u64_u32(vcombine_u32(vget_low_u32(v0), vget_low_u32(v1))))
    }
}

pub open spec fn x2_seq16(x: [U64x2; 16], l: int) -> Seq<u32> {
    Seq::new(16, |i: int| x[i]@[l])
}

pub open spec fn x2_seq8(x: [U64x2; 8], l: int) -> Seq<u32> {
    Seq::new(8, |i: int| x[i]@[l])
}

#[inline(always)]
fn g_xar(
    a: U64x2, b: U64x2, c: U64x2, d: U64x2, mx: U64x2, my: U64x2
) -> (res: (U64x2, U64x2, U64x2, U64x2))
    requires
        a@.len() == 2, b@.len() == 2, c@.len() == 2, d@.len() == 2,
        mx@.len() == 2, my@.len() == 2,
    ensures
        res.0@.len() == 2, res.1@.len() == 2, res.2@.len() == 2, res.3@.len() == 2,
        forall |l: int| 0 <= l < 2 ==>
            (res.0@[l], res.1@[l], res.2@[l], res.3@[l]) == spec_g_tuple(a@[l], b@[l], c@[l], d@[l], mx@[l], my@[l]),
{
    let a = xadd(xadd(a, b), mx);
    let d = xxar16(d, a);
    let c = xadd(c, d);
    let b = xxar12(b, c);
    let a = xadd(xadd(a, b), my);
    let d = xxar8(d, a);
    let c = xadd(c, d);
    let b = xxar7(b, c);
    proof { reveal(spec_g_tuple); }
    (a, b, c, d)
}

#[inline(always)]
fn round_xar(s: [U64x2; 16], m: [U64x2; 16]) -> (out: [U64x2; 16])
    requires
        forall |i: int| 0 <= i < 16 ==> s[i]@.len() == 2,
        forall |i: int| 0 <= i < 16 ==> m[i]@.len() == 2,
    ensures
        forall |i: int| 0 <= i < 16 ==> out[i]@.len() == 2,
        forall |l: int| 0 <= l < 2 ==> x2_seq16(out, l) == spec_round(x2_seq16(s, l), x2_seq16(m, l)),
{
    let (s0, s4, s8, s12)  = g_xar(s[0], s[4], s[8],  s[12], m[0],  m[1]);
    let (s1, s5, s9, s13)  = g_xar(s[1], s[5], s[9],  s[13], m[2],  m[3]);
    let (s2, s6, s10, s14) = g_xar(s[2], s[6], s[10], s[14], m[4],  m[5]);
    let (s3, s7, s11, s15) = g_xar(s[3], s[7], s[11], s[15], m[6],  m[7]);
    let (s0, s5, s10, s15) = g_xar(s0, s5, s10, s15, m[8],  m[9]);
    let (s1, s6, s11, s12) = g_xar(s1, s6, s11, s12, m[10], m[11]);
    let (s2, s7, s8, s13)  = g_xar(s2, s7, s8,  s13, m[12], m[13]);
    let (s3, s4, s9, s14)  = g_xar(s3, s4, s9,  s14, m[14], m[15]);
    let out = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15];
    proof {
        reveal(spec_round);
        assert forall |l: int| 0 <= l < 2 implies
            x2_seq16(out, l) == spec_round(x2_seq16(s, l), x2_seq16(m, l))
        by { assert(x2_seq16(out, l) =~= spec_round(x2_seq16(s, l), x2_seq16(m, l))); }
    }
    out
}

#[inline(always)]
fn permute_xar(m: [U64x2; 16]) -> (out: [U64x2; 16])
    requires forall |i: int| 0 <= i < 16 ==> m[i]@.len() == 2
    ensures
        forall |i: int| 0 <= i < 16 ==> out[i]@.len() == 2,
        forall |l: int| 0 <= l < 2 ==> x2_seq16(out, l) == spec_permute(x2_seq16(m, l)),
{
    let out = [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
        m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8],
    ];
    proof {
        reveal(spec_permute);
        assert forall |l: int| 0 <= l < 2 implies
            x2_seq16(out, l) == spec_permute(x2_seq16(m, l))
        by { assert(x2_seq16(out, l) =~= spec_permute(x2_seq16(m, l))); }
    }
    out
}

proof fn lemma_pack_u64_x(lo: u32, hi: u32)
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
pub fn compress2_xar_cv(
    cv: &[U64x2; 8],
    m: &[U64x2; 16],
    counter_lo: U64x2,
    counter_hi: U64x2,
    block_len: U64x2,
    flags: U64x2,
) -> (out: [U64x2; 8])
    requires
        forall |i: int| 0 <= i < 8 ==> cv[i]@.len() == 2,
        forall |i: int| 0 <= i < 16 ==> m[i]@.len() == 2,
        counter_lo@.len() == 2, counter_hi@.len() == 2,
        block_len@.len() == 2, flags@.len() == 2,
    ensures
        forall |i: int| 0 <= i < 8 ==> out[i]@.len() == 2,
        forall |l: int| 0 <= l < 2 ==>
            x2_seq8(out, l) == spec_compress8(
                x2_seq8(*cv, l), x2_seq16(*m, l),
                (counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64),
                block_len@[l], flags@[l],
            ),
{
    let s0: [U64x2; 16] = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        xdup(IV0), xdup(IV1), xdup(IV2), xdup(IV3),
        counter_lo, counter_hi, block_len, flags,
    ];
    let m0 = *m;
    let s1 = round_xar(s0, m0); let m1 = permute_xar(m0);
    let s2 = round_xar(s1, m1); let m2 = permute_xar(m1);
    let s3 = round_xar(s2, m2); let m3 = permute_xar(m2);
    let s4 = round_xar(s3, m3); let m4 = permute_xar(m3);
    let s5 = round_xar(s4, m4); let m5 = permute_xar(m4);
    let s6 = round_xar(s5, m5); let m6 = permute_xar(m5);
    let s7 = round_xar(s6, m6);
    let out = [
        xxor(s7[0], s7[8]),  xxor(s7[1], s7[9]),  xxor(s7[2], s7[10]), xxor(s7[3], s7[11]),
        xxor(s7[4], s7[12]), xxor(s7[5], s7[13]), xxor(s7[6], s7[14]), xxor(s7[7], s7[15]),
    ];
    proof {
        assert forall |l: int| 0 <= l < 2 implies
            x2_seq8(out, l) == spec_compress8(
                x2_seq8(*cv, l), x2_seq16(*m, l),
                (counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64),
                block_len@[l], flags@[l],
            )
        by {
            lemma_pack_u64_x(counter_lo@[l], counter_hi@[l]);
            let ctr = (counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64);
            let ss0 = seq![
                cv@[0]@[l], cv@[1]@[l], cv@[2]@[l], cv@[3]@[l],
                cv@[4]@[l], cv@[5]@[l], cv@[6]@[l], cv@[7]@[l],
                IV0, IV1, IV2, IV3,
                ctr as u32, (ctr >> 32u64) as u32, block_len@[l], flags@[l],
            ];
            assert(x2_seq16(s0, l) =~= ss0);
            assert(x2_seq16(m0, l) =~= x2_seq16(*m, l));
            let mm1 = spec_permute(x2_seq16(m0, l)); assert(x2_seq16(m1, l) == mm1);
            let ss2 = spec_round(x2_seq16(s1, l), mm1); assert(x2_seq16(s2, l) == ss2);
            let mm2 = spec_permute(mm1); assert(x2_seq16(m2, l) == mm2);
            let ss3 = spec_round(ss2, mm2); assert(x2_seq16(s3, l) == ss3);
            let mm3 = spec_permute(mm2); assert(x2_seq16(m3, l) == mm3);
            let ss4 = spec_round(ss3, mm3); assert(x2_seq16(s4, l) == ss4);
            let mm4 = spec_permute(mm3); assert(x2_seq16(m4, l) == mm4);
            let ss5 = spec_round(ss4, mm4); assert(x2_seq16(s5, l) == ss5);
            let mm5 = spec_permute(mm4); assert(x2_seq16(m5, l) == mm5);
            let ss6 = spec_round(ss5, mm5); assert(x2_seq16(s6, l) == ss6);
            let mm6 = spec_permute(mm5); assert(x2_seq16(m6, l) == mm6);
            let ss7 = spec_round(ss6, mm6); assert(x2_seq16(s7, l) == ss7);
            reveal(spec_compress);
            reveal(spec_compress8);
            assert(x2_seq8(out, l) =~= spec_compress8(
                x2_seq8(*cv, l), x2_seq16(*m, l), ctr, block_len@[l], flags@[l]
            ));
        }
    }
    out
}

#[inline(always)]
fn load_2quad_xar(data: &[u8], o0: usize, o1: usize) -> (q: (U64x2, U64x2, U64x2, U64x2))
    requires o0 + 16 <= data.len(), o1 + 16 <= data.len()
    ensures
        q.0@.len() == 2 && q.1@.len() == 2 && q.2@.len() == 2 && q.3@.len() == 2,
        q.0@[0] == spec_word_at(data@, o0 as int) && q.0@[1] == spec_word_at(data@, o1 as int),
        q.1@[0] == spec_word_at(data@, (o0 + 4) as int) && q.1@[1] == spec_word_at(data@, (o1 + 4) as int),
        q.2@[0] == spec_word_at(data@, (o0 + 8) as int) && q.2@[1] == spec_word_at(data@, (o1 + 8) as int),
        q.3@[0] == spec_word_at(data@, (o0 + 12) as int) && q.3@[1] == spec_word_at(data@, (o1 + 12) as int),
{
    (
        xload_word_pair(data, o0,      o1),
        xload_word_pair(data, o0 + 4,  o1 + 4),
        xload_word_pair(data, o0 + 8,  o1 + 8),
        xload_word_pair(data, o0 + 12, o1 + 12),
    )
}

proof fn lemma_subrange_word_at(data: Seq<u8>, off: int, i: int)
    requires 0 <= off, off + 64 <= data.len(), 0 <= i < 16
    ensures
        spec_word_at(data, off + 4 * i)
            == spec_words16_from_bytes(data.subrange(off, off + 64))[i],
{
    reveal(spec_word_at);
    let sub = data.subrange(off, off + 64);
    assert(sub[4 * i] == data[off + 4 * i]);
    assert(sub[4 * i + 1] == data[off + 4 * i + 1]);
    assert(sub[4 * i + 2] == data[off + 4 * i + 2]);
    assert(sub[4 * i + 3] == data[off + 4 * i + 3]);
}

#[inline(always)]
fn load_2blocks_xar(data: &[u8], base_off: usize, block_off: usize) -> (m: [U64x2; 16])
    requires
        base_off + 2048 <= data.len(),
        block_off + 64 <= 1024,
    ensures
        forall |i: int| 0 <= i < 16 ==> m[i]@.len() == 2,
        forall |l: int| 0 <= l < 2 ==>
            x2_seq16(m, l) == spec_words16_from_bytes(
                data@.subrange((base_off + l * 1024 + block_off) as int, (base_off + l * 1024 + block_off + 64) as int)
            ),
{
    let o0 = base_off + block_off;
    let o1 = base_off + 1024 + block_off;
    let q0 = load_2quad_xar(data, o0,      o1);
    let q1 = load_2quad_xar(data, o0 + 16, o1 + 16);
    let q2 = load_2quad_xar(data, o0 + 32, o1 + 32);
    let q3 = load_2quad_xar(data, o0 + 48, o1 + 48);
    let m: [U64x2; 16] = [
        q0.0, q0.1, q0.2, q0.3,
        q1.0, q1.1, q1.2, q1.3,
        q2.0, q2.1, q2.2, q2.3,
        q3.0, q3.1, q3.2, q3.3,
    ];
    proof {
        assert(x2_seq16(m, 0) =~= spec_words16_from_bytes(data@.subrange(o0 as int, (o0 + 64) as int))) by {
            assert forall |i: int| 0 <= i < 16 implies x2_seq16(m, 0)[i] == spec_words16_from_bytes(data@.subrange(o0 as int, (o0 + 64) as int))[i] by {
                lemma_subrange_word_at(data@, o0 as int, i);
            }
        }
        assert(x2_seq16(m, 1) =~= spec_words16_from_bytes(data@.subrange(o1 as int, (o1 + 64) as int))) by {
            assert forall |i: int| 0 <= i < 16 implies x2_seq16(m, 1)[i] == spec_words16_from_bytes(data@.subrange(o1 as int, (o1 + 64) as int))[i] by {
                lemma_subrange_word_at(data@, o1 as int, i);
            }
        }
    }
    m
}

pub fn hash_2chunks_xar(
    key: &[u32; 8],
    data: &[u8],
    base_off: usize,
    first_counter: u64,
    flags: u32,
) -> (cvs: [[u32; 8]; 2])
    requires
        base_off + 2048 <= data.len(),
        first_counter <= u64::MAX - 1,
    ensures
        forall |l: int| 0 <= l < 2 ==>
            cvs[l]@ == spec_chunk_output(
                key@,
                data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64,
                flags,
            ).cv(),
{
    let mut cv: [U64x2; 8] = [
        xdup(key[0]), xdup(key[1]), xdup(key[2]), xdup(key[3]),
        xdup(key[4]), xdup(key[5]), xdup(key[6]), xdup(key[7]),
    ];
    let c0 = first_counter;
    let c1 = first_counter + 1;
    #[verifier::truncate] let l0 = c0 as u32;
    #[verifier::truncate] let l1 = c1 as u32;
    let counter_lo = xpack(l0, l1);
    let counter_hi = xpack((c0 >> 32) as u32, (c1 >> 32) as u32);
    let blen = xdup(64);
    proof {
        lemma_pack_u64_x(counter_lo@[0], counter_hi@[0]);
        lemma_pack_u64_x(counter_lo@[1], counter_hi@[1]);
        assert forall |l: int| 0 <= l < 2 implies
            ((counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64)) == (first_counter + l as u64) as u64
        by {
            let x = (first_counter + l as u64) as u64;
            assert(((x as u32) as u64) | (((x >> 32u64) as u32 as u64) << 32u64) == x) by (bit_vector);
        }
        assert(x2_seq8(cv, 0) =~= key@);
        assert(x2_seq8(cv, 1) =~= key@);
    }
    let mut b: usize = 0;
    while b < 15
        invariant
            0 <= b <= 15,
            base_off + 2048 <= data.len(),
            first_counter <= u64::MAX - 1,
            forall |i: int| 0 <= i < 8 ==> cv[i]@.len() == 2,
            counter_lo@.len() == 2, counter_hi@.len() == 2, blen@.len() == 2,
            forall |l: int| 0 <= l < 2 ==> blen@[l] == 64u32,
            forall |l: int| 0 <= l < 2 ==>
                ((counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64)) == (first_counter + l as u64) as u64,
            forall |l: int| 0 <= l < 2 ==>
                x2_seq8(cv, l) == spec_chunk_step(
                    key@,
                    data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                    (first_counter + l as u64) as u64,
                    flags, b as nat, 16,
                ),
        decreases 15 - b
    {
        let m = load_2blocks_xar(data, base_off, b * 64);
        let bf: u32 = flags | (if b == 0 { CHUNK_START } else { 0 });
        let fvec = xdup(bf);
        cv = compress2_xar_cv(&cv, &m, counter_lo, counter_hi, blen, fvec);
        proof {
            assert forall |l: int| 0 <= l < 2 implies
                x2_seq8(cv, l) == spec_chunk_step(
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
    let m_last = load_2blocks_xar(data, base_off, 15 * 64);
    let f_last = xdup(flags | CHUNK_END);
    cv = compress2_xar_cv(&cv, &m_last, counter_lo, counter_hi, blen, f_last);
    let w0 = xstore(cv[0]); let w1 = xstore(cv[1]); let w2 = xstore(cv[2]); let w3 = xstore(cv[3]);
    let w4 = xstore(cv[4]); let w5 = xstore(cv[5]); let w6 = xstore(cv[6]); let w7 = xstore(cv[7]);
    let cvs: [[u32; 8]; 2] = [
        [w0[0], w1[0], w2[0], w3[0], w4[0], w5[0], w6[0], w7[0]],
        [w0[1], w1[1], w2[1], w3[1], w4[1], w5[1], w6[1], w7[1]],
    ];
    proof {
        assert forall |l: int| 0 <= l < 2 implies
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
            assert(cvs[l]@ =~= x2_seq8(cv, l));
        }
    }
    cvs
}

} // verus!
