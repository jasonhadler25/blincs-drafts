use vstd::prelude::*;
use crate::spec::*;
use crate::kernels::*;

verus! {

// ─────────────────────────────────────────────────────────────────────────────
// Pure safe 4-lane Structure-of-Arrays (SoA) kernel — zero unsafe, zero asm!
// Designed so LLVM lowers `[u32; 4]` operations straight to 128-bit NEON.
// Every lane `l ∈ 0..4` is proved bit-identical to `spec_compress8`.
// ─────────────────────────────────────────────────────────────────────────────

pub open spec fn lane4_seq16(x: [[u32; 4]; 16], l: int) -> Seq<u32> {
    Seq::new(16, |i: int| x[i][l])
}

pub open spec fn lane4_seq8(x: [[u32; 4]; 8], l: int) -> Seq<u32> {
    Seq::new(8, |i: int| x[i][l])
}

#[inline(always)]
fn add4(a: [u32; 4], b: [u32; 4]) -> (r: [u32; 4])
    ensures forall |l: int| 0 <= l < 4 ==> r[l] == spec_wadd(a[l], b[l])
{
    [
        wadd(a[0], b[0]),
        wadd(a[1], b[1]),
        wadd(a[2], b[2]),
        wadd(a[3], b[3]),
    ]
}

#[inline(always)]
fn xor4(a: [u32; 4], b: [u32; 4]) -> (r: [u32; 4])
    ensures forall |l: int| 0 <= l < 4 ==> r[l] == (a[l] ^ b[l])
{
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}

#[inline(always)]
fn rotr16_4(a: [u32; 4]) -> (r: [u32; 4])
    ensures forall |l: int| 0 <= l < 4 ==> r[l] == spec_rotr16(a[l])
{
    [rotr16(a[0]), rotr16(a[1]), rotr16(a[2]), rotr16(a[3])]
}

#[inline(always)]
fn rotr12_4(a: [u32; 4]) -> (r: [u32; 4])
    ensures forall |l: int| 0 <= l < 4 ==> r[l] == spec_rotr12(a[l])
{
    [rotr12(a[0]), rotr12(a[1]), rotr12(a[2]), rotr12(a[3])]
}

#[inline(always)]
fn rotr8_4(a: [u32; 4]) -> (r: [u32; 4])
    ensures forall |l: int| 0 <= l < 4 ==> r[l] == spec_rotr8(a[l])
{
    [rotr8(a[0]), rotr8(a[1]), rotr8(a[2]), rotr8(a[3])]
}

#[inline(always)]
fn rotr7_4(a: [u32; 4]) -> (r: [u32; 4])
    ensures forall |l: int| 0 <= l < 4 ==> r[l] == spec_rotr7(a[l])
{
    [rotr7(a[0]), rotr7(a[1]), rotr7(a[2]), rotr7(a[3])]
}

proof fn lemma_pack_u64(lo: u32, hi: u32)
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
fn g4(
    a: [u32; 4],
    b: [u32; 4],
    c: [u32; 4],
    d: [u32; 4],
    mx: [u32; 4],
    my: [u32; 4],
) -> (res: ([u32; 4], [u32; 4], [u32; 4], [u32; 4]))
    ensures forall |l: int| 0 <= l < 4 ==>
        (res.0[l], res.1[l], res.2[l], res.3[l]) == spec_g_tuple(a[l], b[l], c[l], d[l], mx[l], my[l])
{
    let a = add4(add4(a, b), mx);
    let d = rotr16_4(xor4(d, a));
    let c = add4(c, d);
    let b = rotr12_4(xor4(b, c));
    let a = add4(add4(a, b), my);
    let d = rotr8_4(xor4(d, a));
    let c = add4(c, d);
    let b = rotr7_4(xor4(b, c));
    proof { reveal(spec_g_tuple); }
    (a, b, c, d)
}

#[inline(always)]
fn round4(s: [[u32; 4]; 16], m: [[u32; 4]; 16]) -> (out: [[u32; 4]; 16])
    ensures forall |l: int| 0 <= l < 4 ==>
        lane4_seq16(out, l) == spec_round(lane4_seq16(s, l), lane4_seq16(m, l))
{
    let (s0, s4, s8, s12)  = g4(s[0], s[4], s[8],  s[12], m[0],  m[1]);
    let (s1, s5, s9, s13)  = g4(s[1], s[5], s[9],  s[13], m[2],  m[3]);
    let (s2, s6, s10, s14) = g4(s[2], s[6], s[10], s[14], m[4],  m[5]);
    let (s3, s7, s11, s15) = g4(s[3], s[7], s[11], s[15], m[6],  m[7]);

    let (s0, s5, s10, s15) = g4(s0, s5, s10, s15, m[8],  m[9]);
    let (s1, s6, s11, s12) = g4(s1, s6, s11, s12, m[10], m[11]);
    let (s2, s7, s8, s13)  = g4(s2, s7, s8,  s13, m[12], m[13]);
    let (s3, s4, s9, s14)  = g4(s3, s4, s9,  s14, m[14], m[15]);

    let out = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15];
    proof {
        reveal(spec_round);
        assert forall |l: int| 0 <= l < 4 implies
            lane4_seq16(out, l) == spec_round(lane4_seq16(s, l), lane4_seq16(m, l))
        by {
            assert(lane4_seq16(out, l) =~= spec_round(lane4_seq16(s, l), lane4_seq16(m, l)));
        }
    }
    out
}

#[inline(always)]
fn permute4(m: [[u32; 4]; 16]) -> (out: [[u32; 4]; 16])
    ensures forall |l: int| 0 <= l < 4 ==> lane4_seq16(out, l) == spec_permute(lane4_seq16(m, l))
{
    let out = [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
        m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8],
    ];
    proof {
        reveal(spec_permute);
        assert forall |l: int| 0 <= l < 4 implies
            lane4_seq16(out, l) == spec_permute(lane4_seq16(m, l))
        by {
            assert(lane4_seq16(out, l) =~= spec_permute(lane4_seq16(m, l)));
        }
    }
    out
}

#[inline(always)]
pub fn compress4_cv(
    cv: &[[u32; 4]; 8],
    m: &[[u32; 4]; 16],
    counter_lo: [u32; 4],
    counter_hi: [u32; 4],
    block_len: [u32; 4],
    flags: [u32; 4],
) -> (out: [[u32; 4]; 8])
    ensures forall |l: int| 0 <= l < 4 ==>
        lane4_seq8(out, l) == spec_compress8(
            lane4_seq8(*cv, l),
            lane4_seq16(*m, l),
            (counter_lo[l] as u64) | ((counter_hi[l] as u64) << 32u64),
            block_len[l],
            flags[l],
        )
{
    let s0: [[u32; 4]; 16] = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        [IV0; 4], [IV1; 4], [IV2; 4], [IV3; 4],
        counter_lo, counter_hi, block_len, flags,
    ];
    let m0 = *m;
    let s1 = round4(s0, m0); let m1 = permute4(m0);
    let s2 = round4(s1, m1); let m2 = permute4(m1);
    let s3 = round4(s2, m2); let m3 = permute4(m2);
    let s4 = round4(s3, m3); let m4 = permute4(m3);
    let s5 = round4(s4, m4); let m5 = permute4(m4);
    let s6 = round4(s5, m5); let m6 = permute4(m5);
    let s7 = round4(s6, m6);
    let out = [
        xor4(s7[0], s7[8]),
        xor4(s7[1], s7[9]),
        xor4(s7[2], s7[10]),
        xor4(s7[3], s7[11]),
        xor4(s7[4], s7[12]),
        xor4(s7[5], s7[13]),
        xor4(s7[6], s7[14]),
        xor4(s7[7], s7[15]),
    ];
    proof {
        assert forall |l: int| 0 <= l < 4 implies
            lane4_seq8(out, l) == spec_compress8(
                lane4_seq8(*cv, l),
                lane4_seq16(*m, l),
                (counter_lo[l] as u64) | ((counter_hi[l] as u64) << 32u64),
                block_len[l],
                flags[l],
            )
        by {
            lemma_pack_u64(counter_lo[l], counter_hi[l]);
            let ctr = (counter_lo[l] as u64) | ((counter_hi[l] as u64) << 32u64);
            let ss0 = seq![
                cv@[0][l], cv@[1][l], cv@[2][l], cv@[3][l],
                cv@[4][l], cv@[5][l], cv@[6][l], cv@[7][l],
                IV0, IV1, IV2, IV3,
                ctr as u32, (ctr >> 32u64) as u32, block_len[l], flags[l],
            ];
            assert(lane4_seq16(s0, l) =~= ss0);
            assert(lane4_seq16(m0, l) =~= lane4_seq16(*m, l));
            assert(lane4_seq16(s1, l) == spec_round(ss0, lane4_seq16(m0, l)));
            let mm1 = spec_permute(lane4_seq16(m0, l)); assert(lane4_seq16(m1, l) == mm1);
            let ss2 = spec_round(lane4_seq16(s1, l), mm1); assert(lane4_seq16(s2, l) == ss2);
            let mm2 = spec_permute(mm1); assert(lane4_seq16(m2, l) == mm2);
            let ss3 = spec_round(ss2, mm2); assert(lane4_seq16(s3, l) == ss3);
            let mm3 = spec_permute(mm2); assert(lane4_seq16(m3, l) == mm3);
            let ss4 = spec_round(ss3, mm3); assert(lane4_seq16(s4, l) == ss4);
            let mm4 = spec_permute(mm3); assert(lane4_seq16(m4, l) == mm4);
            let ss5 = spec_round(ss4, mm4); assert(lane4_seq16(s5, l) == ss5);
            let mm5 = spec_permute(mm4); assert(lane4_seq16(m5, l) == mm5);
            let ss6 = spec_round(ss5, mm5); assert(lane4_seq16(s6, l) == ss6);
            let mm6 = spec_permute(mm5); assert(lane4_seq16(m6, l) == mm6);
            let ss7 = spec_round(ss6, mm6); assert(lane4_seq16(s7, l) == ss7);
            reveal(spec_compress);
            reveal(spec_compress8);
            assert(lane4_seq8(out, l) =~= spec_compress8(
                lane4_seq8(*cv, l), lane4_seq16(*m, l), ctr, block_len[l], flags[l]
            ));
        }
    }
    out
}

#[inline(always)]
fn transpose_4x16(b0: [u32; 16], b1: [u32; 16], b2: [u32; 16], b3: [u32; 16]) -> (m: [[u32; 4]; 16])
    ensures
        lane4_seq16(m, 0) == b0@,
        lane4_seq16(m, 1) == b1@,
        lane4_seq16(m, 2) == b2@,
        lane4_seq16(m, 3) == b3@,
{
    let m: [[u32; 4]; 16] = [
        [b0[0], b1[0], b2[0], b3[0]],
        [b0[1], b1[1], b2[1], b3[1]],
        [b0[2], b1[2], b2[2], b3[2]],
        [b0[3], b1[3], b2[3], b3[3]],
        [b0[4], b1[4], b2[4], b3[4]],
        [b0[5], b1[5], b2[5], b3[5]],
        [b0[6], b1[6], b2[6], b3[6]],
        [b0[7], b1[7], b2[7], b3[7]],
        [b0[8], b1[8], b2[8], b3[8]],
        [b0[9], b1[9], b2[9], b3[9]],
        [b0[10], b1[10], b2[10], b3[10]],
        [b0[11], b1[11], b2[11], b3[11]],
        [b0[12], b1[12], b2[12], b3[12]],
        [b0[13], b1[13], b2[13], b3[13]],
        [b0[14], b1[14], b2[14], b3[14]],
        [b0[15], b1[15], b2[15], b3[15]],
    ];
    proof {
        assert(lane4_seq16(m, 0) =~= b0@);
        assert(lane4_seq16(m, 1) =~= b1@);
        assert(lane4_seq16(m, 2) =~= b2@);
        assert(lane4_seq16(m, 3) =~= b3@);
    }
    m
}

#[inline(always)]
fn load_4blocks_soa(data: &[u8], base_off: usize, block_off: usize) -> (m: [[u32; 4]; 16])
    requires
        base_off + 4096 <= data.len(),
        block_off + 64 <= 1024,
    ensures
        forall |l: int| 0 <= l < 4 ==>
            lane4_seq16(m, l) == spec_words16_from_bytes(
                data@.subrange((base_off + l * 1024 + block_off) as int, (base_off + l * 1024 + block_off + 64) as int)
            )
{
    let b0 = load_block_full(data, base_off + block_off);
    let b1 = load_block_full(data, base_off + 1024 + block_off);
    let b2 = load_block_full(data, base_off + 2048 + block_off);
    let b3 = load_block_full(data, base_off + 3072 + block_off);
    transpose_4x16(b0, b1, b2, b3)
}

pub fn hash_4chunks_soa(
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
            ).cv()
{
    let mut cv: [[u32; 4]; 8] = [
        [key[0]; 4], [key[1]; 4], [key[2]; 4], [key[3]; 4],
        [key[4]; 4], [key[5]; 4], [key[6]; 4], [key[7]; 4],
    ];
    let c0 = first_counter;
    let c1 = first_counter + 1;
    let c2 = first_counter + 2;
    let c3 = first_counter + 3;
    #[verifier::truncate]
    let l0 = c0 as u32;
    #[verifier::truncate]
    let l1 = c1 as u32;
    #[verifier::truncate]
    let l2 = c2 as u32;
    #[verifier::truncate]
    let l3 = c3 as u32;
    let counter_lo: [u32; 4] = [l0, l1, l2, l3];
    let counter_hi: [u32; 4] = [(c0 >> 32) as u32, (c1 >> 32) as u32, (c2 >> 32) as u32, (c3 >> 32) as u32];
    let blen: [u32; 4] = [64; 4];

    proof {
        assert forall |l: int| 0 <= l < 4 implies
            ((counter_lo[l] as u64) | ((counter_hi[l] as u64) << 32u64)) == (first_counter + l as u64) as u64
        by {
            let x = (first_counter + l as u64) as u64;
            assert(((x as u32) as u64) | (((x >> 32u64) as u32 as u64) << 32u64) == x) by (bit_vector);
        }
        assert forall |l: int| 0 <= l < 4 implies
            lane4_seq8(cv, l) == spec_chunk_step(
                key@,
                data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64,
                flags,
                0,
                16,
            )
        by {
            assert(lane4_seq8(cv, l) =~= key@);
        }
    }

    let mut b: usize = 0;
    while b < 15
        invariant
            0 <= b <= 15,
            base_off + 4096 <= data.len(),
            first_counter <= u64::MAX - 3,
            blen@ == seq![64u32, 64u32, 64u32, 64u32],
            forall |l: int| 0 <= l < 4 ==>
                ((counter_lo[l] as u64) | ((counter_hi[l] as u64) << 32u64)) == (first_counter + l as u64) as u64,
            forall |l: int| 0 <= l < 4 ==>
                lane4_seq8(cv, l) == spec_chunk_step(
                    key@,
                    data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                    (first_counter + l as u64) as u64,
                    flags,
                    b as nat,
                    16,
                ),
        decreases 15 - b
    {
        let m = load_4blocks_soa(data, base_off, b * 64);
        let bf: u32 = flags | (if b == 0 { CHUNK_START } else { 0 });
        let fvec: [u32; 4] = [bf; 4];
        cv = compress4_cv(&cv, &m, counter_lo, counter_hi, blen, fvec);
        proof {
            assert forall |l: int| 0 <= l < 4 implies
                lane4_seq8(cv, l) == spec_chunk_step(
                    key@,
                    data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                    (first_counter + l as u64) as u64,
                    flags,
                    (b + 1) as nat,
                    16,
                )
            by {
                let ch = data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int);
                let blk = ch.subrange((b * 64) as int, (b * 64 + 64) as int);
                let blk_direct = data@.subrange((base_off + l * 1024 + b * 64) as int, (base_off + l * 1024 + b * 64 + 64) as int);
                assert(blk =~= blk_direct);
                assert(fvec[l] == (flags | (if b == 0 { CHUNK_START } else { 0u32 })));
                assert(blen[l] == 64u32);
            }
        }
        b += 1;
    }
    let m_last = load_4blocks_soa(data, base_off, 15 * 64);
    let f_last: [u32; 4] = [flags | CHUNK_END; 4];
    cv = compress4_cv(&cv, &m_last, counter_lo, counter_hi, blen, f_last);
    let cvs: [[u32; 8]; 4] = [
        [cv[0][0], cv[1][0], cv[2][0], cv[3][0], cv[4][0], cv[5][0], cv[6][0], cv[7][0]],
        [cv[0][1], cv[1][1], cv[2][1], cv[3][1], cv[4][1], cv[5][1], cv[6][1], cv[7][1]],
        [cv[0][2], cv[1][2], cv[2][2], cv[3][2], cv[4][2], cv[5][2], cv[6][2], cv[7][2]],
        [cv[0][3], cv[1][3], cv[2][3], cv[3][3], cv[4][3], cv[5][3], cv[6][3], cv[7][3]],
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
            assert(f_last[l] == (flags | CHUNK_END));
            assert(blen[l] == 64u32);
            assert(cvs[l]@ =~= lane4_seq8(cv, l));
            let c_l = (first_counter + l as u64) as u64;
            let cv15 = spec_chunk_step(key@, ch, c_l, flags, 15, 16);
            assert((flags | 0u32 | CHUNK_END) == (flags | CHUNK_END)) by (bit_vector);
            assert(spec_chunk_output(key@, ch, c_l, flags).cv()
                == spec_compress8(cv15, spec_words16_from_bytes(blk), c_l, 64u32, flags | CHUNK_END));
        }
    }
    cvs
}

} // verus!
