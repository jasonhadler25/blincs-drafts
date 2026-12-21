use vstd::prelude::*;
use crate::spec::*;
use crate::kernels::*;
use crate::neon2_xar::*;

verus! {

// ─────────────────────────────────────────────────────────────────────────────
// True intra-round heterogeneous dual-pipe kernel (zero `.S` files!):
//   • Lanes 0, 1: AArch64 NEON + SHA-3 `xar.2d` (`U64x2` dup layout, vector regs)
//   • Lane 2:     Scalar integer ALU (`[u32; 16]`, GP regs)
//   • Lane 3:     Scalar integer ALU (`[u32; 16]`, GP regs)
// All 4 chunks advance together inside every quarter-round so Apple M6's wide
// integer ALUs and FP/SIMD+SHA3 units execute concurrently with disjoint regfiles!
// ─────────────────────────────────────────────────────────────────────────────

#[inline(always)]
fn g_s(a: u32, b: u32, c: u32, d: u32, mx: u32, my: u32) -> (res: (u32, u32, u32, u32))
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
fn g_x(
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
fn perm_x(m: [U64x2; 16]) -> (out: [U64x2; 16])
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

#[inline(always)]
fn perm_s(m: [u32; 16]) -> (out: [u32; 16])
    ensures out@ == spec_permute(m@)
{
    let out = [
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
        m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8],
    ];
    proof { reveal(spec_permute); assert(out@ =~= spec_permute(m@)); }
    out
}

#[inline(always)]
fn round_xar2_2s(
    sx: [U64x2; 16], mx: [U64x2; 16],
    sa: [u32; 16],   ma: [u32; 16],
    sb: [u32; 16],   mb: [u32; 16],
) -> (res: ([U64x2; 16], [u32; 16], [u32; 16]))
    requires
        forall |i: int| 0 <= i < 16 ==> sx[i]@.len() == 2,
        forall |i: int| 0 <= i < 16 ==> mx[i]@.len() == 2,
    ensures
        forall |i: int| 0 <= i < 16 ==> res.0[i]@.len() == 2,
        forall |l: int| 0 <= l < 2 ==> x2_seq16(res.0, l) == spec_round(x2_seq16(sx, l), x2_seq16(mx, l)),
        res.1@ == spec_round(sa@, ma@),
        res.2@ == spec_round(sb@, mb@),
{
    // Interleave column quarter-rounds across NEON+XAR (lanes 0,1) and two scalar lanes (2,3)
    let (x0, x4, x8, x12)   = g_x(sx[0], sx[4], sx[8],  sx[12], mx[0],  mx[1]);
    let (a0, a4, a8, a12)   = g_s(sa[0], sa[4], sa[8],  sa[12], ma[0],  ma[1]);
    let (b0, b4, b8, b12)   = g_s(sb[0], sb[4], sb[8],  sb[12], mb[0],  mb[1]);

    let (x1, x5, x9, x13)   = g_x(sx[1], sx[5], sx[9],  sx[13], mx[2],  mx[3]);
    let (a1, a5, a9, a13)   = g_s(sa[1], sa[5], sa[9],  sa[13], ma[2],  ma[3]);
    let (b1, b5, b9, b13)   = g_s(sb[1], sb[5], sb[9],  sb[13], mb[2],  mb[3]);

    let (x2, x6, x10, x14)  = g_x(sx[2], sx[6], sx[10], sx[14], mx[4],  mx[5]);
    let (a2, a6, a10, a14)  = g_s(sa[2], sa[6], sa[10], sa[14], ma[4],  ma[5]);
    let (b2, b6, b10, b14)  = g_s(sb[2], sb[6], sb[10], sb[14], mb[4],  mb[5]);

    let (x3, x7, x11, x15)  = g_x(sx[3], sx[7], sx[11], sx[15], mx[6],  mx[7]);
    let (a3, a7, a11, a15)  = g_s(sa[3], sa[7], sa[11], sa[15], ma[6],  ma[7]);
    let (b3, b7, b11, b15)  = g_s(sb[3], sb[7], sb[11], sb[15], mb[6],  mb[7]);

    // Diagonal quarter-rounds
    let (x0, x5, x10, x15)  = g_x(x0, x5, x10, x15, mx[8],  mx[9]);
    let (a0, a5, a10, a15)  = g_s(a0, a5, a10, a15, ma[8],  ma[9]);
    let (b0, b5, b10, b15)  = g_s(b0, b5, b10, b15, mb[8],  mb[9]);

    let (x1, x6, x11, x12)  = g_x(x1, x6, x11, x12, mx[10], mx[11]);
    let (a1, a6, a11, a12)  = g_s(a1, a6, a11, a12, ma[10], ma[11]);
    let (b1, b6, b11, b12)  = g_s(b1, b6, b11, b12, mb[10], mb[11]);

    let (x2, x7, x8, x13)   = g_x(x2, x7, x8,  x13, mx[12], mx[13]);
    let (a2, a7, a8, a13)   = g_s(a2, a7, a8,  a13, ma[12], ma[13]);
    let (b2, b7, b8, b13)   = g_s(b2, b7, b8,  b13, mb[12], mb[13]);

    let (x3, x4, x9, x14)   = g_x(x3, x4, x9,  x14, mx[14], mx[15]);
    let (a3, a4, a9, a14)   = g_s(a3, a4, a9,  a14, ma[14], ma[15]);
    let (b3, b4, b9, b14)   = g_s(b3, b4, b9,  b14, mb[14], mb[15]);

    let ox = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15];
    let oa = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15];
    let ob = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15];
    proof {
        reveal(spec_round);
        assert forall |l: int| 0 <= l < 2 implies
            x2_seq16(ox, l) == spec_round(x2_seq16(sx, l), x2_seq16(mx, l))
        by { assert(x2_seq16(ox, l) =~= spec_round(x2_seq16(sx, l), x2_seq16(mx, l))); }
        assert(oa@ =~= spec_round(sa@, ma@));
        assert(ob@ =~= spec_round(sb@, mb@));
    }
    (ox, oa, ob)
}

proof fn lemma_pack_u64_h(lo: u32, hi: u32)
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
fn compress_xar2_2s(
    cvx: &[U64x2; 8], mx: &[U64x2; 16], cx_lo: U64x2, cx_hi: U64x2,
    cva: &[u32; 8],   ma: &[u32; 16],   ca: u64,
    cvb: &[u32; 8],   mb: &[u32; 16],   cb: u64,
    block_len: u32,   flags: u32,
) -> (res: ([U64x2; 8], [u32; 8], [u32; 8]))
    requires
        forall |i: int| 0 <= i < 8 ==> cvx[i]@.len() == 2,
        forall |i: int| 0 <= i < 16 ==> mx[i]@.len() == 2,
        cx_lo@.len() == 2, cx_hi@.len() == 2,
    ensures
        forall |i: int| 0 <= i < 8 ==> res.0[i]@.len() == 2,
        forall |l: int| 0 <= l < 2 ==>
            x2_seq8(res.0, l) == spec_compress8(
                x2_seq8(*cvx, l), x2_seq16(*mx, l),
                (cx_lo@[l] as u64) | ((cx_hi@[l] as u64) << 32u64),
                block_len, flags,
            ),
        res.1@ == spec_compress8(cva@, ma@, ca, block_len, flags),
        res.2@ == spec_compress8(cvb@, mb@, cb, block_len, flags),
{
    let bl = xdup(block_len);
    let fl = xdup(flags);
    let sx0: [U64x2; 16] = [
        cvx[0], cvx[1], cvx[2], cvx[3], cvx[4], cvx[5], cvx[6], cvx[7],
        xdup(IV0), xdup(IV1), xdup(IV2), xdup(IV3),
        cx_lo, cx_hi, bl, fl,
    ];
    let sa0 = [
        cva[0], cva[1], cva[2], cva[3], cva[4], cva[5], cva[6], cva[7],
        IV0, IV1, IV2, IV3,
        ca as u32, (ca >> 32) as u32, block_len, flags,
    ];
    let sb0 = [
        cvb[0], cvb[1], cvb[2], cvb[3], cvb[4], cvb[5], cvb[6], cvb[7],
        IV0, IV1, IV2, IV3,
        cb as u32, (cb >> 32) as u32, block_len, flags,
    ];
    let mx0 = *mx; let ma0 = *ma; let mb0 = *mb;
    let (sx1, sa1, sb1) = round_xar2_2s(sx0, mx0, sa0, ma0, sb0, mb0);
    let mx1 = perm_x(mx0); let ma1 = perm_s(ma0); let mb1 = perm_s(mb0);
    let (sx2, sa2, sb2) = round_xar2_2s(sx1, mx1, sa1, ma1, sb1, mb1);
    let mx2 = perm_x(mx1); let ma2 = perm_s(ma1); let mb2 = perm_s(mb1);
    let (sx3, sa3, sb3) = round_xar2_2s(sx2, mx2, sa2, ma2, sb2, mb2);
    let mx3 = perm_x(mx2); let ma3 = perm_s(ma2); let mb3 = perm_s(mb2);
    let (sx4, sa4, sb4) = round_xar2_2s(sx3, mx3, sa3, ma3, sb3, mb3);
    let mx4 = perm_x(mx3); let ma4 = perm_s(ma3); let mb4 = perm_s(mb3);
    let (sx5, sa5, sb5) = round_xar2_2s(sx4, mx4, sa4, ma4, sb4, mb4);
    let mx5 = perm_x(mx4); let ma5 = perm_s(ma4); let mb5 = perm_s(mb4);
    let (sx6, sa6, sb6) = round_xar2_2s(sx5, mx5, sa5, ma5, sb5, mb5);
    let mx6 = perm_x(mx5); let ma6 = perm_s(ma5); let mb6 = perm_s(mb5);
    let (sx7, sa7, sb7) = round_xar2_2s(sx6, mx6, sa6, ma6, sb6, mb6);

    let ox = [
        xxor(sx7[0], sx7[8]),  xxor(sx7[1], sx7[9]),  xxor(sx7[2], sx7[10]), xxor(sx7[3], sx7[11]),
        xxor(sx7[4], sx7[12]), xxor(sx7[5], sx7[13]), xxor(sx7[6], sx7[14]), xxor(sx7[7], sx7[15]),
    ];
    let oa = [
        sa7[0] ^ sa7[8],  sa7[1] ^ sa7[9],  sa7[2] ^ sa7[10], sa7[3] ^ sa7[11],
        sa7[4] ^ sa7[12], sa7[5] ^ sa7[13], sa7[6] ^ sa7[14], sa7[7] ^ sa7[15],
    ];
    let ob = [
        sb7[0] ^ sb7[8],  sb7[1] ^ sb7[9],  sb7[2] ^ sb7[10], sb7[3] ^ sb7[11],
        sb7[4] ^ sb7[12], sb7[5] ^ sb7[13], sb7[6] ^ sb7[14], sb7[7] ^ sb7[15],
    ];
    proof {
        reveal(spec_compress);
        reveal(spec_compress8);
        assert forall |l: int| 0 <= l < 2 implies
            x2_seq8(ox, l) == spec_compress8(
                x2_seq8(*cvx, l), x2_seq16(*mx, l),
                (cx_lo@[l] as u64) | ((cx_hi@[l] as u64) << 32u64),
                block_len, flags,
            )
        by {
            lemma_pack_u64_h(cx_lo@[l], cx_hi@[l]);
            let ctr = (cx_lo@[l] as u64) | ((cx_hi@[l] as u64) << 32u64);
            let ss0 = seq![
                cvx@[0]@[l], cvx@[1]@[l], cvx@[2]@[l], cvx@[3]@[l],
                cvx@[4]@[l], cvx@[5]@[l], cvx@[6]@[l], cvx@[7]@[l],
                IV0, IV1, IV2, IV3, ctr as u32, (ctr >> 32u64) as u32, block_len, flags,
            ];
            assert(x2_seq16(sx0, l) =~= ss0);
            assert(x2_seq16(mx0, l) =~= x2_seq16(*mx, l));
            let mm1 = spec_permute(x2_seq16(mx0, l)); assert(x2_seq16(mx1, l) == mm1);
            let ss2 = spec_round(x2_seq16(sx1, l), mm1); assert(x2_seq16(sx2, l) == ss2);
            let mm2 = spec_permute(mm1); assert(x2_seq16(mx2, l) == mm2);
            let ss3 = spec_round(ss2, mm2); assert(x2_seq16(sx3, l) == ss3);
            let mm3 = spec_permute(mm2); assert(x2_seq16(mx3, l) == mm3);
            let ss4 = spec_round(ss3, mm3); assert(x2_seq16(sx4, l) == ss4);
            let mm4 = spec_permute(mm3); assert(x2_seq16(mx4, l) == mm4);
            let ss5 = spec_round(ss4, mm4); assert(x2_seq16(sx5, l) == ss5);
            let mm5 = spec_permute(mm4); assert(x2_seq16(mx5, l) == mm5);
            let ss6 = spec_round(ss5, mm5); assert(x2_seq16(sx6, l) == ss6);
            let mm6 = spec_permute(mm5); assert(x2_seq16(mx6, l) == mm6);
            let ss7 = spec_round(ss6, mm6); assert(x2_seq16(sx7, l) == ss7);
            assert(x2_seq8(ox, l) =~= spec_compress8(x2_seq8(*cvx, l), x2_seq16(*mx, l), ctr, block_len, flags));
        }
        assert(oa@ =~= spec_compress8(cva@, ma@, ca, block_len, flags));
        assert(ob@ =~= spec_compress8(cvb@, mb@, cb, block_len, flags));
    }
    (ox, oa, ob)
}

pub fn hash_4chunks_xar2_2s(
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
    let mut cvx: [U64x2; 8] = [
        xdup(key[0]), xdup(key[1]), xdup(key[2]), xdup(key[3]),
        xdup(key[4]), xdup(key[5]), xdup(key[6]), xdup(key[7]),
    ];
    let mut cva: [u32; 8] = *key;
    let mut cvb: [u32; 8] = *key;
    let c0 = first_counter;
    let c1 = first_counter + 1;
    let c2 = first_counter + 2;
    let c3 = first_counter + 3;
    #[verifier::truncate] let l0 = c0 as u32;
    #[verifier::truncate] let l1 = c1 as u32;
    let cx_lo = xpack(l0, l1);
    let cx_hi = xpack((c0 >> 32) as u32, (c1 >> 32) as u32);
    proof {
        lemma_pack_u64_h(cx_lo@[0], cx_hi@[0]);
        lemma_pack_u64_h(cx_lo@[1], cx_hi@[1]);
        assert forall |l: int| 0 <= l < 2 implies
            ((cx_lo@[l] as u64) | ((cx_hi@[l] as u64) << 32u64)) == (first_counter + l as u64) as u64
        by {
            let x = (first_counter + l as u64) as u64;
            assert(((x as u32) as u64) | (((x >> 32u64) as u32 as u64) << 32u64) == x) by (bit_vector);
        }
        assert(x2_seq8(cvx, 0) =~= key@);
        assert(x2_seq8(cvx, 1) =~= key@);
    }
    let mut b: usize = 0;
    while b < 15
        invariant
            0 <= b <= 15,
            base_off + 4096 <= data.len(),
            first_counter <= u64::MAX - 3,
            forall |i: int| 0 <= i < 8 ==> cvx[i]@.len() == 2,
            cx_lo@.len() == 2, cx_hi@.len() == 2,
            forall |l: int| 0 <= l < 2 ==>
                ((cx_lo@[l] as u64) | ((cx_hi@[l] as u64) << 32u64)) == (first_counter + l as u64) as u64,
            forall |l: int| 0 <= l < 2 ==>
                x2_seq8(cvx, l) == spec_chunk_step(
                    key@, data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                    (first_counter + l as u64) as u64, flags, b as nat, 16,
                ),
            cva@ == spec_chunk_step(
                key@, data@.subrange((base_off + 2048) as int, (base_off + 3072) as int),
                c2, flags, b as nat, 16,
            ),
            cvb@ == spec_chunk_step(
                key@, data@.subrange((base_off + 3072) as int, (base_off + 4096) as int),
                c3, flags, b as nat, 16,
            ),
        decreases 15 - b
    {
        let bf: u32 = flags | (if b == 0 { CHUNK_START } else { 0 });
        let mx = load_2blocks_xar(data, base_off, b * 64);
        let ma = load_block_full(data, base_off + 2048 + b * 64);
        let mb = load_block_full(data, base_off + 3072 + b * 64);
        let (nx, na, nb) = compress_xar2_2s(&cvx, &mx, cx_lo, cx_hi, &cva, &ma, c2, &cvb, &mb, c3, 64, bf);
        cvx = nx; cva = na; cvb = nb;
        proof {
            assert forall |l: int| 0 <= l < 2 implies
                x2_seq8(cvx, l) == spec_chunk_step(
                    key@, data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                    (first_counter + l as u64) as u64, flags, (b + 1) as nat, 16,
                )
            by {
                let ch = data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int);
                assert(ch.subrange((b * 64) as int, (b * 64 + 64) as int)
                    =~= data@.subrange((base_off + l * 1024 + b * 64) as int, (base_off + l * 1024 + b * 64 + 64) as int));
            }
            let ch2 = data@.subrange((base_off + 2048) as int, (base_off + 3072) as int);
            assert(ch2.subrange((b * 64) as int, (b * 64 + 64) as int)
                =~= data@.subrange((base_off + 2048 + b * 64) as int, (base_off + 2048 + b * 64 + 64) as int));
            let ch3 = data@.subrange((base_off + 3072) as int, (base_off + 4096) as int);
            assert(ch3.subrange((b * 64) as int, (b * 64 + 64) as int)
                =~= data@.subrange((base_off + 3072 + b * 64) as int, (base_off + 3072 + b * 64 + 64) as int));
        }
        b += 1;
    }
    let f_end: u32 = flags | CHUNK_END;
    let mx_l = load_2blocks_xar(data, base_off, 15 * 64);
    let ma_l = load_block_full(data, base_off + 2048 + 15 * 64);
    let mb_l = load_block_full(data, base_off + 3072 + 15 * 64);
    let (nx, na, nb) = compress_xar2_2s(&cvx, &mx_l, cx_lo, cx_hi, &cva, &ma_l, c2, &cvb, &mb_l, c3, 64, f_end);
    let w0 = xstore(nx[0]); let w1 = xstore(nx[1]); let w2 = xstore(nx[2]); let w3 = xstore(nx[3]);
    let w4 = xstore(nx[4]); let w5 = xstore(nx[5]); let w6 = xstore(nx[6]); let w7 = xstore(nx[7]);
    let cvs: [[u32; 8]; 4] = [
        [w0[0], w1[0], w2[0], w3[0], w4[0], w5[0], w6[0], w7[0]],
        [w0[1], w1[1], w2[1], w3[1], w4[1], w5[1], w6[1], w7[1]],
        na,
        nb,
    ];
    proof {
        assert((flags | 0u32 | CHUNK_END) == (flags | CHUNK_END)) by (bit_vector);
        assert forall |l: int| 0 <= l < 2 implies
            cvs[l]@ == spec_chunk_output(
                key@, data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64, flags,
            ).cv()
        by {
            let ch = data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int);
            assert(ch.len() == 1024);
            assert(ch.subrange(15int * 64int, 1024int)
                =~= data@.subrange((base_off + l * 1024 + 15 * 64) as int, (base_off + l * 1024 + 1024) as int));
            assert(cvs[l]@ =~= x2_seq8(nx, l));
        }
        let ch2 = data@.subrange((base_off + 2048) as int, (base_off + 3072) as int);
        assert(ch2.len() == 1024);
        assert(ch2.subrange(15int * 64int, 1024int) =~= data@.subrange((base_off + 2048 + 15 * 64) as int, (base_off + 3072) as int));
        let ch3 = data@.subrange((base_off + 3072) as int, (base_off + 4096) as int);
        assert(ch3.len() == 1024);
        assert(ch3.subrange(15int * 64int, 1024int) =~= data@.subrange((base_off + 3072 + 15 * 64) as int, (base_off + 4096) as int));
    }
    cvs
}

} // verus!
