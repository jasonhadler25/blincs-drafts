use vstd::prelude::*;
use crate::spec::*;
use crate::kernels::*;
use crate::neon4::*;
use crate::neon2_xar::*;

verus! {

// ─────────────────────────────────────────────────────────────────────────────
// Dual-pipe hybrid: 4 chunks on NEON (`U32x4`) interleaved block-by-block with
// 1 chunk on scalar integer ALUs (`[u32; 16]`) — separate execution units and
// register files on Apple Silicon (same idea as `blake3_neon_hybrid_aarch64.S`)!
// ─────────────────────────────────────────────────────────────────────────────

pub fn hash_5chunks_hybrid(
    key: &[u32; 8],
    data: &[u8],
    base_off: usize,
    first_counter: u64,
    flags: u32,
) -> (cvs: [[u32; 8]; 5])
    requires
        base_off + 5120 <= data.len(),
        first_counter <= u64::MAX - 4,
    ensures
        forall |l: int| 0 <= l < 5 ==>
            cvs[l]@ == spec_chunk_output(
                key@,
                data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64,
                flags,
            ).cv(),
{
    let mut cv_n: [U32x4; 8] = [
        vdup4(key[0]), vdup4(key[1]), vdup4(key[2]), vdup4(key[3]),
        vdup4(key[4]), vdup4(key[5]), vdup4(key[6]), vdup4(key[7]),
    ];
    let mut cv_s: [u32; 8] = *key;
    let c0 = first_counter;
    let c1 = first_counter + 1;
    let c2 = first_counter + 2;
    let c3 = first_counter + 3;
    let c4 = first_counter + 4;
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
            n4_seq8(cv_n, l) == spec_chunk_step(
                key@,
                data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64,
                flags, 0, 16,
            )
        by { assert(n4_seq8(cv_n, l) =~= key@); }
    }
    let mut b: usize = 0;
    while b < 15
        invariant
            0 <= b <= 15,
            base_off + 5120 <= data.len(),
            first_counter <= u64::MAX - 4,
            forall |i: int| 0 <= i < 8 ==> cv_n[i]@.len() == 4,
            counter_lo@.len() == 4, counter_hi@.len() == 4, blen@.len() == 4,
            forall |l: int| 0 <= l < 4 ==> blen@[l] == 64u32,
            forall |l: int| 0 <= l < 4 ==>
                ((counter_lo@[l] as u64) | ((counter_hi@[l] as u64) << 32u64)) == (first_counter + l as u64) as u64,
            forall |l: int| 0 <= l < 4 ==>
                n4_seq8(cv_n, l) == spec_chunk_step(
                    key@,
                    data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                    (first_counter + l as u64) as u64,
                    flags, b as nat, 16,
                ),
            cv_s@ == spec_chunk_step(
                key@,
                data@.subrange((base_off + 4096) as int, (base_off + 5120) as int),
                c4, flags, b as nat, 16,
            ),
        decreases 15 - b
    {
        let bf: u32 = flags | (if b == 0 { CHUNK_START } else { 0 });
        let fvec = vdup4(bf);
        let mn = load_4blocks_neon(data, base_off, b * 64);
        let ms = load_block_full(data, base_off + 4096 + b * 64);
        cv_n = compress4_neon_cv(&cv_n, &mn, counter_lo, counter_hi, blen, fvec);
        cv_s = compress8_scalar(&cv_s, &ms, c4, 64, bf);
        proof {
            assert forall |l: int| 0 <= l < 4 implies
                n4_seq8(cv_n, l) == spec_chunk_step(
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
            let ch4 = data@.subrange((base_off + 4096) as int, (base_off + 5120) as int);
            assert(ch4.subrange((b * 64) as int, (b * 64 + 64) as int)
                =~= data@.subrange((base_off + 4096 + b * 64) as int, (base_off + 4096 + b * 64 + 64) as int));
        }
        b += 1;
    }
    let f_end: u32 = flags | CHUNK_END;
    let mn_last = load_4blocks_neon(data, base_off, 15 * 64);
    let ms_last = load_block_full(data, base_off + 4096 + 15 * 64);
    cv_n = compress4_neon_cv(&cv_n, &mn_last, counter_lo, counter_hi, blen, vdup4(f_end));
    cv_s = compress8_scalar(&cv_s, &ms_last, c4, 64, f_end);
    let w0 = vstore_words4(cv_n[0]); let w1 = vstore_words4(cv_n[1]);
    let w2 = vstore_words4(cv_n[2]); let w3 = vstore_words4(cv_n[3]);
    let w4 = vstore_words4(cv_n[4]); let w5 = vstore_words4(cv_n[5]);
    let w6 = vstore_words4(cv_n[6]); let w7 = vstore_words4(cv_n[7]);
    let cvs: [[u32; 8]; 5] = [
        [w0[0], w1[0], w2[0], w3[0], w4[0], w5[0], w6[0], w7[0]],
        [w0[1], w1[1], w2[1], w3[1], w4[1], w5[1], w6[1], w7[1]],
        [w0[2], w1[2], w2[2], w3[2], w4[2], w5[2], w6[2], w7[2]],
        [w0[3], w1[3], w2[3], w3[3], w4[3], w5[3], w6[3], w7[3]],
        cv_s,
    ];
    proof {
        assert((flags | 0u32 | CHUNK_END) == (flags | CHUNK_END)) by (bit_vector);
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
            assert(ch.subrange(15int * 64int, 1024int)
                =~= data@.subrange((base_off + l * 1024 + 15 * 64) as int, (base_off + l * 1024 + 1024) as int));
            assert(cvs[l]@ =~= n4_seq8(cv_n, l));
        }
        let ch4 = data@.subrange((base_off + 4096) as int, (base_off + 5120) as int);
        assert(ch4.len() == 1024);
        assert(ch4.subrange(15int * 64int, 1024int)
            =~= data@.subrange((base_off + 4096 + 15 * 64) as int, (base_off + 5120) as int));
    }
    cvs
}

// ─────────────────────────────────────────────────────────────────────────────
// Triple-pipe hybrid: 2 chunks on NEON+XAR (`U64x2`) + 1 chunk on scalar ALUs
// (3 chunks/pass — stays well inside Apple M6's 32 vector + 31 scalar regs!)
// ─────────────────────────────────────────────────────────────────────────────

pub fn hash_3chunks_xar_hybrid(
    key: &[u32; 8],
    data: &[u8],
    base_off: usize,
    first_counter: u64,
    flags: u32,
) -> (cvs: [[u32; 8]; 3])
    requires
        base_off + 3072 <= data.len(),
        first_counter <= u64::MAX - 2,
    ensures
        forall |l: int| 0 <= l < 3 ==>
            cvs[l]@ == spec_chunk_output(
                key@,
                data@.subrange((base_off + l * 1024) as int, (base_off + (l + 1) * 1024) as int),
                (first_counter + l as u64) as u64,
                flags,
            ).cv(),
{
    let x = hash_2chunks_xar(key, data, base_off, first_counter, flags);
    let s = crate::tree::chunk_output(key, data, base_off + 2048, 1024, first_counter + 2, flags).cv();
    proof {
        assert(data@.subrange((base_off + 2048) as int, (base_off + 3072) as int)
            =~= data@.subrange((base_off + 2 * 1024) as int, (base_off + 3 * 1024) as int));
    }
    [x[0], x[1], s]
}

} // verus!
