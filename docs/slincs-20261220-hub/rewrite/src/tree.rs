use vstd::prelude::*;
use crate::spec::*;
use crate::kernels::*;
use crate::simd4::*;
use crate::neon4::*;

verus! {

pub struct Output {
    pub input_cv: [u32; 8],
    pub block_words: [u32; 16],
    pub counter: u64,
    pub block_len: u32,
    pub flags: u32,
}

impl Output {
    pub open spec fn spec_view(&self) -> SpecOutput {
        SpecOutput {
            input_cv: self.input_cv@,
            block_words: self.block_words@,
            counter: self.counter,
            block_len: self.block_len,
            flags: self.flags,
        }
    }

    pub fn cv(&self) -> (r: [u32; 8])
        ensures r@ == self.spec_view().cv()
    {
        compress8_scalar(&self.input_cv, &self.block_words, self.counter, self.block_len, self.flags)
    }

    pub fn root_words(&self) -> (r: [u32; 8])
        ensures r@ == self.spec_view().root_words()
    {
        compress8_scalar(&self.input_cv, &self.block_words, 0, self.block_len, self.flags | ROOT)
    }

    pub fn root_bytes(&self) -> (r: [u8; 32])
        ensures r@ == self.spec_view().root_bytes()
    {
        let w = self.root_words();
        words8_to_bytes(&w)
    }

    pub fn root_block_bytes(&self, out_block_counter: u64) -> (r: [u8; 64])
        ensures r@ == self.spec_view().root_block_bytes(out_block_counter)
    {
        let w = compress_scalar(&self.input_cv, &self.block_words, out_block_counter, self.block_len, self.flags | ROOT);
        words16_to_bytes(&w)
    }

    pub fn fill_xof(&self, out: &mut [u8])
        requires old(out).len() as u64 <= 0x1_0000_0000_0000u64 // safely avoids u64 block counter overflow
        ensures
            final(out).len() == old(out).len(),
            forall |k: int| 0 <= k < final(out).len() ==>
                final(out)@[k] == self.spec_view().root_block_bytes((k / 64) as u64)[k % 64],
    {
        let n = out.len();
        let mut off: usize = 0;
        let mut blk: u64 = 0;
        while off < n
            invariant
                0 <= off <= n,
                n == old(out).len(),
                out.len() == n,
                off % 64 == 0 || off == n,
                blk == (off / 64) as u64,
                n as u64 <= 0x1_0000_0000_0000u64,
                forall |k: int| 0 <= k < off as int ==>
                    out@[k] == self.spec_view().root_block_bytes((k / 64) as u64)[k % 64],
            decreases n - off
        {
            let b = self.root_block_bytes(blk);
            let take = if n - off < 64 { n - off } else { 64 };
            let mut j: usize = 0;
            while j < take
                invariant
                    0 <= j <= take <= 64,
                    off + take <= n,
                    out.len() == n,
                    off % 64 == 0,
                    blk == (off / 64) as u64,
                    b@ == self.spec_view().root_block_bytes(blk),
                    forall |k: int| 0 <= k < (off + j) as int ==>
                        out@[k] == self.spec_view().root_block_bytes((k / 64) as u64)[k % 64],
                decreases take - j
            {
                out[off + j] = b[j];
                proof {
                    let k = (off + j) as int;
                    assert(k / 64 == blk as int);
                    assert(k % 64 == j as int);
                }
                j += 1;
            }
            off += take;
            if take == 64 {
                blk += 1;
            }
        }
    }
}

pub fn parent_output(left: &[u32; 8], right: &[u32; 8], key: &[u32; 8], flags: u32) -> (out: Output)
    ensures out.spec_view() == spec_parent_output(left@, right@, key@, flags)
{
    let bw: [u32; 16] = [
        left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
        right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7],
    ];
    proof {
        assert(bw@ =~= spec_parent_block(left@, right@));
    }
    Output {
        input_cv: *key,
        block_words: bw,
        counter: 0,
        block_len: 64,
        flags: flags | PARENT,
    }
}

pub fn chunk_output(
    key: &[u32; 8],
    data: &[u8],
    off: usize,
    len: usize,
    chunk_counter: u64,
    flags: u32,
) -> (out: Output)
    requires
        off + len <= data.len(),
        len <= 1024,
    ensures
        out.spec_view() == spec_chunk_output(
            key@,
            data@.subrange(off as int, (off + len) as int),
            chunk_counter,
            flags,
        )
{
    let ghost ch = data@.subrange(off as int, (off + len) as int);
    let mut cv = *key;
    let n_blocks: usize = if len <= 64 { 1 } else { (len + 63) / 64 };
    let last_idx = n_blocks - 1;
    let mut b: usize = 0;
    while b < last_idx
        invariant
            0 <= b <= last_idx,
            n_blocks as nat == (if len <= 64 { 1nat } else { ((len as nat + 63) / 64) as nat }),
            last_idx == n_blocks - 1,
            off + len <= data.len(),
            len <= 1024,
            ch == data@.subrange(off as int, (off + len) as int),
            b * 64 <= len,
            cv@ == spec_chunk_step(key@, ch, chunk_counter, flags, b as nat, n_blocks as nat),
        decreases last_idx - b
    {
        let m = load_block_full(data, off + b * 64);
        let bf: u32 = flags | (if b == 0 { CHUNK_START } else { 0 });
        cv = compress8_scalar(&cv, &m, chunk_counter, 64, bf);
        proof {
            assert(ch.subrange((b * 64) as int, (b * 64 + 64) as int)
                =~= data@.subrange((off + b * 64) as int, (off + b * 64 + 64) as int));
        }
        b += 1;
    }
    let last_off = last_idx * 64;
    let last_len = len - last_off;
    let last_slice = vstd::slice::slice_subrange(data, off + last_off, off + len);
    let last_words = load_block_partial(last_slice);
    let bf_last: u32 = flags | (if last_idx == 0 { CHUNK_START } else { 0 }) | CHUNK_END;
    proof {
        assert(last_slice@ =~= ch.subrange(last_off as int, len as int));
    }
    Output {
        input_cv: cv,
        block_words: last_words,
        counter: chunk_counter,
        block_len: last_len as u32,
        flags: bf_last,
    }
}

pub proof fn lemma_pow2_lt_bounds(n: nat)
    requires n >= 2
    ensures
        1 <= spec_left_len_pow2(n),
        spec_left_len_pow2(n) < n,
    decreases n
{
    if n <= 2 {
    } else {
        let half_n = ((n + 1) / 2) as nat;
        lemma_pow2_lt_bounds(half_n);
    }
}

pub fn left_len_pow2(n: usize) -> (r: usize)
    requires n >= 2
    ensures
        r as nat == spec_left_len_pow2(n as nat),
        1 <= r,
        r < n,
    decreases n
{
    if n <= 2 {
        1
    } else {
        let half = left_len_pow2(n / 2 + n % 2);
        proof { lemma_pow2_lt_bounds(n as nat); }
        half * 2
    }
}

// 4-chunk SoA fast path returning exact Output for a 4096-byte aligned subtree!
pub fn hash_4chunks_output(
    key: &[u32; 8],
    data: &[u8],
    off: usize,
    first_chunk: u64,
    flags: u32,
) -> (out: Output)
    requires
        off + 4096 <= data.len(),
        first_chunk <= u64::MAX - 3,
    ensures
        out.spec_view() == spec_tree_output(
            key@,
            flags,
            data@.subrange(off as int, (off + 4096) as int),
            first_chunk,
        )
{
    let cvs = hash_4chunks_neon(key, data, off, first_chunk, flags);
    let left_out = parent_output(&cvs[0], &cvs[1], key, flags);
    let left = left_out.cv();
    let right_out = parent_output(&cvs[2], &cvs[3], key, flags);
    let right = right_out.cv();
    let out = parent_output(&left, &right, key, flags);
    proof {
        let d = data@.subrange(off as int, (off + 4096) as int);
        assert(d.len() == 4096);
        reveal_with_fuel(spec_left_len_pow2, 4);
        assert(spec_left_len_pow2(4) == 2);
        assert(spec_left_len_pow2(2) == 1);
        let d01 = d.subrange(0, 2048);
        let d23 = d.subrange(2048, 4096);
        assert(d01.len() == 2048 && d23.len() == 2048);
        assert(d01.subrange(0, 1024) =~= data@.subrange(off as int, (off + 1024) as int));
        assert(d01.subrange(1024, 2048) =~= data@.subrange((off + 1024) as int, (off + 2048) as int));
        assert(d23.subrange(0, 1024) =~= data@.subrange((off + 2048) as int, (off + 3072) as int));
        assert(d23.subrange(1024, 2048) =~= data@.subrange((off + 3072) as int, (off + 4096) as int));
        reveal_with_fuel(spec_tree_output, 4);
        assert(left_out.spec_view() == spec_tree_output(key@, flags, d01, first_chunk));
        assert(right_out.spec_view() == spec_tree_output(key@, flags, d23, (first_chunk + 2) as u64));
        assert(out.spec_view() == spec_tree_output(key@, flags, d, first_chunk));
    }
    out
}

pub fn hash_tree_output(
    key: &[u32; 8],
    flags: u32,
    data: &[u8],
    off: usize,
    len: usize,
    first_chunk: u64,
) -> (out: Output)
    requires
        off + len <= data.len(),
        len as u64 <= 0x1000_0000_0000u64,
        first_chunk as nat + ((len + 1023) / 1024) as nat <= u64::MAX as nat,
    ensures
        out.spec_view() == spec_tree_output(
            key@,
            flags,
            data@.subrange(off as int, (off + len) as int),
            first_chunk,
        )
    decreases len
{
    if len <= 1024 {
        chunk_output(key, data, off, len, first_chunk, flags)
    } else if len == 4096 {
        hash_4chunks_output(key, data, off, first_chunk, flags)
    } else {
        let n_chunks = (len - 1) / 1024 + 1;
        let left_chunks = left_len_pow2(n_chunks);
        let split = left_chunks * 1024;
        let left_out = hash_tree_output(key, flags, data, off, split, first_chunk);
        let left = left_out.cv();
        let right_out = hash_tree_output(
            key,
            flags,
            data,
            off + split,
            len - split,
            first_chunk + left_chunks as u64,
        );
        let right = right_out.cv();
        let out = parent_output(&left, &right, key, flags);
        proof {
            let d = data@.subrange(off as int, (off + len) as int);
            assert(0 < split && split < len);
            assert(d.subrange(0, split as int) =~= data@.subrange(off as int, (off + split) as int));
            assert(d.subrange(split as int, d.len() as int) =~= data@.subrange((off + split) as int, (off + len) as int));
        }
        out
    }
}

pub fn hash(data: &[u8]) -> (out: [u8; 32])
    requires data.len() as u64 <= 0x1000_0000_0000u64
    ensures out@ == spec_hash(data@)
{
    let iv: [u32; 8] = [IV0, IV1, IV2, IV3, IV4, IV5, IV6, IV7];
    proof { assert(iv@ =~= spec_iv()); }
    let o = hash_tree_output(&iv, 0, data, 0, data.len(), 0);
    proof { assert(data@.subrange(0, data.len() as int) =~= data@); }
    o.root_bytes()
}

pub fn keyed_hash(key: &[u8; 32], data: &[u8]) -> (out: [u8; 32])
    requires data.len() as u64 <= 0x1000_0000_0000u64
    ensures out@ == spec_keyed_hash(key@, data@)
{
    let kw = load_key(key);
    let o = hash_tree_output(&kw, KEYED_HASH, data, 0, data.len(), 0);
    proof { assert(data@.subrange(0, data.len() as int) =~= data@); }
    o.root_bytes()
}

pub fn derive_key(context: &[u8], key_material: &[u8]) -> (out: [u8; 32])
    requires
        context.len() as u64 <= 0x1000_0000_0000u64,
        key_material.len() as u64 <= 0x1000_0000_0000u64,
    ensures out@ == spec_derive_key(context@, key_material@)
{
    let iv: [u32; 8] = [IV0, IV1, IV2, IV3, IV4, IV5, IV6, IV7];
    proof {
        assert(iv@ =~= spec_iv());
        assert(context@.subrange(0, context.len() as int) =~= context@);
        assert(key_material@.subrange(0, key_material.len() as int) =~= key_material@);
    }
    let ctx_cv = hash_tree_output(&iv, DERIVE_KEY_CONTEXT, context, 0, context.len(), 0).root_words();
    hash_tree_output(&ctx_cv, DERIVE_KEY_MATERIAL, key_material, 0, key_material.len(), 0).root_bytes()
}

} // verus!
