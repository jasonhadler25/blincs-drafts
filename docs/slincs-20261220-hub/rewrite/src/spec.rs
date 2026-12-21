use vstd::prelude::*;

verus! {

// ─────────────────────────────────────────────────────────────────────────────
// Canonical C2SP / BLAKE3 Specification (pure ghost `spec fn`s)
// ─────────────────────────────────────────────────────────────────────────────

pub const IV0: u32 = 0x6A09_E667;
pub const IV1: u32 = 0xBB67_AE85;
pub const IV2: u32 = 0x3C6E_F372;
pub const IV3: u32 = 0xA54F_F53A;
pub const IV4: u32 = 0x510E_527F;
pub const IV5: u32 = 0x9B05_688C;
pub const IV6: u32 = 0x1F83_D9AB;
pub const IV7: u32 = 0x5BE0_CD19;

pub const CHUNK_START: u32 = 1 << 0;
pub const CHUNK_END: u32 = 1 << 1;
pub const PARENT: u32 = 1 << 2;
pub const ROOT: u32 = 1 << 3;
pub const KEYED_HASH: u32 = 1 << 4;
pub const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
pub const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

pub const BLOCK_LEN: usize = 64;
pub const CHUNK_LEN: usize = 1024;
pub const OUT_LEN: usize = 32;
pub const KEY_LEN: usize = 32;

pub open spec fn spec_iv() -> Seq<u32> {
    seq![IV0, IV1, IV2, IV3, IV4, IV5, IV6, IV7]
}

pub open spec fn spec_wadd(a: u32, b: u32) -> u32 {
    ((a as int + b as int) % 0x1_0000_0000int) as u32
}

pub open spec fn spec_rotr16(x: u32) -> u32 { (x >> 16u32) | (x << 16u32) }
pub open spec fn spec_rotr12(x: u32) -> u32 { (x >> 12u32) | (x << 20u32) }
pub open spec fn spec_rotr8(x: u32) -> u32 { (x >> 8u32) | (x << 24u32) }
pub open spec fn spec_rotr7(x: u32) -> u32 { (x >> 7u32) | (x << 25u32) }

#[verifier::opaque]
pub open spec fn spec_g_tuple(a: u32, b: u32, c: u32, d: u32, mx: u32, my: u32) -> (u32, u32, u32, u32) {
    let a = spec_wadd(spec_wadd(a, b), mx);
    let d = spec_rotr16(d ^ a);
    let c = spec_wadd(c, d);
    let b = spec_rotr12(b ^ c);
    let a = spec_wadd(spec_wadd(a, b), my);
    let d = spec_rotr8(d ^ a);
    let c = spec_wadd(c, d);
    let b = spec_rotr7(b ^ c);
    (a, b, c, d)
}

#[verifier::opaque]
pub open spec fn spec_round(s: Seq<u32>, m: Seq<u32>) -> Seq<u32> {
    let (s0, s4, s8, s12)  = spec_g_tuple(s[0], s[4], s[8],  s[12], m[0],  m[1]);
    let (s1, s5, s9, s13)  = spec_g_tuple(s[1], s[5], s[9],  s[13], m[2],  m[3]);
    let (s2, s6, s10, s14) = spec_g_tuple(s[2], s[6], s[10], s[14], m[4],  m[5]);
    let (s3, s7, s11, s15) = spec_g_tuple(s[3], s[7], s[11], s[15], m[6],  m[7]);
    let (s0, s5, s10, s15) = spec_g_tuple(s0, s5, s10, s15, m[8],  m[9]);
    let (s1, s6, s11, s12) = spec_g_tuple(s1, s6, s11, s12, m[10], m[11]);
    let (s2, s7, s8, s13)  = spec_g_tuple(s2, s7, s8,  s13, m[12], m[13]);
    let (s3, s4, s9, s14)  = spec_g_tuple(s3, s4, s9,  s14, m[14], m[15]);
    seq![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
}

#[verifier::opaque]
pub open spec fn spec_permute(m: Seq<u32>) -> Seq<u32> {
    seq![
        m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
        m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8],
    ]
}

#[verifier::opaque]
pub open spec fn spec_compress(
    cv: Seq<u32>,
    m: Seq<u32>,
    counter: u64,
    block_len: u32,
    flags: u32,
) -> Seq<u32> {
    let s0 = seq![
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV0, IV1, IV2, IV3,
        counter as u32, (counter >> 32u64) as u32, block_len, flags,
    ];
    let m0 = m;
    let s1 = spec_round(s0, m0); let m1 = spec_permute(m0);
    let s2 = spec_round(s1, m1); let m2 = spec_permute(m1);
    let s3 = spec_round(s2, m2); let m3 = spec_permute(m2);
    let s4 = spec_round(s3, m3); let m4 = spec_permute(m3);
    let s5 = spec_round(s4, m4); let m5 = spec_permute(m4);
    let s6 = spec_round(s5, m5); let m6 = spec_permute(m5);
    let s7 = spec_round(s6, m6);
    seq![
        s7[0] ^ s7[8],  s7[1] ^ s7[9],  s7[2] ^ s7[10], s7[3] ^ s7[11],
        s7[4] ^ s7[12], s7[5] ^ s7[13], s7[6] ^ s7[14], s7[7] ^ s7[15],
        s7[8] ^ cv[0],  s7[9] ^ cv[1],  s7[10] ^ cv[2], s7[11] ^ cv[3],
        s7[12] ^ cv[4], s7[13] ^ cv[5], s7[14] ^ cv[6], s7[15] ^ cv[7],
    ]
}

#[verifier::opaque]
pub open spec fn spec_compress8(
    cv: Seq<u32>,
    m: Seq<u32>,
    counter: u64,
    block_len: u32,
    flags: u32,
) -> Seq<u32> {
    spec_compress(cv, m, counter, block_len, flags).subrange(0, 8)
}

pub open spec fn spec_u32_le(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)
}

pub open spec fn spec_byte_at_zero_pad(data: Seq<u8>, idx: int) -> u8 {
    if 0 <= idx && idx < data.len() { data[idx] } else { 0u8 }
}

pub open spec fn spec_words16_from_bytes(data: Seq<u8>) -> Seq<u32> {
    Seq::new(16, |i: int|
        spec_u32_le(
            spec_byte_at_zero_pad(data, 4 * i),
            spec_byte_at_zero_pad(data, 4 * i + 1),
            spec_byte_at_zero_pad(data, 4 * i + 2),
            spec_byte_at_zero_pad(data, 4 * i + 3),
        )
    )
}

pub open spec fn spec_words8_from_key(key: Seq<u8>) -> Seq<u32> {
    Seq::new(8, |i: int|
        spec_u32_le(key[4 * i], key[4 * i + 1], key[4 * i + 2], key[4 * i + 3])
    )
}

pub open spec fn spec_bytes_from_words(w: Seq<u32>) -> Seq<u8> {
    Seq::new((w.len() * 4) as nat, |k: int| {
        let word = w[k / 4];
        let shift = ((k % 4) * 8) as u32;
        #[verifier::truncate]
        let b = ((word >> shift) & 0xffu32) as u8;
        b
    })
}

pub open spec fn spec_parent_block(left: Seq<u32>, right: Seq<u32>) -> Seq<u32> {
    left.add(right)
}

// Output record of a BLAKE3 compression node before finalizing with ROOT or CV truncation
pub struct SpecOutput {
    pub input_cv: Seq<u32>,
    pub block_words: Seq<u32>,
    pub counter: u64,
    pub block_len: u32,
    pub flags: u32,
}

impl SpecOutput {
    pub open spec fn cv(self) -> Seq<u32> {
        spec_compress8(self.input_cv, self.block_words, self.counter, self.block_len, self.flags)
    }

    pub open spec fn root_words(self) -> Seq<u32> {
        spec_compress8(
            self.input_cv,
            self.block_words,
            0u64,
            self.block_len,
            self.flags | ROOT,
        )
    }

    pub open spec fn root_bytes(self) -> Seq<u8> {
        spec_bytes_from_words(self.root_words())
    }

    pub open spec fn root_block_bytes(self, out_block_counter: u64) -> Seq<u8> {
        spec_bytes_from_words(
            spec_compress(
                self.input_cv,
                self.block_words,
                out_block_counter,
                self.block_len,
                self.flags | ROOT,
            )
        )
    }
}

pub open spec fn spec_chunk_step(
    cv: Seq<u32>,
    chunk: Seq<u8>,
    chunk_counter: u64,
    flags: u32,
    block_idx: nat,
    n_blocks: nat,
) -> Seq<u32>
    decreases block_idx
{
    if block_idx == 0 {
        cv
    } else {
        let prev = spec_chunk_step(cv, chunk, chunk_counter, flags, (block_idx - 1) as nat, n_blocks);
        let start = ((block_idx - 1) * 64) as int;
        let end = if start + 64 <= chunk.len() { start + 64 } else { chunk.len() as int };
        let b = chunk.subrange(start, end);
        let bf = flags | (if block_idx - 1 == 0 { CHUNK_START } else { 0u32 });
        spec_compress8(prev, spec_words16_from_bytes(b), chunk_counter, (end - start) as u32, bf)
    }
}

pub open spec fn spec_chunk_output(
    key: Seq<u32>,
    chunk: Seq<u8>,
    chunk_counter: u64,
    flags: u32,
) -> SpecOutput {
    let n_blocks: nat = if chunk.len() <= 64 { 1 } else { ((chunk.len() + 63) / 64) as nat };
    let last_idx = (n_blocks - 1) as nat;
    let cv_in = spec_chunk_step(key, chunk, chunk_counter, flags, last_idx, n_blocks);
    let start = (last_idx * 64) as int;
    let end = chunk.len() as int;
    let last_b = chunk.subrange(start, end);
    let bf = flags | (if last_idx == 0 { CHUNK_START } else { 0u32 }) | CHUNK_END;
    SpecOutput {
        input_cv: cv_in,
        block_words: spec_words16_from_bytes(last_b),
        counter: chunk_counter,
        block_len: (end - start) as u32,
        flags: bf,
    }
}

pub open spec fn spec_parent_output(
    left: Seq<u32>,
    right: Seq<u32>,
    key: Seq<u32>,
    flags: u32,
) -> SpecOutput {
    SpecOutput {
        input_cv: key,
        block_words: spec_parent_block(left, right),
        counter: 0u64,
        block_len: 64u32,
        flags: flags | PARENT,
    }
}

// Largest power of 2 strictly less than n (for n >= 2)
pub open spec fn spec_left_len_pow2(n: nat) -> nat
    decreases n
{
    if n <= 2 {
        1
    } else {
        let half = spec_left_len_pow2(((n + 1) / 2) as nat);
        half * 2
    }
}

// Exact recursive C2SP Merkle tree output for any byte sequence
pub open spec fn spec_tree_output(
    key: Seq<u32>,
    flags: u32,
    data: Seq<u8>,
    first_chunk_idx: u64,
) -> SpecOutput
    decreases data.len()
{
    if data.len() <= 1024 {
        spec_chunk_output(key, data, first_chunk_idx, flags)
    } else {
        let n_chunks = ((data.len() + 1023) / 1024) as nat;
        let left_chunks = spec_left_len_pow2(n_chunks);
        let split = (left_chunks * 1024) as int;
        if 0 < split && split < data.len() {
            let left = spec_tree_output(key, flags, data.subrange(0, split), first_chunk_idx).cv();
            let right = spec_tree_output(
                key,
                flags,
                data.subrange(split, data.len() as int),
                (first_chunk_idx + left_chunks as u64) as u64,
            ).cv();
            spec_parent_output(left, right, key, flags)
        } else {
            spec_chunk_output(key, data, first_chunk_idx, flags)
        }
    }
}

pub open spec fn spec_hash_output(data: Seq<u8>) -> SpecOutput {
    spec_tree_output(spec_iv(), 0u32, data, 0u64)
}

pub open spec fn spec_keyed_output(key: Seq<u8>, data: Seq<u8>) -> SpecOutput {
    spec_tree_output(spec_words8_from_key(key), KEYED_HASH, data, 0u64)
}

pub open spec fn spec_derive_key_output(context: Seq<u8>, key_material: Seq<u8>) -> SpecOutput {
    let ctx_cv = spec_tree_output(spec_iv(), DERIVE_KEY_CONTEXT, context, 0u64).root_words();
    spec_tree_output(ctx_cv, DERIVE_KEY_MATERIAL, key_material, 0u64)
}

pub open spec fn spec_hash(data: Seq<u8>) -> Seq<u8> {
    spec_hash_output(data).root_bytes()
}

pub open spec fn spec_keyed_hash(key: Seq<u8>, data: Seq<u8>) -> Seq<u8> {
    spec_keyed_output(key, data).root_bytes()
}

pub open spec fn spec_derive_key(context: Seq<u8>, key_material: Seq<u8>) -> Seq<u8> {
    spec_derive_key_output(context, key_material).root_bytes()
}

} // verus!
