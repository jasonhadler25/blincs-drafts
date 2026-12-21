#![no_std]
pub mod spec;
pub mod kernels;
pub mod simd4;
pub mod neon4;
pub mod neon2_xar;
pub mod hybrid;
pub mod tree;

pub use tree::{Output, derive_key, hash, hash_tree_output, keyed_hash};
pub use spec::{
    BLOCK_LEN, CHUNK_END, CHUNK_LEN, CHUNK_START, DERIVE_KEY_CONTEXT, DERIVE_KEY_MATERIAL,
    KEYED_HASH, KEY_LEN, OUT_LEN, PARENT, ROOT,
};
