# BLINCS-128 vNext wire-interoperability and API audit

**Bottom line:** the reference matches the spec wherever the spec is explicit, and all six KAT rows reproduce. However, the spec is not implementable standalone: FORS, WOTS-MT, QuadFold and Merkle ordering are all deferred to the baseline document. I also found one key-reuse hazard across shapes that the API and spec should close before freeze.

Citations are `spec:N` (line in `BLINCS_VNEXT_SPEC.tex`) and `ref:N` (line in `blincs_vnext_ref.py`). I read only those two files, and ran the reference under `pypy3` with `b3sum` 1.8.7 as an oracle.

## 0. What I checked by running the reference

- **BLAKE3 core:** `keyed_hash` matches `b3sum --keyed` for 25 lengths from 0 to 20000 bytes, including every 64- and 1024-byte boundary. `thash_block_raw` matches `b3sum --keyed --seek 64t` for nine input lengths, six tweaks up to 2^58−1, and both output sizes.
- **KATs (spec:182–188):** shape4, root, AK, R, signature length, ctr and the signature digest reproduce for five rows. The `[19,11]` row reproduces root, AK, R, J=22166328 and ctr=1930; I did not build the 2^19 subtree, so no full signature.
- **Edge cases:** empty message, empty ctx, `device_id=0`, `a=13` with `d=4` (`[2,2,2,2]`), and `[10,10,10,9], a=13` all round-trip or pack correctly. `[40], a=13` and `[10,10,10,10], a=13` are rejected by `H+4+a ≤ 56`, as the spec requires.
- **WOTS-MT injectivity:** C(64,23) ≥ 2^57, C(41,14) ≥ 2^35, C(27,12) ≥ 2^24, C(15,9) ≥ 2^12 all hold, so every rank slice is in range.

## 1. Bit-level ambiguities in the spec

**[V]** means a wrong guess makes signatures fail to verify. **[S]** means signer-only: any 32-byte R verifies, so only KAT reproduction breaks.

### A. Deferred to the baseline document (spec:165) — the largest gap

The whole of FORS, WOTS-MT, QuadFold and Merkle ordering is one sentence ending "follow baseline BLINCS-128". Each item below is a free choice from this document alone.

| # | Sev | Undefined in spec | What the reference does |
|---|---|---|---|
| A1 | V | WOTS-MT digit meaning for counts (23,14,12,9,6) | 23 chains get v=0, then 14/12/9/6 get v=1..4; signer reveals the node after `4−v` steps, verifier applies steps `4−v..3` (ref:432, 451) |
| A2 | V | Slice extraction of (57,35,24,12) | Digest is two u64le words; r0 = bits 0–56, r1 = 57–91, r2 = 92–115, r3 = 116–127 (ref:366–370) |
| A3 | V | Unranking algorithm | Combinadic, greedy from the largest element; picks index the ascending list of remaining chains (ref:348–379) |
| A4 | V | What WOTS signs | The raw 16-byte node: QuadFold16 output at layer 0, the child subtree root above |
| A5 | V | `step` in `0x9` | Index of the source position, 0..3 (ref:418) |
| A6 | V | `pair` in `0x8` and `0x4` | 32-byte output splits as element 2·pair = bytes [0:16), 2·pair+1 = [16:32) (ref:409–410, 576–577); pair < 32 for WOTS, < 2^(a−1) for FORS |
| A7 | V | QuadFold `st` numbering | QuadFold16: groups 0..3, final st=4 (ref:386–389). QuadFold64: st=0..15, then 16..19, final 20 (ref:394–402) |
| A8 | V | Merkle child order and `u` | Left‖right by index parity; `u` is the parent's index (`idx >> h`); auth path is bottom-up (ref:749–751, 768–770) |
| A9 | V | Hypertree leaf value | The QuadFold64 output directly, with no extra leaf hash; the FORS leaf is `0x5` over the 16-byte secret |
| A10 | V | Layer direction | ℓ=0 is the bottom layer and h_0 consumes the low bits of J; only implied by spec:76 |

### B. Primitives (spec:48–61)

| # | Sev | Issue |
|---|---|---|
| B1 | V | **`0xE:2` block length.** The table (spec:101) says "ε (0^64) → Mix64*", while spec:49 says ε is "used only for" `0x4`/`0x8` with `block_len = 0`. The reference uses 64 zero bytes with `block_len = 64` (ref:473). I confirmed it equals `b3sum` over 64 zero bytes and differs from `b3sum` over empty input. A Rust implementer calling `update(b"")` gets a different AK. |
| B2 | V | **Rotation direction.** "Rotate left" on a byte array usually means `out[j] = in[j+s]`. The spec's formula `out[j] = in[(j−s) mod 16]` (spec:54) is the opposite, and is what the reference does (ref:136–141). The reversed direction produces different output. The formula should be the only normative text, with a `Mix64*` test vector added (there is none). |
| B3 | V | "Little-endian lanes" (spec:54) is meaningless for a byte-rotation map and invites u128 conversion mistakes. Define it on byte indices only. |
| B4 | V | Zero-padding is not injective: `tb(K, B)` equals `tb(K, B‖00)`. This is safe only because each domain has a fixed input length; the spec should state that as normative. |
| B5 | V | "s[0..8) ⊕ s[8..16)" (spec:49) are word indices; the u32le serialization is unstated. |

### C. shape4 and tweaks (spec:68–106)

| # | Sev | Issue |
|---|---|---|
| C1 | V | Field widths are only implied by the shifts (2 + 3 + 4×6 = 29 bits). `a` field values 6 and 7, heights 41–63, and nonzero unused heights are all rejected by the reference (ref:273–287), but the spec gives no bit diagram or reject vectors. |
| C2 | V | `H + 16a ≤ 256` (spec:73) can never bind (maximum is 248). Either delete it or say it is redundant. |
| C3 | V | Tweak formulas mix `+` and `|` without parentheses (spec:90–106). They agree only because the fields are disjoint. Publish a bit-field diagram instead. |
| C4 | V | Unused bits are not stated as must-be-zero: bit 55 everywhere, bit 8 of `0x9`, bits 5–6 of `0x8`, bit 5 of `0x6`-domain neighbours. |
| C5 | V | The "Domain" nibble (0x4–0xB) is not encoded in `t` for WOTS/FORS/HT; only the six `(dom ≪ 47)` rows encode it. The actual selectors are bits [57:56] and [53:51]. Expect implementers to OR the nibble in. |
| C6 | V | `c` is the chunk counter on spec:88 and the chain index on spec:90. `g`, `i`, `u` and `s_{J,i,g}` are never given ranges. |
| C7 | V | `posHeap` (spec:76): `h = h_ℓ` gives heap slot 1, slot 0 is never used, and leaves are not heap nodes. Stated only by the range. |

### D. Salt, audit metadata and ctr (spec:116–161)

| # | Sev | Issue |
|---|---|---|
| D1 | S | **`meta8` when auditing is disabled.** Spec:125 says "set meta8 = 0^8" but not whether the AK mask still applies. In the reference it does: `enc_meta = mask8`, not zero, and the eight zero bytes are still hashed ahead of ctxFrame (ref:645–650). Skipping the AK derivation in the default mode gives different R bytes. |
| D2 | S | `device_id = 0` is the off switch, and `count` is then silently dropped: `(0,0)` and `(0,7)` give byte-identical signatures. |
| D3 | S | `count ≥ 2^40` and `device_id ≥ 2^24` are undefined in the spec. The reference only has `assert`s (ref:482), which vanish under `python -O` and would let count bleed into the device bits. |
| D4 | S | **`ctr` width and wrap** (spec:149, 158). `ctr` is implicitly u32 but no limit or exhaustion behaviour is given. The reference raises `struct.error` at 2^32 (ref:658). Nothing is said about a full SlotFilter, epoch rotation, or resetting the filter when the epoch changes. |
| D5 | S | `out32[24:32)` is unused; the spec should say it is discarded. |
| D6 | – | The five audit outcomes (spec:140) are "mutually exclusive" only if evaluated in order. `monotonicNext` and `unobservedGap` lack `dev2 = dev1`. The first signature, a prior `noAudit` record, and count wrap are undefined. |
| D7 | V | `|ctx| > 255`: the spec does not say reject on verify; the reference returns false (ref:724). The leading `0x00` byte of ctxFrame is unexplained. |
| D8 | S | Cached mode is defined only for d=2 "such as" [19,11] (spec:158). For d≥3 the meaning of epoch is undefined. |

### E. KAT section (spec:167–188)

- `sig_b3_P` is undefined. I confirmed it is `keyed_hash(P, sig)[0:8]`.
- The `[19,11]` row has no signature digest, and the epoch and filter state used for the two cached rows is not listed as input.
- **No vector covers the intended default.** Every row uses a non-empty ctx and `device_id = 0x123456`. There is no vector for empty ctx, empty message, or audit off.
- There are no negative vectors for shape4 or signature length.

## 2. Spec-versus-reference discrepancies

There is no byte-level divergence in anything the spec states. The remaining differences are behavioural:

1. **Identifier.** The reference docstring says `blincs-vnext-2026-12-21` (ref:4); the spec says `blincs-128-vnext-2026-12-21-zero-double`.
2. **No KAT harness.** Spec:170 says the vectors were cross-checked against this file, but the file ends at `verify()` with no `__main__` or vector code.
3. **Cached mode is a superset and fails silently.** The reference allows an active epoch with no SlotFilter, which spec:158 does not describe. For d≠2 it ignores the epoch and filter and signs uncached with ctr=0 (ref:662); I confirmed this on `[4,4,4]`. An out-of-range epoch loops until the 2^32 crash. The filter is not tied to the epoch.
4. **Volatile-RAM rule (spec:160).** The reference takes `active_epoch` as a caller field with no RNG sampling. Acceptable for a KAT tool, but it is not a model of the normative behaviour.
5. **Audit classification.** The reference fixes an evaluation order the spec does not state (ref:500–509). A prior no-audit record followed by an audited one is reported as `clonedDevice`.
6. **Edge cases requested:**
   - Empty message and empty ctx: consistent. Framing separates `("a","b")` from `("","ab")`.
   - `device_id = 0`: consistent, with the behaviour in D1/D2.
   - `a = 13`, `d = 4`, `0xE:2` block length: consistent with the spec's table.

**Hazard found (design, not a discrepancy): the seed is not bound to the shape.**

- WOTS and FORS secrets are keyed by the raw `sk_seed` (spec:91, 104), with tweaks that omit `a` and the lower layer heights. Only `sk_prf` binds shape4.
- The spec's own KAT table shows it: `[8], a=8` and `[8], a=9` have the same root (spec:182–183). I also got identical roots for `[3,8]` and `[5,8]`.
- FORS PRF tweaks alias across `a`: `(a=8, J=1, i=0)` equals `(a=9, J=0, i=8)`.
- Using one 64-byte seed under two shapes therefore signs different FORS roots with the same one-time WOTS keys.
- **Fix before freeze:** derive the tree seed with the unused `0xE:1` slot, for example `tb(sk_seed, P‖shape4, 0xE:1, 32)`, and key `0x4`/`0x8` with that. Failing that, the API must make it impossible to pass a seed and a shape separately.

## 3. Default-first API and spec structure

### Rust surface

```rust
// crate root: the default parameter set only, no generics, no options
pub const VERIFYING_KEY_LEN: usize = 52;
pub const SIGNATURE_LEN: usize = 6656;

pub struct SigningKey;                  // seed + fixed shape; Zeroize; no Clone
pub struct VerifyingKey;                // validated on construction
pub struct Signature([u8; SIGNATURE_LEN]);
pub struct Context<'a>(&'a [u8]);       // TryFrom<&[u8]>, rejects len > 255

impl SigningKey {
    pub fn generate(rng: &mut impl CryptoRngCore) -> Self;
    pub fn from_seed(seed: &[u8; 64]) -> Self;
    pub fn verifying_key(&self) -> VerifyingKey;
    pub fn sign(&self, msg: &[u8]) -> Signature;   // OS RNG, empty ctx, ctr = 0
    pub fn sign_with_context(&self, ctx: Context<'_>, msg: &[u8]) -> Signature;
}
impl VerifyingKey {
    pub fn from_bytes(b: &[u8; 52]) -> Result<Self, Error>; // shape4 must be 0e411c00
    pub fn verify(&self, msg: &[u8], sig: &Signature) -> Result<(), Error>;
    pub fn verify_with_context(&self, ctx: Context<'_>, msg: &[u8], sig: &Signature) -> Result<(), Error>;
}
```

Opt-in modules, each behind a Cargo feature that is off by default, each with its own types:

- **`blincs::shapes` (feature `custom-shapes`).** `Shape::new(&[u8], a) -> Result`, `AnySigningKey`, and `AnyVerifyingKey::from_bytes(b, &ShapePolicy)`. The policy argument is mandatory, which turns the spec's "MAY apply policy" (spec:73) into an explicit decision. The default `VerifyingKey::from_bytes` rejects every other shape4, so an attacker-supplied `[8], a=8` key cannot reach a default caller.
- **`blincs::epoch_pinned` (feature `epoch-pinned`).** `EpochPinnedSigner::new(AnySigningKey, &mut rng) -> Result`.
  - It owns the cache, the filter and the epoch together, and samples the epoch internally.
  - It is not `Clone` or `Serialize`.
  - It returns `Err(EpochExhausted)` rather than grinding without bound.
  - It only constructs for d=2 shapes.
- **`blincs::audit` (feature `audit`).** `AuditedSigner::new(sk, DeviceId, counter)`, `SigningKey::audit_key()`, and `AuditKey::open(&Signature) -> AuditRecord`. `DeviceId` wraps a non-zero value below 2^24. The counter returns `Err` at 2^40. A raw `(device_id, count)` integer pair is never exposed.
- **`hazmat`.** Deterministic `sign_internal(opt_rand, …)` for KATs only.

No `Option<Cache>`, `Option<Filter>` or `device_id: u32 = 0` parameters on the default path. Those reference-style arguments (ref:623–633) are how callers fall into other modes by accident.

### Spec structure

1. **Core: BLINCS-128 default.** Constants inlined (d=3, heights 8/8/14, a=11, shape4 `0e411c00`, 6656 bytes). Fully self-contained, including everything in table A above, a tweak bit-field diagram, and pseudocode for verify. Its KATs use empty ctx with audit off, plus a `Mix64*` vector and one vector per tweak domain.
2. **Signer salt derivation.** Marked "does not affect verification". It should state D1 explicitly: with audit off, `meta8 = 0^8` and `enc_meta = mask8`.
3. **Annex A: parametric shapes.** shape4 bit diagram, reject vectors, the policy hook, and the seed-binding rule.
4. **Annex B: cached-slot signer.** Signer-only; ctr width, exhaustion, and epoch/filter lifecycle.
5. **Annex C: audit channel.** Ordered classification, first-signature and overflow rules.

## 4. Naming the cached-slot mode

1. **Epoch-Pinned signing** (`EpochPinnedSigner`): says what it does, which is pin signatures to one randomly chosen subtree for the life of the process. It matches the `ep=` wording already in the KAT table.
2. **Warm-Cache signing**: honest that the benefit exists only while RAM is warm, but undersells the slot-deduplication part.
3. **Volatile-Epoch signing**: foregrounds the "RAM only, never persisted" rule, though it reads more like a warning than a feature.

**My pick is Epoch-Pinned.** It describes the mechanism, makes no safety claim, and gives natural type names (`EpochPinnedSigner`, `EpochExhausted`), with the security floor left to a documented property.
