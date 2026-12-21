# BLINCS-128 vNext: operator and deployer review

Scope: I read only `BLINCS_VNEXT_SPEC.tex`. Anything marked *inference* is my own arithmetic or reading, not a statement in the spec. I ran nothing; this is a paper review.

## Bottom line

- **The default is invisible in the document.** The title and abstract lead with `Stateless-Safe` and `AuditKey`; the default `[8,8,14], a=11` profile appears only as one KAT row (`base-8-8-14`), and no default is ever stated.
- **The cached mode's "unconditional 95.7 b floor" is not unconditional.** It assumes RAM is never duplicated. Fork, memory snapshots and snapshot-restore fleets break that assumption, and the spec's "volatile RAM" rule does not cover them.
- **`AuditKey` is a telemetry channel, not a security control.** It carries a permanent, non-rotatable metadata-leak risk, and it has one real niche: air-gapped devices.
- **The spec lacks the one table operators need:** geometry → signature budget → security at and beyond that budget.

## 1. Deployment walkthrough and failure modes

### (a) Stateless containers and microservices

The default (uncached, `ctr=0`, no state) is fine here. The problems are in what the spec leaves out or invites:

- **Nobody counts q.** The budget of 10^9 is per key across all replicas. At 1,000 signatures/s that is 11.6 days. The spec gives no degradation curve past q and no rotation guidance.
- **Teams will turn on the cached mode for the smaller signatures (4,864 B vs 6,656 B).** Then:
  - **Prefork servers** initialise in the master and fork. Every worker inherits the same `active_epoch` and a copy-on-write `SlotFilter`, so workers reuse each other's slots. This is the most likely misconfiguration.
  - **Threads** need an atomic test-and-set on the filter, set before the signature is released. The spec says neither.
  - **Snapshot-restore runtimes** (CRIU, Firecracker snapshots, SnapStart-style) resume many instances from one memory image with identical epoch and filter.
- **Clone arithmetic (*inference*).** An epoch is 2^19 slots over FORS trees with 256 leaves. 1,000 clones each signing 2^18 times puts about 500 signatures on each slot. That is a practically broken key while still inside q.
- **Epoch collisions are routine (*inference*).** With 2^11 = 2,048 epochs, two process lifetimes share one with 50% probability after about 54 starts, each with a cold filter. That is presumably what the floor models, but the spec gives no derivation.
- **The cached mode leaks topology publicly, with no `AK` needed.** `J`'s top bits are the epoch and are visible in every signature. Anyone can count restarts (epoch changes) and concurrent signers (interleaved epochs).

### (b) VM fleets: migration, snapshots, clones

- **Live migration** moves a process rather than duplicating it, so it is fine.
- **Disk-only snapshots and rewinds** are fine; this is the case the spec addresses.
- **Memory snapshots, restores and clones** are the hole. The spec's rule is "MUST NOT persist `active_epoch` to disk", but a hypervisor memory snapshot persists it for you. Each restore from the same image reuses every slot used since the snapshot.
- **The "local hint" of completed epochs is persisted epoch state**, sitting next to a rule forbidding persisted epoch state. Operators will either skip it or over-trust it, and its rollback behaviour is unspecified.
- **Exhaustion is unspecified.** Grind cost is roughly 2048/(1 − fill) tries, and `ctr` is a u32. A full filter is an infinite loop. There is no MAX_TRIES, no rotation threshold and no rule for choosing the next epoch.
- **Epoch rotation is a latency cliff.** Rebuilding a 2^19-leaf subtree at rotation will show up as p99 spikes unless the next epoch is prebuilt in the background. The spec says nothing about this.

### (c) Hardware wallets and cold custody

- **Geometry locks you into a mode permanently.** `shape4` is in the VK and hashed into `sk_prf` and `K_msg`. A `[19,11]` key signed by an uncached device must build a 2^19-leaf tree per signature. *Inference:* that is seconds on a server and many minutes on a secure element.
- **Disaster recovery breaks on this.** A cached-mode key cannot practically be signed from a cold device in an emergency. Operators will discover this during the emergency.
- **Keygen for the default builds a 2^14-leaf top tree.** The spec gives no cost figures; address generation on a wallet needs them.
- **`SlotFilter` is 64 KiB of RAM** and is cold on every power-up. On a hardware wallet the warm number never applies, so advertising 128 b there would be false.

### (d) Per-UTXO HD multisig (`[8]`, 256 slots)

- **No signature budget is given for `[8]`.** Slot selection is random, so slots collide after a handful of signatures. RBF bumps, PSBT re-signing and co-signer retries all spend budget.
- **A malicious coordinator can drain a device** by requesting signatures on transaction variants. Safe use needs a per-key signing counter on the device, which means "stateless" per-UTXO signing is in practice stateful. The spec should say so.
- **Reusing a seed across shapes looks dangerous (*inference*).** The KAT rows for `[8],a=8` and `[8],a=9` have the same root (`cc1ce249…`). WOTS tweaks carry no shape, so the same one-time keys would sign different FORS roots under each shape. The spec needs "one seed, one shape, forever" as a MUST, and the API must never take a shape at signing time.
- **HD derivation is unspecified.** The seed is an "indivisible 64-byte" `sk_seed ‖ P`; every wallet vendor will invent its own derivation.
- **The verifier accepts everything by default.** One frozen verifier takes any shape from `[8],a=8` to H=40, and the floor check is only a MAY. A product verifier should require an explicit shape allowlist.

### Where each knob gets misconfigured

| Knob | Likely mistake |
|---|---|
| `SubtreeCache` | Built before fork; shared across clones; assumed to be "just a cache" with no security coupling. |
| `SlotFilter` | Non-atomic; per-worker copies; 128 b advertised while the filter is cold; run to full. |
| `active_epoch` | Sampled once in an image or master process; "helpfully" persisted for fast restart; hint file treated as authoritative. |
| `AuditKey` | See section 2. |

## 2. `AuditKey`: net footgun for most operators, useful in one niche

**What it does well:**
- Zero wire bytes.
- Signatures with and without auditing are indistinguishable without `AK`.
- Signing safety never depends on `count` or `device_id`.

**What it is not.** A thief holding the seed derives `AK` and writes any metadata they like. So it detects only accidents by honest software. "Audit" and `clonedDevice` oversell this.

**The real niche** is an air-gapped device whose only output is signatures. If firmware enforces a monotonic counter in the secure element, a watch-only companion can see that the device signed something it never saw (evil-maid use). That is worth keeping, for that case.

**Lost or duplicated state:**

| Event | What the auditor sees |
|---|---|
| `device_id` lost and regenerated | `clonedDevice`, a false alarm. |
| Legitimate N replicas, or restore from seed backup | `clonedDevice` on nearly every signature, because the classifier compares against a single "prior" rather than per-device state. |
| Disk image cloned (same `device_id`, same `count`) | `localRollback`. An actual clone is labelled as a rollback and never as `clonedDevice`. |
| `count` lost or disk read-only | Permanent `localRollback`. |
| Dropped, replaced or unbroadcast signatures | `unobservedGap`, which will be the normal state and cause alert fatigue. |

Other gaps in the spec:
- **`device_id` is 24 random bits.** *Inference:* 50% collision odds at about 4,800 installs, which ephemeral containers reach quickly.
- **Persisting `count` means an fsync per signature**, which makes a stateless signer stateful.
- **Unspecified:** whether `count` is per key or per device (per device leaks other keys' volume through gaps), first value, pre- or post-increment, overflow at 2^40, and fail-open versus fail-closed when the write fails.

**If `AK` leaks:**
- **It is retroactive and permanent.** `AK` is derived deterministically from the seed, so it cannot be rotated, scoped or expired without a new VK and address. Every past on-chain signature decrypts.
- **It is self-authenticating.** A leaked `AK` yields consistent device IDs and monotonic counts, so anyone can confirm it is genuine.
- **What the adversary learns:**
  - exact signing volume and rate;
  - the number of unpublished signatures (gaps), which is commercially sensitive;
  - how many signers exist and when devices are provisioned, restored or failed over;
  - which physical device signs which transactions, which is a targeting map for coercion or physical attack.
- **Operators will mishandle it** because the spec says it "cannot forge". Treat it as a viewing key: confidential, not harmless.
- **HSMs have no clean way to export it.** Deriving and exporting from a non-extractable key is a new mechanism that every vendor must build and certify.

**Keeping it off and invisible:**
1. Move `AK` to an optional annex. The core spec should say only: "`R_msg` is 28 opaque bytes; with `meta8 = 0^8`, compute as follows." Keep the mask computation a MUST so the KATs stay unique.
2. Core API has no `device_id`, `count` or `export_audit_key`. Auditing lives in a separate module or build feature with a separate key-handle type.
3. Exporting `AK` needs the same authorisation tier as a key ceremony, is wrapped to a registered auditor key, is logged, and is never included in backups.
4. Consider making `AK` an independent, provisioned random key rather than seed-derived. Then it is absent by default and rotatable.
5. Rename `clonedDevice` to `otherDevice`, specify per-device auditor state, and state that the channel does not detect key theft.
6. Add KATs with `meta8 = 0`. All six current vectors use `device_id=0x123456, count=7`, so **the default path has no test vectors**.

## 3. Making the default effortless

**Spec layout:**
- Section 1 should be "BLINCS-128: one parameter set", covering `[8,8,14], a=11`, 6,656 B, uncached, `ctr=0`, `meta8=0`. Its KAT should be the first vector.
- Everything else goes in annexes: A (other geometries), B (cached mode), C (audit).
- Add a profile table: shape, signature bytes, keygen cost, signing cost, maximum signatures, and security at q, 2q and 10q.
- Reconcile the three numbers the spec gives without relating them: 128.0 b, −10.24 b and 95.7 b. An operator cannot tell which applies to their configuration.
- The spec does not substantiate "128 b at q=10^9" for the default either. State the derivation.

**API defaults:**
- `keygen()`, `sign(sk, msg, ctx="")` and `verify(vk, msg, sig, ctx="")`, with no shape, mode, epoch or audit parameters.
- The shape is fixed at keygen and sealed inside the secret-key blob.
- `verify` rejects non-default shapes unless the caller passes an explicit allowlist. Change the MAY to a SHOULD.
- Use named profiles only (`BLINCS128`, `BLINCS128_UTXO`, …); no raw `(d, a, h…)` tuples in public APIs.

**Guardrails:**
- "One seed, one shape" as a MUST, with HD derivation specified.
- A non-security usage meter with warnings at 50% and 90% of q. This is ordinary metrics, not `AK`.
- For the cached mode, normatively:
  - sample the epoch after fork, per process;
  - wipe the cache and filter and resample on fork, VM generation-ID change or restore hook (`MADV_WIPEONFORK`, `vmgenid`, `pthread_atfork`);
  - atomic test-and-set on the filter;
  - MAX_TRIES and a rotation threshold;
  - background prebuild of the next epoch;
  - forbid the mode on prefork and snapshot-restore platforms unless those hooks exist.
- For `[8]` profiles, a mandatory device-side per-key signing cap.

## 4. Naming the cached-slot mode

| Name | For | Against |
|---|---|---|
| **Soft-State** | Says plainly that there is state and that losing it degrades rather than breaks. Familiar term from networking. Prompts the right question: "what happens when it's lost?" | Does not say what you gain (speed and size). |
| **Warm-Cache** | Implies a cold case; friendly; matches the warm/cold numbers. | "Cache" suggests performance only and hides that 128 b depends on it. |
| **Epoch-Pinned** | Mechanically exact; hints at the public epoch leak. | Jargon; says nothing about failure behaviour. |

**Winner: `Soft-State`**, always written with both numbers and never one alone: **"Soft-State (128 b warm / 95.7 b cold)"**. Profile ID example: `blincs128-soft-19-11`.

It is the only candidate that does not sound like "stateless plus something extra". It tells a developer this is a different operational class from the default.
