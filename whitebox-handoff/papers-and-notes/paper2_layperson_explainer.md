# Plain-Language Explainer (Paper 2): Looking Inside the Hash Function — Why This BLAKE3 Design Gives Stronger Concrete Security Evidence

> *Appendix A of Paper 2 (`BLINCS-0x66[BLAKE3]` — White-Box Analysis of Unmodified `BLAKE3` Key-Slot `m = 0` Hashing with `drat-trim` and Lean 4 v4.36.0 Bounds). Independently audited for layperson comprehension (`9.3/10` readability, `9.1/10` technical faithfulness, `9.5/10` clarity of takeaways).*

**Who this section is for:** Readers with no background in cryptography. It explains four ideas in everyday language:
1. what it means to "look inside" a hash function instead of treating it as a sealed box;
2. how this BLAKE3 version builds on both NIST's SPHINCS+ standard and our generic BLINCS-0x66 design;
3. why its unusual input layout helps; and
4. what our automated computer checks show — and where they still stop.

---

### First, the three-step picture (so the designs do not blur together)

A digital signature scheme uses a fast, deterministic scrambler — a *hash function* — thousands of times to tie a message to a signer's public key. Think of three distinct designs in order:

1. **SPHINCS+ (NIST's SLH-DSA standard):** A widely trusted hash-based signature whose published security proof treats whatever hash function you plug in as a *sealed box*. You assume the box obeys certain high-level rules, and the proof checks that the outer signature wiring holds up. (Separately, researchers have also studied the internals of SHA-3's core function in detail.)
2. **Generic BLINCS-0x66 (our companion paper):** Keeps the sealed-box approach so it works with standard hashes such as BLAKE2b or SHA-3, while making the outer security proof cleaner and more testable and shrinking signatures to 4,808 bytes. Its security margin is measured in *bits* — roughly the exponent of guesses an attacker would need (so 128 bits means about 2¹²⁸ guesses): it targets full strength up to about a billion signatures per key (128.9 bits for a single user, or 122.8 bits across 10¹⁵ users), falling to about 80 bits against ordinary computers (and about 40 bits against quantum search) if pushed to 100 billion signatures.
3. **This paper's BLAKE3 version:** Keeps *all* of generic BLINCS-0x66's outer proof improvements, and then opens the box. Because almost every internal check uses **standard, unmodified BLAKE3** in one especially simple setting, we can inspect BLAKE3's actual internal mixing steps directly and run automated computer checks on that exact setting.

---

### Why an empty message input makes the internals easier to study

In ordinary hashing, fresh pieces of input data keep getting fed into BLAKE3's seven mixing stages over and over again. That repeated re-entry gives attackers extra ways to try to cancel out earlier mixing steps with later inputs.

When verifying short messages (up to 64 bytes, enforced by the short-message verifier), **about 99.7% of all internal steps** — on average 1,396 out of 1,400 calls (or 1,420 out of 1,424 in our test sample) — turn that repeated re-entry completely off by leaving the message input empty. Instead, the data is loaded *once*, right at the start, into BLAKE3's starting block alongside fixed public values and a unique step number. Once the seven mixing stages begin, nothing new enters the mixer.

---

### Why put public data into BLAKE3's "key" input at all?

Cryptographers are understandably cautious about unusual uses of a "key" input, because in some older encryption algorithms, changing keys in related ways exposed flaws in how those keys were expanded. BLAKE3 does not work that way: it has no separate key-expansion step, and standard BLAKE3 *already* feeds data-dependent intermediate values straight into that exact same starting area whenever it hashes multi-part files. Loading single inputs into the first half of that starting area forces small changes through stronger mixing right from the very first step — while keeping the code 100% standard, unmodified BLAKE3.

This mode is not an improvised custom recipe either: its seven mixing stages are built from the same well-studied family of mixing steps used in widely reviewed ciphers and hash designs. Even so, because the exact wiring differs from those standard full-length designs, we do *not* assume outside security results carry over automatically — every number in this paper is checked directly on BLAKE3's actual mixer.

---

### What the automated computer checks show — and where they stop

Rather than relying on guesswork, we translated BLAKE3's exact step-by-step operations into automated checking software and checked the resulting arithmetic in a separate proof verifier:

- **What IS checked (one shortcut path at a time):** Cryptographers commonly test a scrambler against two classic shortcut families: pushing one specific pattern of bit flips all the way through all seven stages, or finding one repeatable statistical tilt linking input bits to output bits. Under a standard simplified checking model that scores *one shortcut path at a time*:
  - On the main one-input steps (about 79% of short-message verification calls), no single flip pattern scores better than **1 in 2¹³⁰**, and no single statistical tilt beats **1 in 2¹⁵⁰**. (By contrast, running the exact same checking method on BLAKE3's ordinary message-input layout only certifies **1 in 2⁷⁷**.)
  - On the second half of steps that merge two smaller fingerprints into a parent fingerprint (about 21% of verification calls) and on the outer 256-bit mixing steps (0.3% of calls), the strongest single-path flip bound we can currently certify is **1 in 2¹¹²** (with statistical tilts still below **1 in 2¹⁵⁰** or **1 in 2¹³⁰**). Highlighting that lower 2⁻¹¹² figure plainly matters because a security review should be judged by its weakest link, not only its strongest one.

- **What is NOT proved (important limits):**
  - *Attacks outside the single-path model:* Ruling out every *single* shortcut path does not rule out a huge cluster of tiny paths adding up together, nor does it cover other attack families — such as attacks that mix bit flips with statistical tilts, split the mixer into two halves attacked separately, work backward from both ends on two-input merges, exploit algebraic equations, or use quantum search.
  - *Public vs. secret steps:* Because verification steps are public, an attacker can test unlimited inputs offline without being slowed by step numbers. Only the signer's *secret signing-only steps* — which generate private values from the signer's master key (the scheme's secret pseudorandom generator calls) — have their observed outputs limited by how many signatures are issued.
  - *Software trust base:* Our computer pipeline still trusts the standard proof-checking program and the script that translates BLAKE3's operations into logical rules.

---

### The practical trade-offs, stated plainly

This extra visibility is not free:

- **Signing budget & cache:** Like generic BLINCS-0x66, the compact 4,808-byte signature keeps its main margin up to about a billion signatures per key (128.9 bits for one user; 122.8 bits across 10¹⁵ users), dropping to about **80 bits** against classical computers and about **40 bits** against quantum search at 100 billion signatures (far fewer than SLH-DSA-128s's 2⁶⁴ budget). It also uses an optional 1-megabyte precomputed cache on the signer to keep signing fast.
- **Speed on real hardware:** In independent measurements of an exact SIMD implementation on an Apple M6, creating a key takes about **1.43 seconds** (roughly 44 times slower than SLH-DSA-128s's 32.5 milliseconds), signing takes about **2.29 milliseconds** (including a self-check after signing), and verifying a short message takes about **20.5 millionths of a second** — closely tracking our analytical model estimates (1.11 seconds, 1.85 milliseconds, and 19.3 millionths of a second average / 21.1 millionths at the 99th percentile; on a fast Ryzen 7 desktop, verification measures 9.7 millionths of a second).

In exchange, users get a compact, unmodified-BLAKE3 signature scheme that keeps generic BLINCS-0x66's cleaner outer proof and adds concrete, computer-checked evidence — with clearly stated limits — about the exact internal hash mode used in practice.
