# SLINCS vNext — Pre-Freeze Audit & Decision Packet (21 Dec 2026)

*Prepared autonomously before freezing the SLINCS vNext definition. Zero upstream repository changes; all proofs, scripts, and diffs live in `jasonhadler25/blincs-drafts` and local scratch.*

## 1. Executive Verdict: Do NOT Freeze Yet — 10 Consensus Spec Fixes Identified

Two independent blind adversarial cryptographer audits (**Claude Opus** + **Gemini Neon**) attacked the draft vNext spec (`#145, #146, #150, #152–#157`). Every arithmetic figure checked out (`6,656 B`, `5,079,039 KG`, `21/5/36/9/40/9` folds, `251/256 b` digest parse at `N=160, H=35`, and **12/12 exact CNS binomial capacities** proved inside Lean 4.36.0 via factorial ratios). Both reviewers independently surfaced **10 concrete blockers/fixes** to lock down before tagging `SLINCS vNext Frozen`:

| # | Severity | Issue Found | Exact Recommended Fix |
|---:|---|---|---|
| 1 | **Blocker** | **Folding remainder ambiguity on `N=144` WOTS (`m=72, k=3`)** — carry-greedy (`72→24→8→4→2→1`, **5 passes**) and eager-remainder (`72→24→8→3→1`, **4 passes**) both take **36 calls** yet yield **different trees/roots** (proved in Lean `n144_carry_vs_eager_differ` + verified in Python KATs). | Pin one normative rule + remainder order (`hashed \|\| carried`) + `m=72, k=3` KAT. *(Eager-remainder is 1 pass shallower and matches current paper notation; carry-greedy matches `KFold.lean`.)* |
| 2 | **Blocker** | **Legacy `(h, u)` overflows 54 b on `0x6` & heap range included leaves** (`[1, 2^{a+1}-1]`). Legacy fails at `N=144, H=35` (`55 b`) and `N=160, H=34..35` (`55–56 b`). | Use **internal-only 1-indexed binary heaps**: `0x6 ∈ [1, 2^a-1]` (`a` b), `0xB ∈ [1, 2^{h_ℓ}-1]` (`h_ℓ` b); `0` invalid, root = `1`, leaves only from `0x5` / final `0xA`. |
| 3 | **Blocker** | **Missing global fixed tweak bit offsets** (and `d=4` overflows if `tree`+`leaf` are separate). | Freeze one LSB-first `u64 LE` layout per domain, independent of `(N, H, g)` — **all fit in `≤ 52 b`** (`0x4/0x5/0x6: 52b`, `0x7: 39b`, `0x8: 45b`, `0x9: 47b`, `0xA: 44b`, `0xB: 38b`); bits `[63:58] = 0` MUST-reject. |
| 4 | **Blocker** | **`SLINCS-s` zero-padding forgery trap on non-BLAKE3 bindings** (`M`, `M\|\|0x00`, `M\|\|0x00^64` collide unless `|M|` is bound). | Define `SLINCS-s` strictly as an **identical-output fast-path of `Π_msg(K, M)`** for `|M| ≤ 64 B` (never zero-padded; never `Mix64'`). Cap `|M| < 2^{61} B` globally (SHA-256 limit). |
| 5 | **Blocker** | **21-bit profile header cannot encode `g ∈ {1,2,6,7,8,10}` or `primId`, and has redundant alias fields** (`d, h_ℓ, g`). Also cross-profile `P`-reuse aliases layers `1..2`. | Freeze canonical non-redundant **32-bit LE header**: `ver(4b) \| secCode(2b) \| H-14(5b) \| primId(8b) \| mode(1b) \| reserved=0(12b)` — derive `d, h_ℓ, g` normatively, MUST-reject `(SHAKE128, N≥144)`. Define **`0xD`** (`SK_PROFILE_KDF`) + **`0xE`** (`PK_PROFILE_KDF`); pack `B = PK.root \|\| hdr(4B) \|\| 0^(28-n)` in `0x1`. |
| 6 | **Blocker** | **`0x8` accidentally listed in `Mix64'` range** + **`rotl128` byte-direction unspecified**. | Apply `Mix64'` strictly to **`0x5–0x7, 0x9–0xB`** (exclude `0x8`, `|X|=0`). Pin `rotl128(x, 8*s)` as `out[j] = in[(j - s) mod 16]` + ship KATs. |
| 7 | **Blocker** | **Per-primitive byte layouts missing** (esp. **Dual-pipe SHA-256** key/tweak placement & pipe separation; `BLAKE2s` key/tweak; `SHA-512/256` BE/LE order; `SHAKE` pad & lane map; `Π_msg` for SHA-256 cannot be prefix-keyed `K\|\|M`!). | Add normative byte-exact binding table + KATs for every claimed primitive (or drop Dual-pipe SHA-256 until specified). |
| 8 | **Blocker** | **Hidden-state rule wording** (`L_out ≤ W - 2N` vs. `L_prim = 256 > 224, 192` at `N=144,160`). | State normatively as **`g = ⌊min(L_prim, W - 2N) / N⌋ ≥ 1`** (plus sponge `c ≥ 2N`), explicitly discarding trailing `L_prim - g·N` bits. |
| 9 | **Blocker** | **Missing `X → (J, fidx)` bit order** + **domain-to-key table** + **`Π_PRF` `|X| ∈ {0, 32, 64}`** + **`VK` encoding**. | Pin LE bit-stream (`J` first, then `fidx_0..k-1`, upper bits ignored); explicit domain-to-key table; `VK = hdr \|\| P \|\| root` (or mandatory OID→`hdr`). |
| 10 | **Proof** | **`PK.root`-in-`0x1` requires 2-stage `ITSR-ctx`**, **128-bit classical BUFF-CEO ceiling at `N=144/160`** (256-bit internals), and **`+2` vs `+3` Verify delta**. | Restate `ITSR` as 2-stage (`P_1..P_U` → `B` commits `root_u\|\|hdr` → queries); document 128-bit BUFF-CEO ceiling for `N>128`; reconcile `DoubleAB` `+2` (`562`) vs `+3` (`563`). |

## 2. Open Human Decisions Waiting for You (Quick Picks)
1. **`N=144` WOTS `m=72, k=3` fold rule:** **Eager-remainder** (4 passes, matches current paper) vs. **Carry-greedy** (5 passes, matches `KFold.lean`)?
2. **`DoubleAB` scope:** Keep on `0x1/0x2` (heuristic hardener) and **drop on `0x3/0xC`** (Opus recommends dropping on PRF domains where it adds cost with zero generic proof gain), or keep uniformly?
3. **`PK` format:** Embed 4-byte `hdr` in `VK` (`hdr \|\| P \|\| root`, `36+n B`) or keep `PK = P \|\| root` (`32+n B`) OID-typed with `P_prof` (`0xE`) + `hdr`-in-`0x1`?
4. **Dual-pipe SHA-256:** Freeze exact CV/IV pipe separation + HMAC-style `Π_msg` before freeze, or defer SHA-256?
5. **SHAKE Row-0 tweak duplication:** Normative (all sponges) or optional non-normative hardening?

## 3. Ready Artifacts Produced This Autonomous Run
- **Lean 4.36.0 (`vnext-general/`, PR `#10`):** Expanded from 16 → **18 Mathlib-free modules** adding **`Mix64Prime.lean`** (`#150` P1 bijection + Freshman's-Dream zero-kernel proofs) and **`VNextFreezeIntegration.lean`** (all post-audit v2 theorems + exact 12/12 CNS binomial capacities via factorial ratio).
- **Executable Python v2 ref + KATs:** `slincs_vnext_ref_v2.py` + `slincs_vnext_kats_v2.json` (plus byte-for-byte Lean↔Python `Mix64'` kernel KAT match!).
- **Rendered HTML side-by-side diffs:** Every open review PR (`#2, #3, #6, #7, #9, #12`, plus `#11→#12` delta) now has a no-raw-LaTeX visual diff view on GitHub Pages.
- **Full adversarial reports:** `adv-opus.md` and `adv-neon.md` (fresh zero-hint contexts).
