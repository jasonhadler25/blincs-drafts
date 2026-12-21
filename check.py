#!/usr/bin/env python3
"""Clean isolated replay + 63 strict semantic controls + 38 kernel refutations for vnext-general (22 modules)."""
import hashlib, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
MODS = [
    "UnifiedTweak", "ProfileCounts", "WholeSecrets", "TriFold", "ParityLock",
    "FoldOptimality", "KFold", "DoubleProcess", "DoubleIndiff",
    "GeneralTree", "GeneralExtract", "GeneralUD",
    "BinaryDualParity", "ProfileAndRootBinding", "SetupBarrierAndTwoParam",
    "Mix64Prime", "VNextFreezeIntegration", "VNextByteLayouts",
    "VNextDeepReviewBreakthroughs",
    "VNextSelfDescribingH40AndTripwire",
    "VNextZeroDoubleHMsgAndSlotGrind",
    "VNextMaster",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SYNTACTIC_ERRORS = (
    "unknown identifier",
    "unknown constant",
    "unexpected token",
    "expected token",
    "invalid 'import'",
)

def run_lean(src: Path, olean_dir: Path, lean_path: str, timeout: int = 45, warn_as_err: bool = True):
    out = olean_dir / f"{src.stem}.olean"
    env = dict(os.environ, LEAN_PATH=lean_path, TMPDIR=str(olean_dir))
    cmd = [str(LEAN), "-M", "2600", "-j1"]
    if warn_as_err:
        cmd.append("-DwarningAsError=true")
    cmd += ["-o", str(out), str(src)]
    r = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=timeout)
    return r.returncode, r.stdout + r.stderr

def check_axioms(output: str, src: Path, mod: str) -> int:
    expected = re.findall(r"^#print\s+axioms\s+(\S+)", src.read_text(), re.M)
    if not expected:
        raise RuntimeError(f"{mod}: no #print axioms directives in source")
    # Fail-closed multi-line parser for Lean 4 `#print axioms` output.
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        re.S,
    )
    matches = list(pat.finditer(output))
    raw_headers = re.findall(r"depends on axioms:|does not depend on any axioms", output)
    if len(matches) != len(raw_headers):
        raise RuntimeError(f"{mod}: unparsed axiom report ({len(matches)} parsed vs {len(raw_headers)} headers)")
    if len(matches) != len(expected):
        raise RuntimeError(f"{mod}: expected {len(expected)} axiom reports, got {len(matches)}")
    seen_short = []
    for m in matches:
        decl, ax_str = m.group(1), m.group(2)
        seen_short.append(decl.split(".")[-1])
        if ax_str is not None:
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                raise RuntimeError(f"{mod}: disallowed axioms {bad} in {decl}")
    exp_short = [e.split(".")[-1] for e in expected]
    if seen_short != exp_short:
        raise RuntimeError(f"{mod}: axiom decl mismatch: {seen_short} != {exp_short}")
    return len(matches)

def clean_replay() -> Path:
    tmp = Path(tempfile.mkdtemp(prefix="vnext-clean-", dir=str(ROOT / "tmp")))
    ol = tmp / "olean"
    ol.mkdir()
    total_reports = 0
    manifest = []
    axiom_dump = []
    for mod in MODS:
        src = ROOT / "proof" / f"{mod}.lean"
        h = hashlib.sha256(src.read_bytes()).hexdigest()
        rc, out = run_lean(src, ol, str(ol))
        if rc != 0:
            raise RuntimeError(f"Clean build FAILED on {mod}:\n{out[:1500]}")
        n = check_axioms(out, src, mod)
        total_reports += n
        manifest.append(f"{h}  proof/{mod}.lean")
        axiom_dump.append(f"=== {mod} ({n} reports, sha256={h[:12]}) ===\n{out.strip()}\n")
        print(f"PASS {mod:24s}  reports={n:2d}  sha256={h[:12]}")
    (ROOT / "tmp" / "axioms16.txt").write_text("\n".join(axiom_dump))
    m_txt = "\n".join(manifest) + "\n"
    m_sha = hashlib.sha256(m_txt.encode()).hexdigest()
    print(f"CLEAN_REPLAY_OK modules={len(MODS)} reports={total_reports} manifest_sha256={m_sha}")
    return tmp

CONTROLS = [
    ("overflow-H36", "UnifiedTweak", "P.H ≤ 35", "P.H ≤ 36", 160, 175, "Application type mismatch"),
    ("heap-missing-msb", "UnifiedTweak", "def heapNode (h lv pos : Nat) : Nat := 2 ^ (h - lv) + pos", "def heapNode (h lv pos : Nat) : Nat := (h - lv) + pos", 45, 60, "omega could not prove"),
    ("wotsIdx-bad-shift", "UnifiedTweak", "wotsIdx P l tr lf * 2 ^ 9", "wotsIdx P l tr lf * 2 ^ 8", 230, 250, "omega could not prove"),
    ("wrong-trifold-formula", "ProfileCounts", "triCalls m = m / 2", "triCalls m = (m + 1) / 2", 18, 28, "unsolved goals"),
    ("wrong-slincs144-verify", "ProfileCounts", "verifyCalls slincs144_1e9 = 665", "verifyCalls slincs144_1e9 = 668", 115, 128, "decide"),
    ("wrong-slincs32e9-sig", "ProfileCounts", "sigBytes slincs128_32e9 = 6736", "sigBytes slincs128_32e9 = 6720", 125, 138, "decide"),
    ("wrong-g3-ceil", "WholeSecrets", "ceilDiv 2048 3 = 683", "ceilDiv 2048 3 = 682", 70, 82, "decide"),
    ("slice-overflow", "WholeSecrets", "(slot + 1) * nBytes ≤ W", "(slot + 2) * nBytes ≤ W", 62, 72, "omega could not prove"),
    ("trifold-tight-step", "TriFold", "∧ st < s + xs.length / 2 ∧", "∧ st < s + xs.length / 3 ∧", 132, 148, "unsolved goals"),
    ("trifold-wrong-arity", "TriFold", "(g.length = 2 ∨ g.length = 3)", "(g.length = 2 ∨ g.length = 4)", 155, 175, "Application type mismatch"),
    ("trifold-wrong-trace", "TriFold", "      triTrace comp s ys st = some g ∧", "      triTrace comp s xs st = some g ∧", 130, 145, "unsolved goals"),
    ("parity-distance-three", "ParityLock", "2 ≤ slotDiffs a0 a1 a2 b0 b1 b2", "3 ≤ slotDiffs a0 a1 a2 b0 b1 b2", 136, 152, "omega could not prove"),
    ("parity-wrong-bypass-rot", "ParityLock", "leadHalf c0 (xorNode c1 (rotl1 δ))", "leadHalf c0 (xorNode c1 (rotl2 δ))", 170, 188, "Type mismatch"),
    ("pigeonhole-strict-gt", "ParityLock",
     "∃ y : Fin B, K ≤ ((List.finRange A).filter fun x => decide (f x = y)).length := by",
     "∃ y : Fin B, K + 1 ≤ ((List.finRange A).filter fun x => decide (f x = y)).length := by", 240, 260, "Application type mismatch"),
    ("wrong-verify-top", "GeneralTree", "htRoot Pi pk c t (P.d - 1) 0", "htRoot Pi pk c t P.d 0", 290, 305, "Type mismatch"),
    ("drop-forsLeaf-col", "GeneralExtract",
     "ExactHit Pi pk c qs J fidx s ∨ FreshItsrWin Pi pk qs m J fidx",
     "FreshItsrWin Pi pk qs m J fidx", 312, 330, "Application type mismatch"),
    ("bad-agree-cutoff", "GeneralUD", "if dc ≥ t + 2 then", "if dc ≥ t + 1 then", 185, 200, "unsolved goals"),
    ("double-drop-trailing-A", "DoubleProcess",
     "def doublePass1In {w : Nat} (F0 : BitVec w → Nat → BitVec w)\n    (A B : BitVec w) (tag : Nat) : BitVec w × BitVec w × Nat :=\n  (B ^^^ F0 A tag, A, tag)",
     "def doublePass1In {w : Nat} (F0 : BitVec w → Nat → BitVec w)\n    (A B : BitVec w) (tag : Nat) : BitVec w × BitVec w × Nat :=\n  (B ^^^ F0 A tag, 0, tag)", 78, 92, "subst"),
    ("double-same-pass-bit", "DoubleProcess",
     "def pass1Site (P : Profile) (dom tag : Nat) : Site P := .double dom true tag",
     "def pass1Site (P : Profile) (dom tag : Nat) : Site P := .double dom false tag", 28, 42, "unsolved goals"),
    ("double-claim-no-repeats", "DoubleProcess",
     "(allOpts w q).countP (fun xs => !decide xs.Nodup) ≤ (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1)",
     "(allOpts w q).countP (fun xs => !decide xs.Nodup) ≤ 0", 518, 535, "Application type mismatch"),
    ("double-bad-birthday-half", "DoubleProcess",
     "(allOpts w q).countP (fun xs => !decide xs.Nodup) ≤ (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1)",
     "(allOpts w q).countP (fun xs => !decide xs.Nodup) ≤ (q * (q - 1) / 3) * (2 ^ w) ^ (q - 1)", 518, 535, "Application type mismatch"),
    ("double-zero-tv-error", "DoubleProcess",
     "    let err := (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q\n    realC ≤ idealC + err ∧ idealC ≤ realC + err := by",
     "    let err := 0\n    realC ≤ idealC + err ∧ idealC ≤ realC + err := by", 618, 635, "omega could not prove"),
    ("fold-mds42-bad-branch4", "FoldOptimality",
     "3 ≤ blockDiffs (mds42 a0 a1) (mds42 b0 b1) := by",
     "4 ≤ blockDiffs (mds42 a0 a1) (mds42 b0 b1) := by", 246, 265, "omega could not prove"),
    ("fold-mds42-bad-poly", "FoldOptimality",
     "def xtime8 (b : BitVec 8) : BitVec 8 :=\n  (b <<< 1) ^^^ (if b.msb then 0x1B#8 else 0#8)",
     "def xtime8 (b : BitVec 8) : BitVec 8 :=\n  (b <<< 1) ^^^ (if b.msb then 0x00#8 else 0#8)", 150, 168, "decide"),
    ("fold-gf-bad-xplus1-subset", "FoldOptimality",
     "def xtime3_8 (b : BitVec 8) : BitVec 8 := xtime8 (xtime2_8 b)",
     "def xtime3_8 (b : BitVec 8) : BitVec 8 := b ^^^ xtime8 b", 150, 168, "decide"),
    ("fold-wrong-fiber-coeff", "FoldOptimality",
     "gfLeadHalf c0' c1' c2' = gfLeadHalf c0 c1 c2 ↔\n    (c0' = c0 ∧ c1' = xorB c1 (xtime2B (xorB c2 c2'))) := by",
     "gfLeadHalf c0' c1' c2' = gfLeadHalf c0 c1 c2 ↔\n    (c0' = c0 ∧ c1' = xorB c1 (xtimeB (xorB c2 c2'))) := by", 415, 432, "Application type mismatch"),
    ("master-wrong-verify-597", "VNextMaster",
     "verifyCalls slincs128_1e9 = 598 ∧ sigBytes slincs128_1e9 = 6656",
     "verifyCalls slincs128_1e9 = 597 ∧ sigBytes slincs128_1e9 = 6656", 50, 75, "Application type mismatch"),
    ("kfold-wrong-calls-m2", "KFold",
     "if m ≤ 1 then 0 else (m + k - 3) / (k - 1)",
     "if m ≤ 1 then 0 else (m + k - 2) / (k - 1)", 178, 195, "omega could not prove"),
    ("kfold-bad-lower-bound", "KFold",
     "kCalls k t.leaves ≤ t.calls := by",
     "kCalls k t.leaves + 1 ≤ t.calls := by", 304, 322, "Type mismatch"),
    ("kfold-horner-allow-k9", "KFold",
     "(hlen : cs.length = mask.length) (hk : mask.length ≤ 8)",
     "(hlen : cs.length = mask.length) (hk : mask.length ≤ 9)", 734, 754, "omega could not prove"),
    ("kfold-step-too-narrow-6b", "KFold",
     "(∀ m, m ≤ 81 → kCalls k m < 2 ^ 7) := by",
     "(∀ m, m ≤ 81 → kCalls k m < 2 ^ 6) := by", 805, 822, "omega could not prove"),
    ("kfold-slot-missing-msb", "KFold",
     "def zeroIdxSlot (h lv pos : Nat) : Nat := 2 ^ (h - 1 - lv) + pos",
     "def zeroIdxSlot (h lv pos : Nat) : Nat := (h - 1 - lv) + pos", 818, 836, "omega could not prove"),
    ("kfold-rotl4-wrong-shift", "KFold",
     "xorB c0 (xorB (rotlBytes16 4 c1) (rotlBytes16 8 c2))",
     "xorB c0 (xorB (rotlBytes16 4 c1) (rotlBytes16 4 c2))", 900, 916, "Type mismatch"),
    ("doubleAB-zero-pass2-coll", "DoubleIndiff",
     "sameATagPairs qs * (2 ^ w) ^ (qs.length - 1)",
     "0", 245, 265, "`simp` made no progress"),
    ("doubleAB-zero-tv-error", "DoubleIndiff",
     "let err := 2 * ((q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q * (2 ^ w) ^ q)",
     "let err := 0", 676, 696, "omega could not prove"),
    ("opt1b-bad-gcd-32", "BinaryDualParity",
     "Nat.Coprime 31 128 ∧ Nat.Coprime 31 144 ∧ Nat.Coprime 31 160 := by",
     "Nat.Coprime 32 128 ∧ Nat.Coprime 31 144 ∧ Nat.Coprime 31 160 := by", 372, 385, "decide"),
    ("opt1b-wrong-d3-verify-695", "BinaryDualParity",
     "560 + 136 = 696 ∧",
     "560 + 136 = 695 ∧", 845, 865, "decide"),
    ("opt1b-step-6b-at-144", "BinaryDualParity",
     "kCalls 2 18 < 2 ^ 5 ∧ kCalls 2 81 < 2 ^ 7 ∧ 2 ^ 6 ≤ kCalls 2 72) := by",
     "kCalls 2 18 < 2 ^ 5 ∧ kCalls 2 81 < 2 ^ 6 ∧ 2 ^ 6 ≤ kCalls 2 72) := by", 850, 870, "decide"),
    ("profile-header-bad-20b", "ProfileAndRootBinding",
     "packProfileHeader p < 2 ^ 21 := by",
     "packProfileHeader p < 2 ^ 20 := by", 55, 65, "omega could not prove"),
    ("profile-drop-h0-pack", "ProfileAndRootBinding",
     "p.h0 + 32 * (p.h1 + 32 * (p.h2 + 32 * p.gTag))",
     "0 + 32 * (p.h1 + 32 * (p.h2 + 32 * p.gTag))", 65, 80, "omega could not prove"),
    ("bound-eo-zero-hits", "ProfileAndRootBinding",
     "pks.length * K * M ^ (pks.length - 1) := by",
     "0 := by", 230, 260, "Application type mismatch"),
    ("bl12-claim-strict-even", "SetupBarrierAndTwoParam",
     "l.length ≤ 2 * countVal true l ∨ l.length ≤ 2 * countVal false l := by",
     "l.length < 2 * countVal true l ∨ l.length < 2 * countVal false l := by", 48, 62, "omega could not prove"),
    ("two-param-bad-omega-minus1", "SetupBarrierAndTwoParam",
     "qs.length * ω * M ^ (qs.length - 1) := by",
     "qs.length * (ω - 1) * M ^ (qs.length - 1) := by", 255, 290, "Application type mismatch"),
    ("two-param-zero-hits", "SetupBarrierAndTwoParam",
     "(List.finRange M).countP (hitsRegisteredTarget targets t) ≤ ω := by",
     "(List.finRange M).countP (hitsRegisteredTarget targets t) ≤ 0 := by", 180, 205, "omega could not prove"),
    ("mix64p-claim-even-poly-inv", "Mix64Prime",
     "theorem evalPoly_odd_eq_zero (p : List Nat) (hodd : p.length % 2 = 1) (x : Lane)",
     "theorem evalPoly_odd_eq_zero (p : List Nat) (hodd : p.length % 2 = 0) (x : Lane)", 184, 202, "simp"),
    ("mix64p-wrong-det-parity", "Mix64Prime",
     "exact evalPoly_2x2_zero_kernel\n    [0, 32, 72] [64, 40, 8] [8, 40, 96] [0, 40, 16, 72, 48, 32]\n    (by decide) c0 c1 he0 he1",
     "exact evalPoly_2x2_zero_kernel\n    [0, 32, 72] [64, 40, 8] [8, 40, 96] [0, 40, 16, 72, 48]\n    (by decide) c0 c1 he0 he1", 448, 456, "decide"),
    ("mix64p-bad-byte-shift", "Mix64Prime",
     "8 % 8 = 0 ∧ 32 % 8 = 0 ∧ 40 % 8 = 0 ∧ 64 % 8 = 0 := by decide",
     "8 % 8 = 0 ∧ 32 % 8 = 0 ∧ 40 % 8 = 0 ∧ 65 % 8 = 0 := by decide", 293, 300, "decide"),
    ("freeze-wrong-shake128-g11", "VNextFreezeIntegration",
     "(groupWidth 1600 1344 128 = 10 ∧ 256 < 2 * 144 ∧ 256 < 2 * 160) := by decide",
     "(groupWidth 1600 1344 128 = 11 ∧ 256 < 2 * 144 ∧ 256 < 2 * 160) := by decide", 136, 150, "decide"),
    ("freeze-header-overflow-19b", "VNextFreezeIntegration",
     "packCanonHeader32 p < 2 ^ 20 ∧ packCanonHeader32 p < 2 ^ 32 := by",
     "packCanonHeader32 p < 2 ^ 19 ∧ packCanonHeader32 p < 2 ^ 32 := by", 108, 122, "omega could not prove"),
    ("freeze-legacy-0x6-fits-160", "VNextFreezeIntegration",
     "(54 < 35 + 5 + 4 + 11) ∧ (54 < 34 + 5 + 4 + 12) ∧ (54 < 35 + 5 + 4 + 12) := by decide",
     "(54 < 35 + 5 + 4 + 11) ∧ (54 < 34 + 5 + 4 + 12) ∧ (35 + 5 + 4 + 12 ≤ 54) := by decide", 174, 194, "decide"),
    ("byte-zeroPad64-no-collision", "VNextByteLayouts",
     "m1 ≠ m2 ∧ zeroPad64 m1 = zeroPad64 m2 := by decide",
     "m1 ≠ m2 ∧ zeroPad64 m1 ≠ zeroPad64 m2 := by decide", 96, 110, "decide"),
    ("byte-mix64p-includes-0x8", "VNextByteLayouts",
     "theorem mix64p_excludes_0x8 : mix64pEligible 0x8 = false := by decide",
     "theorem mix64p_excludes_0x8 : mix64pEligible 0x8 = true := by decide", 118, 130, "decide"),
    ("byte-digest-tightest-254", "VNextByteLayouts",
     "35 + 22 * 10 = 255 ∧ 35 + 25 * 9 = 260 ∧ 256 < 260 := by decide",
     "35 + 22 * 10 = 254 ∧ 35 + 25 * 9 = 260 ∧ 256 < 260 := by decide", 230, 246, "decide"),
    ("deep-mix64star-bad-det", "VNextDeepReviewBreakthroughs",
     "evalPoly_2x2_zero_kernel [48, 104, 120] [56, 88, 120] [32, 96] [8, 40, 80]",
     "evalPoly_2x2_zero_kernel [48, 104] [56, 88] [32, 96] [8, 40]", 183, 192, "decide"),
    ("deep-keccak-rot24-0nl", "VNextDeepReviewBreakthroughs",
     "((List.range 32).all fun m => 1 ≤ chiRowExtraNL [1, 4] m) = true ∧",
     "((List.range 32).all fun m => 2 ≤ chiRowExtraNL [1, 4] m) = true ∧", 248, 258, "decide"),
    ("deep-door3-not-nodup", "VNextDeepReviewBreakthroughs",
     "ys = [0, 3, 4, 2] ∧ ys.Nodup ∧ 64 + 64 = 128",
     "ys = [0, 3, 4, 2] ∧ ys.Nodup ∧ 64 + 64 = 129", 262, 272, "decide"),
    ("h40-shape-too-narrow-28b", "VNextSelfDescribingH40AndTripwire",
     "packShape32 s < 2 ^ 29 ∧ packShape32 s < 2 ^ 32 := by",
     "packShape32 s < 2 ^ 28 ∧ packShape32 s < 2 ^ 32 := by", 68, 79, "omega could not prove"),
    ("h40-tweak-overflow-57b", "VNextSelfDescribingH40AndTripwire",
     "encodeH40 a logK s < 2 ^ 58 ∧ 64 * encodeH40 a logK s + 31 < 2 ^ 64 := by",
     "encodeH40 a logK s < 2 ^ 57 ∧ 64 * encodeH40 a logK s + 31 < 2 ^ 64 := by", 210, 226, "Application type mismatch"),
    ("h40-twk-wrong-slice-split", "VNextSelfDescribingH40AndTripwire",
     "(pt.extractLsb' 40 24, pt.extractLsb' 0 40)",
     "(pt.extractLsb' 39 24, pt.extractLsb' 0 40)", 294, 312, "`simp` made no progress"),
    ("h40-rslot-const-not-bij", "VNextSelfDescribingH40AndTripwire",
     "def rSlotMask (r0 ctr : BitVec 32) : BitVec 32 := r0 ^^^ ctr",
     "def rSlotMask (r0 ctr : BitVec 32) : BitVec 32 := ctr", 405, 435, "Type mismatch"),
    ("zdouble-kmsg-overflow", "VNextZeroDoubleHMsgAndSlotGrind",
     "28 + 4 + 16 ≤ 64 ∧ 28 + 4 + 18 ≤ 64 ∧ 28 + 4 + 20 ≤ 64 := by decide",
     "28 + 4 + 16 ≤ 64 ∧ 28 + 4 + 18 ≤ 64 ∧ 28 + 4 + 33 ≤ 64 := by decide", 50, 58, "decide"),
    ("zdouble-grind-bad-count", "VNextZeroDoubleHMsgAndSlotGrind",
     "(List.finRange Jtot).countP A := by",
     "(List.finRange Jtot).countP A + 1 := by", 215, 226, "Type mismatch"),
    ("zdouble-rslot-fiber-two", "VNextZeroDoubleHMsgAndSlotGrind",
     "(allBV w).countP (fun r0 => decide (r0 ^^^ ctr = y)) = 1 := by",
     "(allBV w).countP (fun r0 => decide (r0 ^^^ ctr = y)) = 2 := by", 268, 280, "Type mismatch"),
]

def run_controls(clean_dir: Path):
    ol = clean_dir / "olean"
    for name, mod, old, new, exp_line_lo, exp_line_hi, exp_sub in CONTROLS:
        src = (ROOT / "proof" / f"{mod}.lean").read_text()
        cnt = src.count(old)
        if cnt != 1:
            raise RuntimeError(f"Control {name}: expected unique match in {mod}.lean, found {cnt}")
        mut_dir = Path(tempfile.mkdtemp(prefix=f"ctrl-{name}-", dir=str(clean_dir)))
        mut_src = mut_dir / f"{mod}.lean"
        mut_src.write_text(src.replace(old, new, 1))
        rc, out = run_lean(mut_src, mut_dir, f"{mut_dir}:{ol}", warn_as_err=False)
        if rc == 0:
            raise RuntimeError(f"NEGATIVE CONTROL FAILED (unexpectedly compiled): {name}")
        err_lines = [ln.replace(str(mut_dir) + "/", "") for ln in out.splitlines() if ": error" in ln]
        if not err_lines:
            raise RuntimeError(f"Control {name}: nonzero exit but no ': error' line:\n{out[:400]}")
        for el in err_lines:
            for bad in SYNTACTIC_ERRORS:
                if bad in el:
                    raise RuntimeError(f"Control {name} hit syntactic/lint error ({bad}): {el}")
        # Verify at least one error falls in the expected [exp_line_lo, exp_line_hi] window with exp_sub.
        matched = None
        for el in err_lines:
            m = re.match(rf"{re.escape(mod)}\.lean:(\d+):\d+: error: (.*)", el)
            if m:
                ln_no, msg = int(m.group(1)), m.group(2)
                if exp_line_lo <= ln_no <= exp_line_hi and exp_sub in msg:
                    matched = el
                    break
        if matched is None:
            raise RuntimeError(
                f"Control {name}: no error in lines {exp_line_lo}..{exp_line_hi} containing {exp_sub!r}; got:\n"
                + "\n".join(err_lines[:4])
            )
        print(f"REJECTED {name:26s} ({mod:14s}) -> {matched[:110]}")
    print(f"CONTROLS_OK rejected={len(CONTROLS)}/{len(CONTROLS)}")

REFUTATIONS = [
    ("refute-no-repeats", "DoubleProcess", """
import DoubleProcess
open SlincsVNext.DoubleProcess
theorem refute_no_repeats :
    ¬ (∀ w q, (allOpts w q).countP (fun xs => !decide xs.Nodup) ≤ 0) := by
  intro h
  have h12 := h 1 2
  have hval : (allOpts 1 2).countP (fun xs => !decide xs.Nodup) = 2 := by decide
  omega
#print axioms refute_no_repeats
"""),
    ("refute-birthday-div3", "DoubleProcess", """
import DoubleProcess
open SlincsVNext.DoubleProcess
theorem refute_birthday_div3 :
    ¬ (∀ w q, (allOpts w q).countP (fun xs => !decide xs.Nodup) ≤ (q * (q - 1) / 3) * (2 ^ w) ^ (q - 1)) := by
  intro h
  have h12 := h 1 2
  have hval : (allOpts 1 2).countP (fun xs => !decide xs.Nodup) = 2 := by decide
  have hrhs : (2 * (2 - 1) / 3) * (2 ^ 1) ^ (2 - 1) = 0 := by decide
  omega
#print axioms refute_birthday_div3
"""),
    ("refute-zero-tv-error", "DoubleProcess", """
import DoubleProcess
open SlincsVNext.DoubleProcess
theorem refute_zero_tv_error :
    ¬ (∀ (E : List (BitVec 1) → Bool),
        totalAdaptiveCount (fun x => x) (fun _ (_ : Unit) => 0#1) (fun _ => 0)
          (fun _ _ => 0#1) (fun _ => ()) E 2 ≤
        totalUniformCount 1 E 2) := by
  intro h
  let E : List (BitVec 1) → Bool := fun xs =>
    match xs with
    | [a, b] => decide (a = b)
    | _ => false
  have hle := h E
  have hreal : totalAdaptiveCount (fun x => x) (fun _ (_ : Unit) => 0#1) (fun _ => 0)
      (fun _ _ => 0#1) (fun _ => ()) E 2 = 12 := by decide
  have hideal : totalUniformCount 1 E 2 = 8 := by decide
  omega
#print axioms refute_zero_tv_error
"""),
    ("refute-wrong-fiber-coeff", "FoldOptimality", """
import FoldOptimality
open SlincsVNext.FoldOptimality
theorem refute_wrong_fiber_coeff :
    ¬ (∀ c0 c1 c2 c0' c1' c2' : Node128B,
        gfLeadHalf c0' c1' c2' = gfLeadHalf c0 c1 c2 ↔
        (c0' = c0 ∧ c1' = xorB c1 (xtimeB (xorB c2 c2')))) := by
  intro h
  let oneB : Node128B := fun _ => 1#8
  have hiff := (h zeroB zeroB zeroB zeroB (xtimeB oneB) oneB).mpr ⟨rfl, ?_⟩
  · have hp := congrFun (Prod.mk.inj hiff).1 ⟨0, by decide⟩
    have hne : gfParity zeroB (xtimeB oneB) oneB ⟨0, by decide⟩ ≠ gfParity zeroB zeroB zeroB ⟨0, by decide⟩ := by decide
    exact hne hp
  · funext i; unfold xorB xtimeB zeroB oneB; dsimp only; decide
#print axioms refute_wrong_fiber_coeff
"""),
    ("refute-verify-597", "VNextMaster", """
import VNextMaster
open SlincsVNext.Counts
theorem refute_verify_597 : ¬ (verifyCalls slincs128_1e9 = 597) := by
  have h := blincs_vnext_anchor.2.2.2.1
  omega
#print axioms refute_verify_597
"""),
    ("refute-horner-k9-no-cancel", "KFold", """
import KFold
open SlincsVNext.FoldOptimality SlincsVNext.KFold
theorem refute_horner_k9_no_cancel :
    ¬ (∀ (cs : List Node128B) (mask : List Bool) (δ : Node128B),
        cs.length = mask.length → mask.length ≤ 9 → (∃ b ∈ mask, b = true) → δ ≠ zeroB →
        gfHornerParity (List.zipWith (fun c b => if b then xorB c δ else c) cs mask) ≠ gfHornerParity cs) := by
  intro h
  let oneB : Node128B := fun _ => 1#8
  let mask9 : List Bool := [true, true, false, true, true, false, false, false, true]
  let zs9 : List Node128B := List.replicate 9 zeroB
  have hne := h zs9 mask9 oneB (by decide) (by decide) ⟨true, by decide, rfl⟩
    (fun heq => by have := congrFun heq ⟨0, by decide⟩; revert this; decide)
  have hzero : gfHornerParity zs9 = zeroB := by
    funext i; simp [gfHornerParity, zs9, zeroB, xorB, xtimeB, xtime8]
  have hx0 : xorB zeroB oneB = oneB := by
    funext i; simp [xorB, zeroB, oneB]
  have hcancel : gfHornerParity (List.zipWith (fun c b => if b then xorB c oneB else c) zs9 mask9) = zeroB := by
    have hzip : List.zipWith (fun c b => if b then xorB c oneB else c) zs9 mask9 =
        mask9.map (fun b => if b then oneB else zeroB) := by
      simp [zs9, mask9, hx0]
    rw [hzip]; exact gfHornerParity_sharp_k9
  exact hne (by rw [hcancel, hzero])
#print axioms refute_horner_k9_no_cancel
"""),
    ("refute-rotl4-same-shift-bypass", "KFold", """
import KFold
open SlincsVNext.FoldOptimality SlincsVNext.KFold
theorem refute_rotl4_same_shift_bypass :
    ¬ (∀ dc1 dc2 : Node128B,
        xorB zeroB (xorB (rotlBytes16 4 dc1) (rotlBytes16 4 dc2)) = zeroB →
        (dc1 ≠ zeroB ∨ dc2 ≠ zeroB) →
        hasEvenWordNonzero dc1 ∨ hasEvenWordNonzero dc2) := by
  intro h
  -- Byte 4 lies in odd word 1 (`(4 / 4) % 2 = 1`), so `oddByte` has NO nonzero even-word byte!
  let oddByte : Node128B := fun i => if i.val = 4 then 1#8 else 0#8
  have hdp : xorB zeroB (xorB (rotlBytes16 4 oddByte) (rotlBytes16 4 oddByte)) = zeroB := by
    funext i; simp [xorB, zeroB]
  have hne : oddByte ≠ zeroB := fun heq => by
    have := congrFun heq ⟨4, by decide⟩; revert this; decide
  rcases h oddByte oddByte hdp (Or.inl hne) with ⟨i, heven, hnz⟩ | ⟨i, heven, hnz⟩
  · have hi : i.val = 4 := Classical.byContradiction fun hne4 => hnz (by simp [oddByte, hne4])
    rw [hi] at heven; revert heven; decide
  · have hi : i.val = 4 := Classical.byContradiction fun hne4 => hnz (by simp [oddByte, hne4])
    rw [hi] at heven; revert heven; decide
#print axioms refute_rotl4_same_shift_bypass
"""),
    ("refute-parityRot4K-k5-nocancel", "KFold", """
import KFold
open SlincsVNext.FoldOptimality SlincsVNext.KFold
theorem refute_parityRot4K_k5_nocancel :
    ¬ (∀ (c0 c1 c2 c3 c4 δ : Node128B), δ ≠ zeroB →
        parityRotBytes4K [xorB c0 δ, c1, c2, c3, xorB c4 δ] ≠
        parityRotBytes4K [c0, c1, c2, c3, c4]) := by
  intro h
  let oneB : Node128B := fun _ => 1#8
  have hne : oneB ≠ zeroB := fun heq => by
    have := congrFun heq ⟨0, by decide⟩; revert this; decide
  exact h zeroB zeroB zeroB zeroB zeroB oneB hne (parityRotBytes4K_k5_cancel zeroB zeroB zeroB zeroB zeroB oneB)
#print axioms refute_parityRot4K_k5_nocancel
"""),
    ("refute-kfold-step-6b", "KFold", """
import KFold
open SlincsVNext.KFold
theorem refute_kfold_step_6b :
    ¬ (∀ k, 2 ≤ k → ∀ m, m ≤ 81 → kCalls k m < 2 ^ 6) := by
  intro h
  have h80 := h 2 (by decide) 81 (by decide)
  have hv : kCalls 2 81 = 80 := by decide
  omega
#print axioms refute_kfold_step_6b
"""),
    ("refute-doubleAB-zero-pass2-coll", "DoubleIndiff", """
import DoubleIndiff
open SlincsVNext.DoubleProcess SlincsVNext.DoubleIndiff
theorem refute_doubleAB_zero_pass2_coll :
    ¬ (∀ qs : List (BitVec 1 × BitVec 1 × Nat),
        (allOpts 1 qs.length).countP (fun ys => !decide (pass2Inputs qs ys).Nodup) ≤ 0) := by
  intro h
  let qs : List (BitVec 1 × BitVec 1 × Nat) := [(0#1, 0#1, 0), (0#1, 1#1, 0)]
  have hle := h qs
  have hval : (allOpts 1 qs.length).countP (fun ys => !decide (pass2Inputs qs ys).Nodup) = 2 := by
    decide
  omega
#print axioms refute_doubleAB_zero_pass2_coll
"""),
    ("refute-doubleAB-zero-tv-error", "DoubleIndiff", """
import DoubleIndiff
open SlincsVNext.DoubleProcess SlincsVNext.DoubleIndiff
theorem refute_doubleAB_zero_tv_error :
    ¬ (∀ (E : List (BitVec 1) → Bool),
        totalAdaptiveABCount (fun x => x) (fun _ (_ : Unit) => 0#1) (fun _ => 0)
          (fun _ => ()) E 2 ≤
        totalUniformABCount 1 E 2) := by
  intro h
  let E : List (BitVec 1) → Bool := fun xs =>
    match xs with
    | [a, b] => decide (a = b)
    | _ => false
  have hle := h E
  have hreal : totalAdaptiveABCount (fun x => x) (fun _ (_ : Unit) => 0#1) (fun _ => 0)
      (fun _ => ()) E 2 = 40 := by decide
  have hideal : totalUniformABCount 1 E 2 = 32 := by decide
  omega
#print axioms refute_doubleAB_zero_tv_error
"""),
    ("refute-kfold-wrong-calls-m2", "KFold", """
import KFold
open SlincsVNext.KFold
theorem refute_kfold_wrong_calls_m2 :
    ¬ (∀ (k : Nat) (hk : 2 ≤ k) (m : Nat),
        kFoldCount k hk m = if m ≤ 1 then 0 else (m + k - 2) / (k - 1)) := by
  intro h
  have h33 := h 3 (by decide) 3
  rw [kFoldCount_eq_kCalls] at h33
  have h1 : kCalls 3 3 = 1 := by decide
  have h2 : (if 3 ≤ 1 then 0 else (3 + 3 - 2) / (3 - 1)) = 2 := by decide
  omega
#print axioms refute_kfold_wrong_calls_m2
"""),
    ("refute-kfold-bad-lower-bound", "KFold", """
import KFold
open SlincsVNext.KFold
theorem refute_kfold_bad_lower_bound :
    ¬ (∀ (t : FoldTree), t.Valid 3 → kCalls 3 t.leaves + 1 ≤ t.calls) := by
  intro h
  have hleaf := h .leaf trivial
  simp [FoldTree.leaves, FoldTree.calls, kCalls] at hleaf
#print axioms refute_kfold_bad_lower_bound
"""),
    ("refute-kfold-slot-missing-msb", "KFold", """
import KFold
open SlincsVNext.KFold
theorem refute_kfold_slot_missing_msb :
    ¬ (∀ h lv1 pos1 lv2 pos2,
        lv1 < h → pos1 < 2 ^ (h - 1 - lv1) →
        lv2 < h → pos2 < 2 ^ (h - 1 - lv2) →
        (h - 1 - lv1) + pos1 = (h - 1 - lv2) + pos2 →
        lv1 = lv2 ∧ pos1 = pos2) := by
  intro h
  have hc := h 3 0 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
#print axioms refute_kfold_slot_missing_msb
"""),
    ("refute-pack1-rotl64-prefix-zero-kernel", "BinaryDualParity", """
import BinaryDualParity
open SlincsVNext.BinaryDualParity
theorem refute_pack1_rotl64_prefix_zero_kernel :
    ¬ (∀ x : BitVec 128, foldPrefix (n := 16) (P := 32) x (rotl 128 x 64) = 0 → x = 0) := by
  intro h
  have h1 : foldPrefix (n := 16) (P := 32) (allOnes 128) (rotl 128 (allOnes 128) 64) = 0 :=
    (pack1_via_pack2_prefix_kernel_iff_128 (allOnes 128)).mpr (Or.inr rfl)
  have h0 : allOnes 128 = 0 := h (allOnes 128) h1
  exact (by decide : allOnes 128 ≠ 0) h0
#print axioms refute_pack1_rotl64_prefix_zero_kernel
"""),
    ("refute-opt1b-plain-p0-injective", "BinaryDualParity", """
import BinaryDualParity
open SlincsVNext.BinaryDualParity
theorem refute_opt1b_plain_p0_injective :
    ¬ (∀ L R L' R' : BitVec 144, parity0 L' R' = parity0 L R → L' = L ∧ R' = R) := by
  intro h
  have h1 : (1#144 : BitVec 144) ≠ 0 := by decide
  obtain ⟨hne, heq⟩ := plain_p0_bypass_exists (0 : BitVec 144) (0 : BitVec 144) (1#144) h1
  obtain ⟨hL, hR⟩ := h 0 0 _ _ heq
  exact hne (Prod.ext hL hR)
#print axioms refute_opt1b_plain_p0_injective
"""),
    ("refute-unbound-eo-holds", "ProfileAndRootBinding", """
import ProfileAndRootBinding
open SlincsVNext.ProfileAndRootBinding
theorem refute_unbound_eo_holds :
    ¬ (∀ (pk1 pk2 : PubKey Bool Bool) (m : Unit) (σ : Sig Unit Unit),
        verifyUnbound (fun s _ _ => s) (fun s _ d => s && d) pk1 m σ →
        verifyUnbound (fun s _ _ => s) (fun s _ d => s && d) pk2 m σ →
        pk1 = pk2) := by
  intro h
  let pk1 : PubKey Bool Bool := ⟨false, false⟩
  have hv1 : verifyUnbound (fun s _ _ => s) (fun s _ d => s && d) pk1 () ⟨(), ()⟩ := rfl
  obtain ⟨pk2, hne, hv2⟩ :=
    unbound_hmsg_breaks_exclusive_ownership (fun s _ _ => s) (fun s _ d => s && d) pk1 () ⟨(), ()⟩ true (by decide)
  exact hne (h pk1 pk2 () ⟨(), ()⟩ hv1 hv2).symm
#print axioms refute_unbound_eo_holds
"""),
    ("refute-bound-eo-zero-hits", "ProfileAndRootBinding", """
import ProfileAndRootBinding
open SlincsVNext.ProfileAndRootBinding
theorem refute_bound_eo_zero_hits :
    ¬ (∀ (pks : List (PubKey Unit (Fin 2))),
        (allFinTuples 2 pks.length).countP (anyBoundKeyVerifies (fun _ _ d => d) () pks) ≤ 0) := by
  intro h
  have h1 := h [⟨(), ⟨0, by decide⟩⟩]
  simp only [List.length_cons, List.length_nil] at h1
  have hv : (allFinTuples 2 1).countP (anyBoundKeyVerifies (fun _ _ d => d) () [⟨(), ⟨0, by decide⟩⟩]) = 1 := by decide
  rw [hv] at h1; omega
#print axioms refute_bound_eo_zero_hits
"""),
    ("refute-profile-header-drop-h0", "ProfileAndRootBinding", """
import ProfileAndRootBinding
open SlincsVNext.ProfileAndRootBinding
theorem refute_profile_header_drop_h0 :
    ¬ (∀ p1 p2 : PackedProfile, p1.Valid → p2.Valid →
        p1.secCode + 4 * (p1.dCode + 4 * (0 + 32 * (p1.h1 + 32 * (p1.h2 + 32 * p1.gTag)))) =
        p2.secCode + 4 * (p2.dCode + 4 * (0 + 32 * (p2.h1 + 32 * (p2.h2 + 32 * p2.gTag)))) → p1 = p2) := by
  intro h
  have hv30 : prof_H30.Valid := by unfold PackedProfile.Valid prof_H30; decide
  have hv31 : prof_H31.Valid := by unfold PackedProfile.Valid prof_H31; decide
  have heq := h prof_H30 prof_H31 hv30 hv31 rfl
  exact (by decide : prof_H30 ≠ prof_H31) heq
#print axioms refute_profile_header_drop_h0
"""),
    ("refute-even-list-strict-majority", "SetupBarrierAndTwoParam", """
import SetupBarrierAndTwoParam
open SlincsVNext.SetupBarrierAndTwoParam
theorem refute_even_list_strict_majority :
    ¬ (∀ l : List Bool, l.length < 2 * countVal true l ∨ l.length < 2 * countVal false l) := by
  intro h
  have h2 := h [true, false]
  have ht : countVal true [true, false] = 1 := by decide
  have hf : countVal false [true, false] = 1 := by decide
  simp [ht, hf] at h2
#print axioms refute_even_list_strict_majority
"""),
    ("refute-bound-eo-needs-hbal", "ProfileAndRootBinding", """
import ProfileAndRootBinding
open SlincsVNext.ProfileAndRootBinding
theorem refute_bound_eo_needs_hbal :
    ¬ (∀ (recomputeRoot : Unit → Unit → Fin 2 → Fin 2)
        (pks : List (PubKey Unit (Fin 2))), pks.Nodup →
        (allFinTuples 2 pks.length).countP (anyBoundKeyVerifies recomputeRoot () pks) ≤
          pks.length * 1 * 2 ^ (pks.length - 1)) := by
  intro h
  -- Constant recomputeRoot maps BOTH digests in Fin 2 to root 0 (violating K = 1 `hbal`!).
  let pk0 : PubKey Unit (Fin 2) := ⟨(), ⟨0, by decide⟩⟩
  have h1 := h (fun _ _ _ => ⟨0, by decide⟩) [pk0] (by simp)
  simp only [List.length_cons, List.length_nil] at h1
  have hv : (allFinTuples 2 1).countP (anyBoundKeyVerifies (fun _ _ _ => ⟨0, by decide⟩) () [pk0]) = 2 := by decide
  rw [hv] at h1; omega
#print axioms refute_bound_eo_needs_hbal
"""),
    ("refute-two-param-omega2-cap-1q", "SetupBarrierAndTwoParam", """
import SetupBarrierAndTwoParam
open SlincsVNext.ProfileAndRootBinding SlincsVNext.SetupBarrierAndTwoParam
theorem refute_two_param_omega2_cap_1q :
    ¬ (∀ (targets : List (Bool × Nat × Fin 4)),
        (∀ t : Bool, (targets.filter fun r => r.1 == t).length ≤ 2) →
        ∀ qs : List (Bool × Nat), qs.Nodup →
          (∀ q ∈ qs, q ∉ targets.map fun r => (r.1, r.2.1)) →
          (allFinTuples 4 qs.length).countP (anyQueryHitsTarget targets qs) ≤
            qs.length * 1 * 4 ^ (qs.length - 1)) := by
  intro h
  let ts : List (Bool × Nat × Fin 4) := [(true, 0, ⟨0, by decide⟩), (true, 1, ⟨1, by decide⟩)]
  have hcap : ∀ t : Bool, (ts.filter fun r => r.1 == t).length ≤ 2 := by decide
  have h1 := h ts hcap [(true, 2)] (by simp) (by decide)
  simp only [List.length_cons, List.length_nil] at h1
  have hv : (allFinTuples 4 1).countP (anyQueryHitsTarget ts [(true, 2)]) = 2 := by decide
  rw [hv] at h1; omega
#print axioms refute_two_param_omega2_cap_1q
"""),
    ("refute-two-param-zero-hits-q1", "SetupBarrierAndTwoParam", """
import SetupBarrierAndTwoParam
open SlincsVNext.ProfileAndRootBinding SlincsVNext.SetupBarrierAndTwoParam
theorem refute_two_param_zero_hits_q1 :
    ¬ (∀ (targets : List (Bool × Nat × Fin 2)) (qs : List (Bool × Nat)),
        qs.Nodup → (∀ q ∈ qs, q ∉ targets.map fun r => (r.1, r.2.1)) →
        (allFinTuples 2 qs.length).countP (anyQueryHitsTarget targets qs) ≤ 0) := by
  intro h
  let ts : List (Bool × Nat × Fin 2) := [(true, 0, ⟨0, by decide⟩)]
  have h1 := h ts [(true, 1)] (by simp) (by decide)
  simp only [List.length_cons, List.length_nil] at h1
  have hv : (allFinTuples 2 1).countP (anyQueryHitsTarget ts [(true, 1)]) = 1 := by decide
  rw [hv] at h1; omega
#print axioms refute_two_param_zero_hits_q1
"""),
    ("refute-even-poly-zero-kernel", "Mix64Prime", """
import Mix64Prime
open SlincsVNext.Mix64Prime
theorem refute_even_poly_zero_kernel :
    ¬ (∀ (p : List Nat), p.length % 2 = 0 → ∀ (x : Lane), evalPoly p x = 0 → x = 0) := by
  intro h
  have h1 := h [0, 0] (by decide) 1 (by simp [evalPoly, rotl128_r0, BitVec.xor_self])
  exact (by decide : (1 : Lane) ≠ 0) h1
#print axioms refute_even_poly_zero_kernel
"""),
    ("refute-mix64p-4child-r0col-inj", "Mix64Prime", """
import Mix64Prime
open SlincsVNext.Mix64Prime
theorem refute_mix64p_4child_r0col_inj :
    ¬ (∀ Δx : Block64, (mix64Prime Δx).1 = 0 ∧ (mix64Prime Δx).2.1 = 0 → Δx = (0, 0, 0, 0)) := by
  intro h
  obtain ⟨Δx, hne, h0, h1⟩ := mix64Prime_4child_r0col_cancel
  exact hne (h Δx ⟨h0, h1⟩)
#print axioms refute_mix64p_4child_r0col_inj
"""),
    ("refute-n144-carry-eq-eager", "VNextFreezeIntegration", """
import VNextFreezeIntegration
open SlincsVNext.FreezeIntegration
theorem refute_n144_carry_eq_eager :
    ¬ (carrySchedule72 = eagerSchedule72) :=
  n144_carry_vs_eager_differ.2.2.2.2
#print axioms refute_n144_carry_eq_eager
"""),
    ("refute-shake128-144-valid", "VNextFreezeIntegration", """
import VNextFreezeIntegration
open SlincsVNext.FreezeIntegration
theorem refute_shake128_144_valid :
    ¬ (∀ p : CanonProfileHeader32, p.ver < 16 → p.secCode ≤ 2 → p.hOff ≤ 21 →
        p.primId ≤ 5 → p.mode ≤ 1 → p.Valid) := by
  intro h
  exact shake128_144_invalid (h ⟨1, 1, 16, 5, 0⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
#print axioms refute_shake128_144_valid
"""),
    ("refute-zero-pad-injective", "VNextByteLayouts", """
import VNextByteLayouts
open SlincsVNext.ByteLayouts
theorem refute_zero_pad_injective :
    ¬ (∀ m1 m2 : List (BitVec 8), m1.length ≤ 64 → m2.length ≤ 64 →
        zeroPad64 m1 = zeroPad64 m2 → m1 = m2) := by
  intro h
  obtain ⟨hne, heq⟩ := zeroPad64_collision_witness
  exact hne (h [0x42] [0x42, 0x00] (by decide) (by decide) heq)
#print axioms refute_zero_pad_injective
"""),
    ("refute-mix64p-includes-0x8", "VNextByteLayouts", """
import VNextByteLayouts
open SlincsVNext.ByteLayouts
theorem refute_mix64p_includes_0x8 :
    ¬ (mix64pEligible 0x8 = true) := by
  rw [mix64p_excludes_0x8]; decide
#print axioms refute_mix64p_includes_0x8
"""),
    ("refute-mix64pp-hi2child-zero-kernel", "VNextDeepReviewBreakthroughs", """
import VNextDeepReviewBreakthroughs
open SlincsVNext.Mix64Prime SlincsVNext.DeepReview
theorem refute_mix64pp_hi2child_zero_kernel :
    ¬ (∀ c2 c3 : Lane, (mix64PP (0, 0, c2, c3)).1 = 0 ∧ (mix64PP (0, 0, c2, c3)).2.1 = 0 → c2 = 0 ∧ c3 = 0) := by
  intro h
  have hf := mix64PP_64bit_fixed_point 1#64
  have h01 : (mix64PP (0, 0, 0, dup64 1#64)).1 = 0 ∧ (mix64PP (0, 0, 0, dup64 1#64)).2.1 = 0 := by
    rw [hf]; exact ⟨rfl, rfl⟩
  have hzero := (h 0 (dup64 1#64) h01).2
  exact (by decide : dup64 1#64 ≠ 0) hzero
#print axioms refute_mix64pp_hi2child_zero_kernel
"""),
    ("refute-mix64pp-2child-a0-inj", "VNextDeepReviewBreakthroughs", """
import VNextDeepReviewBreakthroughs
open SlincsVNext.Mix64Prime SlincsVNext.DeepReview
theorem refute_mix64pp_2child_a0_inj :
    ¬ (∀ c1 : Lane, (mix64PP (0, c1, 0, 0)).1 = 0 → c1 = 0) := by
  intro h
  have h0 := h (dup64 1#64) (mix64PP_2child_a0_silent 1#64)
  exact (by decide : dup64 1#64 ≠ 0) h0
#print axioms refute_mix64pp_2child_a0_inj
"""),
    ("refute-160-H35-a9-k25-fits-256", "VNextByteLayouts", """
import VNextByteLayouts
open SlincsVNext.ByteLayouts
theorem refute_160_H35_a9_k25_fits_256 : ¬ (35 + 25 * 9 ≤ 256) := by decide
#print axioms refute_160_H35_a9_k25_fits_256
"""),
    ("refute-n160-H41-a12-valid", "VNextSelfDescribingH40AndTripwire", """
import VNextSelfDescribingH40AndTripwire
open SlincsVNext.SelfDescH40
theorem refute_n160_H41_a12_valid :
    ¬ (({ dMinus1 := 3, aMinus8 := 4, h0 := 11, h1 := 10, h2 := 10, h3 := 10 } : SelfDescVKShape32).Valid 2) := by
  intro h
  simp [SelfDescVKShape32.Valid, SelfDescVKShape32.H, SelfDescVKShape32.a, kOfSec] at h
#print axioms refute_n160_H41_a12_valid
"""),
    ("refute-ak-noaudit-is-rollback", "VNextSelfDescribingH40AndTripwire", """
import VNextSelfDescribingH40AndTripwire
open SlincsVNext.SelfDescH40
theorem refute_ak_noaudit_is_rollback :
    ¬ (classifyAudit (some (1#24, 5#40)) 0#24 3#40 = .localRollback) := by decide
#print axioms refute_ak_noaudit_is_rollback
"""),
    ("refute-rslot-const-hides-ctr", "VNextSelfDescribingH40AndTripwire", """
import VNextSelfDescribingH40AndTripwire
open SlincsVNext.SelfDescH40
theorem refute_rslot_const_hides_ctr :
    ¬ (∀ r0 r0' ctr : BitVec 32, (fun _ c => c) r0 ctr = (fun _ c => c) r0' ctr ↔ r0 = r0') := by
  intro h
  have h01 := (h 0#32 1#32 0#32).mp rfl
  exact (by decide : (0#32 : BitVec 32) ≠ 1#32) h01
#print axioms refute_rslot_const_hides_ctr
"""),
    ("refute-static-D-resists-CR", "VNextZeroDoubleHMsgAndSlotGrind", """
import VNextZeroDoubleHMsgAndSlotGrind
open SlincsVNext.ZeroDoubleHMsg
theorem refute_static_D_resists_CR :
    ¬ (∀ (hS : Unit → Bool → Unit) (hF : Unit → Unit → Bool → Bool),
        (∃ m1 m2, m1 ≠ m2 ∧ hS () m1 = hS () m2) →
        ∃ R, hF () (hS () false) R ≠ hF () (hS () true) R) := by
  intro h
  obtain ⟨R, hne⟩ := h (fun _ _ => ()) (fun _ _ r => r) ⟨false, true, by decide, rfl⟩
  exact hne (static_D_breaks_eTCR_via_offline_CR (fun _ _ => ()) (fun _ _ r => r) () false true rfl R)
#print axioms refute_static_D_resists_CR
"""),
    ("refute-rslot-fiber-two", "VNextZeroDoubleHMsgAndSlotGrind", """
import VNextZeroDoubleHMsgAndSlotGrind
open SlincsVNext.ZeroDoubleHMsg
theorem refute_rslot_fiber_two :
    ¬ ((allBV 2).countP (fun r0 => decide (r0 ^^^ 1#2 = 3#2)) = 2) := by
  rw [rSlot_xor_mask_uniform 1#2 3#2]; decide
#print axioms refute_rslot_fiber_two
"""),
    ("refute-slotfilter-cover-two", "VNextZeroDoubleHMsgAndSlotGrind", """
import VNextZeroDoubleHMsgAndSlotGrind
open SlincsVNext.ZeroDoubleHMsg
theorem refute_slotfilter_cover_two :
    ¬ ((List.finRange 4).countP (fun f => decide (f = ⟨0, by decide⟩)) = 2) := by
  rw [(slotFilter_r1_exact_cover (⟨0, by decide⟩ : Fin 4)).1]; decide
#print axioms refute_slotfilter_cover_two
"""),
]

def run_refutations(clean_dir: Path):
    ol = clean_dir / "olean"
    for name, _, body in REFUTATIONS:
        rdir = Path(tempfile.mkdtemp(prefix=f"{name}-", dir=str(clean_dir)))
        rsrc = rdir / f"{name.replace('-', '_')}.lean"
        rsrc.write_text(body.lstrip())
        rc, out = run_lean(rsrc, rdir, f"{rdir}:{ol}")
        if rc != 0:
            raise RuntimeError(f"REFUTATION FAILED to compile ({name}):\n{out[:1200]}")
        n = check_axioms(out, rsrc, name)
        print(f"REFUTED  {name:26s} (kernel proof ¬Mutant, reports={n})")
    print(f"REFUTATIONS_OK proved={len(REFUTATIONS)}/{len(REFUTATIONS)}")

if __name__ == "__main__":
    clean_dir = clean_replay()
    try:
        run_controls(clean_dir)
        run_refutations(clean_dir)
    finally:
        shutil.rmtree(clean_dir, ignore_errors=True)
