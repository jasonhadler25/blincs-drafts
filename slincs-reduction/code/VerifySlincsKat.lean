import Blincs128.VerifiedSoftware

open Blincs128.InteractiveGames
open Blincs128.StatefulReduction
open Blincs128.VerifyRef
open Blincs128.VerifiedSoftware

/-- Extract all `"key": "hex..."` strings from `blincs_0x67_kat.json`. -/
def extractAllHex (content : String) (key : String) : Array String := Id.run do
  let needle := s!"\"{key}\": \""
  let parts := content.splitOn needle
  let mut out : Array String := #[]
  for idx in [1:parts.length] do
    let rest := parts[idx]!
    match rest.splitOn "\"" with
    | hex :: _ => out := out.push hex
    | [] => pure ()
  return out

/-- Fast bottom-up top-layer (`l = 3`, `h = 12`) Merkle heap builder matching `htTopAuthOf`
and `htTopRoot32Of` (for fast live E2E KeyGen + Sign parity verification!). -/
def buildTopHeap (skSeed P : ByteArray) : ByteArray × (Nat → List Node16) := Id.run do
  let nLeaves := 4096
  let mut heap : Array Node16 := Array.replicate (2 * nLeaves) zeroNode16
  for u in [:nLeaves] do
    let leafPk := wotsPkOf blincsPrim zeroNode16 P
      (deriveUserSecrets blincsPrim skSeed).wotsSk 3 u
    heap := heap.set! (nLeaves + u) leafPk
  -- Heights 1 .. 11 using 0xB HT_NODE
  for h in [1:12] do
    let cnt := 1 <<< (12 - h)
    for u in [:cnt] do
      let hid := cnt + u
      let node := blincsPrim.c2 P heap[2 * hid]! heap[2 * hid + 1]!
        (packHtNode64 0x67 3 0 hid)
      heap := heap.set! hid node
  -- Final height 12 using 0xC HT_ROOT -> 32-byte root
  let root32 := blincsPrim.c2Root P heap[2]! heap[3]! (packSimple64 0x67 0xC 0)
  let authFn : Nat → List Node16 := fun idx => Id.run do
    let mut out : Array Node16 := #[]
    let mut pos := nLeaves + idx
    for _ in [:12] do
      out := out.push heap[pos ^^^ 1]!
      pos := pos >>> 1
    return out.toList
  return (P ++ root32, authFn)

def main (args : List String) : IO UInt32 := do
  -- 1. Standard BLAKE3("abc") sanity check
  let abcGot := bytesToHex (blake3Hash b3IV 0 "abc".toUTF8)
  let abcExp := "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
  if abcGot != abcExp then
    IO.eprintln s!"BLAKE3(\"abc\") FAILED: got {abcGot}"
    return 1
  IO.println "BLAKE3(\"abc\") pure-Lean sanity: PASS"

  -- 2. Load official BLINCS := SLINCS-128[BLAKE3f, BLAKE3] (PID = 0x67) KAT JSON
  let path := args.headD "../../blincs-0x67-reduction/ref/blincs_0x67_kat.json"
  let content ← IO.FS.readFile path
  let skHex := (extractAllHex content "sk_seed")[0]!
  let pkHex := (extractAllHex content "pk_seed")[0]!
  let skPrfHex := (extractAllHex content "sk_prf")[0]!
  let vkHex := (extractAllHex content "vk")[0]!
  let msgs := extractAllHex content "msg"
  let opts := extractAllHex content "opt_rand"
  let sigs := extractAllHex content "sig"
  if msgs.size != 3 || opts.size != 3 || sigs.size != 3 then
    IO.eprintln s!"Unexpected KAT counts: msgs={msgs.size}, opts={opts.size}, sigs={sigs.size}"
    return 1

  let skSeed := hexToBytes skHex
  let P := hexToBytes pkHex
  let vkExp := hexToBytes vkHex

  -- 3. Check 0x0 SK_prf derivation
  let skPrfGot := bytesToHex (blincsPrim.prfSkPrf skSeed (packSimple64 0x67 0x0 0))
  if skPrfGot != skPrfHex then
    IO.eprintln s!"SK_prf (0x0) mismatch: got {skPrfGot}, expected {skPrfHex}"
    return 1
  IO.println "SK_prf (0x0) derivation: PASS"

  -- 4. Verify all 3 official E2E KATs using the formally verified `blincsVerifyBytes`!
  for i in [:msgs.size] do
    let msg := hexToBytes msgs[i]!
    let sig := hexToBytes sigs[i]!
    if !blincsVerifyBytes vkExp msg sig then
      IO.eprintln s!"KAT {i} (msg_len={msg.size} B) FAILED blincsVerifyBytes!"
      return 1
    IO.println s!"KAT {i} (msg_len={msg.size} B, sig_len={sig.size} B) blincsVerifyBytes: PASS"

  -- 5. Canonical 26-case negative tamper suite on KAT 0 (matches Doc 1 §6.2.3 & verify_0x67_kat.py)!
  let msg0 := hexToBytes msgs[0]!
  let sig0 := hexToBytes sigs[0]!
  let tamperOffsets : Array Nat := #[
    0, 31,          -- R
    32, 48, 64, 80, -- ckpts[0..3]
    96, 300,        -- fors_sk
    500, 2700,      -- fors_auth wave-major
    2736, 3824,     -- layer 0 wots + ht_auth
    3936, 5024,     -- layer 1 wots + ht_auth
    5136, 6224,     -- layer 2 wots + ht_auth
    6352, 7440, 7631-- layer 3 wots + ht_auth (incl. top sibling)
  ]
  let mut rejCount : Nat := 0
  for off in tamperOffsets do
    let bad := sig0.set! off ((sig0.get! off) ^^^ 1)
    if blincsVerifyBytes vkExp msg0 bad then
      IO.eprintln s!"TAMPER AT OFFSET {off} WRONGLY ACCEPTED!"
      return 1
    rejCount := rejCount + 1
  -- Additional 7 structural tampers: wrong message (0x00), 2 VK bit-flips (0, 63),
  -- 2 sig length checks (7631, 7633), and 2 VK length checks (63, 65) => 19 + 7 = 26 total!
  if blincsVerifyBytes vkExp (ByteArray.mk #[0x00]) sig0 then
    IO.eprintln "WRONG MESSAGE WRONGLY ACCEPTED!"; return 1
  if blincsVerifyBytes (vkExp.set! 0 ((vkExp.get! 0) ^^^ 1)) msg0 sig0 then
    IO.eprintln "TAMPERED VK.P WRONGLY ACCEPTED!"; return 1
  if blincsVerifyBytes (vkExp.set! 63 ((vkExp.get! 63) ^^^ 1)) msg0 sig0 then
    IO.eprintln "TAMPERED VK.root32 WRONGLY ACCEPTED!"; return 1
  if blincsVerifyBytes vkExp msg0 (sig0.extract 0 7631) then
    IO.eprintln "TRUNCATED SIG WRONGLY ACCEPTED!"; return 1
  if blincsVerifyBytes vkExp msg0 (sig0 ++ ByteArray.mk #[0x00]) then
    IO.eprintln "EXTENDED SIG WRONGLY ACCEPTED!"; return 1
  if blincsVerifyBytes (vkExp.extract 0 63) msg0 sig0 then
    IO.eprintln "TRUNCATED VK WRONGLY ACCEPTED!"; return 1
  if blincsVerifyBytes (vkExp ++ ByteArray.mk #[0x00]) msg0 sig0 then
    IO.eprintln "EXTENDED VK WRONGLY ACCEPTED!"; return 1
  IO.println s!"Negative tamper suite ({rejCount} sig bit-flips + 7 structural = {rejCount + 7} checks): ALL REJECTED (PASS)"

  -- 6. Live bit-exact KeyGen + Sign roundtrip check against gen_kat_0x67.c!
  IO.println "Building top layer-3 (h=12, 4,096 leaves) for live KeyGen + Sign parity check..."
  let (vkGot, topAuthCache) := buildTopHeap skSeed P
  if bytesToHex vkGot != vkHex then
    IO.eprintln s!"KeyGen VK mismatch!\n  got: {bytesToHex vkGot}\n  exp: {vkHex}"
    return 1
  IO.println "Live KeyGen 64 B VK matches gen_kat_0x67.c BIT-FOR-BIT: PASS"

  for i in [:msgs.size] do
    let msg := hexToBytes msgs[i]!
    let opt := hexToBytes opts[i]!
    let sigGot := blincsSignLazyBytes skSeed P topAuthCache opt msg
    if bytesToHex sigGot != sigs[i]! then
      IO.eprintln s!"Sign KAT {i} (msg_len={msg.size} B) 7,632 B signature MISMATCH!"
      return 1
    IO.println s!"Live Sign KAT {i} (msg_len={msg.size} B) 7,632 B sig matches gen_kat_0x67.c BIT-FOR-BIT: PASS"

  IO.println "ALL BLINCS := SLINCS-128[BLAKE3f, BLAKE3] VERIFIED SOFTWARE KAT & TAMPER CHECKS PASSED!"
  return 0
