(* ========================================================================= *)
(* HOL Light 3.2.0 Formalization: Generic Byte-Level Wire Codec &            *)
(*   Abstract Software-to-Specification Bridge for SLINCS-N[Pi_short,Pi_msg] *)
(*                                                                           *)
(* Chains into stateful_reduction.ml (SLINCS_STATEFUL_SUF_CMA_REDUCTION) so  *)
(* HOL Light independently verifies:                                         *)
(*   1. Little-endian 64-bit word serialization round-trip (STORE64LE/LOAD64) *)
(*   2. Exact 64 B VK and 7,632 / 9,644 / 11,672 B wave-major wire lengths   *)
(*   3. Exact 64 B VK and 5-section Sig codec round-trip & injectivity       *)
(*      (DECODE_ENCODE_VK_BYTES, ENCODE_VK_BYTES_INJECTIVE,                  *)
(*       DECODE_ENCODE_SIG_BYTES, ENCODE_SIG_BYTES_INJECTIVE,                *)
(*       BLINCS_SIG_BYTES_LEN_EQ)                                            *)
(*   4. Generic byte-level KeyGen / Sign / Lazy-Sign / Verify refinement     *)
(*      and abstract event-level bridge (BLINCS_VERIFIED_SOFTWARE_SUF_CMA).  *)
(*   (Note: Concrete executable BLAKE3f/BLAKE3 instantiation & live KAT      *)
(*    parity are additionally verified in Lean 4 Blincs128.VerifiedSoftware.)*)
(*                                                                           *)
(* Standard HOL Light axioms only (INFINITY_AX, SELECT_AX, ETA_AX), hyp = 0. *)
(* ========================================================================= *)

#use "stateful_reduction.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1: Fixed-Length Byte-List Slicing & Concatenation Round-Trip      *)
(* ------------------------------------------------------------------------- *)

let TAKE_N = define
 `(TAKE_N 0 xs = []) /\
  (TAKE_N (SUC n) [] = []) /\
  (TAKE_N (SUC n) (CONS x xs) = CONS x (TAKE_N n xs))`;;

let DROP_N = define
 `(DROP_N 0 xs = xs) /\
  (DROP_N (SUC n) [] = []) /\
  (DROP_N (SUC n) (CONS x xs) = DROP_N n xs)`;;

let TAKE_APPEND_EXACT = prove
 (`!(xs:A list) (ys:A list). TAKE_N (LENGTH xs) (APPEND xs ys) = xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND; TAKE_N] THEN
  ASM_REWRITE_TAC[]);;

let DROP_APPEND_EXACT = prove
 (`!(xs:A list) (ys:A list). DROP_N (LENGTH xs) (APPEND xs ys) = ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND; DROP_N] THEN
  ASM_REWRITE_TAC[]);;

let LENGTH_TAKE_LE = prove
 (`!n (xs:A list). n <= LENGTH xs ==> LENGTH (TAKE_N n xs) = n`,
  INDUCT_TAC THENL
  [REWRITE_TAC[TAKE_N; LENGTH];
   LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LE; NOT_SUC; TAKE_N; SUC_INJ] THEN
   DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let LENGTH_DROP_LE = prove
 (`!n (xs:A list). n <= LENGTH xs ==> LENGTH (DROP_N n xs) = LENGTH xs - n`,
  INDUCT_TAC THENL
  [REWRITE_TAC[DROP_N; SUB_0];
   LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LE; NOT_SUC; DROP_N] THEN
   DISCH_TAC THEN REWRITE_TAC[SUB_SUC] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let APPEND_TAKE_DROP = prove
 (`!n (xs:A list). APPEND (TAKE_N n xs) (DROP_N n xs) = xs`,
  INDUCT_TAC THENL
  [REWRITE_TAC[TAKE_N; DROP_N; APPEND];
   LIST_INDUCT_TAC THEN REWRITE_TAC[TAKE_N; DROP_N; APPEND] THEN
   ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 2: Little-Endian Byte-Array Serialization (store64le / load64le)  *)
(* ------------------------------------------------------------------------- *)

let STORE_LE_N = define
 `(STORE_LE_N 0 x = []) /\
  (STORE_LE_N (SUC k) x = CONS (x MOD 256) (STORE_LE_N k (x DIV 256)))`;;

let LOAD_LE_N = define
 `(LOAD_LE_N [] = 0) /\
  (LOAD_LE_N (CONS b bs) = b + 256 * LOAD_LE_N bs)`;;

let LENGTH_STORE_LE_N = prove
 (`!k x. LENGTH (STORE_LE_N k x) = k`,
  INDUCT_TAC THEN REWRITE_TAC[STORE_LE_N; LENGTH] THEN ASM_REWRITE_TAC[]);;

let LOAD_STORE_LE_N = prove
 (`!k x. x < 256 EXP k ==> LOAD_LE_N (STORE_LE_N k x) = x`,
  INDUCT_TAC THENL
  [REWRITE_TAC[EXP; STORE_LE_N; LOAD_LE_N] THEN ARITH_TAC;
   REPEAT STRIP_TAC THEN REWRITE_TAC[STORE_LE_N; LOAD_LE_N] THEN
   SUBGOAL_THEN `x DIV 256 < 256 EXP k` ASSUME_TAC THENL
   [UNDISCH_TAC `x < 256 EXP SUC k` THEN REWRITE_TAC[EXP] THEN DISCH_TAC THEN
    MP_TAC (SPECL [`x:num`; `256`] DIVISION) THEN
    ANTS_TAC THENL [ARITH_TAC; STRIP_TAC] THEN
    ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `256 EXP k <= x DIV 256` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `256 * 256 EXP k <= 256 * (x DIV 256)` ASSUME_TAC THENL
    [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC]; ALL_TAC] THEN
   ASM_SIMP_TAC[] THEN
   MP_TAC (SPECL [`x:num`; `256`] DIVISION) THEN
   ANTS_TAC THENL [ARITH_TAC; ARITH_TAC]]);;

let STORE64LE = new_definition `STORE64LE x = STORE_LE_N 8 x`;;
let LOAD64LE  = new_definition `LOAD64LE bs = LOAD_LE_N bs`;;

let LOAD64LE_STORE64LE = prove
 (`!x. x < 2 EXP 64 ==> LOAD64LE (STORE64LE x) = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LOAD64LE; STORE64LE] THEN
  MATCH_MP_TAC LOAD_STORE_LE_N THEN
  SUBGOAL_THEN `256 EXP 8 = 2 EXP 64` (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Section 3: Exact SLINCS-N Wire Sizes & 64 B VK / Sig Wire Codecs          *)
(* ------------------------------------------------------------------------- *)

let SLINCS_VK_LEN = new_definition `SLINCS_VK_LEN = 64`;;

let SLINCS_SIG_BYTES_LEN = new_definition
 `SLINCS_SIG_BYTES_LEN n k a L d H = 32 + d * n + k * (a + 1) * n + d * L * n + H * n`;;

let SLINCS_WIRE_SIZES_VERIFIED = prove
 (`SLINCS_VK_LEN = 64 /\
   SLINCS_SIG_BYTES_LEN 16 15 10 68 4 34 = 7632 /\
   SLINCS_SIG_BYTES_LEN 18 16 11 76 4 34 = 9644 /\
   SLINCS_SIG_BYTES_LEN 20 16 12 84 4 34 = 11672`,
  REWRITE_TAC[SLINCS_VK_LEN; SLINCS_SIG_BYTES_LEN] THEN CONV_TAC NUM_REDUCE_CONV);;

(* 64-byte public key codec: VK = P (32 B) || root32 (32 B) *)
let ENCODE_VK_BYTES = new_definition
 `ENCODE_VK_BYTES (pkSeed:num list) (root32:num list) = APPEND pkSeed root32`;;

let DECODE_VK_BYTES = new_definition
 `DECODE_VK_BYTES (bs:num list) =
    if LENGTH bs = 64 then SOME (TAKE_N 32 bs, DROP_N 32 bs) else NONE`;;

let DECODE_ENCODE_VK_BYTES = prove
 (`!(pkSeed:num list) (root32:num list).
     LENGTH pkSeed = 32 /\ LENGTH root32 = 32
     ==> LENGTH (ENCODE_VK_BYTES pkSeed root32) = 64 /\
         DECODE_VK_BYTES (ENCODE_VK_BYTES pkSeed root32) = SOME (pkSeed, root32)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENCODE_VK_BYTES; DECODE_VK_BYTES; LENGTH_APPEND] THEN
  ASM_REWRITE_TAC[ARITH_RULE `32 + 32 = 64`] THEN
  SUBGOAL_THEN `32 = LENGTH (pkSeed:num list)` (fun th -> ONCE_REWRITE_TAC[th]) THENL
  [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]]);;

let ENCODE_VK_BYTES_INJECTIVE = prove
 (`!(p1:num list) (r1:num list) (p2:num list) (r2:num list).
     LENGTH p1 = 32 /\ LENGTH r1 = 32 /\
     LENGTH p2 = 32 /\ LENGTH r2 = 32 /\
     ENCODE_VK_BYTES p1 r1 = ENCODE_VK_BYTES p2 r2
     ==> p1 = p2 /\ r1 = r2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ENCODE_VK_BYTES p1 r1 = ENCODE_VK_BYTES p2 r2` THEN
  MP_TAC (SPECL [`p1:num list`; `r1:num list`] DECODE_ENCODE_VK_BYTES) THEN
  MP_TAC (SPECL [`p2:num list`; `r2:num list`] DECODE_ENCODE_VK_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN (MP_TAC o AP_TERM `DECODE_VK_BYTES`) THEN
  ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN DISCH_THEN ACCEPT_TAC);;

(* Canonical 5-section SLINCS wire signature codec:
     R (32 B) || ckpts (cLen) || forsLeaves (flLen) || forsAuth (faLen) || htBytes (htLen)
   For BLINCS (PID = 0x67): 32 + 64 + 240 + 2400 + 4896 = 7,632 bytes. *)
let ENCODE_SIG_BYTES = new_definition
 `ENCODE_SIG_BYTES (rB:num list) (ckB:num list) (flB:num list) (faB:num list) (htB:num list) =
    APPEND rB (APPEND ckB (APPEND flB (APPEND faB htB)))`;;

let DECODE_SIG_BYTES = new_definition
 `DECODE_SIG_BYTES cLen flLen faLen htLen (bs:num list) =
    if LENGTH bs = 32 + cLen + flLen + faLen + htLen then
      let rB  = TAKE_N 32 bs in
      let s1  = DROP_N 32 bs in
      let ckB = TAKE_N cLen s1 in
      let s2  = DROP_N cLen s1 in
      let flB = TAKE_N flLen s2 in
      let s3  = DROP_N flLen s2 in
      let faB = TAKE_N faLen s3 in
      let htB = DROP_N faLen s3 in
      SOME (rB, ckB, flB, faB, htB)
    else NONE`;;

let DECODE_ENCODE_SIG_BYTES = prove
 (`!cLen flLen faLen htLen (rB:num list) (ckB:num list) (flB:num list) (faB:num list) (htB:num list).
     LENGTH rB = 32 /\ LENGTH ckB = cLen /\ LENGTH flB = flLen /\
     LENGTH faB = faLen /\ LENGTH htB = htLen
     ==> LENGTH (ENCODE_SIG_BYTES rB ckB flB faB htB) = 32 + cLen + flLen + faLen + htLen /\
         DECODE_SIG_BYTES cLen flLen faLen htLen
           (ENCODE_SIG_BYTES rB ckB flB faB htB) = SOME (rB, ckB, flB, faB, htB)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
  [REWRITE_TAC[ENCODE_SIG_BYTES; LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ENCODE_SIG_BYTES; DECODE_SIG_BYTES; LENGTH_APPEND] THEN
  ASM_REWRITE_TAC[ADD_ASSOC] THEN
  CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `32 = LENGTH (rB:num list)` (fun th -> ONCE_REWRITE_TAC[th]) THENL
  [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]] THEN
  SUBGOAL_THEN `cLen = LENGTH (ckB:num list)` (fun th -> ONCE_REWRITE_TAC[th]) THENL
  [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]] THEN
  SUBGOAL_THEN `flLen = LENGTH (flB:num list)` (fun th -> ONCE_REWRITE_TAC[th]) THENL
  [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]] THEN
  SUBGOAL_THEN `faLen = LENGTH (faB:num list)` (fun th -> ONCE_REWRITE_TAC[th]) THENL
  [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]]);;

let ENCODE_SIG_BYTES_INJECTIVE = prove
 (`!cLen flLen faLen htLen r1 ck1 fl1 fa1 ht1 r2 ck2 fl2 fa2 ht2.
     LENGTH r1 = 32 /\ LENGTH ck1 = cLen /\ LENGTH fl1 = flLen /\ LENGTH fa1 = faLen /\ LENGTH ht1 = htLen /\
     LENGTH r2 = 32 /\ LENGTH ck2 = cLen /\ LENGTH fl2 = flLen /\ LENGTH fa2 = faLen /\ LENGTH ht2 = htLen /\
     ENCODE_SIG_BYTES r1 ck1 fl1 fa1 ht1 = ENCODE_SIG_BYTES r2 ck2 fl2 fa2 ht2
     ==> r1 = r2 /\ ck1 = ck2 /\ fl1 = fl2 /\ fa1 = fa2 /\ ht1 = ht2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ENCODE_SIG_BYTES r1 ck1 fl1 fa1 ht1 = ENCODE_SIG_BYTES r2 ck2 fl2 fa2 ht2` THEN
  MP_TAC (SPECL [`cLen:num`; `flLen:num`; `faLen:num`; `htLen:num`;
    `r1:num list`; `ck1:num list`; `fl1:num list`; `fa1:num list`; `ht1:num list`]
    DECODE_ENCODE_SIG_BYTES) THEN
  MP_TAC (SPECL [`cLen:num`; `flLen:num`; `faLen:num`; `htLen:num`;
    `r2:num list`; `ck2:num list`; `fl2:num list`; `fa2:num list`; `ht2:num list`]
    DECODE_ENCODE_SIG_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN (MP_TAC o AP_TERM `DECODE_SIG_BYTES cLen flLen faLen htLen`) THEN
  ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN DISCH_THEN ACCEPT_TAC);;

(* Explicitly ties ENCODE_SIG_BYTES on BLINCS section widths to SLINCS_SIG_BYTES_LEN = 7,632 B *)
let BLINCS_SIG_BYTES_LEN_EQ = prove
 (`!(rB:num list) (ckB:num list) (flB:num list) (faB:num list) (htB:num list).
     LENGTH rB = 32 /\ LENGTH ckB = 64 /\ LENGTH flB = 240 /\
     LENGTH faB = 2400 /\ LENGTH htB = 4896
     ==> LENGTH (ENCODE_SIG_BYTES rB ckB flB faB htB) =
         SLINCS_SIG_BYTES_LEN 16 15 10 68 4 34 /\
         LENGTH (ENCODE_SIG_BYTES rB ckB flB faB htB) = 7632`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ENCODE_SIG_BYTES; LENGTH_APPEND; SLINCS_SIG_BYTES_LEN] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Section 4: Concrete Byte-Level Software API & Refinement to Abstract Spec *)
(* ------------------------------------------------------------------------- *)

let BLINCS_KEYGEN_BYTES = new_definition
 `BLINCS_KEYGEN_BYTES rootOf pkSeed skSeed =
    ENCODE_VK_BYTES pkSeed (rootOf pkSeed skSeed)`;;

let BLINCS_VERIFY_BYTES = new_definition
 `BLINCS_VERIFY_BYTES cLen flLen faLen htLen specVerify vkBytes msg sigBytes =
    match DECODE_VK_BYTES vkBytes with
    | NONE -> F
    | SOME vk ->
        (match DECODE_SIG_BYTES cLen flLen faLen htLen sigBytes with
         | NONE -> F
         | SOME sigTuple -> specVerify vk msg sigTuple)`;;

let BLINCS_SIGN_BYTES = new_definition
 `BLINCS_SIGN_BYTES specSign sk msg opt =
    let (rB, ckB, flB, faB, htB) = specSign sk msg opt in
    ENCODE_SIG_BYTES rB ckB flB faB htB`;;

let BLINCS_SIGN_LAZY_BYTES = new_definition
 `BLINCS_SIGN_LAZY_BYTES specSignLazy sk msg opt =
    let (rB, ckB, flB, faB, htB) = specSignLazy sk msg opt in
    ENCODE_SIG_BYTES rB ckB flB faB htB`;;

let BLINCS_KEYGEN_REFINES_SPEC = prove
 (`!(rootOf:num list->A->num list) (pkSeed:num list) (skSeed:A).
     LENGTH pkSeed = 32 /\ LENGTH (rootOf pkSeed skSeed) = 32
     ==> LENGTH (BLINCS_KEYGEN_BYTES rootOf pkSeed skSeed) = 64 /\
         DECODE_VK_BYTES (BLINCS_KEYGEN_BYTES rootOf pkSeed skSeed) =
         SOME (pkSeed, rootOf pkSeed skSeed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[BLINCS_KEYGEN_BYTES] THEN
  MATCH_MP_TAC DECODE_ENCODE_VK_BYTES THEN ASM_REWRITE_TAC[]);;

let BLINCS_VERIFY_REFINES_SPEC = prove
 (`!cLen flLen faLen htLen specVerify vkBytes msg sigBytes.
     BLINCS_VERIFY_BYTES cLen flLen faLen htLen specVerify vkBytes msg sigBytes <=>
     (?vk sigTuple.
        DECODE_VK_BYTES vkBytes = SOME vk /\
        DECODE_SIG_BYTES cLen flLen faLen htLen sigBytes = SOME sigTuple /\
        specVerify vk msg sigTuple)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BLINCS_VERIFY_BYTES] THEN
  STRUCT_CASES_TAC (ISPEC `DECODE_VK_BYTES vkBytes` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
  STRUCT_CASES_TAC (ISPEC `DECODE_SIG_BYTES cLen flLen faLen htLen sigBytes` (cases "option")) THEN
  REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
  MESON_TAC[]);;

let BLINCS_SIGN_REFINES_SPEC = prove
 (`!cLen flLen faLen htLen specSign sk msg opt rB ckB flB faB htB.
     specSign sk msg opt = (rB, ckB, flB, faB, htB) /\
     LENGTH rB = 32 /\ LENGTH ckB = cLen /\ LENGTH flB = flLen /\
     LENGTH faB = faLen /\ LENGTH htB = htLen
     ==> LENGTH (BLINCS_SIGN_BYTES specSign sk msg opt) = 32 + cLen + flLen + faLen + htLen /\
         DECODE_SIG_BYTES cLen flLen faLen htLen (BLINCS_SIGN_BYTES specSign sk msg opt) =
         SOME (rB, ckB, flB, faB, htB)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[BLINCS_SIGN_BYTES] THEN
  CONV_TAC (ONCE_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC DECODE_ENCODE_SIG_BYTES THEN ASM_REWRITE_TAC[]);;

let BLINCS_SIGN_LAZY_BYTES_EQ = prove
 (`!specSignFull specSignLazy sk msg opt.
     specSignFull sk msg opt = specSignLazy sk msg opt
     ==> BLINCS_SIGN_BYTES specSignFull sk msg opt =
         BLINCS_SIGN_LAZY_BYTES specSignLazy sk msg opt`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[BLINCS_SIGN_BYTES; BLINCS_SIGN_LAZY_BYTES]);;

let BLINCS_CORRECTNESS_BYTES = prove
 (`!cLen flLen faLen htLen (rootOf:num list->A->num list)
    (specSign:num list#A->B->C->num list#num list#num list#num list#num list)
    (specVerify:num list#num list->B->num list#num list#num list#num list#num list->bool)
    (pkSeed:num list) (skSeed:A) (msg:B) (opt:C) rB ckB flB faB htB.
     LENGTH pkSeed = 32 /\ LENGTH (rootOf pkSeed skSeed) = 32 /\
     specSign (pkSeed, skSeed) msg opt = (rB, ckB, flB, faB, htB) /\
     LENGTH rB = 32 /\ LENGTH ckB = cLen /\ LENGTH flB = flLen /\
     LENGTH faB = faLen /\ LENGTH htB = htLen /\
     specVerify (pkSeed, rootOf pkSeed skSeed) msg (rB, ckB, flB, faB, htB)
     ==> BLINCS_VERIFY_BYTES cLen flLen faLen htLen specVerify
           (BLINCS_KEYGEN_BYTES rootOf pkSeed skSeed) msg
           (BLINCS_SIGN_BYTES specSign (pkSeed, skSeed) msg opt)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`rootOf:num list->A->num list`; `pkSeed:num list`; `skSeed:A`]
    BLINCS_KEYGEN_REFINES_SPEC) THEN
  MP_TAC (ISPECL [`cLen:num`; `flLen:num`; `faLen:num`; `htLen:num`;
    `specSign:num list#A->B->C->num list#num list#num list#num list#num list`;
    `(pkSeed:num list, skSeed:A)`; `msg:B`; `opt:C`;
    `rB:num list`; `ckB:num list`; `flB:num list`; `faB:num list`; `htB:num list`]
    BLINCS_SIGN_REFINES_SPEC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BLINCS_VERIFY_REFINES_SPEC] THEN
  EXISTS_TAC `(pkSeed:num list, (rootOf:num list->A->num list) pkSeed skSeed)` THEN
  EXISTS_TAC `(rB:num list, ckB:num list, flB:num list, faB:num list, htB:num list)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 5: End-to-End Chaining Theorem (DJB Bar in HOL Light 3.2.0!)      *)
(*   Chains concrete serialized-byte software API directly into              *)
(*   SLINCS_STATEFUL_SUF_CMA_REDUCTION with ZERO custom axioms!              *)
(* ------------------------------------------------------------------------- *)

let BLINCS_VERIFIED_SOFTWARE_SUF_CMA = prove
 (`!(S:A->bool) (wt:A->real) cLen flLen faLen htLen
    (specSignFull:A->B->num list#num list#num list#num list#num list)
    (specSignLazy:A->B->num list#num list#num list#num list#num list)
    (nextQ:D->B) (update:D->B->num list->D) (forge:D->E) q (st0:D)
    (winBytes:A->E->bool) (winSpec:A->E->bool)
    (winG1:A->bool) (winG2:A->bool) (winG3:A->bool)
    (badColUser:A->bool) (itsrEv:A->bool) (opreEv:A->bool) (preEv:A->bool)
    advPRFsk advPRFmsg advUDcut advTCR advITSR advOPRE advPRE.
     FINITE S /\ (!x. x IN S ==> &0 <= wt x) /\
     (!x req. x IN S ==> specSignFull x req = specSignLazy x req) /\
     (!x out. x IN S ==> (winBytes x out ==> winSpec x out)) /\
     abs (PROB_EVENT S wt
           (\x. winSpec x (forge (RUN_ORACLE
             (\req. let (rB, ckB, flB, faB, htB) = specSignLazy x req in
                    ENCODE_SIG_BYTES rB ckB flB faB htB)
             nextQ update q st0))) -
          PROB_EVENT S wt winG1) <= advPRFsk /\
     abs (PROB_EVENT S wt winG1 - PROB_EVENT S wt winG2) <= advPRFmsg /\
     abs (PROB_EVENT S wt winG2 - PROB_EVENT S wt winG3) <= advUDcut /\
     (!x. x IN S /\ winG3 x ==> badColUser x \/ itsrEv x \/ opreEv x \/ preEv x) /\
     PROB_EVENT S wt badColUser <= advTCR /\
     PROB_EVENT S wt itsrEv <= advITSR /\
     PROB_EVENT S wt opreEv <= advOPRE /\
     PROB_EVENT S wt preEv <= advPRE
     ==> PROB_EVENT S wt
           (\x. winBytes x (forge (RUN_ORACLE
             (\req. let (rB, ckB, flB, faB, htB) = specSignFull x req in
                    ENCODE_SIG_BYTES rB ckB flB faB htB)
             nextQ update q st0))) <=
         advPRFsk + advPRFmsg + advUDcut + advTCR + advITSR + advOPRE + advPRE`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `PROB_EVENT (S:A->bool) wt
      (\x. (winSpec:A->E->bool) x ((forge:D->E) (RUN_ORACLE
        (\req. let (rB, ckB, flB, faB, htB) = (specSignFull:A->B->num list#num list#num list#num list#num list) x req in
               ENCODE_SIG_BYTES rB ckB flB faB htB)
        nextQ update q st0)))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC PROB_EVENT_MONO THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
   ALL_TAC] THEN
  MATCH_MP_TAC SLINCS_STATEFUL_SUF_CMA_REDUCTION THEN
  EXISTS_TAC `\x (req:B). let (rB, ckB, flB, faB, htB) = (specSignLazy:A->B->num list#num list#num list#num list#num list) x req in
                          ENCODE_SIG_BYTES rB ckB flB faB htB` THEN
  EXISTS_TAC `winG1:A->bool` THEN EXISTS_TAC `winG2:A->bool` THEN EXISTS_TAC `winG3:A->bool` THEN
  EXISTS_TAC `badColUser:A->bool` THEN EXISTS_TAC `itsrEv:A->bool` THEN
  EXISTS_TAC `opreEv:A->bool` THEN EXISTS_TAC `preEv:A->bool` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Audit Verification Block (HOL Light 3.2.0, hyp=0, 3 standard axioms only) *)
(* ------------------------------------------------------------------------- *)

let software_refinement_theorems = [
  ("TAKE_APPEND_EXACT", TAKE_APPEND_EXACT);
  ("DROP_APPEND_EXACT", DROP_APPEND_EXACT);
  ("LENGTH_TAKE_LE", LENGTH_TAKE_LE);
  ("LENGTH_DROP_LE", LENGTH_DROP_LE);
  ("APPEND_TAKE_DROP", APPEND_TAKE_DROP);
  ("LENGTH_STORE_LE_N", LENGTH_STORE_LE_N);
  ("LOAD_STORE_LE_N", LOAD_STORE_LE_N);
  ("LOAD64LE_STORE64LE", LOAD64LE_STORE64LE);
  ("SLINCS_WIRE_SIZES_VERIFIED", SLINCS_WIRE_SIZES_VERIFIED);
  ("DECODE_ENCODE_VK_BYTES", DECODE_ENCODE_VK_BYTES);
  ("ENCODE_VK_BYTES_INJECTIVE", ENCODE_VK_BYTES_INJECTIVE);
  ("DECODE_ENCODE_SIG_BYTES", DECODE_ENCODE_SIG_BYTES);
  ("ENCODE_SIG_BYTES_INJECTIVE", ENCODE_SIG_BYTES_INJECTIVE);
  ("BLINCS_SIG_BYTES_LEN_EQ", BLINCS_SIG_BYTES_LEN_EQ);
  ("BLINCS_KEYGEN_REFINES_SPEC", BLINCS_KEYGEN_REFINES_SPEC);
  ("BLINCS_VERIFY_REFINES_SPEC", BLINCS_VERIFY_REFINES_SPEC);
  ("BLINCS_SIGN_REFINES_SPEC", BLINCS_SIGN_REFINES_SPEC);
  ("BLINCS_SIGN_LAZY_BYTES_EQ", BLINCS_SIGN_LAZY_BYTES_EQ);
  ("BLINCS_CORRECTNESS_BYTES", BLINCS_CORRECTNESS_BYTES);
  ("BLINCS_VERIFIED_SOFTWARE_SUF_CMA", BLINCS_VERIFIED_SOFTWARE_SUF_CMA)
];;

let () =
  let axs = axioms () in
  Printf.printf "HOL Light %s (OCaml %s) — software_refinement.ml active axioms (%d):\n"
    hol_version Sys.ocaml_version (List.length axs);
  if List.length axs <> 3 then failwith "UNEXPECTED CUSTOM AXIOMS!";
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith ("UNDISCHARGED HYPOTHESIS in " ^ name);
    Printf.printf "[HOL LIGHT VERIFIED] %s (hyp=0)\n" name
  ) software_refinement_theorems;
  Printf.printf "SOFTWARE REFINEMENT HOL LIGHT AUDIT PASSED: %d theorems, %d standard axioms only.\n%!"
    (List.length software_refinement_theorems) (List.length axs);;
