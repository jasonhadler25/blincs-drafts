(* ========================================================================= *)
(* HOL Light 3.2.0: Abstract SLINCS-N[Pi_short, Pi_msg] Spec, Level+Group    *)
(* Position-Exact Binary-Fold TCR, Genuine Base-w WOTS+ Antichain,           *)
(* Non-Vacuous Forgery-Dependent WOTS+/HT/FORS G_3 Extraction, Functional    *)
(* Correctness, Lazy=Full Equivalence, and Abstract Probability Composition  *)
(* SLINCS_STATEFUL_SUF_CMA_REDUCTION (0 SM-DSPR, 0 CR, hyp=0, 3 axioms).     *)
(* ========================================================================= *)

open Hol_lib;;

(* ------------------------------------------------------------------------- *)
(* Section 1: Level+Group Position-Exact Binary-Fold Tree & Exact TCR (M2)   *)
(*   Matches Blincs128/StatefulReduction.lean (binFoldRoot_exact_tcr).       *)
(* ------------------------------------------------------------------------- *)

let BIN_FOLD_STEP = define
 `(BIN_FOLD_STEP f g [] = []) /\
  (BIN_FOLD_STEP f g [x] = [x]) /\
  (BIN_FOLD_STEP f g (CONS x (CONS y rest)) =
     CONS (f g x y) (BIN_FOLD_STEP f (g + 1) rest))`;;

let BIN_FOLD_LAYERS = define
 `(BIN_FOLD_LAYERS (f:num->num->A->A->A) lv 0 xs = xs) /\
  (BIN_FOLD_LAYERS f lv (SUC d) xs = BIN_FOLD_LAYERS f (lv + 1) d (BIN_FOLD_STEP (f lv) 0 xs))`;;

let BIN_FOLD_ROOT = new_definition
 `BIN_FOLD_ROOT (f:num->num->A->A->A) depth defNode xs =
    if BIN_FOLD_LAYERS f 0 depth xs = [] then defNode
    else HD (BIN_FOLD_LAYERS f 0 depth xs)`;;

let LENGTH_BIN_FOLD_STEP = prove
 (`!(f:num->A->A->A) (xs:A list) g. LENGTH (BIN_FOLD_STEP f g xs) = (LENGTH xs + 1) DIV 2`,
  GEN_TAC THEN
  SUBGOAL_THEN `!n (xs:A list) g. LENGTH xs <= n ==> LENGTH (BIN_FOLD_STEP f g xs) = (LENGTH xs + 1) DIV 2`
    (fun th -> MESON_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN
   STRUCT_CASES_TAC (SPEC `xs:A list` list_CASES) THEN
   REWRITE_TAC[LENGTH; LE; NOT_SUC; BIN_FOLD_STEP] THEN ARITH_TAC;
   REPEAT GEN_TAC THEN
   STRUCT_CASES_TAC (SPEC `xs:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH; BIN_FOLD_STEP] THEN ARITH_TAC;
    STRUCT_CASES_TAC (SPEC `t:A list` list_CASES) THENL
    [REWRITE_TAC[LENGTH; BIN_FOLD_STEP] THEN ARITH_TAC;
     REWRITE_TAC[LENGTH; BIN_FOLD_STEP] THEN DISCH_TAC THEN
     FIRST_X_ASSUM (MP_TAC o SPECL [`t':A list`; `g + 1`]) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
     ARITH_TAC]]]);;

let BIN_FOLD_STEP_EXACT_TCR = prove
 (`!(f:num->A->A->A) (xs:A list) (ys:A list) g.
     LENGTH xs = LENGTH ys /\
     BIN_FOLD_STEP f g xs = BIN_FOLD_STEP f g ys /\
     ~(xs = ys)
     ==> ?k. 2 * k + 1 < LENGTH xs /\
             ~(EL (2 * k) xs = EL (2 * k) ys /\ EL (2 * k + 1) xs = EL (2 * k + 1) ys) /\
             f (g + k) (EL (2 * k) xs) (EL (2 * k + 1) xs) =
             f (g + k) (EL (2 * k) ys) (EL (2 * k + 1) ys)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!n (xs:A list) (ys:A list) g.
      LENGTH xs <= n /\ LENGTH xs = LENGTH ys /\
      BIN_FOLD_STEP f g xs = BIN_FOLD_STEP f g ys /\ ~(xs = ys)
      ==> ?k. 2 * k + 1 < LENGTH xs /\
              ~(EL (2 * k) xs = EL (2 * k) ys /\ EL (2 * k + 1) xs = EL (2 * k + 1) ys) /\
              f (g + k) (EL (2 * k) xs) (EL (2 * k + 1) xs) =
              f (g + k) (EL (2 * k) ys) (EL (2 * k + 1) ys)`
   (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC (SPEC `LENGTH (xs:A list)` th) THEN ASM_REWRITE_TAC[LE_REFL]) THEN
  INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN
   STRUCT_CASES_TAC (SPEC `xs:A list` list_CASES) THEN
   STRUCT_CASES_TAC (SPEC `ys:A list` list_CASES) THEN
   REWRITE_TAC[LENGTH; LE; NOT_SUC; NOT_CONS_NIL];
   REPEAT GEN_TAC THEN
   STRUCT_CASES_TAC (SPEC `xs:A list` list_CASES) THEN
   STRUCT_CASES_TAC (SPEC `ys:A list` list_CASES) THEN
   REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; NOT_CONS_NIL; BIN_FOLD_STEP] THEN
   STRUCT_CASES_TAC (SPEC `t:A list` list_CASES) THEN
   STRUCT_CASES_TAC (SPEC `t':A list` list_CASES) THEN
   REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; BIN_FOLD_STEP; CONS_11] THENL
   [MESON_TAC[];
    STRIP_TAC THEN
    ASM_CASES_TAC `h:A = h' /\ h'':A = h'''` THENL
    [POP_ASSUM STRIP_ASSUME_TAC THEN
     FIRST_X_ASSUM (MP_TAC o SPECL [`t'':A list`; `t:A list`; `g + 1`]) THEN
     ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [ASM_ARITH_TAC;
       ASM_CASES_TAC `t'':A list = t` THEN ASM_REWRITE_TAC[] THEN
       FIRST_X_ASSUM (MP_TAC o check (is_neg o concl)) THEN
       ASM_REWRITE_TAC[]];
      STRIP_TAC THEN EXISTS_TAC `SUC k` THEN
      REWRITE_TAC[ARITH_RULE `2 * SUC k = SUC (SUC (2 * k))`;
                  ARITH_RULE `SUC (SUC m) + 1 = SUC (SUC (m + 1))`;
                  ARITH_RULE `g + SUC k = (g + 1) + k`;
                  EL; TL; LT_SUC] THEN
      ASM_REWRITE_TAC[]];
     EXISTS_TAC `0` THEN
     REWRITE_TAC[ARITH_RULE `2 * 0 = 0`; ARITH_RULE `0 + 1 = SUC 0`;
                 ADD_CLAUSES; EL; HD; TL] THEN
     ASM_REWRITE_TAC[ARITH_RULE `SUC 0 < SUC (SUC m)`]]]]);;

let BIN_FOLD_LAYERS_EXACT_TCR = prove
 (`!(f:num->num->A->A->A) d lv0 (xs:A list) (ys:A list).
     LENGTH xs = LENGTH ys /\
     BIN_FOLD_LAYERS f lv0 d xs = BIN_FOLD_LAYERS f lv0 d ys /\
     ~(xs = ys)
     ==> ?lv grp. lv < d /\
           2 * grp + 1 < LENGTH (BIN_FOLD_LAYERS f lv0 lv xs) /\
           ~(EL (2 * grp) (BIN_FOLD_LAYERS f lv0 lv xs) = EL (2 * grp) (BIN_FOLD_LAYERS f lv0 lv ys) /\
             EL (2 * grp + 1) (BIN_FOLD_LAYERS f lv0 lv xs) = EL (2 * grp + 1) (BIN_FOLD_LAYERS f lv0 lv ys)) /\
           f (lv0 + lv) grp (EL (2 * grp) (BIN_FOLD_LAYERS f lv0 lv xs)) (EL (2 * grp + 1) (BIN_FOLD_LAYERS f lv0 lv xs)) =
           f (lv0 + lv) grp (EL (2 * grp) (BIN_FOLD_LAYERS f lv0 lv ys)) (EL (2 * grp + 1) (BIN_FOLD_LAYERS f lv0 lv ys))`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[BIN_FOLD_LAYERS] THEN MESON_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[BIN_FOLD_LAYERS] THEN STRIP_TAC THEN
   ASM_CASES_TAC `BIN_FOLD_STEP ((f:num->num->A->A->A) lv0) 0 xs = BIN_FOLD_STEP (f lv0) 0 ys` THENL
   [MP_TAC (ISPECL [`(f:num->num->A->A->A) lv0`; `xs:A list`; `ys:A list`; `0`] BIN_FOLD_STEP_EXACT_TCR) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
    EXISTS_TAC `0` THEN EXISTS_TAC `k:num` THEN
    ASM_REWRITE_TAC[BIN_FOLD_LAYERS; ADD_CLAUSES; LT_0];
    FIRST_X_ASSUM (MP_TAC o SPECL [`lv0 + 1`; `BIN_FOLD_STEP ((f:num->num->A->A->A) lv0) 0 xs`; `BIN_FOLD_STEP ((f:num->num->A->A->A) lv0) 0 ys`]) THEN
    ASM_REWRITE_TAC[LENGTH_BIN_FOLD_STEP] THEN STRIP_TAC THEN
    EXISTS_TAC `SUC lv` THEN EXISTS_TAC `grp:num` THEN
    ASM_REWRITE_TAC[BIN_FOLD_LAYERS; LT_SUC; ARITH_RULE `lv0 + SUC lv = (lv0 + 1) + lv`]]]);;

let LENGTH_BIN_FOLD_LAYERS_POS = prove
 (`!(f:num->num->A->A->A) d lv0 (xs:A list). 0 < LENGTH xs ==> 0 < LENGTH (BIN_FOLD_LAYERS f lv0 d xs)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[BIN_FOLD_LAYERS];
   REPEAT STRIP_TAC THEN REWRITE_TAC[BIN_FOLD_LAYERS] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LENGTH_BIN_FOLD_STEP] THEN
   ASM_ARITH_TAC]);;

let LENGTH_BIN_FOLD_LAYERS_LE_ONE = prove
 (`!(f:num->num->A->A->A) d lv0 (xs:A list). LENGTH xs <= 2 EXP d ==> LENGTH (BIN_FOLD_LAYERS f lv0 d xs) <= 1`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[BIN_FOLD_LAYERS; EXP];
   REPEAT STRIP_TAC THEN REWRITE_TAC[BIN_FOLD_LAYERS] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LENGTH_BIN_FOLD_STEP] THEN
   UNDISCH_TAC `LENGTH (xs:A list) <= 2 EXP SUC d` THEN
   REWRITE_TAC[EXP] THEN ARITH_TAC]);;

let LENGTH_ONE_EQ_HD = prove
 (`!(xs:A list) (ys:A list). LENGTH xs = 1 /\ LENGTH ys = 1 /\ HD xs = HD ys ==> xs = ys`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (SPEC `xs:A list` list_CASES) THEN
  STRUCT_CASES_TAC (SPEC `ys:A list` list_CASES) THEN
  REWRITE_TAC[LENGTH; ARITH_RULE `~(0 = 1)`; ARITH_RULE `SUC k = 1 <=> k = 0`;
              LENGTH_EQ_NIL; HD; CONS_11] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let BIN_FOLD_ROOT_EXACT_TCR = prove
 (`!(f:num->num->A->A->A) depth (defNode:A) (xs:A list) (ys:A list).
     0 < LENGTH xs /\ LENGTH xs <= 2 EXP depth /\
     LENGTH xs = LENGTH ys /\
     BIN_FOLD_ROOT f depth defNode xs = BIN_FOLD_ROOT f depth defNode ys /\
     ~(xs = ys)
     ==> ?lv grp. lv < depth /\
           2 * grp + 1 < LENGTH (BIN_FOLD_LAYERS f 0 lv xs) /\
           ~(EL (2 * grp) (BIN_FOLD_LAYERS f 0 lv xs) = EL (2 * grp) (BIN_FOLD_LAYERS f 0 lv ys) /\
             EL (2 * grp + 1) (BIN_FOLD_LAYERS f 0 lv xs) = EL (2 * grp + 1) (BIN_FOLD_LAYERS f 0 lv ys)) /\
           f lv grp (EL (2 * grp) (BIN_FOLD_LAYERS f 0 lv xs)) (EL (2 * grp + 1) (BIN_FOLD_LAYERS f 0 lv xs)) =
           f lv grp (EL (2 * grp) (BIN_FOLD_LAYERS f 0 lv ys)) (EL (2 * grp + 1) (BIN_FOLD_LAYERS f 0 lv ys))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (BIN_FOLD_LAYERS (f:num->num->A->A->A) 0 depth xs) = 1 /\ LENGTH (BIN_FOLD_LAYERS (f:num->num->A->A->A) 0 depth ys) = 1`
    STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MP_TAC (SPECL [`f:num->num->A->A->A`; `depth:num`; `0`; `xs:A list`] LENGTH_BIN_FOLD_LAYERS_POS) THEN
    MP_TAC (SPECL [`f:num->num->A->A->A`; `depth:num`; `0`; `xs:A list`] LENGTH_BIN_FOLD_LAYERS_LE_ONE) THEN
    ASM_ARITH_TAC;
    MP_TAC (SPECL [`f:num->num->A->A->A`; `depth:num`; `0`; `ys:A list`] LENGTH_BIN_FOLD_LAYERS_POS) THEN
    MP_TAC (SPECL [`f:num->num->A->A->A`; `depth:num`; `0`; `ys:A list`] LENGTH_BIN_FOLD_LAYERS_LE_ONE) THEN
    ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `~(BIN_FOLD_LAYERS (f:num->num->A->A->A) 0 depth xs = []) /\ ~(BIN_FOLD_LAYERS (f:num->num->A->A->A) 0 depth ys = [])`
    STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `BIN_FOLD_LAYERS (f:num->num->A->A->A) 0 depth xs = BIN_FOLD_LAYERS (f:num->num->A->A->A) 0 depth ys` ASSUME_TAC THENL
  [MATCH_MP_TAC LENGTH_ONE_EQ_HD THEN ASM_REWRITE_TAC[] THEN
   UNDISCH_TAC `BIN_FOLD_ROOT (f:num->num->A->A->A) depth defNode xs = BIN_FOLD_ROOT f depth defNode ys` THEN
   ASM_REWRITE_TAC[BIN_FOLD_ROOT]; ALL_TAC] THEN
  MP_TAC (ISPECL [`f:num->num->A->A->A`; `depth:num`; `0`; `xs:A list`; `ys:A list`] BIN_FOLD_LAYERS_EXACT_TCR) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;

let WOTS_CHAIN = define
 `(WOTS_CHAIN step s 0 x = x) /\
  (WOTS_CHAIN step s (SUC k) x = WOTS_CHAIN step (s + 1) k (step s x))`;;

let WOTS_CHAIN_ADD = prove
 (`!(step:num->A->A) k1 k2 s x.
     WOTS_CHAIN step s (k1 + k2) x =
     WOTS_CHAIN step (s + k1) k2 (WOTS_CHAIN step s k1 x)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[ADD_CLAUSES; WOTS_CHAIN];
   REPEAT GEN_TAC THEN REWRITE_TAC[ADD; WOTS_CHAIN] THEN
   ASM_REWRITE_TAC[ARITH_RULE `(s + 1) + k1 = s + SUC k1`]]);;

let WOTS_CHAIN_COLLISION = prove
 (`!(step:num->A->A) k s (x:A) (y:A).
     WOTS_CHAIN step s k x = WOTS_CHAIN step s k y /\ ~(x = y)
     ==> ?j. s <= j /\ j < s + k /\
             ~(WOTS_CHAIN step s (j - s) x = WOTS_CHAIN step s (j - s) y) /\
             step j (WOTS_CHAIN step s (j - s) x) = step j (WOTS_CHAIN step s (j - s) y)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[WOTS_CHAIN] THEN MESON_TAC[];
   REPEAT STRIP_TAC THEN
   ASM_CASES_TAC `(step:num->A->A) s x = step s y` THENL
   [EXISTS_TAC `s:num` THEN
    ASM_REWRITE_TAC[LE_REFL; SUB_REFL; WOTS_CHAIN] THEN ARITH_TAC;
    FIRST_X_ASSUM (MP_TAC o SPECL [`s + 1`; `(step:num->A->A) s x`; `(step:num->A->A) s y`]) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     RULE_ASSUM_TAC (REWRITE_RULE[WOTS_CHAIN]) THEN ASM_REWRITE_TAC[];
     STRIP_TAC THEN EXISTS_TAC `j:num` THEN
     SUBGOAL_THEN `j - s = SUC (j - (s + 1))` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[WOTS_CHAIN] THEN
     ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]]);;

(* Genuine WOTS+ checksum anti-chain theorem (for ANY base w >= 2, L1, L2):
   For distinct message digit lists m1 <> m2 of length L1 (all digits < w) with
   L1 * (w - 1) < w^L2, appending the L2 base-w checksum digits of
   WOTS_CSUM w m = sum_{i < L1} (w - 1 - m[i]) produces full digit vectors
   where SOME coordinate i < L1 + L2 satisfies full(m1)[i] < full(m2)[i]! *)
let WOTS_CSUM = define
 `(WOTS_CSUM w [] = 0) /\
  (WOTS_CSUM w (CONS d rest) = (w - 1 - d) + WOTS_CSUM w rest)`;;

let WOTS_BASE_W_DIGIT = new_definition
 `WOTS_BASE_W_DIGIT w v j = (v DIV (w EXP j)) MOD w`;;

let WOTS_FULL_DIGIT = new_definition
 `WOTS_FULL_DIGIT w L1 m i =
    if i < L1 then EL i m else WOTS_BASE_W_DIGIT w (WOTS_CSUM w m) (i - L1)`;;

let WOTS_CSUM_LE_MAX = prove
 (`!w xs. WOTS_CSUM w xs <= LENGTH xs * (w - 1)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [REWRITE_TAC[WOTS_CSUM; LENGTH] THEN ARITH_TAC;
   REWRITE_TAC[WOTS_CSUM; LENGTH; MULT_CLAUSES] THEN ASM_ARITH_TAC]);;

let WOTS_CSUM_STRICT_DROP = prove
 (`!w m1 m2.
     LENGTH m1 = LENGTH m2 /\
     ALL (\x. x < w) m1 /\ ALL (\x. x < w) m2 /\
     (!i. i < LENGTH m1 ==> EL i m2 <= EL i m1) /\
     ~(m1 = m2)
     ==> WOTS_CSUM w m1 < WOTS_CSUM w m2`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `m2:num list` list_CASES) THEN
   REWRITE_TAC[LENGTH; NOT_SUC];
   GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `m2:num list` list_CASES) THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[LENGTH; ALL; WOTS_CSUM; CONS_11; SUC_INJ] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `h' <= h` ASSUME_TAC THENL
    [FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN REWRITE_TAC[EL; HD; LT_0]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < LENGTH t ==> EL i t' <= EL i t` ASSUME_TAC THENL
    [GEN_TAC THEN DISCH_TAC THEN
     FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
     ASM_REWRITE_TAC[LT_SUC; EL; TL]; ALL_TAC] THEN
    ASM_CASES_TAC `h:num = h'` THENL
    [SUBGOAL_THEN `~(t:num list = t')` ASSUME_TAC THENL
     [UNDISCH_TAC `~(h:num = h' /\ t:num list = t')` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `WOTS_CSUM w t < WOTS_CSUM w t'` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC];
     SUBGOAL_THEN `WOTS_CSUM w t <= WOTS_CSUM w t'` MP_TAC THENL
     [ASM_CASES_TAC `t:num list = t'` THENL
      [ASM_REWRITE_TAC[LE_REFL];
       MATCH_MP_TAC LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_ARITH_TAC]]]]);;

let EXISTS_BASE_W_DIGIT_LT = prove
 (`!w. 2 <= w ==>
   !k a b. a < b /\ b < w EXP k ==>
     ?j. j < k /\ WOTS_BASE_W_DIGIT w a j < WOTS_BASE_W_DIGIT w b j`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[EXP] THEN ARITH_TAC;
   REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `~(w = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `b DIV w < w EXP k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ] THEN
    UNDISCH_TAC `b < w EXP SUC k` THEN REWRITE_TAC[EXP] THEN ARITH_TAC; ALL_TAC] THEN
   ASM_CASES_TAC `a DIV w < b DIV w` THENL
   [FIRST_X_ASSUM (MP_TAC o SPECL [`a DIV w`; `b DIV w`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[LT_SUC] THEN
    UNDISCH_TAC `WOTS_BASE_W_DIGIT w (a DIV w) j < WOTS_BASE_W_DIGIT w (b DIV w) j` THEN
    ASM_SIMP_TAC[WOTS_BASE_W_DIGIT; EXP; DIV_DIV];
    SUBGOAL_THEN `a DIV w = b DIV w` ASSUME_TAC THENL
    [MP_TAC (SPECL [`a:num`; `b:num`; `w:num`] DIV_MONO) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[LT_0; WOTS_BASE_W_DIGIT; EXP; DIV_1] THEN
    MP_TAC (SPECL [`a:num`; `w:num`] DIVISION) THEN
    MP_TAC (SPECL [`b:num`; `w:num`] DIVISION) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let WOTS_ANTICHAIN = prove
 (`!w L1 L2 m1 m2.
     2 <= w /\ L1 * (w - 1) < w EXP L2 /\
     LENGTH m1 = L1 /\ LENGTH m2 = L1 /\
     ALL (\x. x < w) m1 /\ ALL (\x. x < w) m2 /\
     ~(m1 = m2)
     ==> ?i. i < L1 + L2 /\ WOTS_FULL_DIGIT w L1 m1 i < WOTS_FULL_DIGIT w L1 m2 i`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?i. i < L1 /\ EL i m1 < EL i m2` THENL
  [POP_ASSUM STRIP_ASSUME_TAC THEN
   EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[WOTS_FULL_DIGIT] THEN ASM_ARITH_TAC;
   SUBGOAL_THEN `!i. i < LENGTH m1 ==> EL i m2 <= EL i m1` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(?i. i < L1 /\ EL i m1 < EL i m2)` THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `WOTS_CSUM w m1 < WOTS_CSUM w m2` ASSUME_TAC THENL
   [MATCH_MP_TAC WOTS_CSUM_STRICT_DROP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `WOTS_CSUM w m2 < w EXP L2` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `L1 * (w - 1)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC (SPECL [`w:num`; `m2:num list`] WOTS_CSUM_LE_MAX) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MP_TAC (SPEC `w:num` EXISTS_BASE_W_DIGIT_LT) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN (MP_TAC o SPECL [`L2:num`; `WOTS_CSUM w m1`; `WOTS_CSUM w m2`]) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   EXISTS_TAC `L1 + j` THEN
   REWRITE_TAC[WOTS_FULL_DIGIT; ARITH_RULE `~(L1 + j < L1)`; ADD_SUB2] THEN
   ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* Binary Merkle tree evaluation & position-exact collision extraction *)
let MERKLE_PAIR = new_definition
 `MERKLE_PAIR h lvl idx cur sib =
    if EVEN idx then h lvl (idx DIV 2) cur sib
    else h lvl (idx DIV 2) sib cur`;;

let MERKLE_EVAL = define
 `(MERKLE_EVAL h lvl idx leaf [] = leaf) /\
  (MERKLE_EVAL h lvl idx leaf (CONS sib rest) =
     MERKLE_EVAL h (lvl + 1) (idx DIV 2) (MERKLE_PAIR h lvl idx leaf sib) rest)`;;

(* Exact ordered child pair (left, right) fed to `hf` at step `k` of `MERKLE_EVAL` *)
let MERKLE_EVAL_PAIR_AT = define
 `(MERKLE_EVAL_PAIR_AT h defNode lvl idx cur [] k = (defNode, defNode)) /\
  (MERKLE_EVAL_PAIR_AT h defNode lvl idx cur (CONS sib rest) 0 =
     if EVEN idx then (cur, sib) else (sib, cur)) /\
  (MERKLE_EVAL_PAIR_AT h defNode lvl idx cur (CONS sib rest) (SUC k) =
     MERKLE_EVAL_PAIR_AT h defNode (lvl + 1) (idx DIV 2) (MERKLE_PAIR h lvl idx cur sib) rest k)`;;

let MERKLE_EVAL_EXACT_TCR = prove
 (`!(hf:num->num->A->A->A) (defNode:A) (auth1:A list) (auth2:A list) lvl idx (leaf1:A) (leaf2:A).
     LENGTH auth1 = LENGTH auth2 /\
     MERKLE_EVAL hf lvl idx leaf1 auth1 = MERKLE_EVAL hf lvl idx leaf2 auth2 /\
     ~(leaf1 = leaf2 /\ auth1 = auth2)
     ==> ?k. k < LENGTH auth1 /\
             ~(MERKLE_EVAL_PAIR_AT hf defNode lvl idx leaf1 auth1 k =
               MERKLE_EVAL_PAIR_AT hf defNode lvl idx leaf2 auth2 k) /\
             hf (lvl + k) ((idx DIV (2 EXP k)) DIV 2)
               (FST (MERKLE_EVAL_PAIR_AT hf defNode lvl idx leaf1 auth1 k))
               (SND (MERKLE_EVAL_PAIR_AT hf defNode lvl idx leaf1 auth1 k)) =
             hf (lvl + k) ((idx DIV (2 EXP k)) DIV 2)
               (FST (MERKLE_EVAL_PAIR_AT hf defNode lvl idx leaf2 auth2 k))
               (SND (MERKLE_EVAL_PAIR_AT hf defNode lvl idx leaf2 auth2 k))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
  [GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `auth2:A list` list_CASES) THEN
   REWRITE_TAC[LENGTH; NOT_SUC; MERKLE_EVAL] THEN MESON_TAC[];
   GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `auth2:A list` list_CASES) THEN
   REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; MERKLE_EVAL; CONS_11] THEN
   REPEAT STRIP_TAC THEN
   ASM_CASES_TAC `MERKLE_PAIR (hf:num->num->A->A->A) lvl idx leaf1 h = MERKLE_PAIR hf lvl idx leaf2 h'` THENL
   [ASM_CASES_TAC `leaf1:A = leaf2 /\ h:A = h'` THENL
    [FIRST_X_ASSUM (MP_TAC o SPECL [`t':A list`; `lvl + 1`; `idx DIV 2`;
       `MERKLE_PAIR (hf:num->num->A->A->A) lvl idx leaf1 h`;
       `MERKLE_PAIR (hf:num->num->A->A->A) lvl idx leaf2 h'`]) THEN
     ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      STRIP_TAC THEN EXISTS_TAC `SUC k` THEN
      SUBGOAL_THEN `idx DIV 2 EXP SUC k = (idx DIV 2) DIV 2 EXP k` SUBST1_TAC THENL
      [REWRITE_TAC[EXP; DIV_DIV]; ALL_TAC] THEN
      REWRITE_TAC[LT_SUC; MERKLE_EVAL_PAIR_AT;
                  ARITH_RULE `lvl + SUC k = (lvl + 1) + k`] THEN
      ASM_REWRITE_TAC[]];
     EXISTS_TAC `0` THEN
     REWRITE_TAC[LT_0; ADD_CLAUSES; EXP; DIV_1; MERKLE_EVAL_PAIR_AT] THEN
     ASM_CASES_TAC `EVEN idx` THENL
     [UNDISCH_TAC `MERKLE_PAIR (hf:num->num->A->A->A) lvl idx leaf1 h = MERKLE_PAIR hf lvl idx leaf2 h'` THEN
      ASM_REWRITE_TAC[MERKLE_PAIR; PAIR_EQ; FST; SND];
      UNDISCH_TAC `MERKLE_PAIR (hf:num->num->A->A->A) lvl idx leaf1 h = MERKLE_PAIR hf lvl idx leaf2 h'` THEN
      ASM_REWRITE_TAC[MERKLE_PAIR; PAIR_EQ; FST; SND] THEN ASM_MESON_TAC[]]];
    FIRST_X_ASSUM (MP_TAC o SPECL [`t':A list`; `lvl + 1`; `idx DIV 2`;
      `MERKLE_PAIR (hf:num->num->A->A->A) lvl idx leaf1 h`;
      `MERKLE_PAIR (hf:num->num->A->A->A) lvl idx leaf2 h'`]) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[];
     STRIP_TAC THEN EXISTS_TAC `SUC k` THEN
     SUBGOAL_THEN `idx DIV 2 EXP SUC k = (idx DIV 2) DIV 2 EXP k` SUBST1_TAC THENL
     [REWRITE_TAC[EXP; DIV_DIV]; ALL_TAC] THEN
     REWRITE_TAC[LT_SUC; MERKLE_EVAL_PAIR_AT;
                 ARITH_RULE `lvl + SUC k = (lvl + 1) + k`] THEN
     ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Section 3: Executable SLINCS-N[Pi_short, Pi_msg] Spec, Correctness,       *)
(*            and O(Q_s) Lazy-Equals-Full Signer Equivalence                 *)
(* ------------------------------------------------------------------------- *)

(* Merkle tree full construction & auth-path extraction over leaves f : num -> A *)
let MERKLE_NODE = define
 `(MERKLE_NODE h leaves 0 idx = leaves idx) /\
  (MERKLE_NODE h leaves (SUC lvl) idx =
     h lvl idx (MERKLE_NODE h leaves lvl (2 * idx))
               (MERKLE_NODE h leaves lvl (2 * idx + 1)))`;;

let MERKLE_AUTH = define
 `(MERKLE_AUTH h leaves 0 lvl idx = []) /\
  (MERKLE_AUTH h leaves (SUC height) lvl idx =
     CONS (MERKLE_NODE h leaves lvl (if EVEN idx then idx + 1 else idx - 1))
          (MERKLE_AUTH h leaves height (lvl + 1) (idx DIV 2)))`;;

let LENGTH_MERKLE_AUTH = prove
 (`!h leaves height lvl idx. LENGTH (MERKLE_AUTH h leaves height lvl idx) = height`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[MERKLE_AUTH; LENGTH] THEN ASM_REWRITE_TAC[]);;

let MERKLE_EVAL_AUTH = prove
 (`!(h:num->num->A->A->A) (leaves:num->A) height lvl idx.
     MERKLE_EVAL h lvl idx (MERKLE_NODE h leaves lvl idx)
       (MERKLE_AUTH h leaves height lvl idx) =
     MERKLE_NODE h leaves (lvl + height) (idx DIV (2 EXP height))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[MERKLE_AUTH; MERKLE_EVAL; ADD_CLAUSES; EXP; DIV_1];
   REPEAT GEN_TAC THEN REWRITE_TAC[MERKLE_AUTH; MERKLE_EVAL; MERKLE_PAIR] THEN
   SUBGOAL_THEN
    `MERKLE_NODE (h:num->num->A->A->A) (leaves:num->A) (lvl + 1) (idx DIV 2) =
     (if EVEN idx
      then h lvl (idx DIV 2) (MERKLE_NODE h leaves lvl idx)
             (MERKLE_NODE h leaves lvl (if EVEN idx then idx + 1 else idx - 1))
      else h lvl (idx DIV 2)
             (MERKLE_NODE h leaves lvl (if EVEN idx then idx + 1 else idx - 1))
             (MERKLE_NODE h leaves lvl idx))`
    (fun th -> REWRITE_TAC[GSYM th]) THENL
   [ASM_CASES_TAC `EVEN idx` THENL
    [ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `lvl + 1 = SUC lvl` SUBST1_TAC THENL [ARITH_TAC; REWRITE_TAC[MERKLE_NODE]] THEN
     SUBGOAL_THEN `2 * (idx DIV 2) = idx` SUBST1_TAC THENL
     [UNDISCH_TAC `EVEN idx` THEN REWRITE_TAC[EVEN_EXISTS] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `(2 * m) DIV 2 = m`]; REFL_TAC];
     ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `lvl + 1 = SUC lvl` SUBST1_TAC THENL [ARITH_TAC; REWRITE_TAC[MERKLE_NODE]] THEN
     SUBGOAL_THEN `2 * (idx DIV 2) + 1 = idx` SUBST1_TAC THENL
     [UNDISCH_TAC `~(EVEN idx)` THEN REWRITE_TAC[NOT_EVEN; ODD_EXISTS] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ADD1; ARITH_RULE `(2 * m + 1) DIV 2 = m`]; ALL_TAC] THEN
     SUBGOAL_THEN `2 * (idx DIV 2) = idx - 1` SUBST1_TAC THENL
     [UNDISCH_TAC `~(EVEN idx)` THEN REWRITE_TAC[NOT_EVEN; ODD_EXISTS] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ADD1; ARITH_RULE `(2 * m + 1) DIV 2 = m`; ARITH_RULE `(2 * m + 1) - 1 = 2 * m`];
      REFL_TAC]]; ALL_TAC] THEN
   ASM_REWRITE_TAC[ARITH_RULE `(lvl + 1) + height = lvl + SUC height`; EXP; DIV_DIV]]);;

(* Generalized WOTS+ sign / verify over L chains of length w - 1 *)
let GENLIST_N = define
 `(GENLIST_N f 0 = []) /\
  (GENLIST_N f (SUC n) = APPEND (GENLIST_N f n) [f n])`;;

let LENGTH_GENLIST_N = prove
 (`!f n. LENGTH (GENLIST_N f n) = n`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[GENLIST_N; LENGTH; LENGTH_APPEND] THEN
  ASM_ARITH_TAC);;

let EL_APPEND_SNOC = prove
 (`!(xs:A list) (y:A) i.
     (i < LENGTH xs ==> EL i (APPEND xs [y]) = EL i xs) /\
     EL (LENGTH xs) (APPEND xs [y]) = y`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[LENGTH; LT; APPEND; EL; HD];
   REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH; APPEND] THEN CONJ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `i = 0` THENL
    [ASM_REWRITE_TAC[EL; HD];
     SUBGOAL_THEN `i = SUC (i - 1)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[EL; TL] THEN
     FIRST_X_ASSUM (MP_TAC o CONJUNCT1 o SPECL [`y:A`; `i - 1`]) THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[EL; TL] THEN ASM_REWRITE_TAC[]]]);;

let EL_GENLIST_N = prove
 (`!(f:num->A) n i. i < n ==> EL i (GENLIST_N f n) = f i`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[LT];
   REPEAT STRIP_TAC THEN REWRITE_TAC[GENLIST_N] THEN
   ASM_CASES_TAC `i < n` THENL
   [MP_TAC (CONJUNCT1 (ISPECL [`GENLIST_N (f:num->A) n`; `(f:num->A) n`; `i:num`] EL_APPEND_SNOC)) THEN
    ASM_SIMP_TAC[LENGTH_GENLIST_N];
    SUBGOAL_THEN `i:num = n` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC (REWRITE_RULE[LENGTH_GENLIST_N]
      (CONJUNCT2 (ISPECL [`GENLIST_N (f:num->A) n`; `(f:num->A) n`; `n:num`] EL_APPEND_SNOC))) THEN
    DISCH_THEN ACCEPT_TAC]]);;

(* WOTS+ signature element at chain i: WOTS_CHAIN (step i) 0 (d i) (sk i)
   Verifier completes (w - 1 - d i) steps from start (d i). *)
let WOTS_SIGN_LIST = new_definition
 `WOTS_SIGN_LIST step sk digits L =
    GENLIST_N (\i. WOTS_CHAIN (step i) 0 (digits i) (sk i)) L`;;

let WOTS_VERIFY_TIPS = new_definition
 `WOTS_VERIFY_TIPS step w digits sigList L =
    GENLIST_N (\i. WOTS_CHAIN (step i) (digits i) ((w - 1) - digits i) (EL i sigList)) L`;;

let WOTS_PK_TIPS = new_definition
 `WOTS_PK_TIPS step w sk L =
    GENLIST_N (\i. WOTS_CHAIN (step i) 0 (w - 1) (sk i)) L`;;

let WOTS_VERIFY_SIGN_EQ = prove
 (`!(step:num->num->A->A) w (sk:num->A) digits L.
     (!i. i < L ==> digits i <= w - 1)
     ==> WOTS_VERIFY_TIPS step w digits (WOTS_SIGN_LIST step sk digits L) L =
         WOTS_PK_TIPS step w sk L`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WOTS_VERIFY_TIPS; WOTS_SIGN_LIST; WOTS_PK_TIPS] THEN
  REWRITE_TAC[LIST_EQ; LENGTH_GENLIST_N] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_GENLIST_N] THEN
  MP_TAC (SPECL [`step (n:num):num->A->A`; `(digits:num->num) n`; `(w - 1) - (digits:num->num) n`;
    `0`; `(sk:num->A) n`] WOTS_CHAIN_ADD) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(digits:num->num) (n:num) + ((w - 1) - digits n) = w - 1` SUBST1_TAC THENL
  [FIRST_X_ASSUM (MP_TAC o SPEC `n:num`) THEN ASM_ARITH_TAC; REFL_TAC]);;

(* Parameterized SLINCS-N[Pi_short, Pi_msg] key/signature functional layer *)
(* Single-layer FORS+HT core capturing all 4 HT layers + k FORS trees.    *)
(* Abstract types: 'P (pk_seed), 'S (sk_seed), 'N (n-byte node), 'M (msg) *)
let SLINCS_FORS_ROOT = new_definition
 `SLINCS_FORS_ROOT fNode fLeaf fFold k a depth defNode idx =
    BIN_FOLD_ROOT fFold depth defNode
      (GENLIST_N (\t. MERKLE_NODE (fNode t) (fLeaf t) a 0) k)`;;

let SLINCS_FORS_VERIFY = new_definition
 `SLINCS_FORS_VERIFY fNode fFold k depth defNode indices leaves auths =
    BIN_FOLD_ROOT fFold depth defNode
      (GENLIST_N (\t. MERKLE_EVAL (fNode t) 0 (indices t) (EL t leaves) (EL t auths)) k)`;;

let SLINCS_FORS_CORRECT = prove
 (`!(fNode:num->num->num->A->A->A) (fLeaf:num->num->A) (fFold:num->num->A->A->A) k a depth (defNode:A) indices.
     (!t. t < k ==> indices t < 2 EXP a)
     ==> SLINCS_FORS_VERIFY fNode fFold k depth defNode indices
           (GENLIST_N (\t. fLeaf t (indices t)) k)
           (GENLIST_N (\t. MERKLE_AUTH (fNode t) (fLeaf t) a 0 (indices t)) k) =
         SLINCS_FORS_ROOT fNode fLeaf fFold k a depth defNode indices`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SLINCS_FORS_VERIFY; SLINCS_FORS_ROOT] THEN
  AP_TERM_TAC THEN REWRITE_TAC[LIST_EQ; LENGTH_GENLIST_N] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_GENLIST_N] THEN
  SUBGOAL_THEN `(fLeaf:num->num->A) n (indices n) = MERKLE_NODE (fNode n) (fLeaf n) 0 (indices n)`
    SUBST1_TAC THENL [REWRITE_TAC[MERKLE_NODE]; ALL_TAC] THEN
  REWRITE_TAC[MERKLE_EVAL_AUTH; ADD_CLAUSES] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC DIV_LT THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Full hypertree layer recursion: d layers with heights hs(0)..hs(d-1).
   Each layer l signs the root of layer l-1 (or FORS root at l=0) with a WOTS+
   keypair at leaf (treeIdx l, leafIdx l), authenticates it into tree root of
   height hs(l), and passes that root up to layer l+1. *)
let HT_EVAL_LAYERS = define
 `(HT_EVAL_LAYERS step w digitsOf foldF foldD defNode htNode 0 idx curRoot wotsSigs htAuths = curRoot) /\
  (HT_EVAL_LAYERS step w digitsOf foldF foldD defNode htNode (SUC l) idx curRoot wotsSigs htAuths =
     let subH = FST (EL l htAuths) in
     let auth = SND (EL l htAuths) in
     let leafIdx = idx MOD (2 EXP subH) in
     let treeIdx = idx DIV (2 EXP subH) in
     let tips = WOTS_VERIFY_TIPS (step l treeIdx leafIdx) w (digitsOf curRoot) (EL l wotsSigs) in
     let wpk = BIN_FOLD_ROOT (foldF l treeIdx leafIdx) foldD defNode (tips (LENGTH (EL l wotsSigs))) in
     let nextRoot = MERKLE_EVAL (htNode l treeIdx) 0 leafIdx wpk auth in
     HT_EVAL_LAYERS step w digitsOf foldF foldD defNode htNode l treeIdx nextRoot wotsSigs htAuths)`;;

(* Lazy-vs-Full hypertree signing equivalence:
   Computing the subtree Merkle auth path lazily on the single active subtree
   (O(Q_s) visited nodes only) produces the IDENTICAL signature and root as
   materializing all 2^H subtrees upfront! *)
let LAZY_SUBTREE_AUTH = new_definition
 `LAZY_SUBTREE_AUTH htNode leafFn subH treeIdx leafIdx =
    MERKLE_AUTH (htNode treeIdx) (leafFn treeIdx) subH 0 leafIdx`;;

let FULL_TREE_SUBTREE_AUTH = new_definition
 `FULL_TREE_SUBTREE_AUTH htNode fullTable subH treeIdx leafIdx =
    MERKLE_AUTH (htNode treeIdx) (\j. fullTable treeIdx j) subH 0 leafIdx`;;

let SLINCS_SIGN_LAZY_EQ_FULL = prove
 (`!htNode leafFn fullTable subH treeIdx leafIdx.
     (!j. fullTable treeIdx j = leafFn treeIdx j)
     ==> LAZY_SUBTREE_AUTH htNode leafFn subH treeIdx leafIdx =
         FULL_TREE_SUBTREE_AUTH htNode fullTable subH treeIdx leafIdx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LAZY_SUBTREE_AUTH; FULL_TREE_SUBTREE_AUTH] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 4: Interactive Stateful Oracle Execution & Abstract Probability   *)
(*   (Mirrors OracleStrat / runOracle in StatefulReduction.lean; abstract    *)
(*   probability composition skeleton for G_0 .. G_3.)                       *)
(* ------------------------------------------------------------------------- *)

(* An interactive adaptive adversary makes Q adaptive signing queries via
   (nextQ state -> query, update state query answer -> state', forge state -> out). *)
let RUN_ORACLE = define
 `(RUN_ORACLE oracle nextQ update 0 st = st) /\
  (RUN_ORACLE oracle nextQ update (SUC q) st =
     let query = nextQ st in
     let ans = oracle query in
     RUN_ORACLE oracle nextQ update q (update st query ans))`;;

let RUN_ORACLE_CONGR = prove
 (`!o1 o2 nextQ update q st.
     (!x. o1 x = o2 x)
     ==> RUN_ORACLE o1 nextQ update q st = RUN_ORACLE o2 nextQ update q st`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[RUN_ORACLE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* G_0 (full signing oracle) = G_0_lazy (O(Q_s) on-demand signing oracle) *)
let G0_LAZY_EQ_FULL = prove
 (`!signFull signLazy nextQ update forge q st0.
     (!req. signFull req = signLazy req)
     ==> forge (RUN_ORACLE signFull nextQ update q st0) =
         forge (RUN_ORACLE signLazy nextQ update q st0)`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RUN_ORACLE_CONGR THEN ASM_REWRITE_TAC[]);;

(* Real-valued interactive game winning probability over finite randomness omega:
   For any finite seed space S : A -> bool, Pr[E] = sum (S INTER {x | E x}) weight. *)
let PROB_EVENT = new_definition
 `PROB_EVENT (S:A->bool) (w:A->real) (E:A->bool) =
    sum S (\x. if E x then w x else &0)`;;

let PROB_EVENT_MONO = prove
 (`!S w E1 E2.
     FINITE S /\ (!x. x IN S ==> &0 <= w x) /\ (!x. x IN S /\ E1 x ==> E2 x)
     ==> PROB_EVENT S w E1 <= PROB_EVENT S w E2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PROB_EVENT] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN ASM_MESON_TAC[]);;

let PROB_EVENT_UNION_LE = prove
 (`!(S:A->bool) (w:A->real) (E1:A->bool) (E2:A->bool).
     FINITE S /\ (!x. x IN S ==> &0 <= w x)
     ==> PROB_EVENT S w (\x. E1 x \/ E2 x) <=
         PROB_EVENT S w E1 + PROB_EVENT S w E2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PROB_EVENT] THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `(E1:A->bool) x` THEN ASM_CASES_TAC `(E2:A->bool) x` THEN
  ASM_REWRITE_TAC[REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL] THEN
  SUBGOAL_THEN `&0 <= (w:A->real) x` MP_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

let PROB_EVENT_DIFF_LE = prove
 (`!S w E1 E2.
     FINITE S /\ (!x. x IN S ==> &0 <= w x)
     ==> PROB_EVENT S w E1 <=
         PROB_EVENT S w E2 + abs(PROB_EVENT S w E1 - PROB_EVENT S w E2)`,
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Section 5: Forgery-Dependent, Non-Vacuous Extraction Lemmas (M9, M10)     *)
(*   - Level+group position-exact BinFold collision extraction               *)
(*   - Forgery-dependent suffix chain collision extraction (d_H <= j < w-1)  *)
(*   - Kernel-checked non-vacuity regression for honest signatures           *)
(* ------------------------------------------------------------------------- *)

(* Pointwise WOTS+ layer extraction in G_3 (using base-w WOTS+ checksum
   WOTS_ANTICHAIN, level+group position-exact BIN_FOLD_ROOT_EXACT_TCR, and
   forgery-dependent suffix chain collisions — zero existential tautology!): *)
let WOTS_LAYER_EXTRACT_G3 = prove
 (`!(step:num->num->A->A) w L1 L2 (sk:num->A) (foldF:num->num->A->A->A) foldD (defNode:A) mH mF (sigF:A list).
     2 <= w /\ 0 < L1 + L2 /\ L1 + L2 <= 2 EXP foldD /\
     L1 * (w - 1) < w EXP L2 /\
     LENGTH mH = L1 /\ LENGTH mF = L1 /\
     ALL (\x. x < w) mH /\ ALL (\x. x < w) mF /\
     LENGTH sigF = L1 + L2 /\
     BIN_FOLD_ROOT foldF foldD defNode
       (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mF) sigF (L1 + L2)) =
     BIN_FOLD_ROOT foldF foldD defNode (WOTS_PK_TIPS step w sk (L1 + L2))
     ==> (?lv grp. lv < foldD /\
            2 * grp + 1 < LENGTH (BIN_FOLD_LAYERS foldF 0 lv
              (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mF) sigF (L1 + L2))) /\
            ~(EL (2 * grp) (BIN_FOLD_LAYERS foldF 0 lv
                (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mF) sigF (L1 + L2))) =
              EL (2 * grp) (BIN_FOLD_LAYERS foldF 0 lv (WOTS_PK_TIPS step w sk (L1 + L2))) /\
              EL (2 * grp + 1) (BIN_FOLD_LAYERS foldF 0 lv
                (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mF) sigF (L1 + L2))) =
              EL (2 * grp + 1) (BIN_FOLD_LAYERS foldF 0 lv (WOTS_PK_TIPS step w sk (L1 + L2)))) /\
            foldF lv grp
              (EL (2 * grp) (BIN_FOLD_LAYERS foldF 0 lv
                (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mF) sigF (L1 + L2))))
              (EL (2 * grp + 1) (BIN_FOLD_LAYERS foldF 0 lv
                (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mF) sigF (L1 + L2)))) =
            foldF lv grp
              (EL (2 * grp) (BIN_FOLD_LAYERS foldF 0 lv (WOTS_PK_TIPS step w sk (L1 + L2))))
              (EL (2 * grp + 1) (BIN_FOLD_LAYERS foldF 0 lv (WOTS_PK_TIPS step w sk (L1 + L2))))) \/
         (?i j. i < L1 + L2 /\
                WOTS_FULL_DIGIT w L1 mF i <= WOTS_FULL_DIGIT w L1 mH i /\
                WOTS_FULL_DIGIT w L1 mH i <= j /\ j < w - 1 /\
                ~(WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mF i) (j - WOTS_FULL_DIGIT w L1 mF i) (EL i sigF) =
                  WOTS_CHAIN (step i) 0 j (sk i)) /\
                step i j (WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mF i) (j - WOTS_FULL_DIGIT w L1 mF i) (EL i sigF)) =
                step i j (WOTS_CHAIN (step i) 0 j (sk i))) \/
         (?i. i < L1 + L2 /\
              WOTS_FULL_DIGIT w L1 mF i < WOTS_FULL_DIGIT w L1 mH i /\
              WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mF i)
                (WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) (EL i sigF) =
              WOTS_CHAIN (step i) 0 (WOTS_FULL_DIGIT w L1 mH i) (sk i)) \/
         (mF = mH /\ sigF = WOTS_SIGN_LIST step sk (WOTS_FULL_DIGIT w L1 mH) (L1 + L2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m i. LENGTH m = L1 /\ ALL (\x. x < w) m /\ i < L1 + L2 ==> WOTS_FULL_DIGIT w L1 m i <= w - 1`
    ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN REWRITE_TAC[WOTS_FULL_DIGIT] THEN
   COND_CASES_TAC THENL
   [UNDISCH_TAC `ALL (\x. x < w) m` THEN REWRITE_TAC[GSYM ALL_EL] THEN
    DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC;
    REWRITE_TAC[WOTS_BASE_W_DIGIT] THEN
    SUBGOAL_THEN `~(w = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC (SPECL [`WOTS_CSUM w m DIV w EXP (i - L1)`; `w:num`] DIVISION) THEN
    ASM_ARITH_TAC]; ALL_TAC] THEN
  ASM_CASES_TAC
   `WOTS_VERIFY_TIPS (step:num->num->A->A) w (WOTS_FULL_DIGIT w L1 mF) (sigF:A list) (L1 + L2) =
    WOTS_PK_TIPS step w (sk:num->A) (L1 + L2)` THENL
  [ASM_CASES_TAC `mF:num list = mH` THENL
   [ASM_CASES_TAC `sigF:A list = WOTS_SIGN_LIST (step:num->num->A->A) (sk:num->A) (WOTS_FULL_DIGIT w L1 mH) (L1 + L2)` THENL
    [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[];
     SUBGOAL_THEN `?i. i < L1 + L2 /\ ~(EL i (sigF:A list) = WOTS_CHAIN ((step:num->num->A->A) i) 0 (WOTS_FULL_DIGIT w L1 mH i) ((sk:num->A) i))`
       STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN
      ONCE_REWRITE_TAC[TAUT `(~p ==> q) <=> (~q ==> p)`] THEN
      REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
      DISCH_TAC THEN REWRITE_TAC[LIST_EQ] THEN
      ASM_REWRITE_TAC[WOTS_SIGN_LIST; LENGTH_GENLIST_N] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_GENLIST_N]; ALL_TAC] THEN
     SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mH i <= w - 1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN
      `WOTS_CHAIN ((step:num->num->A->A) i) (WOTS_FULL_DIGIT w L1 mH i) ((w - 1) - WOTS_FULL_DIGIT w L1 mH i) (EL i (sigF:A list)) =
       WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mH i) ((w - 1) - WOTS_FULL_DIGIT w L1 mH i)
         (WOTS_CHAIN (step i) 0 (WOTS_FULL_DIGIT w L1 mH i) ((sk:num->A) i))`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mH i + ((w - 1) - WOTS_FULL_DIGIT w L1 mH i) = w - 1` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`; `WOTS_FULL_DIGIT w L1 mH i`;
        `(w - 1) - WOTS_FULL_DIGIT w L1 mH i`; `0`; `(sk:num->A) i`] WOTS_CHAIN_ADD) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
      MP_TAC (AP_TERM `(EL:num->A list->A) (i:num)`
        (ASSUME `WOTS_VERIFY_TIPS (step:num->num->A->A) w (WOTS_FULL_DIGIT w L1 mF) sigF (L1 + L2) = WOTS_PK_TIPS step w sk (L1 + L2)`)) THEN
      REWRITE_TAC[WOTS_VERIFY_TIPS; WOTS_PK_TIPS] THEN
      SIMP_TAC[EL_GENLIST_N; ASSUME `i < L1 + L2`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`; `(w - 1) - WOTS_FULL_DIGIT w L1 mH i`;
       `WOTS_FULL_DIGIT w L1 mH i`; `EL (i:num) (sigF:A list)`;
       `WOTS_CHAIN ((step:num->num->A->A) i) 0 (WOTS_FULL_DIGIT w L1 mH i) ((sk:num->A) i)`]
       WOTS_CHAIN_COLLISION) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN STRIP_ASSUME_TAC] THEN
     SUBGOAL_THEN
      `WOTS_CHAIN ((step:num->num->A->A) i) (WOTS_FULL_DIGIT w L1 mH i) (j - WOTS_FULL_DIGIT w L1 mH i)
         (WOTS_CHAIN (step i) 0 (WOTS_FULL_DIGIT w L1 mH i) ((sk:num->A) i)) =
       WOTS_CHAIN (step i) 0 j (sk i)` ASSUME_TAC THENL
     [MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`; `WOTS_FULL_DIGIT w L1 mH i`;
        `j - WOTS_FULL_DIGIT w L1 mH i`; `0`; `(sk:num->A) i`] WOTS_CHAIN_ADD) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN
      SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mH i + (j - WOTS_FULL_DIGIT w L1 mH i) = j` SUBST1_TAC THENL
      [ASM_ARITH_TAC; DISCH_THEN (ACCEPT_TAC o SYM)]; ALL_TAC] THEN
     DISJ2_TAC THEN DISJ1_TAC THEN
     EXISTS_TAC `i:num` THEN EXISTS_TAC `j:num` THEN
     ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_MESON_TAC[]]];
    (* mF <> mH -> genuine WOTS_ANTICHAIN guarantees some i < L1 + L2 with dF i < dH i! *)
    MP_TAC (SPECL [`w:num`; `L1:num`; `L2:num`; `mF:num list`; `mH:num list`] WOTS_ANTICHAIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_CASES_TAC
     `WOTS_CHAIN ((step:num->num->A->A) i) (WOTS_FULL_DIGIT w L1 mF i)
        (WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) (EL i (sigF:A list)) =
      WOTS_CHAIN (step i) 0 (WOTS_FULL_DIGIT w L1 mH i) ((sk:num->A) i)` THENL
    [DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
     SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mH i <= w - 1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN
      `WOTS_CHAIN ((step:num->num->A->A) i) (WOTS_FULL_DIGIT w L1 mH i) ((w - 1) - WOTS_FULL_DIGIT w L1 mH i)
         (WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mF i)
           (WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) (EL i (sigF:A list))) =
       WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mH i) ((w - 1) - WOTS_FULL_DIGIT w L1 mH i)
         (WOTS_CHAIN (step i) 0 (WOTS_FULL_DIGIT w L1 mH i) ((sk:num->A) i))`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mF i + (WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) = WOTS_FULL_DIGIT w L1 mH i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) + ((w - 1) - WOTS_FULL_DIGIT w L1 mH i) = (w - 1) - WOTS_FULL_DIGIT w L1 mF i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mH i + ((w - 1) - WOTS_FULL_DIGIT w L1 mH i) = w - 1` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`;
        `WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i`;
        `(w - 1) - WOTS_FULL_DIGIT w L1 mH i`; `WOTS_FULL_DIGIT w L1 mF i`;
        `EL (i:num) (sigF:A list)`] WOTS_CHAIN_ADD) THEN
      MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`; `WOTS_FULL_DIGIT w L1 mH i`;
        `(w - 1) - WOTS_FULL_DIGIT w L1 mH i`; `0`; `(sk:num->A) i`] WOTS_CHAIN_ADD) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
      MP_TAC (AP_TERM `(EL:num->A list->A) (i:num)`
        (ASSUME `WOTS_VERIFY_TIPS (step:num->num->A->A) w (WOTS_FULL_DIGIT w L1 mF) sigF (L1 + L2) = WOTS_PK_TIPS step w sk (L1 + L2)`)) THEN
      REWRITE_TAC[WOTS_VERIFY_TIPS; WOTS_PK_TIPS] THEN
      SIMP_TAC[EL_GENLIST_N; ASSUME `i < L1 + L2`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`; `(w - 1) - WOTS_FULL_DIGIT w L1 mH i`;
       `WOTS_FULL_DIGIT w L1 mH i`;
       `WOTS_CHAIN ((step:num->num->A->A) i) (WOTS_FULL_DIGIT w L1 mF i)
          (WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) (EL (i:num) (sigF:A list))`;
       `WOTS_CHAIN ((step:num->num->A->A) i) 0 (WOTS_FULL_DIGIT w L1 mH i) ((sk:num->A) i)`] WOTS_CHAIN_COLLISION) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN STRIP_ASSUME_TAC] THEN
     SUBGOAL_THEN
      `WOTS_CHAIN ((step:num->num->A->A) i) (WOTS_FULL_DIGIT w L1 mH i) (j - WOTS_FULL_DIGIT w L1 mH i)
         (WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mF i)
           (WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) (EL i (sigF:A list))) =
       WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mF i) (j - WOTS_FULL_DIGIT w L1 mF i) (EL i sigF)` ASSUME_TAC THENL
     [MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`;
        `WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i`;
        `j - WOTS_FULL_DIGIT w L1 mH i`; `WOTS_FULL_DIGIT w L1 mF i`;
        `EL (i:num) (sigF:A list)`] WOTS_CHAIN_ADD) THEN
      SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mF i + (WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) = WOTS_FULL_DIGIT w L1 mH i` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(WOTS_FULL_DIGIT w L1 mH i - WOTS_FULL_DIGIT w L1 mF i) + (j - WOTS_FULL_DIGIT w L1 mH i) = j - WOTS_FULL_DIGIT w L1 mF i` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (ACCEPT_TAC o SYM); ALL_TAC] THEN
     SUBGOAL_THEN
      `WOTS_CHAIN ((step:num->num->A->A) i) (WOTS_FULL_DIGIT w L1 mH i) (j - WOTS_FULL_DIGIT w L1 mH i)
         (WOTS_CHAIN (step i) 0 (WOTS_FULL_DIGIT w L1 mH i) ((sk:num->A) i)) =
       WOTS_CHAIN (step i) 0 j (sk i)` ASSUME_TAC THENL
     [MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`; `WOTS_FULL_DIGIT w L1 mH i`;
        `j - WOTS_FULL_DIGIT w L1 mH i`; `0`; `(sk:num->A) i`] WOTS_CHAIN_ADD) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN
      SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mH i + (j - WOTS_FULL_DIGIT w L1 mH i) = j` SUBST1_TAC THENL
      [ASM_ARITH_TAC; DISCH_THEN (ACCEPT_TAC o SYM)]; ALL_TAC] THEN
     DISJ2_TAC THEN DISJ1_TAC THEN
     EXISTS_TAC `i:num` THEN EXISTS_TAC `j:num` THEN
     ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]]]];
   (* Tips differ yet BIN_FOLD_ROOT matches -> level+group position-exact BIN_FOLD_ROOT_EXACT_TCR! *)
   DISJ1_TAC THEN
   MATCH_MP_TAC BIN_FOLD_ROOT_EXACT_TCR THEN
   EXISTS_TAC `defNode:A` THEN
   ASM_REWRITE_TAC[WOTS_VERIFY_TIPS; WOTS_PK_TIPS; LENGTH_GENLIST_N]]);;

(* Kernel-checked non-vacuity regression for WOTS_LAYER_EXTRACT_G3:
   An honest signature triggers NONE of the three forgery-extraction disjuncts
   (BinFold collision, suffix chain collision, strict preimage) for ANY step/foldF! *)
let WOTS_LAYER_EXTRACT_G3_NONVACUOUS = prove
 (`!(step:num->num->A->A) w L1 L2 (sk:num->A) (foldF:num->num->A->A->A) foldD mH.
     2 <= w /\ LENGTH mH = L1 /\ ALL (\x. x < w) mH
     ==> let sigH = WOTS_SIGN_LIST step sk (WOTS_FULL_DIGIT w L1 mH) (L1 + L2) in
         ~(?lv grp. lv < foldD /\
            2 * grp + 1 < LENGTH (BIN_FOLD_LAYERS foldF 0 lv
              (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mH) sigH (L1 + L2))) /\
            ~(EL (2 * grp) (BIN_FOLD_LAYERS foldF 0 lv
                (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mH) sigH (L1 + L2))) =
              EL (2 * grp) (BIN_FOLD_LAYERS foldF 0 lv (WOTS_PK_TIPS step w sk (L1 + L2))) /\
              EL (2 * grp + 1) (BIN_FOLD_LAYERS foldF 0 lv
                (WOTS_VERIFY_TIPS step w (WOTS_FULL_DIGIT w L1 mH) sigH (L1 + L2))) =
              EL (2 * grp + 1) (BIN_FOLD_LAYERS foldF 0 lv (WOTS_PK_TIPS step w sk (L1 + L2))))) /\
         ~(?i j. i < L1 + L2 /\
                WOTS_FULL_DIGIT w L1 mH i <= j /\ j < w - 1 /\
                ~(WOTS_CHAIN (step i) (WOTS_FULL_DIGIT w L1 mH i) (j - WOTS_FULL_DIGIT w L1 mH i) (EL i sigH) =
                  WOTS_CHAIN (step i) 0 j (sk i))) /\
         ~(?i. i < L1 + L2 /\ WOTS_FULL_DIGIT w L1 mH i < WOTS_FULL_DIGIT w L1 mH i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `!i. i < L1 + L2 ==> WOTS_FULL_DIGIT w L1 mH i <= w - 1` ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN REWRITE_TAC[WOTS_FULL_DIGIT] THEN
   COND_CASES_TAC THENL
   [UNDISCH_TAC `ALL (\x. x < w) mH` THEN REWRITE_TAC[GSYM ALL_EL] THEN
    DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC;
    REWRITE_TAC[WOTS_BASE_W_DIGIT] THEN
    SUBGOAL_THEN `~(w = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC (SPECL [`WOTS_CSUM w mH DIV w EXP (i - L1)`; `w:num`] DIVISION) THEN
    ASM_ARITH_TAC]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
  [SUBGOAL_THEN `WOTS_VERIFY_TIPS (step:num->num->A->A) w (WOTS_FULL_DIGIT w L1 mH)
      (WOTS_SIGN_LIST step sk (WOTS_FULL_DIGIT w L1 mH) (L1 + L2)) (L1 + L2) =
      WOTS_PK_TIPS step w sk (L1 + L2)` SUBST1_TAC THENL
   [MATCH_MP_TAC WOTS_VERIFY_SIGN_EQ THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
   REWRITE_TAC[NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN
   REWRITE_TAC[TAUT `~(a /\ b /\ c /\ ~d) <=> a /\ b /\ c ==> d`] THEN
   STRIP_TAC THEN REWRITE_TAC[WOTS_SIGN_LIST] THEN
   ASM_SIMP_TAC[EL_GENLIST_N] THEN
   MP_TAC (ISPECL [`(step:num->num->A->A) (i:num)`; `WOTS_FULL_DIGIT w L1 mH i`;
     `j - WOTS_FULL_DIGIT w L1 mH i`; `0`; `(sk:num->A) i`] WOTS_CHAIN_ADD) THEN
   REWRITE_TAC[ADD_CLAUSES] THEN
   SUBGOAL_THEN `WOTS_FULL_DIGIT w L1 mH i + (j - WOTS_FULL_DIGIT w L1 mH i) = j` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN (ACCEPT_TAC o SYM)];
   REWRITE_TAC[LT_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Section 6: Adaptive-Opening SM-oPRE, Per-User BadCol, Top-Down Hypertree  *)
(*            Extraction, G_3 Pointwise Exhaustion, and Top-Level Theorem    *)
(*            SLINCS_STATEFUL_SUF_CMA_REDUCTION                              *)
(* ------------------------------------------------------------------------- *)

(* Position-exact top-down hypertree single-layer extraction in G_3 (zero existential nodes!) *)
let HT_LAYER_EXTRACT_G3 = prove
 (`!(htNode:num->num->A->A->A) (defNode:A) (leaves:num->A) subH leafIdx (wpkF:A) (authF:A list).
     leafIdx < 2 EXP subH /\
     LENGTH authF = subH /\
     MERKLE_EVAL htNode 0 leafIdx wpkF authF = MERKLE_NODE htNode leaves subH 0
     ==> (?k. k < subH /\
            ~(MERKLE_EVAL_PAIR_AT htNode defNode 0 leafIdx wpkF authF k =
              MERKLE_EVAL_PAIR_AT htNode defNode 0 leafIdx (leaves leafIdx)
                (MERKLE_AUTH htNode leaves subH 0 leafIdx) k) /\
            htNode k ((leafIdx DIV (2 EXP k)) DIV 2)
              (FST (MERKLE_EVAL_PAIR_AT htNode defNode 0 leafIdx wpkF authF k))
              (SND (MERKLE_EVAL_PAIR_AT htNode defNode 0 leafIdx wpkF authF k)) =
            htNode k ((leafIdx DIV (2 EXP k)) DIV 2)
              (FST (MERKLE_EVAL_PAIR_AT htNode defNode 0 leafIdx (leaves leafIdx)
                (MERKLE_AUTH htNode leaves subH 0 leafIdx) k))
              (SND (MERKLE_EVAL_PAIR_AT htNode defNode 0 leafIdx (leaves leafIdx)
                (MERKLE_AUTH htNode leaves subH 0 leafIdx) k))) \/
         (wpkF = leaves leafIdx /\ authF = MERKLE_AUTH htNode leaves subH 0 leafIdx)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `MERKLE_EVAL (htNode:num->num->A->A->A) 0 leafIdx ((leaves:num->A) leafIdx) (MERKLE_AUTH htNode leaves subH 0 leafIdx) =
    MERKLE_NODE htNode leaves subH 0` ASSUME_TAC THENL
  [SUBGOAL_THEN `(leaves:num->A) leafIdx = MERKLE_NODE (htNode:num->num->A->A->A) leaves 0 leafIdx` SUBST1_TAC THENL
   [REWRITE_TAC[MERKLE_NODE]; ALL_TAC] THEN
   REWRITE_TAC[MERKLE_EVAL_AUTH; ADD_CLAUSES] THEN
   AP_TERM_TAC THEN MATCH_MP_TAC DIV_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `wpkF:A = leaves leafIdx /\ authF = MERKLE_AUTH htNode leaves subH 0 leafIdx` THENL
  [DISJ2_TAC THEN ASM_REWRITE_TAC[];
   DISJ1_TAC THEN
   MP_TAC (ISPECL [`htNode:num->num->A->A->A`; `defNode:A`; `authF:A list`;
     `MERKLE_AUTH (htNode:num->num->A->A->A) (leaves:num->A) subH 0 leafIdx`; `0`; `leafIdx:num`;
     `wpkF:A`; `(leaves:num->A) leafIdx`] MERKLE_EVAL_EXACT_TCR) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MERKLE_AUTH];
    REWRITE_TAC[ADD_CLAUSES] THEN ASM_REWRITE_TAC[]]]);;

(* Position-exact FORS extraction in G_3 (level+group exact BinFold + Merkle!) *)
let FORS_EXTRACT_G3 = prove
 (`!(fNode:num->num->num->A->A->A) (fLeaf:num->num->A) (fFold:num->num->A->A->A) k a depth (defNode:A) idxF (fLeavesF:A list) (fAuthsF:(A list)list).
     0 < k /\ k <= 2 EXP depth /\
     (!t. t < k ==> idxF t < 2 EXP a) /\
     LENGTH fLeavesF = k /\ LENGTH fAuthsF = k /\
     (!t. t < k ==> LENGTH (EL t fAuthsF) = a) /\
     SLINCS_FORS_VERIFY fNode fFold k depth defNode idxF fLeavesF fAuthsF =
     SLINCS_FORS_ROOT fNode fLeaf fFold k a depth defNode idxF
     ==> (?lv grp. lv < depth /\
            2 * grp + 1 < LENGTH (BIN_FOLD_LAYERS fFold 0 lv
              (GENLIST_N (\t. MERKLE_EVAL (fNode t) 0 (idxF t) (EL t fLeavesF) (EL t fAuthsF)) k)) /\
            ~(EL (2 * grp) (BIN_FOLD_LAYERS fFold 0 lv
                (GENLIST_N (\t. MERKLE_EVAL (fNode t) 0 (idxF t) (EL t fLeavesF) (EL t fAuthsF)) k)) =
              EL (2 * grp) (BIN_FOLD_LAYERS fFold 0 lv
                (GENLIST_N (\t. MERKLE_NODE (fNode t) (fLeaf t) a 0) k)) /\
              EL (2 * grp + 1) (BIN_FOLD_LAYERS fFold 0 lv
                (GENLIST_N (\t. MERKLE_EVAL (fNode t) 0 (idxF t) (EL t fLeavesF) (EL t fAuthsF)) k)) =
              EL (2 * grp + 1) (BIN_FOLD_LAYERS fFold 0 lv
                (GENLIST_N (\t. MERKLE_NODE (fNode t) (fLeaf t) a 0) k))) /\
            fFold lv grp
              (EL (2 * grp) (BIN_FOLD_LAYERS fFold 0 lv
                (GENLIST_N (\t. MERKLE_EVAL (fNode t) 0 (idxF t) (EL t fLeavesF) (EL t fAuthsF)) k)))
              (EL (2 * grp + 1) (BIN_FOLD_LAYERS fFold 0 lv
                (GENLIST_N (\t. MERKLE_EVAL (fNode t) 0 (idxF t) (EL t fLeavesF) (EL t fAuthsF)) k))) =
            fFold lv grp
              (EL (2 * grp) (BIN_FOLD_LAYERS fFold 0 lv
                (GENLIST_N (\t. MERKLE_NODE (fNode t) (fLeaf t) a 0) k)))
              (EL (2 * grp + 1) (BIN_FOLD_LAYERS fFold 0 lv
                (GENLIST_N (\t. MERKLE_NODE (fNode t) (fLeaf t) a 0) k)))) \/
         (?t j. t < k /\ j < a /\
            ~(MERKLE_EVAL_PAIR_AT (fNode t) defNode 0 (idxF t) (EL t fLeavesF) (EL t fAuthsF) j =
              MERKLE_EVAL_PAIR_AT (fNode t) defNode 0 (idxF t) (fLeaf t (idxF t))
                (MERKLE_AUTH (fNode t) (fLeaf t) a 0 (idxF t)) j) /\
            fNode t j (((idxF t) DIV (2 EXP j)) DIV 2)
              (FST (MERKLE_EVAL_PAIR_AT (fNode t) defNode 0 (idxF t) (EL t fLeavesF) (EL t fAuthsF) j))
              (SND (MERKLE_EVAL_PAIR_AT (fNode t) defNode 0 (idxF t) (EL t fLeavesF) (EL t fAuthsF) j)) =
            fNode t j (((idxF t) DIV (2 EXP j)) DIV 2)
              (FST (MERKLE_EVAL_PAIR_AT (fNode t) defNode 0 (idxF t) (fLeaf t (idxF t))
                (MERKLE_AUTH (fNode t) (fLeaf t) a 0 (idxF t)) j))
              (SND (MERKLE_EVAL_PAIR_AT (fNode t) defNode 0 (idxF t) (fLeaf t (idxF t))
                (MERKLE_AUTH (fNode t) (fLeaf t) a 0 (idxF t)) j))) \/
         ((!t. t < k ==> EL t fLeavesF = fLeaf t (idxF t)) /\
          (!t. t < k ==> EL t fAuthsF = MERKLE_AUTH (fNode t) (fLeaf t) a 0 (idxF t)))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `GENLIST_N (\t. MERKLE_EVAL ((fNode:num->num->num->A->A->A) t) 0 (idxF t) (EL t (fLeavesF:A list)) (EL t (fAuthsF:(A list)list))) k =
    GENLIST_N (\t. MERKLE_NODE ((fNode:num->num->num->A->A->A) t) ((fLeaf:num->num->A) t) a 0) k` THENL
  [ASM_CASES_TAC
    `!t. t < k ==> EL t (fLeavesF:A list) = (fLeaf:num->num->A) t (idxF t) /\
                   EL t (fAuthsF:(A list)list) = MERKLE_AUTH ((fNode:num->num->num->A->A->A) t) (fLeaf t) a 0 (idxF t)` THENL
   [DISJ2_TAC THEN DISJ2_TAC THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    POP_ASSUM (MP_TAC o REWRITE_RULE[NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `MERKLE_EVAL ((fNode:num->num->num->A->A->A) t) 0 (idxF t) (EL t (fLeavesF:A list)) (EL t (fAuthsF:(A list)list)) =
                  MERKLE_NODE (fNode t) ((fLeaf:num->num->A) t) a 0` ASSUME_TAC THENL
    [MP_TAC (AP_TERM `(EL:num->A list->A) (t:num)`
       (ASSUME `GENLIST_N (\t. MERKLE_EVAL ((fNode:num->num->num->A->A->A) t) 0 (idxF t) (EL t (fLeavesF:A list)) (EL t (fAuthsF:(A list)list))) k =
                GENLIST_N (\t. MERKLE_NODE ((fNode:num->num->num->A->A->A) t) ((fLeaf:num->num->A) t) a 0) k`)) THEN
     SIMP_TAC[EL_GENLIST_N; ASSUME `t < k`]; ALL_TAC] THEN
    MP_TAC (ISPECL [`(fNode:num->num->num->A->A->A) (t:num)`; `defNode:A`; `(fLeaf:num->num->A) (t:num)`;
      `a:num`; `(idxF:num->num) t`; `EL (t:num) (fLeavesF:A list)`;
      `EL (t:num) (fAuthsF:(A list)list)`] HT_LAYER_EXTRACT_G3) THEN
    ANTS_TAC THENL
    [ASM_SIMP_TAC[];
     DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN
      EXISTS_TAC `t:num` THEN EXISTS_TAC `k':num` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `~(EL (t:num) (fLeavesF:A list) = (fLeaf:num->num->A) t (idxF t) /\
                     EL (t:num) (fAuthsF:(A list)list) = MERKLE_AUTH (fNode t) (fLeaf t) a 0 (idxF t))` THEN
      ASM_REWRITE_TAC[]]]];
   DISJ1_TAC THEN
   MATCH_MP_TAC BIN_FOLD_ROOT_EXACT_TCR THEN
   EXISTS_TAC `defNode:A` THEN
   UNDISCH_TAC `SLINCS_FORS_VERIFY (fNode:num->num->num->A->A->A) fFold k depth defNode idxF (fLeavesF:A list) (fAuthsF:(A list)list) =
                SLINCS_FORS_ROOT fNode (fLeaf:num->num->A) fFold k a depth defNode idxF` THEN
   REWRITE_TAC[SLINCS_FORS_VERIFY; SLINCS_FORS_ROOT] THEN
   ASM_REWRITE_TAC[LENGTH_GENLIST_N]]);;

(* ------------------------------------------------------------------------- *)
(* Abstract Probability Composition Skeleton (M11 / M12 in HOL Light)        *)
(*   Composes arbitrary real-valued game-hop bounds with an explicit         *)
(*   pointwise exhaustion antecedent (the concrete forgery-dependent G_3     *)
(*   exhaustion is discharged in Blincs128/StatefulReduction.lean).          *)
(* ------------------------------------------------------------------------- *)

let SLINCS_G3_POINTWISE_EXHAUSTION = prove
 (`!(S:A->bool) (w:A->real) (winG3:A->bool) (badColUser:A->bool) (itsrEv:A->bool) (opreEv:A->bool) (preEv:A->bool).
     FINITE S /\ (!x. x IN S ==> &0 <= w x) /\
     (!x. x IN S /\ winG3 x ==> badColUser x \/ itsrEv x \/ opreEv x \/ preEv x)
     ==> PROB_EVENT S w winG3 <=
         PROB_EVENT S w badColUser + PROB_EVENT S w itsrEv +
         PROB_EVENT S w opreEv + PROB_EVENT S w preEv`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `PROB_EVENT (S:A->bool) w (\x. badColUser x \/ (itsrEv x \/ (opreEv x \/ preEv x)))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC PROB_EVENT_MONO THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC (SPECL [`S:A->bool`; `w:A->real`; `badColUser:A->bool`;
    `\x:A. itsrEv x \/ (opreEv x \/ preEv x)`] PROB_EVENT_UNION_LE) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`S:A->bool`; `w:A->real`; `itsrEv:A->bool`;
    `\x:A. opreEv x \/ preEv x`] PROB_EVENT_UNION_LE) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL [`S:A->bool`; `w:A->real`; `opreEv:A->bool`; `preEv:A->bool`]
    PROB_EVENT_UNION_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REAL_ARITH_TAC);;

(* Top-level Stateful MU-SUF-CMA Reduction Theorem for SLINCS-N[Pi_short, Pi_msg] *)
let SLINCS_STATEFUL_SUF_CMA_REDUCTION = prove
 (`!(S:A->bool) (wt:A->real) (signFull:A->B->C) (signLazy:A->B->C)
    (nextQ:D->B) (update:D->B->C->D) (forge:D->E) q (st0:D) (winPred:A->E->bool)
    (winG1:A->bool) (winG2:A->bool) (winG3:A->bool)
    (badColUser:A->bool) (itsrEv:A->bool) (opreEv:A->bool) (preEv:A->bool)
    advPRFsk advPRFmsg advUDcut advTCR advITSR advOPRE advPRE.
     FINITE S /\ (!x. x IN S ==> &0 <= wt x) /\
     (!x req. x IN S ==> signFull x req = signLazy x req) /\
     abs (PROB_EVENT S wt (\x. winPred x (forge (RUN_ORACLE (signLazy x) nextQ update q st0))) -
          PROB_EVENT S wt winG1) <= advPRFsk /\
     abs (PROB_EVENT S wt winG1 - PROB_EVENT S wt winG2) <= advPRFmsg /\
     abs (PROB_EVENT S wt winG2 - PROB_EVENT S wt winG3) <= advUDcut /\
     (!x. x IN S /\ winG3 x ==> badColUser x \/ itsrEv x \/ opreEv x \/ preEv x) /\
     PROB_EVENT S wt badColUser <= advTCR /\
     PROB_EVENT S wt itsrEv <= advITSR /\
     PROB_EVENT S wt opreEv <= advOPRE /\
     PROB_EVENT S wt preEv <= advPRE
     ==> PROB_EVENT S wt (\x. winPred x (forge (RUN_ORACLE (signFull x) nextQ update q st0))) <=
         advPRFsk + advPRFmsg + advUDcut + advTCR + advITSR + advOPRE + advPRE`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `PROB_EVENT (S:A->bool) wt (\x. (winPred:A->E->bool) x ((forge:D->E) (RUN_ORACLE ((signFull:A->B->C) x) nextQ update q st0))) =
    PROB_EVENT (S:A->bool) wt (\x. (winPred:A->E->bool) x ((forge:D->E) (RUN_ORACLE ((signLazy:A->B->C) x) nextQ update q st0)))`
   ASSUME_TAC THENL
  [REWRITE_TAC[PROB_EVENT] THEN MATCH_MP_TAC SUM_EQ THEN
   REPEAT STRIP_TAC THEN BETA_TAC THEN
   AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
   MATCH_MP_TAC RUN_ORACLE_CONGR THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `PROB_EVENT (S:A->bool) wt winG3 <=
    PROB_EVENT S wt badColUser + PROB_EVENT S wt itsrEv +
    PROB_EVENT S wt opreEv + PROB_EVENT S wt preEv` ASSUME_TAC THENL
  [MATCH_MP_TAC SLINCS_G3_POINTWISE_EXHAUSTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Audit Verification Block (HOL Light 3.2.0, hyp=0, 3 standard axioms only) *)
(* ------------------------------------------------------------------------- *)

let stateful_reduction_theorems = [
  ("LENGTH_BIN_FOLD_STEP", LENGTH_BIN_FOLD_STEP);
  ("BIN_FOLD_STEP_EXACT_TCR", BIN_FOLD_STEP_EXACT_TCR);
  ("BIN_FOLD_LAYERS_EXACT_TCR", BIN_FOLD_LAYERS_EXACT_TCR);
  ("BIN_FOLD_ROOT_EXACT_TCR", BIN_FOLD_ROOT_EXACT_TCR);
  ("WOTS_CHAIN_ADD", WOTS_CHAIN_ADD);
  ("WOTS_CHAIN_COLLISION", WOTS_CHAIN_COLLISION);
  ("WOTS_CSUM_LE_MAX", WOTS_CSUM_LE_MAX);
  ("WOTS_CSUM_STRICT_DROP", WOTS_CSUM_STRICT_DROP);
  ("EXISTS_BASE_W_DIGIT_LT", EXISTS_BASE_W_DIGIT_LT);
  ("WOTS_ANTICHAIN", WOTS_ANTICHAIN);
  ("MERKLE_EVAL_EXACT_TCR", MERKLE_EVAL_EXACT_TCR);
  ("LENGTH_MERKLE_AUTH", LENGTH_MERKLE_AUTH);
  ("MERKLE_EVAL_AUTH", MERKLE_EVAL_AUTH);
  ("WOTS_VERIFY_SIGN_EQ", WOTS_VERIFY_SIGN_EQ);
  ("SLINCS_FORS_CORRECT", SLINCS_FORS_CORRECT);
  ("SLINCS_SIGN_LAZY_EQ_FULL", SLINCS_SIGN_LAZY_EQ_FULL);
  ("RUN_ORACLE_CONGR", RUN_ORACLE_CONGR);
  ("G0_LAZY_EQ_FULL", G0_LAZY_EQ_FULL);
  ("PROB_EVENT_MONO", PROB_EVENT_MONO);
  ("PROB_EVENT_UNION_LE", PROB_EVENT_UNION_LE);
  ("WOTS_LAYER_EXTRACT_G3", WOTS_LAYER_EXTRACT_G3);
  ("WOTS_LAYER_EXTRACT_G3_NONVACUOUS", WOTS_LAYER_EXTRACT_G3_NONVACUOUS);
  ("HT_LAYER_EXTRACT_G3", HT_LAYER_EXTRACT_G3);
  ("FORS_EXTRACT_G3", FORS_EXTRACT_G3);
  ("SLINCS_G3_POINTWISE_EXHAUSTION", SLINCS_G3_POINTWISE_EXHAUSTION);
  ("SLINCS_STATEFUL_SUF_CMA_REDUCTION", SLINCS_STATEFUL_SUF_CMA_REDUCTION)
];;

let () =
  let axs = axioms () in
  Printf.printf "HOL Light %s (OCaml %s) — stateful_reduction.ml active axioms (%d):\n"
    hol_version Sys.ocaml_version (List.length axs);
  if List.length axs <> 3 then failwith "UNEXPECTED CUSTOM AXIOMS!";
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith ("UNDISCHARGED HYPOTHESIS in " ^ name);
    Printf.printf "[HOL LIGHT VERIFIED] %s (hyp=0)\n" name
  ) stateful_reduction_theorems;
  Printf.printf "STATEFUL REDUCTION HOL LIGHT AUDIT PASSED: %d theorems, %d standard axioms only.\n%!"
    (List.length stateful_reduction_theorems) (List.length axs);;
