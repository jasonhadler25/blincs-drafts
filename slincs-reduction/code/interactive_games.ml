(* ========================================================================= *)
(* Independent HOL Light (3.2.0) Formal Proofs for Paper 1:                  *)
(*   1. Exact Finite-Support Probabilistic Game Algebra & Hybrid Telescope   *)
(*   2. Exact 4-Game Interactive SM-DSPR Bridge (BH19 / ePrint 2024/910)     *)
(*   3. Arbitrary-w WOTS+ Antichain, Merkle, Binary Odd-Lift Fold & Spec     *)
(*                                                                           *)
(* Zero custom axioms (ETA_AX, SELECT_AX, INFINITY_AX only), hyp th = [].    *)
(* ========================================================================= *)

open Hol_lib;;

(* ------------------------------------------------------------------------- *)
(* Section 1: Exact Finite-Support Probability Algebra                       *)
(* ------------------------------------------------------------------------- *)

let PROB_MONO = prove
 (`!s (P:A->bool) Q.
     FINITE s /\ (!x. x IN s /\ P x ==> Q x)
     ==> CARD {x | x IN s /\ P x} <= CARD {x | x IN s /\ Q x}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
  [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
   MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
   ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

let PROB_UNION_BOUND = prove
 (`!s (P:A->bool) Q.
     FINITE s
     ==> CARD {x | x IN s /\ (P x \/ Q x)} <=
         CARD {x | x IN s /\ P x} + CARD {x | x IN s /\ Q x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN (s:A->bool) /\ (P x \/ Q x)} =
                {x | x IN s /\ P x} UNION {x | x IN s /\ Q x}` SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
   MP_TAC (ISPECL [`{x | x IN (s:A->bool) /\ P x}`;
                   `{x | x IN (s:A->bool) /\ Q x}`] CARD_UNION_GEN) THEN
   ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC]]);;

let PROB_PARTITION_BOOL = prove
 (`!s (P:A->bool) B.
     FINITE s
     ==> CARD {x | x IN s /\ P x} =
         CARD {x | x IN s /\ P x /\ B x} + CARD {x | x IN s /\ P x /\ ~B x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN (s:A->bool) /\ P x} =
                {x | x IN s /\ P x /\ B x} UNION {x | x IN s /\ P x /\ ~B x}`
    SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
   MP_TAC (ISPECL [`{x | x IN (s:A->bool) /\ P x /\ B x}`;
                   `{x | x IN (s:A->bool) /\ P x /\ ~B x}`] CARD_UNION_GEN) THEN
   ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    SUBGOAL_THEN
     `{x | x IN (s:A->bool) /\ P x /\ B x} INTER
      {x | x IN s /\ P x /\ ~B x} = {}` SUBST1_TAC THENL
    [REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
     MESON_TAC[];
     REWRITE_TAC[CARD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC]]]);;

let NAT_DIST = new_definition
 `NAT_DIST a b = if a <= b then b - a else a - b`;;

let NAT_DIST_TRIANGLE = prove
 (`!a b c. NAT_DIST a c <= NAT_DIST a b + NAT_DIST b c`,
  REWRITE_TAC[NAT_DIST] THEN ARITH_TAC);;

let SUM_STEPS = define
 `(SUM_STEPS 0 g = 0) /\
  (SUM_STEPS (SUC k) g = SUM_STEPS k g + NAT_DIST (g k) (g (SUC k)))`;;

let HYBRID_TELESCOPE = prove
 (`!g k. NAT_DIST (g 0) (g k) <= SUM_STEPS k g`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[NAT_DIST; SUM_STEPS] THEN ARITH_TAC;
   REWRITE_TAC[SUM_STEPS] THEN
   MP_TAC (SPECL [`(g:num->num) 0`; `(g:num->num) k`; `(g:num->num) (SUC k)`]
                 NAT_DIST_TRIANGLE) THEN
   ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Section 2: Exact 4-Game Interactive SM-DSPR Bridge (ePrint 2024/910)      *)
(* ------------------------------------------------------------------------- *)

let HAS_SP = new_definition
 `HAS_SP (f:A->B) s x <=> ?x'. x' IN s /\ ~(x' = x) /\ f x' = f x`;;

let WIN_PRE = new_definition
 `WIN_PRE (f:A->B) A x <=> f (A (f x)) = f x`;;

let WIN_TCR = new_definition
 `WIN_TCR (f:A->B) A x <=> f (A (f x)) = f x /\ ~(A (f x) = x)`;;

let WIN_G2_EQ = new_definition
 `WIN_G2_EQ (f:A->B) s A x <=> A (f x) = x /\ HAS_SP f s x`;;

let WIN_G3 = new_definition
 `WIN_G3 (f:A->B) s A x <=> WIN_PRE f A x /\ ~HAS_SP f s x`;;

let DSPR_DIST = new_definition
 `DSPR_DIST (f:A->B) A x <=> ~(A (f x) = x)`;;

let WIN_DSPR = new_definition
 `WIN_DSPR (f:A->B) s D x <=> (D x <=> HAS_SP f s x)`;;

let SP_WITNESS = new_definition
 `SP_WITNESS (f:A->B) s x = @x'. x' IN s /\ ~(x' = x) /\ f x' = f x`;;

let SP_WITNESS_SPEC = prove
 (`!(f:A->B) s x.
     HAS_SP f s x ==>
     SP_WITNESS f s x IN s /\ ~(SP_WITNESS f s x = x) /\
     f (SP_WITNESS f s x) = f x`,
  REWRITE_TAC[HAS_SP; SP_WITNESS] THEN REPEAT STRIP_TAC THEN
  MP_TAC (ISPEC `\x':A. x' IN s /\ ~(x' = x) /\ f x' = f x` SELECT_AX) THEN
  ASM_MESON_TAC[]);;

let SP_WITNESS_INJ = prove
 (`!(f:A->B) s A x y.
     WIN_G2_EQ f s A x /\ WIN_G2_EQ f s A y /\
     SP_WITNESS f s x = SP_WITNESS f s y
     ==> x = y`,
  REWRITE_TAC[WIN_G2_EQ] THEN MESON_TAC[SP_WITNESS_SPEC]);;

let SP_WITNESS_MAPS_TO_TCR = prove
 (`!(f:A->B) s A y.
     WIN_G2_EQ f s A y
     ==> SP_WITNESS f s y IN s /\ WIN_TCR f A (SP_WITNESS f s y)`,
  REWRITE_TAC[WIN_G2_EQ; WIN_TCR] THEN MESON_TAC[SP_WITNESS_SPEC]);;

(* Core Conditional-Fiber Lemma (ePrint 2024/910 / BH19):
   Pr[x* = x /\ SP(x)] <= Pr[TCR], proved via injective SP_WITNESS map! *)
let FOUR_GAME_FIBER_BOUND = prove
 (`!s (f:A->B) A.
     FINITE s
     ==> CARD {x | x IN s /\ WIN_G2_EQ f s A x} <=
         CARD {x | x IN s /\ WIN_TCR f A x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {x | x IN (s:A->bool) /\ WIN_G2_EQ (f:A->B) s A x}` ASSUME_TAC THENL
  [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
   ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {x | x IN (s:A->bool) /\ WIN_TCR (f:A->B) A x}` ASSUME_TAC THENL
  [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
   ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
    `CARD (IMAGE (SP_WITNESS (f:A->B) s) {x | x IN s /\ WIN_G2_EQ f s A x}) =
     CARD {x | x IN s /\ WIN_G2_EQ f s A x}`
    (fun th -> SUBST1_TAC (SYM th)) THENL
  [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
   SIMP_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
   MP_TAC (ISPECL [`f:A->B`; `s:A->bool`; `A:B->A`; `x:A`; `y:A`] SP_WITNESS_INJ) THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN GEN_TAC THEN
  SIMP_TAC[IN_ELIM_THM] THEN
  DISCH_THEN (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPECL [`f:A->B`; `s:A->bool`; `A:B->A`; `u:A`] SP_WITNESS_MAPS_TO_TCR) THEN
  ASM_REWRITE_TAC[]);;

let WIN_G1_SET_EQ = prove
 (`!s (f:A->B) A. (!y. A y IN s)
     ==> {x | x IN s /\ (WIN_PRE f A x /\ HAS_SP f s x) /\ ~(A (f x) = x)} =
         {x | x IN s /\ WIN_TCR f A x}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; WIN_PRE; WIN_TCR; HAS_SP] THEN
  X_GEN_TAC `u:A` THEN EQ_TAC THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
  [ASM_REWRITE_TAC[];
   ASM_REWRITE_TAC[] THEN EXISTS_TAC `(A:B->A) ((f:A->B) u)` THEN ASM_SIMP_TAC[]]);;

let WIN_G2_SET_EQ = prove
 (`!s (f:A->B) A.
     {x | x IN s /\ (WIN_PRE f A x /\ HAS_SP f s x) /\ A (f x) = x} =
     {x | x IN s /\ WIN_G2_EQ f s A x}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; WIN_PRE; WIN_G2_EQ] THEN
  MESON_TAC[]);;

let WIN_G3_SET_EQ = prove
 (`!s (f:A->B) A.
     {x | x IN s /\ WIN_PRE f A x /\ ~HAS_SP f s x} =
     {x | x IN s /\ WIN_G3 f s A x}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; WIN_G3] THEN
  MESON_TAC[]);;

let FOUR_GAME_PARTITION = prove
 (`!s (f:A->B) A.
     FINITE s /\ (!y. A y IN s)
     ==> CARD {x | x IN s /\ WIN_PRE f A x} =
         CARD {x | x IN s /\ WIN_TCR f A x} +
         CARD {x | x IN s /\ WIN_G2_EQ f s A x} +
         CARD {x | x IN s /\ WIN_G3 f s A x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `WIN_PRE (f:A->B) A`; `HAS_SP (f:A->B) s`]
                 PROB_PARTITION_BOOL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `\x:A. WIN_PRE (f:A->B) A x /\ HAS_SP f s x`;
                  `\x:A. ~(A ((f:A->B) x) = x)`]
                 PROB_PARTITION_BOOL) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `f:A->B`; `A:B->A`] WIN_G1_SET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[WIN_G2_SET_EQ; WIN_G3_SET_EQ] THEN
  ARITH_TAC);;

let WIN_DSPR_NO_SP_SET_EQ = prove
 (`!s (f:A->B) A. (!y. A y IN s)
     ==> {x | x IN s /\ WIN_DSPR f s (DSPR_DIST f A) x /\ ~HAS_SP f s x} =
         {x | x IN s /\ WIN_G3 f s A x}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; WIN_DSPR; DSPR_DIST; WIN_G3; WIN_PRE] THEN
  X_GEN_TAC `u:A` THEN EQ_TAC THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
  [SUBGOAL_THEN `(A:B->A) ((f:A->B) u) = u` ASSUME_TAC THENL
   [REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC TAUT;
    ASM_REWRITE_TAC[]];
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `(A:B->A) ((f:A->B) u) = u` ASSUME_TAC THENL
   [ASM_CASES_TAC `(A:B->A) ((f:A->B) u) = u` THENL
    [ASM_REWRITE_TAC[];
     SUBGOAL_THEN `HAS_SP (f:A->B) s u` ASSUME_TAC THENL
     [REWRITE_TAC[HAS_SP] THEN EXISTS_TAC `(A:B->A) ((f:A->B) u)` THEN ASM_SIMP_TAC[];
      REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC TAUT]];
    ASM_REWRITE_TAC[]]]);;

let FOUR_GAME_DSPR_EXACT_IDENTITY = prove
 (`!s (f:A->B) A.
     FINITE s /\ (!y. A y IN s)
     ==> CARD {x | x IN s /\ WIN_DSPR f s (DSPR_DIST f A) x} +
         CARD {x | x IN s /\ WIN_G2_EQ f s A x} =
         CARD {x | x IN s /\ HAS_SP f s x} +
         CARD {x | x IN s /\ WIN_G3 f s A x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `WIN_DSPR (f:A->B) s (DSPR_DIST f A)`;
                  `HAS_SP (f:A->B) s`] PROB_PARTITION_BOOL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `HAS_SP (f:A->B) s`;
                  `\x:A. ~(A ((f:A->B) x) = x)`] PROB_PARTITION_BOOL) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{x | x IN (s:A->bool) /\ WIN_DSPR (f:A->B) s (DSPR_DIST f A) x /\ HAS_SP f s x} =
    {x | x IN s /\ HAS_SP f s x /\ ~(A (f x) = x)}` SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM; WIN_DSPR; DSPR_DIST] THEN
   MESON_TAC[]; ALL_TAC] THEN
  MP_TAC (ISPECL [`s:A->bool`; `f:A->B`; `A:B->A`] WIN_DSPR_NO_SP_SET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{x | x IN (s:A->bool) /\ HAS_SP (f:A->B) s x /\ A (f x) = x} =
    {x | x IN s /\ WIN_G2_EQ f s A x}` SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM; WIN_G2_EQ] THEN
   MESON_TAC[]; ALL_TAC] THEN
  ARITH_TAC);;

let FOUR_GAME_BH19_FACTOR3_BOUND = prove
 (`!s (f:A->B) A.
     FINITE s /\ (!y. A y IN s)
     ==> CARD {x | x IN s /\ WIN_PRE f A x} +
         CARD {x | x IN s /\ HAS_SP f s x} <=
         3 * CARD {x | x IN s /\ WIN_TCR f A x} +
         CARD {x | x IN s /\ WIN_DSPR f s (DSPR_DIST f A) x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `f:A->B`; `A:B->A`] FOUR_GAME_PARTITION) THEN
  MP_TAC (ISPECL [`s:A->bool`; `f:A->B`; `A:B->A`] FOUR_GAME_FIBER_BOUND) THEN
  MP_TAC (ISPECL [`s:A->bool`; `f:A->B`; `A:B->A`] FOUR_GAME_DSPR_EXACT_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* Sharpness counterexample for Proposition A.1:
   On s = {0,1,2,3}, f(x) = x DIV 2 (two 2-element fibers), A(y) = 0:
   |WIN_PRE| = 2, |HAS_SP| = 4, |WIN_TCR| = 1, |WIN_DSPR| = 3.
   Thus 2 + 4 = 6 = 3 * 1 + 3 (factor 3 is tight, and any coefficient < 3 fails: 6 > 2 * 1 + 3). *)
let DSPR_FACTOR3_SHARP_COUNTEREXAMPLE = prove
 (`CARD {x | x IN {0, 1, 2, 3} /\ WIN_PRE (\x. x DIV 2) (\y. 0) x} = 2 /\
   CARD {x | x IN {0, 1, 2, 3} /\ HAS_SP (\x. x DIV 2) {0, 1, 2, 3} x} = 4 /\
   CARD {x | x IN {0, 1, 2, 3} /\ WIN_TCR (\x. x DIV 2) (\y. 0) x} = 1 /\
   CARD {x | x IN {0, 1, 2, 3} /\ WIN_DSPR (\x. x DIV 2) {0, 1, 2, 3} (DSPR_DIST (\x. x DIV 2) (\y. 0)) x} = 3 /\
   CARD {x | x IN {0, 1, 2, 3} /\ WIN_PRE (\x. x DIV 2) (\y. 0) x} +
   CARD {x | x IN {0, 1, 2, 3} /\ HAS_SP (\x. x DIV 2) {0, 1, 2, 3} x} =
     3 * CARD {x | x IN {0, 1, 2, 3} /\ WIN_TCR (\x. x DIV 2) (\y. 0) x} +
     CARD {x | x IN {0, 1, 2, 3} /\ WIN_DSPR (\x. x DIV 2) {0, 1, 2, 3} (DSPR_DIST (\x. x DIV 2) (\y. 0)) x}`,
  let SUBST_VAR_CLOSE =
    REPEAT (POP_ASSUM (fun th ->
      if is_eq (concl th) && is_var (lhs (concl th))
      then SUBST_ALL_TAC th else MP_TAC th)) THEN
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC TAUT in
  SUBGOAL_THEN `!x. x IN {0, 1, 2, 3} ==> HAS_SP (\x. x DIV 2) {0, 1, 2, 3} x` ASSUME_TAC THENL
  [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; HAS_SP] THEN
   GEN_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `1`; EXISTS_TAC `0`; EXISTS_TAC `3`; EXISTS_TAC `2`] THEN
   CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN {0, 1, 2, 3} /\ WIN_PRE (\x. x DIV 2) (\y. 0) x} = {0, 1}` SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY; WIN_PRE] THEN
   GEN_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THEN SUBST_VAR_CLOSE; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN {0, 1, 2, 3} /\ HAS_SP (\x. x DIV 2) {0, 1, 2, 3} x} = {0, 1, 2, 3}` SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN {0, 1, 2, 3} /\ WIN_TCR (\x. x DIV 2) (\y. 0) x} = {1}` SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY; WIN_TCR] THEN
   GEN_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THEN SUBST_VAR_CLOSE; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN {0, 1, 2, 3} /\ WIN_DSPR (\x. x DIV 2) {0, 1, 2, 3} (DSPR_DIST (\x. x DIV 2) (\y. 0)) x} = {1, 2, 3}` SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM; WIN_DSPR; DSPR_DIST] THEN
   X_GEN_TAC `u:num` THEN
   ASM_CASES_TAC `u IN {0, 1, 2, 3}` THENL
   [FIRST_ASSUM (fun h ->
      MP_TAC (MATCH_MP (ASSUME `!x. x IN {0, 1, 2, 3} ==> HAS_SP (\x. x DIV 2) {0, 1, 2, 3} x`) h)) THEN
    DISCH_THEN (fun hsp -> ASM_REWRITE_TAC[hsp]) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC TAUT]; ALL_TAC] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let FOUR_GAME_INTERACTIVE_RANDOM_ORACLE_LIFT = prove
 (`!t s (f:A->B) (A:C->B->A).
     FINITE t /\ FINITE s /\ (!m y. m IN t ==> A m y IN s)
     ==> nsum t (\m. CARD {x | x IN s /\ WIN_PRE f (A m) x}) +
         CARD t * CARD {x | x IN s /\ HAS_SP f s x} <=
         3 * nsum t (\m. CARD {x | x IN s /\ WIN_TCR f (A m) x}) +
         nsum t (\m. CARD {x | x IN s /\ WIN_DSPR f s (DSPR_DIST f (A m)) x})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `nsum (t:C->bool) (\m. CARD {x | x IN (s:A->bool) /\ WIN_PRE (f:A->B) ((A:C->B->A) m) x} +
                          CARD {x | x IN s /\ HAS_SP f s x}) <=
    nsum t (\m. 3 * CARD {x | x IN s /\ WIN_TCR f (A m) x} +
                CARD {x | x IN s /\ WIN_DSPR f s (DSPR_DIST f (A m)) x})`
   MP_TAC THENL
  [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN
   REPEAT STRIP_TAC THEN BETA_TAC THEN
   MATCH_MP_TAC FOUR_GAME_BH19_FACTOR3_BOUND THEN
   ASM_SIMP_TAC[];
   ASM_SIMP_TAC[NSUM_ADD; NSUM_CONST; NSUM_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Section 3: Arbitrary-w WOTS+ Antichain & Chain-Extraction Lemmas          *)
(* ------------------------------------------------------------------------- *)

let BASE_W_DIGIT = new_definition
 `BASE_W_DIGIT w val j = (val DIV (w EXP j)) MOD w`;;

let WOTS_CHECKSUM = define
 `(WOTS_CHECKSUM w [] = 0) /\
  (WOTS_CHECKSUM w (CONS d tl) = (w - 1 - d) + WOTS_CHECKSUM w tl)`;;

let WOTS_CHECKSUM_LE_MAX = prove
 (`!w digits. WOTS_CHECKSUM w digits <= LENGTH digits * (w - 1)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [REWRITE_TAC[WOTS_CHECKSUM; LENGTH] THEN ARITH_TAC;
   REWRITE_TAC[WOTS_CHECKSUM; LENGTH] THEN
   UNDISCH_TAC `WOTS_CHECKSUM w t <= LENGTH t * (w - 1)` THEN
   REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC]);;

let WOTS16_TOP_CSUM_DIGIT_LE_1 = prove
 (`!digits. LENGTH digits = 32 ==> WOTS_CHECKSUM 16 digits DIV (16 EXP 2) <= 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`16`; `digits:num list`] WOTS_CHECKSUM_LE_MAX) THEN
  ASM_REWRITE_TAC[EXP_2] THEN ARITH_TAC);;

let WOTS8_TOP_CSUM_DIGIT_LE_4 = prove
 (`!digits. LENGTH digits = 43 ==> WOTS_CHECKSUM 8 digits DIV (8 EXP 2) <= 4`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`8`; `digits:num list`] WOTS_CHECKSUM_LE_MAX) THEN
  ASM_REWRITE_TAC[EXP_2] THEN ARITH_TAC);;

let WOTS4_TOP_CSUM_DIGIT_LE_3 = prove
 (`!digits. LENGTH digits = 64 ==> WOTS_CHECKSUM 4 digits DIV (4 EXP 3) <= 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`4`; `digits:num list`] WOTS_CHECKSUM_LE_MAX) THEN
  ASM_REWRITE_TAC[ARITH_RULE `4 EXP 3 = 64`] THEN ARITH_TAC);;

let WOTS_CHECKSUM_STRICT_DROP = prove
 (`!w d1 d2.
     LENGTH d1 = LENGTH d2 /\
     ALL (\x. x < w) d1 /\ ALL (\x. x < w) d2 /\
     (!i. i < LENGTH d1 ==> EL i d2 <= EL i d1) /\
     ~(d1 = d2)
     ==> WOTS_CHECKSUM w d1 < WOTS_CHECKSUM w d2`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `d2:num list` list_CASES) THEN
   REWRITE_TAC[LENGTH; NOT_SUC];
   GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `d2:num list` list_CASES) THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[LENGTH; ALL; WOTS_CHECKSUM; CONS_11; SUC_INJ] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `h' <= h` ASSUME_TAC THENL
    [FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN
     REWRITE_TAC[EL; HD; LT_0]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < LENGTH t ==> EL i t' <= EL i t` ASSUME_TAC THENL
    [GEN_TAC THEN DISCH_TAC THEN
     FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
     ASM_REWRITE_TAC[LT_SUC; EL; TL]; ALL_TAC] THEN
    ASM_CASES_TAC `h:num = h'` THENL
    [SUBGOAL_THEN `~(t:num list = t')` ASSUME_TAC THENL
     [UNDISCH_TAC `~(h:num = h' /\ t:num list = t')` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `WOTS_CHECKSUM w t < WOTS_CHECKSUM w t'` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     ASM_ARITH_TAC;
     SUBGOAL_THEN `WOTS_CHECKSUM w t <= WOTS_CHECKSUM w t'` MP_TAC THENL
     [ASM_CASES_TAC `t:num list = t'` THENL
      [ASM_REWRITE_TAC[LE_REFL];
       MATCH_MP_TAC LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[]];
      ASM_ARITH_TAC]]]]) ;;

let EXISTS_DIGIT_LT_OF_LT = prove
 (`!w. 2 <= w ==>
   !k a b. a < b /\ b < w EXP k ==>
     ?j. j < k /\ BASE_W_DIGIT w a j < BASE_W_DIGIT w b j`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[EXP] THEN ARITH_TAC;
   REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `~(w = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `b DIV w < w EXP k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ] THEN
    UNDISCH_TAC `b < w EXP SUC k` THEN REWRITE_TAC[EXP] THEN
    ARITH_TAC; ALL_TAC] THEN
   ASM_CASES_TAC `a DIV w < b DIV w` THENL
   [FIRST_X_ASSUM (MP_TAC o SPECL [`a DIV w`; `b DIV w`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[LT_SUC] THEN
    UNDISCH_TAC `BASE_W_DIGIT w (a DIV w) j < BASE_W_DIGIT w (b DIV w) j` THEN
    ASM_SIMP_TAC[BASE_W_DIGIT; EXP; DIV_DIV];
    SUBGOAL_THEN `a DIV w = b DIV w` ASSUME_TAC THENL
    [MP_TAC (SPECL [`a:num`; `b:num`; `w:num`] DIV_MONO) THEN
     ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[LT_0; BASE_W_DIGIT; EXP; DIV_1] THEN
    MP_TAC (SPECL [`a:num`; `w:num`] DIVISION) THEN
    MP_TAC (SPECL [`b:num`; `w:num`] DIVISION) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let EXISTS_HIGHEST_FORGED_LAYER = prove
 (`!d (fresh:num->bool).
     (?l. l < d /\ fresh l)
     ==> ?lstar. lstar < d /\ fresh lstar /\
                 (!l. lstar < l /\ l < d ==> ~fresh l)`,
  INDUCT_TAC THENL
  [REWRITE_TAC[LT];
   GEN_TAC THEN DISCH_TAC THEN
   ASM_CASES_TAC `(fresh:num->bool) d` THENL
   [EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[LT_SUC_LE; LE_REFL] THEN
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `?l. l < d /\ (fresh:num->bool) l` MP_TAC THENL
    [UNDISCH_TAC `?l. l < SUC d /\ (fresh:num->bool) l` THEN
     DISCH_THEN (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
     ASM_CASES_TAC `l:num = d` THENL
     [UNDISCH_TAC `~((fresh:num->bool) d)` THEN
      UNDISCH_TAC `(fresh:num->bool) l` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC TAUT;
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
     DISCH_THEN (fun h -> FIRST_X_ASSUM (MP_TAC o C MP h o SPEC `fresh:num->bool`)) THEN
     DISCH_THEN (X_CHOOSE_THEN `lstar:num` STRIP_ASSUME_TAC) THEN
     EXISTS_TAC `lstar:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `l:num = d` THENL
      [ASM_REWRITE_TAC[];
       UNDISCH_TAC `!l. lstar < l /\ l < d ==> ~(fresh:num->bool) l` THEN
       DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]]]]]);;

(* ------------------------------------------------------------------------- *)
(* Section 4: BadCol-Preserving Hybrid, Arbitrary-w Chain Extraction & 0x67  *)
(* ------------------------------------------------------------------------- *)

let BADCOL_HYBRID_TELESCOPE = prove
 (`!s (Win0:A->bool) BadCol0 h k.
     FINITE s /\ h 0 = CARD {x | x IN s /\ Win0 x /\ ~BadCol0 x}
     ==> CARD {x | x IN s /\ Win0 x} <=
         CARD {x | x IN s /\ BadCol0 x} + SUM_STEPS k h + h k`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `Win0:A->bool`; `BadCol0:A->bool`]
                 PROB_PARTITION_BOOL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `\x:A. Win0 x /\ BadCol0 x`; `BadCol0:A->bool`]
                 PROB_MONO) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN
  ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  MP_TAC (SPECL [`h:num->num`; `k:num`] HYBRID_TELESCOPE) THEN
  REWRITE_TAC[NAT_DIST] THEN DISCH_TAC THEN
  ASM_ARITH_TAC);;

let CHAIN_ITER = define
 `(CHAIN_ITER (stepF:num->A->A) s 0 x = x) /\
  (CHAIN_ITER stepF s (SUC n) x = CHAIN_ITER stepF (SUC s) n (stepF s x))`;;

let CHAIN_ITER_ADD = prove
 (`!(stepF:num->A->A) m n s x.
     CHAIN_ITER stepF s (m + n) x = CHAIN_ITER stepF (s + m) n (CHAIN_ITER stepF s m x)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[ADD_CLAUSES; CHAIN_ITER];
   REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; CHAIN_ITER] THEN
   ASM_REWRITE_TAC[ADD_CLAUSES]]);;

let CHAIN_SUFFIX_FIRST_COLLISION = prove
 (`!(stepF:num->A->A) m s u v.
     ~(u = v) /\ CHAIN_ITER stepF s m u = CHAIN_ITER stepF s m v
     ==> ?j. s <= j /\ j < s + m /\
             ~(CHAIN_ITER stepF s (j - s) u = CHAIN_ITER stepF s (j - s) v) /\
             stepF j (CHAIN_ITER stepF s (j - s) u) = stepF j (CHAIN_ITER stepF s (j - s) v)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[CHAIN_ITER] THEN MESON_TAC[];
   REPEAT STRIP_TAC THEN
   UNDISCH_TAC `CHAIN_ITER (stepF:num->A->A) s (SUC m) u = CHAIN_ITER stepF s (SUC m) v` THEN
   REWRITE_TAC[CHAIN_ITER] THEN DISCH_TAC THEN
   ASM_CASES_TAC `(stepF:num->A->A) s u = stepF s v` THENL
   [EXISTS_TAC `s:num` THEN
    ASM_REWRITE_TAC[LE_REFL; SUB_REFL; CHAIN_ITER] THEN ARITH_TAC;
    FIRST_X_ASSUM (MP_TAC o SPECL [`SUC s`; `(stepF:num->A->A) s u`; `(stepF:num->A->A) s v`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN
    SUBGOAL_THEN `j - s = SUC (j - SUC s)` SUBST1_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[CHAIN_ITER] THEN ASM_ARITH_TAC]]);;

let WOTS_CHAIN_SUFFIX_BADCOL_OR_PRE = prove
 (`!(stepF:num->A->A) w d dStar xStar xHonD.
     dStar < d /\ d <= w - 1 /\
     CHAIN_ITER stepF dStar ((w - 1) - dStar) xStar = CHAIN_ITER stepF d ((w - 1) - d) xHonD
     ==> stepF (d - 1) (CHAIN_ITER stepF dStar ((d - 1) - dStar) xStar) = xHonD \/
         ?j. d <= j /\ j < w - 1 /\
             ~(CHAIN_ITER stepF d (j - d) (stepF (d - 1) (CHAIN_ITER stepF dStar ((d - 1) - dStar) xStar)) =
               CHAIN_ITER stepF d (j - d) xHonD) /\
             stepF j (CHAIN_ITER stepF d (j - d) (stepF (d - 1) (CHAIN_ITER stepF dStar ((d - 1) - dStar) xStar))) =
             stepF j (CHAIN_ITER stepF d (j - d) xHonD)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `zStar:A = CHAIN_ITER (stepF:num->A->A) dStar ((d - 1) - dStar) xStar` THEN
  ABBREV_TAC `yStar:A = (stepF:num->A->A) (d - 1) zStar` THEN
  ASM_CASES_TAC `(yStar:A) = xHonD` THENL
  [ASM_REWRITE_TAC[];
   DISJ2_TAC THEN
   SUBGOAL_THEN `CHAIN_ITER (stepF:num->A->A) d ((w - 1) - d) yStar =
                 CHAIN_ITER stepF d ((w - 1) - d) xHonD` ASSUME_TAC THENL
   [SUBGOAL_THEN `(w - 1) - dStar = ((d - 1) - dStar) + SUC ((w - 1) - d)` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `dStar + ((d - 1) - dStar) = d - 1` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `SUC (d - 1) = d` ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `CHAIN_ITER (stepF:num->A->A) dStar ((w - 1) - dStar) xStar =
                 CHAIN_ITER stepF d ((w - 1) - d) xHonD` THEN
    ASM_REWRITE_TAC[CHAIN_ITER_ADD; CHAIN_ITER]; ALL_TAC] THEN
   MP_TAC (ISPECL [`stepF:num->A->A`; `(w - 1) - d`; `d:num`; `yStar:A`; `xHonD:A`]
                  CHAIN_SUFFIX_FIRST_COLLISION) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let WOTS_CHAIN_W2_DIRECT_PRE = prove
 (`!(stepF:num->A->A) xStar xHon1.
     CHAIN_ITER stepF 0 1 xStar = CHAIN_ITER stepF 1 0 xHon1
     ==> stepF 0 xStar = xHon1`,
  REWRITE_TAC[ARITH_RULE `1 = SUC 0`; CHAIN_ITER]);;

let WOTS_EQUAL_DIGIT_SUFFIX_BADCOL = prove
 (`!(stepF:num->A->A) w d xStar xHonD.
     d <= w - 1 /\ ~(xStar = xHonD) /\
     CHAIN_ITER stepF d ((w - 1) - d) xStar = CHAIN_ITER stepF d ((w - 1) - d) xHonD
     ==> ?j. d <= j /\ j < w - 1 /\
             ~(CHAIN_ITER stepF d (j - d) xStar = CHAIN_ITER stepF d (j - d) xHonD) /\
             stepF j (CHAIN_ITER stepF d (j - d) xStar) = stepF j (CHAIN_ITER stepF d (j - d) xHonD)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`stepF:num->A->A`; `(w - 1) - d`; `d:num`; `xStar:A`; `xHonD:A`]
                 CHAIN_SUFFIX_FIRST_COLLISION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let BLINCS_0X67_SUF_CMA_GAME_COMPOSITION = prove
 (`!(s:A->bool) (winG0:A->bool) winG1 badSeed badCol hUd k itsr oPre wPre.
     FINITE s /\
     hUd 0 = CARD {x | x IN s /\ winG1 x /\ ~badSeed x /\ ~badCol x} /\
     hUd k <= itsr + oPre + wPre
     ==> CARD {x | x IN s /\ winG0 x} <=
         NAT_DIST (CARD {x | x IN s /\ winG0 x}) (CARD {x | x IN s /\ winG1 x}) +
         CARD {x | x IN s /\ badSeed x} + CARD {x | x IN s /\ badCol x} +
         SUM_STEPS k hUd + itsr + oPre + wPre`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `winG1:A->bool`; `badSeed:A->bool`] PROB_PARTITION_BOOL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `\x:A. winG1 x /\ badSeed x`; `badSeed:A->bool`] PROB_MONO) THEN
  BETA_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `\x:A. winG1 x /\ ~badSeed x`; `badCol:A->bool`] PROB_PARTITION_BOOL) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`s:A->bool`; `\x:A. (winG1 x /\ ~badSeed x) /\ badCol x`; `badCol:A->bool`] PROB_MONO) THEN
  BETA_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN s /\ (winG1 x /\ ~badSeed x) /\ ~badCol x} =
    {x | x IN s /\ winG1 x /\ ~badSeed x /\ ~badCol x}` SUBST_ALL_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
  MP_TAC (SPECL [`hUd:num->num`; `k:num`] HYBRID_TELESCOPE) THEN
  REWRITE_TAC[NAT_DIST] THEN DISCH_TAC THEN
  ASM_ARITH_TAC);;

let SHARED_SM_UD_HYBRIDS = new_definition `SHARED_SM_UD_HYBRIDS w = w - 2`;;

let SHARED_SM_UD_VALUES = prove
 (`SHARED_SM_UD_HYBRIDS 16 = 14 /\
   SHARED_SM_UD_HYBRIDS 8 = 6 /\
   SHARED_SM_UD_HYBRIDS 4 = 2 /\
   SHARED_SM_UD_HYBRIDS 2 = 0`,
  REWRITE_TAC[SHARED_SM_UD_HYBRIDS] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Section 5: 64-Bit addr_8 Packing, Disjointness, Injectivity, Heap-ID,     *)
(*            Merkle Auth-Path & Multi-Level Fold Extraction, & 3-Level Spec *)
(* ------------------------------------------------------------------------- *)

let PACK_SIMPLE64 = new_definition
 `PACK_SIMPLE64 pid dom sub = pid * 2 EXP 56 + dom * 2 EXP 52 + sub`;;

let PACK_FORS64 = new_definition
 `PACK_FORS64 pid dom leaf r idx =
    pid * 2 EXP 56 + dom * 2 EXP 52 + leaf * 2 EXP 16 + r * 2 EXP 12 + idx`;;

let PACK_WOTS64 = new_definition
 `PACK_WOTS64 pid dom layer gkp chain step =
    pid * 2 EXP 56 + dom * 2 EXP 52 + layer * 2 EXP 50 + gkp * 2 EXP 12 + chain * 16 + step`;;

let PACK_WOTS_OTK64 = new_definition
 `PACK_WOTS_OTK64 pid layer gkp lvl grp =
    pid * 2 EXP 56 + 10 * 2 EXP 52 + layer * 2 EXP 50 + gkp * 2 EXP 12 + lvl * 256 + grp`;;

let PACK_HT_NODE64 = new_definition
 `PACK_HT_NODE64 pid layer tree hId =
    pid * 2 EXP 56 + 11 * 2 EXP 52 + layer * 2 EXP 50 + tree * 2 EXP 16 + hId`;;

let ADDR64_TAG = new_definition `ADDR64_TAG a = a DIV (2 EXP 52)`;;

let HEAP_ID = new_definition `HEAP_ID hMax h u = 2 EXP (hMax - h) + u`;;

let HEAP_ID_ROOT_EQ_ONE = prove
 (`!hMax. HEAP_ID hMax hMax 0 = 1`,
  REWRITE_TAC[HEAP_ID; SUB_REFL; EXP; ADD_CLAUSES]);;

let HEAP_ID_LT_POW = prove
 (`!hMax h u. 1 <= h /\ h <= hMax /\ u < 2 EXP (hMax - h)
     ==> HEAP_ID hMax h u < 2 EXP hMax`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HEAP_ID] THEN
  SUBGOAL_THEN `2 EXP ((hMax - h) + 1) <= 2 EXP hMax` MP_TAC THENL
  [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
   REWRITE_TAC[EXP_ADD; EXP_1] THEN ASM_ARITH_TAC]);;

let HEAP_ID_INJECTIVE = prove
 (`!hMax h1 h2 u1 u2.
     1 <= h1 /\ h1 <= hMax /\ u1 < 2 EXP (hMax - h1) /\
     1 <= h2 /\ h2 <= hMax /\ u2 < 2 EXP (hMax - h2) /\
     HEAP_ID hMax h1 u1 = HEAP_ID hMax h2 u2
     ==> h1 = h2 /\ u1 = u2`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISJ_CASES_TAC (ARITH_RULE `h1:num = h2 \/ h1 < h2 \/ h2 < h1`) THENL
  [ASM_REWRITE_TAC[] THEN
   UNDISCH_TAC `HEAP_ID hMax h1 u1 = HEAP_ID hMax h2 u2` THEN
   ASM_REWRITE_TAC[HEAP_ID] THEN ARITH_TAC;
   FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [SUBGOAL_THEN `2 EXP ((hMax - h2) + 1) <= 2 EXP (hMax - h1)` MP_TAC THENL
    [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
     UNDISCH_TAC `HEAP_ID hMax h1 u1 = HEAP_ID hMax h2 u2` THEN
     REWRITE_TAC[HEAP_ID; EXP_ADD; EXP_1] THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `2 EXP ((hMax - h1) + 1) <= 2 EXP (hMax - h2)` MP_TAC THENL
    [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
     UNDISCH_TAC `HEAP_ID hMax h1 u1 = HEAP_ID hMax h2 u2` THEN
     REWRITE_TAC[HEAP_ID; EXP_ADD; EXP_1] THEN ASM_ARITH_TAC]]]);;

let ADDR64_TAG_PACK_SIMPLE = prove
 (`!pid dom sub. pid < 256 /\ dom < 16 /\ sub < 2 EXP 32
     ==> PACK_SIMPLE64 pid dom sub < 2 EXP 64 /\
         ADDR64_TAG (PACK_SIMPLE64 pid dom sub) = pid * 16 + dom`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PACK_SIMPLE64; ADDR64_TAG] THEN
  UNDISCH_TAC `sub < 2 EXP 32` THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN ASM_ARITH_TAC);;

let PACK_SIMPLE64_INJECTIVE = prove
 (`!pid1 dom1 sub1 pid2 dom2 sub2.
     dom1 < 16 /\ sub1 < 2 EXP 32 /\
     dom2 < 16 /\ sub2 < 2 EXP 32 /\
     PACK_SIMPLE64 pid1 dom1 sub1 = PACK_SIMPLE64 pid2 dom2 sub2
     ==> pid1 = pid2 /\ dom1 = dom2 /\ sub1 = sub2`,
  REWRITE_TAC[PACK_SIMPLE64] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `pid1:num = pid2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `dom1:num = dom2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let ADDR64_TAG_PACK_FORS = prove
 (`!pid dom leaf r idx.
     pid < 256 /\ dom < 16 /\ leaf < 2 EXP 36 /\ r < 16 /\ idx < 2 EXP 12
     ==> PACK_FORS64 pid dom leaf r idx < 2 EXP 64 /\
         ADDR64_TAG (PACK_FORS64 pid dom leaf r idx) = pid * 16 + dom`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PACK_FORS64; ADDR64_TAG] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  UNDISCH_TAC `leaf < 2 EXP 36` THEN UNDISCH_TAC `idx < 2 EXP 12` THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN ASM_ARITH_TAC);;

let ADDR64_TAG_PACK_WOTS = prove
 (`!pid dom layer gkp chain step.
     pid < 256 /\ dom < 16 /\ layer < 4 /\ gkp < 2 EXP 38 /\ chain < 256 /\ step < 16
     ==> PACK_WOTS64 pid dom layer gkp chain step < 2 EXP 64 /\
         ADDR64_TAG (PACK_WOTS64 pid dom layer gkp chain step) = pid * 16 + dom`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PACK_WOTS64; ADDR64_TAG] THEN
  UNDISCH_TAC `gkp < 2 EXP 38` THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN ASM_ARITH_TAC);;

let ADDR64_TAG_PACK_WOTS_OTK = prove
 (`!pid layer gkp lvl grp.
     pid < 256 /\ layer < 4 /\ gkp < 2 EXP 38 /\ lvl < 16 /\ grp < 256
     ==> PACK_WOTS_OTK64 pid layer gkp lvl grp < 2 EXP 64 /\
         ADDR64_TAG (PACK_WOTS_OTK64 pid layer gkp lvl grp) = pid * 16 + 10`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PACK_WOTS_OTK64; ADDR64_TAG] THEN
  UNDISCH_TAC `gkp < 2 EXP 38` THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN ASM_ARITH_TAC);;

let ADDR64_TAG_PACK_HT_NODE = prove
 (`!pid layer tree hId.
     pid < 256 /\ layer < 4 /\ tree < 2 EXP 34 /\ hId < 2 EXP 16
     ==> PACK_HT_NODE64 pid layer tree hId < 2 EXP 64 /\
         ADDR64_TAG (PACK_HT_NODE64 pid layer tree hId) = pid * 16 + 11`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PACK_HT_NODE64; ADDR64_TAG] THEN
  UNDISCH_TAC `tree < 2 EXP 34` THEN UNDISCH_TAC `hId < 2 EXP 16` THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN ASM_ARITH_TAC);;

let ADDR64_DISJOINT_OF_TAG_NE = prove
 (`!a b. ~(ADDR64_TAG a = ADDR64_TAG b) ==> ~(a = b)`,
  MESON_TAC[]);;

let PACK_FORS64_INJECTIVE = prove
 (`!pid1 dom1 leaf1 r1 idx1 pid2 dom2 leaf2 r2 idx2.
     dom1 < 16 /\ leaf1 < 2 EXP 36 /\ r1 < 16 /\ idx1 < 2 EXP 12 /\
     dom2 < 16 /\ leaf2 < 2 EXP 36 /\ r2 < 16 /\ idx2 < 2 EXP 12 /\
     PACK_FORS64 pid1 dom1 leaf1 r1 idx1 = PACK_FORS64 pid2 dom2 leaf2 r2 idx2
     ==> pid1 = pid2 /\ dom1 = dom2 /\ leaf1 = leaf2 /\ r1 = r2 /\ idx1 = idx2`,
  REWRITE_TAC[PACK_FORS64] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `pid1:num = pid2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `dom1:num = dom2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `leaf1:num = leaf2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r1:num = r2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let PACK_WOTS64_INJECTIVE = prove
 (`!pid1 dom1 l1 g1 c1 s1 pid2 dom2 l2 g2 c2 s2.
     dom1 < 16 /\ l1 < 4 /\ g1 < 2 EXP 38 /\ c1 < 256 /\ s1 < 16 /\
     dom2 < 16 /\ l2 < 4 /\ g2 < 2 EXP 38 /\ c2 < 256 /\ s2 < 16 /\
     PACK_WOTS64 pid1 dom1 l1 g1 c1 s1 = PACK_WOTS64 pid2 dom2 l2 g2 c2 s2
     ==> pid1 = pid2 /\ dom1 = dom2 /\ l1 = l2 /\ g1 = g2 /\ c1 = c2 /\ s1 = s2`,
  REWRITE_TAC[PACK_WOTS64] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `pid1:num = pid2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `dom1:num = dom2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `l1:num = l2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `g1:num = g2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c1:num = c2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let PACK_WOTS_OTK64_INJECTIVE = prove
 (`!pid1 l1 g1 lv1 gr1 pid2 l2 g2 lv2 gr2.
     l1 < 4 /\ g1 < 2 EXP 38 /\ lv1 < 16 /\ gr1 < 256 /\
     l2 < 4 /\ g2 < 2 EXP 38 /\ lv2 < 16 /\ gr2 < 256 /\
     PACK_WOTS_OTK64 pid1 l1 g1 lv1 gr1 = PACK_WOTS_OTK64 pid2 l2 g2 lv2 gr2
     ==> pid1 = pid2 /\ l1 = l2 /\ g1 = g2 /\ lv1 = lv2 /\ gr1 = gr2`,
  REWRITE_TAC[PACK_WOTS_OTK64] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `pid1:num = pid2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `l1:num = l2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `g1:num = g2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `lv1:num = lv2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let PACK_HT_NODE64_INJECTIVE = prove
 (`!pid1 l1 t1 h1 pid2 l2 t2 h2.
     l1 < 4 /\ t1 < 2 EXP 34 /\ h1 < 2 EXP 16 /\
     l2 < 4 /\ t2 < 2 EXP 34 /\ h2 < 2 EXP 16 /\
     PACK_HT_NODE64 pid1 l1 t1 h1 = PACK_HT_NODE64 pid2 l2 t2 h2
     ==> pid1 = pid2 /\ l1 = l2 /\ t1 = t2 /\ h1 = h2`,
  REWRITE_TAC[PACK_HT_NODE64] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `pid1:num = pid2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `l1:num = l2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t1:num = t2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let ZERO_CARRY_MOD_GEN = prove
 (`!M B q s. ~(M = 0) /\ ~(B = 0) /\ s + 1 < B
     ==> (q * B + s + 1) DIV (M * B) = (q * B + s) DIV (M * B) /\
         (q * B + s + 1) MOD (M * B) = (q * B + s) MOD (M * B) + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`q:num`; `M:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun h ->
    let h1, h2 = CONJ_PAIR h in
    ASSUME_TAC h2 THEN
    SUBGOAL_THEN `q * B + s = (q DIV M) * (M * B) + ((q MOD M) * B + s)` ASSUME_TAC THENL
    [CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV[h1])) THEN
     REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_ASSOC] THEN ARITH_TAC; ALL_TAC]) THEN
  SUBGOAL_THEN `q * B + s + 1 = (q DIV M) * (M * B) + ((q MOD M) * B + s + 1)` ASSUME_TAC THENL
  [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(q MOD M) * B + s + 1 < M * B` ASSUME_TAC THENL
  [SUBGOAL_THEN `((q MOD M) + 1) * B <= M * B` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `(q MOD M) * B + s < M * B` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(M * B = 0)` ASSUME_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT; ADD_CLAUSES] THEN
  ARITH_TAC);;

let PACK_WOTS64_STEP_ZERO_CARRY = prove
 (`!pid dom l g c s. s + 1 < 16
     ==> PACK_WOTS64 pid dom l g c (s + 1) DIV 2 EXP 32 =
         PACK_WOTS64 pid dom l g c s DIV 2 EXP 32 /\
         PACK_WOTS64 pid dom l g c (s + 1) MOD 2 EXP 32 =
         PACK_WOTS64 pid dom l g c s MOD 2 EXP 32 + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[PACK_WOTS64] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  MP_TAC (SPECL [`268435456`; `16`;
                 `pid * 4503599627370496 + dom * 281474976710656 +
                  l * 70368744177664 + g * 256 + c`; `s:num`] ZERO_CARRY_MOD_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `268435456 * 16 = 4294967296`] THEN
  SUBGOAL_THEN
   `pid * 72057594037927936 + dom * 4503599627370496 + l * 1125899906842624 +
    g * 4096 + c * 16 + s =
    (pid * 4503599627370496 + dom * 281474976710656 +
     l * 70368744177664 + g * 256 + c) * 16 + s` SUBST1_TAC THENL
  [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `pid * 72057594037927936 + dom * 4503599627370496 + l * 1125899906842624 +
    g * 4096 + c * 16 + s + 1 =
    (pid * 4503599627370496 + dom * 281474976710656 +
     l * 70368744177664 + g * 256 + c) * 16 + s + 1` SUBST1_TAC THENL
  [ARITH_TAC; SIMP_TAC[]]);;

let PACK_FORS64_IDX_ZERO_CARRY = prove
 (`!pid dom leaf r idx. idx + 1 < 2 EXP 12
     ==> PACK_FORS64 pid dom leaf r (idx + 1) DIV 2 EXP 32 =
         PACK_FORS64 pid dom leaf r idx DIV 2 EXP 32 /\
         PACK_FORS64 pid dom leaf r (idx + 1) MOD 2 EXP 32 =
         PACK_FORS64 pid dom leaf r idx MOD 2 EXP 32 + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[PACK_FORS64] THEN
  UNDISCH_TAC `idx + 1 < 2 EXP 12` THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN DISCH_TAC THEN
  MP_TAC (SPECL [`1048576`; `4096`;
                 `pid * 17592186044416 + dom * 1099511627776 +
                  leaf * 16 + r`; `idx:num`] ZERO_CARRY_MOD_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `1048576 * 4096 = 4294967296`] THEN
  SUBGOAL_THEN
   `pid * 72057594037927936 + dom * 4503599627370496 + leaf * 65536 + r * 4096 + idx =
    (pid * 17592186044416 + dom * 1099511627776 + leaf * 16 + r) * 4096 + idx` SUBST1_TAC THENL
  [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `pid * 72057594037927936 + dom * 4503599627370496 + leaf * 65536 + r * 4096 + idx + 1 =
    (pid * 17592186044416 + dom * 1099511627776 + leaf * 16 + r) * 4096 + idx + 1` SUBST1_TAC THENL
  [ARITH_TAC; SIMP_TAC[]]);;

let PACK_WOTS_OTK64_GRP_ZERO_CARRY = prove
 (`!pid l g lv grp. grp + 1 < 256
     ==> PACK_WOTS_OTK64 pid l g lv (grp + 1) DIV 2 EXP 32 =
         PACK_WOTS_OTK64 pid l g lv grp DIV 2 EXP 32 /\
         PACK_WOTS_OTK64 pid l g lv (grp + 1) MOD 2 EXP 32 =
         PACK_WOTS_OTK64 pid l g lv grp MOD 2 EXP 32 + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[PACK_WOTS_OTK64] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  MP_TAC (SPECL [`16777216`; `256`;
                 `pid * 281474976710656 + 10 * 17592186044416 +
                  l * 4398046511104 + g * 16 + lv`; `grp:num`] ZERO_CARRY_MOD_GEN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `16777216 * 256 = 4294967296`] THEN
  SUBGOAL_THEN
   `pid * 72057594037927936 + 10 * 4503599627370496 + l * 1125899906842624 +
    g * 4096 + lv * 256 + grp =
    (pid * 281474976710656 + 10 * 17592186044416 +
     l * 4398046511104 + g * 16 + lv) * 256 + grp` SUBST1_TAC THENL
  [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `pid * 72057594037927936 + 10 * 4503599627370496 + l * 1125899906842624 +
    g * 4096 + lv * 256 + grp + 1 =
    (pid * 281474976710656 + 10 * 17592186044416 +
     l * 4398046511104 + g * 16 + lv) * 256 + grp + 1` SUBST1_TAC THENL
  [ARITH_TAC; SIMP_TAC[]]);;

let MERKLE_EVAL = define
 `(MERKLE_EVAL (H:num->A->A->A) h idx node [] = node) /\
  (MERKLE_EVAL H h idx node (CONS sib rest) =
     MERKLE_EVAL H (SUC h) (idx DIV 2)
       (if idx MOD 2 = 0 then H h node sib else H h sib node) rest)`;;

let MERKLE_PAIR = define
 `(MERKLE_PAIR (H:num->A->A->A) h idx node [] k = (node, node)) /\
  (MERKLE_PAIR H h idx node (CONS sib rest) 0 =
     if idx MOD 2 = 0 then (node, sib) else (sib, node)) /\
  (MERKLE_PAIR H h idx node (CONS sib rest) (SUC k) =
     MERKLE_PAIR H (SUC h) (idx DIV 2)
       (if idx MOD 2 = 0 then H h node sib else H h sib node) rest k)`;;

let MERKLE_AUTH_PATH_COLLISION = prove
 (`!(H:num->A->A->A) ax ay lvl idx x y.
     LENGTH ax = LENGTH ay /\ ~(x = y) /\
     MERKLE_EVAL H lvl idx x ax = MERKLE_EVAL H lvl idx y ay
     ==> ?j L1 R1 L2 R2.
           lvl <= j /\ j < lvl + LENGTH ax /\
           MERKLE_PAIR H lvl idx x ax (j - lvl) = (L1, R1) /\
           ~(L1 = L2 /\ R1 = R2) /\ H j L1 R1 = H j L2 R2`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ay:A list` list_CASES) THENL
   [REWRITE_TAC[MERKLE_EVAL] THEN MESON_TAC[];
    REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC]];
   REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ay:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC];
    REWRITE_TAC[LENGTH; SUC_INJ; MERKLE_EVAL] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC
     `(if idx MOD 2 = 0 then (H:num->A->A->A) lvl x h else H lvl h x) =
      (if idx MOD 2 = 0 then H lvl y h' else H lvl h' y)` THENL
    [ASM_CASES_TAC `idx MOD 2 = 0` THENL
     [MAP_EVERY EXISTS_TAC [`lvl:num`; `x:A`; `h:A`; `y:A`; `h':A`] THEN
      ASM_REWRITE_TAC[SUB_REFL; MERKLE_PAIR] THEN
      ASM_MESON_TAC[ARITH_RULE `lvl <= lvl /\ lvl < lvl + SUC n`];
      MAP_EVERY EXISTS_TAC [`lvl:num`; `h:A`; `x:A`; `h':A`; `y:A`] THEN
      ASM_REWRITE_TAC[SUB_REFL; MERKLE_PAIR] THEN
      ASM_MESON_TAC[ARITH_RULE `lvl <= lvl /\ lvl < lvl + SUC n`]];
     FIRST_X_ASSUM (MP_TAC o SPECL
      [`t':A list`; `SUC lvl`; `idx DIV 2`;
       `if idx MOD 2 = 0 then (H:num->A->A->A) lvl x h else H lvl h x`;
       `if idx MOD 2 = 0 then (H:num->A->A->A) lvl y h' else H lvl h' y`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `L1:A` (X_CHOOSE_THEN `R1:A`
       (X_CHOOSE_THEN `L2:A` (X_CHOOSE_THEN `R2:A` STRIP_ASSUME_TAC))))) THEN
     MAP_EVERY EXISTS_TAC [`j:num`; `L1:A`; `R1:A`; `L2:A`; `R2:A`] THEN
     SUBGOAL_THEN `j - lvl = SUC (j - SUC lvl)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[MERKLE_PAIR] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]]);;

let MERKLE_EQUAL_LEAF_DIFF_PATH_COLLISION = prove
 (`!(H:num->A->A->A) ax ay lvl idx x.
     LENGTH ax = LENGTH ay /\ ~(ax = ay) /\
     MERKLE_EVAL H lvl idx x ax = MERKLE_EVAL H lvl idx x ay
     ==> ?j L1 R1 L2 R2.
           lvl <= j /\ j < lvl + LENGTH ax /\
           MERKLE_PAIR H lvl idx x ax (j - lvl) = (L1, R1) /\
           ~(L1 = L2 /\ R1 = R2) /\ H j L1 R1 = H j L2 R2`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ay:A list` list_CASES) THENL
   [MESON_TAC[]; REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC]];
   REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ay:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC];
    REWRITE_TAC[LENGTH; SUC_INJ; MERKLE_EVAL; CONS_11] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(h:A) = h'` THENL
    [SUBGOAL_THEN `~(t:A list = t')` ASSUME_TAC THENL
     [UNDISCH_TAC `~(h:A = h' /\ t:A list = t')` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     FIRST_X_ASSUM (MP_TAC o SPECL
      [`t':A list`; `SUC lvl`; `idx DIV 2`;
       `if idx MOD 2 = 0 then (H:num->A->A->A) lvl x h else H lvl h x`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `L1:A` (X_CHOOSE_THEN `R1:A`
       (X_CHOOSE_THEN `L2:A` (X_CHOOSE_THEN `R2:A` STRIP_ASSUME_TAC))))) THEN
     MAP_EVERY EXISTS_TAC [`j:num`; `L1:A`; `R1:A`; `L2:A`; `R2:A`] THEN
     SUBGOAL_THEN `j - lvl = SUC (j - SUC lvl)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[MERKLE_PAIR] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
     ASM_CASES_TAC
      `(if idx MOD 2 = 0 then (H:num->A->A->A) lvl x h else H lvl h x) =
       (if idx MOD 2 = 0 then H lvl x h' else H lvl h' x)` THENL
     [ASM_CASES_TAC `idx MOD 2 = 0` THENL
      [MAP_EVERY EXISTS_TAC [`lvl:num`; `x:A`; `h:A`; `x:A`; `h':A`] THEN
       ASM_REWRITE_TAC[SUB_REFL; MERKLE_PAIR] THEN
       ASM_MESON_TAC[ARITH_RULE `lvl <= lvl /\ lvl < lvl + SUC n`];
       MAP_EVERY EXISTS_TAC [`lvl:num`; `h:A`; `x:A`; `h':A`; `x:A`] THEN
       ASM_REWRITE_TAC[SUB_REFL; MERKLE_PAIR] THEN
       ASM_MESON_TAC[ARITH_RULE `lvl <= lvl /\ lvl < lvl + SUC n`]];
      MP_TAC (ISPECL
       [`H:num->A->A->A`; `t:A list`; `t':A list`; `SUC lvl`; `idx DIV 2`;
        `if idx MOD 2 = 0 then (H:num->A->A->A) lvl x h else H lvl h x`;
        `if idx MOD 2 = 0 then (H:num->A->A->A) lvl x h' else H lvl h' x`]
       MERKLE_AUTH_PATH_COLLISION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `L1:A` (X_CHOOSE_THEN `R1:A`
        (X_CHOOSE_THEN `L2:A` (X_CHOOSE_THEN `R2:A` STRIP_ASSUME_TAC))))) THEN
      MAP_EVERY EXISTS_TAC [`j:num`; `L1:A`; `R1:A`; `L2:A`; `R2:A`] THEN
      SUBGOAL_THEN `j - lvl = SUC (j - SUC lvl)` SUBST1_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[MERKLE_PAIR] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]]]);;

let LAYER_MAP = define
 `(LAYER_MAP (H:num->A->B) idx [] = []) /\
  (LAYER_MAP H idx (CONS x xt) = CONS (H idx x) (LAYER_MAP H (SUC idx) xt))`;;

let LAYER_CHUNK_COLLISION = prove
 (`!(H:num->A->B) xs ys idx.
     LENGTH xs = LENGTH ys /\ ~(xs = ys) /\
     LAYER_MAP H idx xs = LAYER_MAP H idx ys
     ==> ?j u v. idx <= j /\ j < idx + LENGTH xs /\
                 MEM u xs /\ ~(u = v) /\ H j u = H j v`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ys:A list` list_CASES) THENL
   [MESON_TAC[]; REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC]];
   REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ys:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH; NOT_SUC; GSYM NOT_SUC];
    REWRITE_TAC[LENGTH; SUC_INJ; LAYER_MAP; CONS_11] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(h:A) = h'` THENL
    [SUBGOAL_THEN `~(t:A list = t')` ASSUME_TAC THENL
     [UNDISCH_TAC `~(h:A = h' /\ t:A list = t')` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     FIRST_X_ASSUM (MP_TAC o SPECL [`t':A list`; `SUC idx`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))) THEN
     MAP_EVERY EXISTS_TAC [`j:num`; `u:A`; `v:A`] THEN
     ASM_REWRITE_TAC[MEM] THEN ASM_ARITH_TAC;
     MAP_EVERY EXISTS_TAC [`idx:num`; `h:A`; `h':A`] THEN
     ASM_REWRITE_TAC[MEM] THEN ARITH_TAC]]]);;

let MULTI_LAYER_FOLD = define
 `(MULTI_LAYER_FOLD (chunk:A list -> (A list) list) (H:num->num->A list->A) 0 xs = xs) /\
  (MULTI_LAYER_FOLD chunk H (SUC lv) xs =
     LAYER_MAP (H lv) 0 (chunk (MULTI_LAYER_FOLD chunk H lv xs)))`;;

let LAYER_MAP_LENGTH = prove
 (`!(H:num->A->B) xs idx. LENGTH (LAYER_MAP H idx xs) = LENGTH xs`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LAYER_MAP; LENGTH] THEN ASM_REWRITE_TAC[]);;

let MULTI_LAYER_FOLD_HONEST_TCR = prove
 (`!(chunk:A list -> (A list) list) (H:num->num->A list->A).
     (!xs ys. LENGTH xs = LENGTH ys ==> LENGTH (chunk xs) = LENGTH (chunk ys)) /\
     (!xs ys. LENGTH xs = LENGTH ys /\ ~(xs = ys) ==> ~(chunk xs = chunk ys))
     ==> !levels xs ys.
           LENGTH xs = LENGTH ys /\ ~(xs = ys) /\
           MULTI_LAYER_FOLD chunk H levels xs = MULTI_LAYER_FOLD chunk H levels ys
           ==> ?lv j u v. lv < levels /\
                 MEM u (chunk (MULTI_LAYER_FOLD chunk H lv xs)) /\
                 ~(u = v) /\ H lv j u = H lv j v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[MULTI_LAYER_FOLD] THEN MESON_TAC[];
   REPEAT STRIP_TAC THEN
   ASM_CASES_TAC `MULTI_LAYER_FOLD (chunk:A list -> (A list) list) (H:num->num->A list->A) levels xs =
                  MULTI_LAYER_FOLD chunk H levels ys` THENL
   [FIRST_X_ASSUM (MP_TAC o SPECL [`xs:A list`; `ys:A list`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `lv:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:A list`
      (X_CHOOSE_THEN `v:A list` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`lv:num`; `j:num`; `u:A list`; `v:A list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN
     `LENGTH (MULTI_LAYER_FOLD (chunk:A list -> (A list) list) (H:num->num->A list->A) levels xs) =
      LENGTH (MULTI_LAYER_FOLD chunk H levels ys)` ASSUME_TAC THENL
    [SPEC_TAC (`levels:num`, `m:num`) THEN INDUCT_TAC THENL
     [ASM_REWRITE_TAC[MULTI_LAYER_FOLD];
      REWRITE_TAC[MULTI_LAYER_FOLD; LAYER_MAP_LENGTH] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN
     `LENGTH ((chunk:A list -> (A list) list) (MULTI_LAYER_FOLD chunk H levels xs)) =
      LENGTH (chunk (MULTI_LAYER_FOLD chunk H levels ys))` ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((chunk:A list -> (A list) list) (MULTI_LAYER_FOLD chunk H levels xs) =
        chunk (MULTI_LAYER_FOLD chunk H levels ys))` ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC (ISPECL [`(H:num->num->A list->A) levels`;
                    `(chunk:A list -> (A list) list) (MULTI_LAYER_FOLD chunk H levels xs)`;
                    `(chunk:A list -> (A list) list) (MULTI_LAYER_FOLD chunk H levels ys)`;
                    `0`] LAYER_CHUNK_COLLISION) THEN
    UNDISCH_TAC `MULTI_LAYER_FOLD (chunk:A list -> (A list) list) (H:num->num->A list->A) (SUC levels) xs =
                 MULTI_LAYER_FOLD chunk H (SUC levels) ys` THEN
    REWRITE_TAC[MULTI_LAYER_FOLD] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:A list` (X_CHOOSE_THEN `v:A list` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`levels:num`; `j:num`; `u:A list`; `v:A list`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

(* Canonical binary odd-lift fold (0x7 FORS root / 0xA WOTS+ OTK compression) *)
let BIN_FOLD_LAYER = define
 `(BIN_FOLD_LAYER (H:num->A->A->A) grp [] = []) /\
  (BIN_FOLD_LAYER H grp [x] = [x]) /\
  (BIN_FOLD_LAYER H grp (CONS x (CONS y rest)) =
     CONS (H grp x y) (BIN_FOLD_LAYER H (SUC grp) rest))`;;

let BIN_FOLD_LIFT = define
 `(BIN_FOLD_LIFT (H:num->num->A->A->A) 0 lv xs = xs) /\
  (BIN_FOLD_LIFT H (SUC steps) lv xs =
     BIN_FOLD_LIFT H steps (SUC lv) (BIN_FOLD_LAYER (H lv) 0 xs))`;;

let BIN_FOLD_LAYER_LENGTH = prove
 (`!(H:num->A->A->A) n xs grp. LENGTH xs = n ==> LENGTH (BIN_FOLD_LAYER H grp xs) = (n + 1) DIV 2`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `xs:A list` list_CASES) THENL
  [REWRITE_TAC[BIN_FOLD_LAYER; LENGTH] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
   CONV_TAC NUM_REDUCE_CONV;
   STRUCT_CASES_TAC (ISPEC `t:A list` list_CASES) THENL
   [REWRITE_TAC[BIN_FOLD_LAYER; LENGTH] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[BIN_FOLD_LAYER; LENGTH] THEN DISCH_THEN (SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH (t':A list)`) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPECL [`t':A list`; `SUC grp`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC]]);;

let BIN_FOLD_LAYER_COLLISION = prove
 (`!(H:num->A->A->A) n xs ys grp.
     LENGTH xs = n /\ LENGTH ys = n /\ ~(xs = ys) /\
     BIN_FOLD_LAYER H grp xs = BIN_FOLD_LAYER H grp ys
     ==> ?g a1 b1 a2 b2.
           grp <= g /\ ~(a1 = a2 /\ b1 = b2) /\ H g a1 b1 = H g a2 b2 /\
           MEM a1 xs /\ MEM b1 xs`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN REPEAT GEN_TAC THEN DISCH_THEN (LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `xs:A list` list_CASES) THENL
  [STRUCT_CASES_TAC (ISPEC `ys:A list` list_CASES) THENL
   [REWRITE_TAC[]; REWRITE_TAC[LENGTH] THEN ARITH_TAC];
   STRUCT_CASES_TAC (ISPEC `ys:A list` list_CASES) THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    STRUCT_CASES_TAC (ISPEC `t:A list` list_CASES) THENL
    [STRUCT_CASES_TAC (ISPEC `t':A list` list_CASES) THENL
     [REWRITE_TAC[BIN_FOLD_LAYER; CONS_11] THEN MESON_TAC[];
      REWRITE_TAC[LENGTH] THEN ARITH_TAC];
     STRUCT_CASES_TAC (ISPEC `t':A list` list_CASES) THENL
     [REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      REWRITE_TAC[LENGTH; BIN_FOLD_LAYER; CONS_11] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (LABEL_TAC "hne")
            (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
      ASM_CASES_TAC `(h:A) = h' /\ (h'':A) = h'''` THENL
      [POP_ASSUM STRIP_ASSUME_TAC THEN
       SUBGOAL_THEN `~(t'':A list = t)` ASSUME_TAC THENL
       [STRIP_TAC THEN REMOVE_THEN "hne" MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
       USE_THEN "ih" (MP_TAC o SPEC `LENGTH (t'':A list)`) THEN
       ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
       DISCH_THEN (MP_TAC o SPECL [`t'':A list`; `t:A list`; `SUC grp`]) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
       DISCH_THEN (X_CHOOSE_THEN `g:num` (X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A`
         (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC))))) THEN
       MAP_EVERY EXISTS_TAC [`g:num`; `a1:A`; `b1:A`; `a2:A`; `b2:A`] THEN
       ASM_REWRITE_TAC[MEM] THEN ASM_ARITH_TAC;
       MAP_EVERY EXISTS_TAC [`grp:num`; `h:A`; `h'':A`; `h':A`; `h''':A`] THEN
       ASM_REWRITE_TAC[MEM; LE_REFL]]]]]]);;

let BIN_FOLD_LIFT_HONEST_TCR = prove
 (`!(H:num->num->A->A->A) steps lv xs ys.
     LENGTH xs = LENGTH ys /\ ~(xs = ys) /\
     BIN_FOLD_LIFT H steps lv xs = BIN_FOLD_LIFT H steps lv ys
     ==> ?l g a1 b1 a2 b2.
           lv <= l /\ l < lv + steps /\ ~(a1 = a2 /\ b1 = b2) /\ H l g a1 b1 = H l g a2 b2 /\
           MEM a1 (BIN_FOLD_LIFT H (l - lv) lv xs) /\ MEM b1 (BIN_FOLD_LIFT H (l - lv) lv xs)`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[BIN_FOLD_LIFT] THEN MESON_TAC[];
   REPEAT STRIP_TAC THEN
   ASM_CASES_TAC `BIN_FOLD_LAYER ((H:num->num->A->A->A) lv) 0 xs = BIN_FOLD_LAYER (H lv) 0 ys` THENL
   [MP_TAC (ISPECL [`(H:num->num->A->A->A) lv`; `LENGTH (xs:A list)`; `xs:A list`; `ys:A list`; `0`]
      BIN_FOLD_LAYER_COLLISION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `g:num` (X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A`
      (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`lv:num`; `g:num`; `a1:A`; `b1:A`; `a2:A`; `b2:A`] THEN
    ASM_REWRITE_TAC[SUB_REFL; BIN_FOLD_LIFT] THEN ARITH_TAC;
    SUBGOAL_THEN
     `LENGTH (BIN_FOLD_LAYER ((H:num->num->A->A->A) lv) 0 xs) =
      LENGTH (BIN_FOLD_LAYER (H lv) 0 ys)` ASSUME_TAC THENL
    [MP_TAC (ISPECL [`(H:num->num->A->A->A) lv`; `LENGTH (xs:A list)`; `xs:A list`; `0`]
       BIN_FOLD_LAYER_LENGTH) THEN
     MP_TAC (ISPECL [`(H:num->num->A->A->A) lv`; `LENGTH (xs:A list)`; `ys:A list`; `0`]
       BIN_FOLD_LAYER_LENGTH) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL
     [`SUC lv`; `BIN_FOLD_LAYER ((H:num->num->A->A->A) lv) 0 xs`;
      `BIN_FOLD_LAYER ((H:num->num->A->A->A) lv) 0 ys`]) THEN
    UNDISCH_TAC `BIN_FOLD_LIFT (H:num->num->A->A->A) (SUC steps) lv xs =
                 BIN_FOLD_LIFT H (SUC steps) lv ys` THEN
    REWRITE_TAC[BIN_FOLD_LIFT] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `g:num` (X_CHOOSE_THEN `a1:A`
      (X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC)))))) THEN
    MAP_EVERY EXISTS_TAC [`l:num`; `g:num`; `a1:A`; `b1:A`; `a2:A`; `b2:A`] THEN
    SUBGOAL_THEN `l - lv = SUC (l - SUC lv)` SUBST1_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[BIN_FOLD_LIFT] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let SLINCS_THREE_LEVELS_SPEC = prove
 (`32 + 16 * (4 + 15 + 4 * 68 + 15 * 10 + 34) = 7632 /\
   32 + 18 * (4 + 16 + 4 * 76 + 16 * 11 + 34) = 9644 /\
   32 + 20 * (4 + 16 + 4 * 84 + 16 * 12 + 34) = 11672 /\
   32 + 16 * (4 + 15 + 4 * 46 + 15 * 10 + 34) = 6224 /\
   32 + 16 * (4 + 15 + 4 * 136 + 15 * 10 + 34) = 11984 /\
   32 + 32 = 64 /\
   2 * 16 + 8 = 40 /\ 2 * 18 + 8 = 44 /\ 2 * 20 + 8 = 48 /\ 48 + 9 <= 64 /\
   34 + 15 * 10 = 184 /\ 34 + 16 * 11 = 210 /\ 34 + 16 * 12 = 226 /\ 226 <= 256 /\
   64 * 3 = 192 /\ 72 * 3 = 216 /\ 80 * 3 = 240 /\ 240 < 4 EXP 4 /\
   43 * 7 = 301 /\ 301 < 8 EXP 3 /\ 128 * 1 = 128 /\ 128 < 2 EXP 8 /\
   32 * 15 = 480 /\ 480 < 16 EXP 3 /\
   (2 EXP 12 - 2) * 16 + 32 = 65536  /\ (2 EXP 13 - 2) * 16 + 32 = 131072 /\
   (2 EXP 12 - 2) * 18 + 32 = 73724  /\ (2 EXP 13 - 2) * 18 + 32 = 147452 /\
   (2 EXP 12 - 2) * 20 + 32 = 81912  /\ (2 EXP 13 - 2) * 20 + 32 = 163832 /\
   2 EXP 12 * (34 + 68 * 3 + 67) + (2 EXP 12 - 1) + 1 = 1253376 /\ 1253376 < 2 EXP 21 /\
   2 EXP 12 * (76 + 76 * 3 + 75) + (2 EXP 12 - 1) + 1 = 1556480 /\ 1556480 < 2 EXP 21 /\
   2 EXP 12 * (84 + 84 * 3 + 83) + (2 EXP 12 - 1) + 1 = 1720320 /\ 1720320 < 2 EXP 21 /\
   2 EXP 12 * (23 + 46 * 7 + 45) + (2 EXP 12 - 1) + 1 = 1601536 /\ 1601536 < 2 EXP 21 /\
   2 EXP 12 * (68 + 136 * 1 + 135) + (2 EXP 12 - 1) + 1 = 1392640 /\ 1392640 < 2 EXP 21`,
  CONV_TAC NUM_REDUCE_CONV);;

let PK_SEED_MU_SEPARATION_1E15 = prove
 (`(10 EXP 15) EXP 2 * 2 EXP 157 < 2 EXP 257 /\
   (10 EXP 15) EXP 3 * 2 EXP 365 < 6 * 2 EXP 512 /\
   2 EXP 129 < (10 EXP 15) EXP 2 * 2 EXP 30`,
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Automated Axiom & Zero-Hypothesis Audit                                   *)
(* ------------------------------------------------------------------------- *)

let paper1_theorems = [
  ("PROB_MONO", PROB_MONO);
  ("PROB_UNION_BOUND", PROB_UNION_BOUND);
  ("PROB_PARTITION_BOOL", PROB_PARTITION_BOOL);
  ("NAT_DIST_TRIANGLE", NAT_DIST_TRIANGLE);
  ("HYBRID_TELESCOPE", HYBRID_TELESCOPE);
  ("SP_WITNESS_SPEC", SP_WITNESS_SPEC);
  ("FOUR_GAME_FIBER_BOUND", FOUR_GAME_FIBER_BOUND);
  ("FOUR_GAME_PARTITION", FOUR_GAME_PARTITION);
  ("FOUR_GAME_DSPR_EXACT_IDENTITY", FOUR_GAME_DSPR_EXACT_IDENTITY);
  ("FOUR_GAME_BH19_FACTOR3_BOUND", FOUR_GAME_BH19_FACTOR3_BOUND);
  ("DSPR_FACTOR3_SHARP_COUNTEREXAMPLE", DSPR_FACTOR3_SHARP_COUNTEREXAMPLE);
  ("FOUR_GAME_INTERACTIVE_RANDOM_ORACLE_LIFT", FOUR_GAME_INTERACTIVE_RANDOM_ORACLE_LIFT);
  ("WOTS_CHECKSUM_LE_MAX", WOTS_CHECKSUM_LE_MAX);
  ("WOTS16_TOP_CSUM_DIGIT_LE_1", WOTS16_TOP_CSUM_DIGIT_LE_1);
  ("WOTS8_TOP_CSUM_DIGIT_LE_4", WOTS8_TOP_CSUM_DIGIT_LE_4);
  ("WOTS4_TOP_CSUM_DIGIT_LE_3", WOTS4_TOP_CSUM_DIGIT_LE_3);
  ("WOTS_CHECKSUM_STRICT_DROP", WOTS_CHECKSUM_STRICT_DROP);
  ("EXISTS_DIGIT_LT_OF_LT", EXISTS_DIGIT_LT_OF_LT);
  ("EXISTS_HIGHEST_FORGED_LAYER", EXISTS_HIGHEST_FORGED_LAYER);
  ("BADCOL_HYBRID_TELESCOPE", BADCOL_HYBRID_TELESCOPE);
  ("CHAIN_ITER_ADD", CHAIN_ITER_ADD);
  ("CHAIN_SUFFIX_FIRST_COLLISION", CHAIN_SUFFIX_FIRST_COLLISION);
  ("WOTS_CHAIN_SUFFIX_BADCOL_OR_PRE", WOTS_CHAIN_SUFFIX_BADCOL_OR_PRE);
  ("WOTS_CHAIN_W2_DIRECT_PRE", WOTS_CHAIN_W2_DIRECT_PRE);
  ("WOTS_EQUAL_DIGIT_SUFFIX_BADCOL", WOTS_EQUAL_DIGIT_SUFFIX_BADCOL);
  ("BLINCS_0X67_SUF_CMA_GAME_COMPOSITION", BLINCS_0X67_SUF_CMA_GAME_COMPOSITION);
  ("SHARED_SM_UD_VALUES", SHARED_SM_UD_VALUES);
  ("HEAP_ID_ROOT_EQ_ONE", HEAP_ID_ROOT_EQ_ONE);
  ("HEAP_ID_LT_POW", HEAP_ID_LT_POW);
  ("HEAP_ID_INJECTIVE", HEAP_ID_INJECTIVE);
  ("ADDR64_TAG_PACK_SIMPLE", ADDR64_TAG_PACK_SIMPLE);
  ("PACK_SIMPLE64_INJECTIVE", PACK_SIMPLE64_INJECTIVE);
  ("ADDR64_TAG_PACK_FORS", ADDR64_TAG_PACK_FORS);
  ("ADDR64_TAG_PACK_WOTS", ADDR64_TAG_PACK_WOTS);
  ("ADDR64_TAG_PACK_WOTS_OTK", ADDR64_TAG_PACK_WOTS_OTK);
  ("ADDR64_TAG_PACK_HT_NODE", ADDR64_TAG_PACK_HT_NODE);
  ("ADDR64_DISJOINT_OF_TAG_NE", ADDR64_DISJOINT_OF_TAG_NE);
  ("PACK_FORS64_INJECTIVE", PACK_FORS64_INJECTIVE);
  ("PACK_WOTS64_INJECTIVE", PACK_WOTS64_INJECTIVE);
  ("PACK_WOTS_OTK64_INJECTIVE", PACK_WOTS_OTK64_INJECTIVE);
  ("PACK_HT_NODE64_INJECTIVE", PACK_HT_NODE64_INJECTIVE);
  ("PACK_WOTS64_STEP_ZERO_CARRY", PACK_WOTS64_STEP_ZERO_CARRY);
  ("PACK_FORS64_IDX_ZERO_CARRY", PACK_FORS64_IDX_ZERO_CARRY);
  ("PACK_WOTS_OTK64_GRP_ZERO_CARRY", PACK_WOTS_OTK64_GRP_ZERO_CARRY);
  ("MERKLE_AUTH_PATH_COLLISION", MERKLE_AUTH_PATH_COLLISION);
  ("MERKLE_EQUAL_LEAF_DIFF_PATH_COLLISION", MERKLE_EQUAL_LEAF_DIFF_PATH_COLLISION);
  ("LAYER_CHUNK_COLLISION", LAYER_CHUNK_COLLISION);
  ("MULTI_LAYER_FOLD_HONEST_TCR", MULTI_LAYER_FOLD_HONEST_TCR);
  ("BIN_FOLD_LAYER_COLLISION", BIN_FOLD_LAYER_COLLISION);
  ("BIN_FOLD_LIFT_HONEST_TCR", BIN_FOLD_LIFT_HONEST_TCR);
  ("SLINCS_THREE_LEVELS_SPEC", SLINCS_THREE_LEVELS_SPEC);
  ("PK_SEED_MU_SEPARATION_1E15", PK_SEED_MU_SEPARATION_1E15)
];;

let () =
  let axs = axioms () in
  Printf.printf "HOL Light %s (OCaml %s) — interactive_games.ml active axioms (%d):\n"
    hol_version Sys.ocaml_version (List.length axs);
  List.iteri (fun i ax ->
    Printf.printf "  axiom[%d]: %s\n" i (string_of_term (concl ax))
  ) axs;
  if List.length axs <> 3 then failwith "UNEXPECTED CUSTOM AXIOMS!";
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith ("UNDISCHARGED HYPOTHESIS in " ^ name);
    Printf.printf "[HOL LIGHT VERIFIED] %s (hyp=0)\n" name
  ) paper1_theorems;
  Printf.printf "PAPER 1 HOL LIGHT AUDIT PASSED: %d theorems, %d standard axioms only.\n%!"
    (List.length paper1_theorems) (List.length axs);;
