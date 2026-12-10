(* ========================================================================= *)
(* BLINCS-0x67[BLAKE3] Structural, Domain-Separation, top_mid, and           *)
(* Constructive 2-Phase SM-TCR Proofs — HOL Light 3.2.0 Mirror               *)
(* Faithful 1-to-1 mirror of Blincs128/Blincs0x67Whitebox.lean &             *)
(* blincs_0x67_ref.py. Zero custom axioms, zero mk_thm/cheat, hyp = [].      *)
(* ========================================================================= *)

open Hol_lib;;

(* Section 1: Exact BLINCS-0x67-{B,F,S} Parameters (48 B VK, top_mid, caches) *)
let PARAMS_0X67_EXACT = prove
 (`16 + 32 = 48 /\
   32 + 48 = 80 /\ 64 + 16 = 80 /\
   32 + 5 * 16 + 13 * 11 * 16 + 4 * 46 * 16 + 36 * 16 = 5920 /\
   32 + 4 * 16 + 13 * 12 * 16 + 3 * 46 * 16 + 32 * 16 = 5312 /\
   32 + 5 * 16 + 14 * 11 * 16 + 4 * 35 * 16 + 34 * 16 = 5360 /\
   (2 EXP 15 - 2) * 16 + 32 = 512 * 1024 /\
   (2 EXP 16 - 2) * 16 + 32 = 1024 * 1024 /\
   (2 EXP 14 - 2) * 16 + 32 = 256 * 1024 /\
   36 + 13 * 10 = 166 /\ 166 <= 256 /\
   32 + 13 * 11 = 175 /\ 175 <= 256 /\
   34 + 14 * 10 = 174 /\ 174 <= 256 /\
   6 + 6 + 6 + 6 + 6 + 6 + 5 + 5 = 46 /\ 46 + 8 = 54 /\ 54 < 2 * (46 - 1) /\
   5 * 7 = 35 /\ 35 + 7 = 42 /\ 42 < 2 * (35 - 1) /\
   4 + 3 + 3 + 3 = 13 /\ 13 + 4 = 17 /\ 17 < 2 * (13 - 1) /\
   4 + 4 + 3 + 3 = 14 /\ 14 + 4 = 18 /\ 18 < 2 * (14 - 1)`,
  CONV_TAC NUM_REDUCE_CONV);;

(* Section 2: BLAKE3 Flag Separation & All-8 Counter Packers (0x3..0xA) *)
let FLAG_SEPARATION_0X67 = prove
 (`16 + 1 + 2 + 8 = 27 /\
   (27 DIV 16) MOD 2 = 1 /\
   (27 DIV 4) MOD 2 = 0 /\
   (27 DIV 32) MOD 2 = 0 /\
   (27 DIV 64) MOD 2 = 0 /\
   (!f. (f DIV 16) MOD 2 = 0 ==> ~(f = 27))`,
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV;
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NUM_REDUCE_CONV]]]]]);;

let PACK_DOM = new_definition `PACK_DOM dom body = dom * 2 EXP 54 + body`;;

let PACK_DOM_RANGE_AND_V13 = prove
 (`!dom body.
     3 <= dom /\ dom <= 10 /\ body < 2 EXP 54
     ==> PACK_DOM dom body < 2 EXP 58 /\
         64 * PACK_DOM dom body < 2 EXP 64 /\
         3 * 2 EXP 22 <= PACK_DOM dom body DIV 2 EXP 32 /\
         PACK_DOM dom body DIV 2 EXP 54 = dom`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ARITH_TAC);;

let PACK_DOM_PAIRWISE_DISJOINT = prove
 (`!d1 d2 b1 b2.
     b1 < 2 EXP 54 /\ b2 < 2 EXP 54 /\ ~(d1 = d2)
     ==> ~(PACK_DOM d1 b1 = PACK_DOM d2 b2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ARITH_TAC);;

let OUTER_CHUNK_COUNTER_DISJOINT = prove
 (`!c dom body.
     c < 2 EXP 48 /\ 3 <= dom ==> ~(c = PACK_DOM dom body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ARITH_TAC);;

(* Exact 8 internal m=0 counter packers matching blincs_0x67_ref.py bit-for-bit *)
let PACK_WOTS_CHAIN = new_definition
 `PACK_WOTS_CHAIN l g c s = PACK_DOM 3 (l * 2 EXP 46 + g * 2 EXP 10 + c * 2 EXP 4 + s)`;;
let PACK_FORS_LEAF = new_definition
 `PACK_FORS_LEAF J j f = PACK_DOM 4 (J * 2 EXP 15 + j * 2 EXP 11 + f)`;;
let PACK_FORS_NODE = new_definition
 `PACK_FORS_NODE J j h s = PACK_DOM 5 (J * 2 EXP 16 + j * 2 EXP 12 + h * 2 + s)`;;
let PACK_HT_NODE = new_definition
 `PACK_HT_NODE l h_ell t u s = PACK_DOM 6 (l * 2 EXP 37 + (t * 2 EXP h_ell + u) * 2 + s)`;;
let PACK_FORS_ROOT = new_definition
 `PACK_FORS_ROOT J p n s = PACK_DOM 7 (J * 2 EXP 8 + p * 2 EXP 7 + n * 2 EXP 4 + s)`;;
let PACK_WOTS_PRF = new_definition
 `PACK_WOTS_PRF l g c = PACK_DOM 8 (l * 2 EXP 42 + g * 2 EXP 6 + c)`;;
let PACK_FORS_PRF = new_definition
 `PACK_FORS_PRF J j f = PACK_DOM 9 (J * 2 EXP 15 + j * 2 EXP 11 + f)`;;
let PACK_WOTS_OTK = new_definition
 `PACK_WOTS_OTK l g p n s = PACK_DOM 10 (l * 2 EXP 46 + g * 2 EXP 8 + p * 2 EXP 7 + n * 2 EXP 4 + s)`;;

let PACK_PAIR_INJ = prove
 (`!b q1 q2 r1 r2.
     r1 < b /\ r2 < b /\ q1 * b + r1 = q2 * b + r2 ==> q1 = q2 /\ r1 = r2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(q1 * b + r1) DIV b = (q2 * b + r2) DIV b /\
                (q1 * b + r1) MOD b = (q2 * b + r2) MOD b` MP_TAC THENL
  [ASM_REWRITE_TAC[];
   ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT; ADD_CLAUSES]]);;

let PACK_WOTS_CHAIN_INJ = prove
 (`!l1 l2 g1 g2 c1 c2 s1 s2.
     g1 < 2 EXP 36 /\ g2 < 2 EXP 36 /\ c1 < 64 /\ c2 < 64 /\ s1 < 16 /\ s2 < 16 /\
     PACK_WOTS_CHAIN l1 g1 c1 s1 = PACK_WOTS_CHAIN l2 g2 c2 s2
     ==> l1 = l2 /\ g1 = g2 /\ c1 = c2 /\ s1 = s2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_WOTS_CHAIN; PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `l1:num = l2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `g1:num = g2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c1:num = c2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let PACK_FORS_LEAF_INJ = prove
 (`!J1 J2 j1 j2 f1 f2.
     j1 < 16 /\ j2 < 16 /\ f1 < 2 EXP 11 /\ f2 < 2 EXP 11 /\
     PACK_FORS_LEAF J1 j1 f1 = PACK_FORS_LEAF J2 j2 f2
     ==> J1 = J2 /\ j1 = j2 /\ f1 = f2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_FORS_LEAF; PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `J1:num = J2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `j1:num = j2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let PACK_FORS_NODE_INJ = prove
 (`!J1 J2 j1 j2 h1 h2 s1 s2.
     j1 < 16 /\ j2 < 16 /\ h1 < 2 EXP 11 /\ h2 < 2 EXP 11 /\ s1 < 2 /\ s2 < 2 /\
     PACK_FORS_NODE J1 j1 h1 s1 = PACK_FORS_NODE J2 j2 h2 s2
     ==> J1 = J2 /\ j1 = j2 /\ h1 = h2 /\ s1 = s2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_FORS_NODE; PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `J1:num = J2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `j1:num = j2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `h1:num = h2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let PACK_HT_NODE_INJ = prove
 (`!h_ell l1 l2 t1 t2 u1 u2 s1 s2.
     u1 < 2 EXP h_ell /\ u2 < 2 EXP h_ell /\
     t1 * 2 EXP h_ell + u1 < 2 EXP 36 /\ t2 * 2 EXP h_ell + u2 < 2 EXP 36 /\
     s1 < 2 /\ s2 < 2 /\
     PACK_HT_NODE l1 h_ell t1 u1 s1 = PACK_HT_NODE l2 h_ell t2 u2 s2
     ==> l1 = l2 /\ t1 = t2 /\ u1 = u2 /\ s1 = s2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_HT_NODE; PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV (CHANGED_CONV (fun tm ->
    if is_comb tm && fst (dest_const (fst (strip_comb tm))) = "EXP" && is_numeral (rand tm)
    then NUM_REDUCE_CONV tm else failwith "skip"))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `l1:num = l2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t1 * 2 EXP h_ell + u1 = t2 * 2 EXP h_ell + u2` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s1:num = s2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PACK_PAIR_INJ THEN EXISTS_TAC `2 EXP h_ell` THEN ASM_REWRITE_TAC[]);;

let PACK_FORS_ROOT_INJ = prove
 (`!J1 J2 p1 p2 n1 n2 s1 s2.
     p1 < 2 /\ p2 < 2 /\ n1 < 8 /\ n2 < 8 /\ s1 < 16 /\ s2 < 16 /\
     PACK_FORS_ROOT J1 p1 n1 s1 = PACK_FORS_ROOT J2 p2 n2 s2
     ==> J1 = J2 /\ p1 = p2 /\ n1 = n2 /\ s1 = s2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_FORS_ROOT; PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `J1:num = J2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p1:num = p2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n1:num = n2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let PACK_WOTS_PRF_INJ = prove
 (`!l1 l2 g1 g2 c1 c2.
     g1 < 2 EXP 36 /\ g2 < 2 EXP 36 /\ c1 < 64 /\ c2 < 64 /\
     PACK_WOTS_PRF l1 g1 c1 = PACK_WOTS_PRF l2 g2 c2
     ==> l1 = l2 /\ g1 = g2 /\ c1 = c2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_WOTS_PRF; PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `l1:num = l2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `g1:num = g2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let PACK_FORS_PRF_INJ = prove
 (`!J1 J2 j1 j2 f1 f2.
     j1 < 16 /\ j2 < 16 /\ f1 < 2 EXP 11 /\ f2 < 2 EXP 11 /\
     PACK_FORS_PRF J1 j1 f1 = PACK_FORS_PRF J2 j2 f2
     ==> J1 = J2 /\ j1 = j2 /\ f1 = f2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_FORS_PRF; PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `J1:num = J2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `j1:num = j2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let PACK_WOTS_OTK_INJ = prove
 (`!l1 l2 g1 g2 p1 p2 n1 n2 s1 s2.
     g1 < 2 EXP 36 /\ g2 < 2 EXP 36 /\ p1 < 2 /\ p2 < 2 /\ n1 < 8 /\ n2 < 8 /\
     s1 < 16 /\ s2 < 16 /\
     PACK_WOTS_OTK l1 g1 p1 n1 s1 = PACK_WOTS_OTK l2 g2 p2 n2 s2
     ==> l1 = l2 /\ g1 = g2 /\ p1 = p2 /\ n1 = n2 /\ s1 = s2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PACK_WOTS_OTK; PACK_DOM] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `l1:num = l2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `g1:num = g2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p1:num = p2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n1:num = n2` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* Section 3: Constructive 2-Phase simd_fold_m0 Honest SM-TCR Extractor *)
let M0_FOLD = define
 `(M0_FOLD (hf:num->A->A->A) s acc [] = acc) /\
  (M0_FOLD hf s acc (CONS x xs) = M0_FOLD hf (SUC s) (hf s acc x) xs)`;;

let M0_FOLD_STATE = define
 `(M0_FOLD_STATE (hf:num->A->A->A) s a [] idx = a) /\
  (M0_FOLD_STATE hf s a (CONS x xs) 0 = a) /\
  (M0_FOLD_STATE hf s a (CONS x xs) (SUC idx) = M0_FOLD_STATE hf (SUC s) (hf s a x) xs idx)`;;

(* Honest Target-Collision-Resistance: forged (uAdv, yAdv) collides specifically with the
   HONEST accumulator state M0_FOLD_STATE hf s aHon xs idx and HONEST input EL idx xs! *)
let M0_FOLD_HONEST_TCR = prove
 (`!hf:num->A->A->A. !xs ys s aHon aAdv.
     LENGTH xs = LENGTH ys /\ (~(aAdv = aHon) \/ ~(ys = xs)) /\
     M0_FOLD hf s aAdv ys = M0_FOLD hf s aHon xs
     ==> ?idx uAdv yAdv.
           idx < LENGTH xs /\
           (~(uAdv = M0_FOLD_STATE hf s aHon xs idx) \/ ~(yAdv = EL idx xs)) /\
           hf (s + idx) uAdv yAdv = hf (s + idx) (M0_FOLD_STATE hf s aHon xs idx) (EL idx xs)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC; M0_FOLD] THEN MESON_TAC[];
   LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; NOT_SUC];
    REWRITE_TAC[LENGTH; SUC_INJ; M0_FOLD; CONS_11] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_CASES_TAC `(hf:num->A->A->A) s aAdv h' = hf s aHon h` THENL
    [ASM_CASES_TAC `~(aAdv:A = aHon) \/ ~(h':A = h)` THENL
     [MAP_EVERY EXISTS_TAC [`0`; `aAdv:A`; `h':A`] THEN
      ASM_REWRITE_TAC[LT_0; M0_FOLD_STATE; EL; HD; ADD_CLAUSES];
      FIRST_X_ASSUM (MP_TAC o SPECL [`t':A list`; `SUC s`; `(hf:num->A->A->A) s aHon h`; `(hf:num->A->A->A) s aAdv h'`]) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`SUC i`; `u:A`; `v:A`] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ADD_CLAUSES]) THEN
      ASM_REWRITE_TAC[LT_SUC; M0_FOLD_STATE; EL; TL; ADD_CLAUSES]];
     FIRST_X_ASSUM (MP_TAC o SPECL [`t':A list`; `SUC s`; `(hf:num->A->A->A) s aHon h`; `(hf:num->A->A->A) s aAdv h'`]) THEN
     ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
     DISCH_THEN (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))) THEN
     MAP_EVERY EXISTS_TAC [`SUC i`; `u:A`; `v:A`] THEN
     RULE_ASSUM_TAC (REWRITE_RULE[ADD_CLAUSES]) THEN
     ASM_REWRITE_TAC[LT_SUC; M0_FOLD_STATE; EL; TL; ADD_CLAUSES]]]]);;

let SIMD_LANE_OUTS = define
 `(SIMD_LANE_OUTS (hf:num->num->num->A->A->A) pk li [] = []) /\
  (SIMD_LANE_OUTS hf pk li (CONS l ls) =
     CONS (M0_FOLD (hf 0 li) 0 pk l) (SIMD_LANE_OUTS hf pk (SUC li) ls))`;;

let SIMD_LANE_OUTS_LEN = prove
 (`!hf:num->num->num->A->A->A. !pk ls li.
     LENGTH (SIMD_LANE_OUTS hf pk li ls) = LENGTH ls`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[SIMD_LANE_OUTS; LENGTH] THEN ASM_REWRITE_TAC[]);;

let SIMD_FOLD_2PHASE = new_definition
 `SIMD_FOLD_2PHASE (hf:num->num->num->A->A->A) pk lanes =
    M0_FOLD (hf 1 0) 0 pk (SIMD_LANE_OUTS hf pk 0 lanes)`;;

let SAME_SHAPE = define
 `(SAME_SHAPE [] [] = T) /\
  (SAME_SHAPE [] (CONS y ys) = F) /\
  (SAME_SHAPE (CONS x xs) [] = F) /\
  (SAME_SHAPE (CONS x xs) (CONS y ys) = (LENGTH x = LENGTH y /\ SAME_SHAPE xs ys))`;;

let SAME_SHAPE_LEN = prove
 (`!hs as:(A list) list. SAME_SHAPE hs as ==> LENGTH hs = LENGTH as`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[SAME_SHAPE; LENGTH; SUC_INJ] THEN ASM_MESON_TAC[]);;

let PHASE0_DIFF_LANE_TCR = prove
 (`!hf:num->num->num->A->A->A. !pk hs as li.
     SAME_SHAPE hs as /\ ~(as = hs) /\
     SIMD_LANE_OUTS hf pk li as = SIMD_LANE_OUTS hf pk li hs
     ==> ?lj lHon idx uAdv yAdv.
           lj < LENGTH hs /\ lHon = EL lj hs /\ idx < LENGTH lHon /\
           (~(uAdv = M0_FOLD_STATE (hf 0 (li + lj)) 0 pk lHon idx) \/ ~(yAdv = EL idx lHon)) /\
           hf 0 (li + lj) idx uAdv yAdv =
             hf 0 (li + lj) idx (M0_FOLD_STATE (hf 0 (li + lj)) 0 pk lHon idx) (EL idx lHon)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
  [GEN_TAC THEN DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `h':A list` (X_CHOOSE_THEN `t':(A list) list` SUBST1_TAC))
     (ISPEC `as:(A list) list` list_CASES) THEN
   REWRITE_TAC[SAME_SHAPE];
   GEN_TAC THEN DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `h':A list` (X_CHOOSE_THEN `t':(A list) list` SUBST1_TAC))
     (ISPEC `as:(A list) list` list_CASES) THENL
   [REWRITE_TAC[SAME_SHAPE];
    REWRITE_TAC[SAME_SHAPE; SIMD_LANE_OUTS; CONS_11; LENGTH] THEN
    GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
                 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    ASM_CASES_TAC `~(h':A list = h)` THENL
    [MP_TAC (ISPECL [`(hf:num->num->num->A->A->A) 0 li`; `h:A list`; `h':A list`; `0`; `pk:A`; `pk:A`]
                    M0_FOLD_HONEST_TCR) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN (X_CHOOSE_THEN `idx:num` (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))) THEN
     MAP_EVERY EXISTS_TAC [`0`; `h:A list`; `idx:num`; `u:A`; `v:A`] THEN
     RULE_ASSUM_TAC (REWRITE_RULE[ADD_CLAUSES]) THEN
     ASM_REWRITE_TAC[LT_0; EL; HD; ADD_CLAUSES];
     FIRST_X_ASSUM (MP_TAC o SPECL [`t':(A list) list`; `SUC li`]) THEN
     ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
     DISCH_THEN (X_CHOOSE_THEN `lj:num` (X_CHOOSE_THEN `lH:A list`
       (X_CHOOSE_THEN `idx:num` (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))))) THEN
     MAP_EVERY EXISTS_TAC [`SUC lj`; `lH:A list`; `idx:num`; `u:A`; `v:A`] THEN
     RULE_ASSUM_TAC (REWRITE_RULE[ADD_CLAUSES]) THEN
     REWRITE_TAC[LT_SUC; EL; TL; ADD_CLAUSES] THEN ASM_MESON_TAC[]]]]);;

let SIMD_FOLD_2PHASE_HONEST_TCR = prove
 (`!hf:num->num->num->A->A->A. !pk hon adv.
     SAME_SHAPE hon adv /\ ~(adv = hon) /\
     SIMD_FOLD_2PHASE hf pk adv = SIMD_FOLD_2PHASE hf pk hon
     ==> (?idx uAdv yAdv.
            idx < LENGTH (SIMD_LANE_OUTS hf pk 0 hon) /\
            (~(uAdv = M0_FOLD_STATE (hf 1 0) 0 pk (SIMD_LANE_OUTS hf pk 0 hon) idx) \/
             ~(yAdv = EL idx (SIMD_LANE_OUTS hf pk 0 hon))) /\
            hf 1 0 idx uAdv yAdv =
              hf 1 0 idx (M0_FOLD_STATE (hf 1 0) 0 pk (SIMD_LANE_OUTS hf pk 0 hon) idx)
                         (EL idx (SIMD_LANE_OUTS hf pk 0 hon))) \/
         (?li lHon idx uAdv yAdv.
            li < LENGTH hon /\ lHon = EL li hon /\ idx < LENGTH lHon /\
            (~(uAdv = M0_FOLD_STATE (hf 0 li) 0 pk lHon idx) \/ ~(yAdv = EL idx lHon)) /\
            hf 0 li idx uAdv yAdv =
              hf 0 li idx (M0_FOLD_STATE (hf 0 li) 0 pk lHon idx) (EL idx lHon))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SIMD_FOLD_2PHASE] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_CASES_TAC `~(SIMD_LANE_OUTS (hf:num->num->num->A->A->A) pk 0 adv =
                   SIMD_LANE_OUTS hf pk 0 hon)` THENL
  [DISJ1_TAC THEN
   MP_TAC (ISPECL [`(hf:num->num->num->A->A->A) 1 0`;
                   `SIMD_LANE_OUTS (hf:num->num->num->A->A->A) pk 0 hon`;
                   `SIMD_LANE_OUTS (hf:num->num->num->A->A->A) pk 0 adv`;
                   `0`; `pk:A`; `pk:A`] M0_FOLD_HONEST_TCR) THEN
   ANTS_TAC THENL
   [ASM_SIMP_TAC[SIMD_LANE_OUTS_LEN; SAME_SHAPE_LEN];
    REWRITE_TAC[ADD_CLAUSES]];
   DISJ2_TAC THEN
   MP_TAC (ISPECL [`hf:num->num->num->A->A->A`; `pk:A`; `hon:(A list) list`;
                   `adv:(A list) list`; `0`] PHASE0_DIFF_LANE_TCR) THEN
   ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[ADD_CLAUSES]]]);;

(* Section 4: Exact top_mid Merkle-Path Split Equivalence *)
let MERKLE_STEP = new_definition
 `MERKLE_STEP (H:num->A->A->A) pos cur sib =
    if pos MOD 2 = 0 then H (pos DIV 2) cur sib else H (pos DIV 2) sib cur`;;

let MERKLE_RANGE = define
 `(MERKLE_RANGE (H:num->A->A->A) pos cur [] = cur) /\
  (MERKLE_RANGE H pos cur (CONS s auth) =
     MERKLE_RANGE H (pos DIV 2) (MERKLE_STEP H pos cur s) auth)`;;

let MERKLE_RANGE_APPEND = prove
 (`!H:num->A->A->A. !a1 a2 pos cur.
     MERKLE_RANGE H pos cur (APPEND a1 a2) =
     MERKLE_RANGE H (pos DIV 2 EXP LENGTH a1) (MERKLE_RANGE H pos cur a1) a2`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [REWRITE_TAC[APPEND; LENGTH; EXP; DIV_1; MERKLE_RANGE];
   REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; LENGTH; EXP; MERKLE_RANGE] THEN
   ASM_REWRITE_TAC[DIV_DIV; MULT_SYM]]);;

let MERKLE_RANGE_SPLIT_IFF = prove
 (`!H:num->A->A->A. !pos leaf topMid root32 a1 a2.
     (MERKLE_RANGE H pos leaf a1 = topMid /\
      MERKLE_RANGE H (pos DIV 2 EXP LENGTH a1) topMid a2 = root32) <=>
     (MERKLE_RANGE H pos leaf (APPEND a1 a2) = root32 /\
      MERKLE_RANGE H pos leaf a1 = topMid)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MERKLE_RANGE_APPEND] THEN MESON_TAC[]);;

(* Section 5: Arithmetic Compositions of External drat-trim Bounds *)
let DRAT_COMPOSITION_ARITHMETIC_0X67 = prove
 (`38 + 30 + 30 + 30 = 128 /\
   38 + 30 + 30 + 24 = 122 /\
   46 + 30 + 30 + 30 = 136 /\
   46 + 30 + 30 + 24 = 130 /\
   37 + 30 + 30 + 30 = 127 /\
   37 + 30 + 30 + 35 = 132 /\
   2 * (23 + 18 + 18 + 18) = 154`,
  ARITH_TAC);;

let paper3_theorems = [
  ("PARAMS_0X67_EXACT", PARAMS_0X67_EXACT);
  ("FLAG_SEPARATION_0X67", FLAG_SEPARATION_0X67);
  ("PACK_DOM_RANGE_AND_V13", PACK_DOM_RANGE_AND_V13);
  ("PACK_DOM_PAIRWISE_DISJOINT", PACK_DOM_PAIRWISE_DISJOINT);
  ("OUTER_CHUNK_COUNTER_DISJOINT", OUTER_CHUNK_COUNTER_DISJOINT);
  ("PACK_WOTS_CHAIN_INJ", PACK_WOTS_CHAIN_INJ);
  ("PACK_FORS_LEAF_INJ", PACK_FORS_LEAF_INJ);
  ("PACK_FORS_NODE_INJ", PACK_FORS_NODE_INJ);
  ("PACK_HT_NODE_INJ", PACK_HT_NODE_INJ);
  ("PACK_FORS_ROOT_INJ", PACK_FORS_ROOT_INJ);
  ("PACK_WOTS_PRF_INJ", PACK_WOTS_PRF_INJ);
  ("PACK_FORS_PRF_INJ", PACK_FORS_PRF_INJ);
  ("PACK_WOTS_OTK_INJ", PACK_WOTS_OTK_INJ);
  ("M0_FOLD_HONEST_TCR", M0_FOLD_HONEST_TCR);
  ("SIMD_FOLD_2PHASE_HONEST_TCR", SIMD_FOLD_2PHASE_HONEST_TCR);
  ("MERKLE_RANGE_SPLIT_IFF", MERKLE_RANGE_SPLIT_IFF);
  ("DRAT_COMPOSITION_ARITHMETIC_0X67", DRAT_COMPOSITION_ARITHMETIC_0X67)
];;

let () =
  List.iter (fun (name, th) ->
    let hyps = hyp th in
    if hyps <> [] then failwith ("NON-EMPTY HYPOTHESES in " ^ name);
    Printf.printf "[HOL LIGHT 3.2.0 VERIFIED] %s (hyp=0)\n" name
  ) paper3_theorems;
  let axs = axioms () in
  Printf.printf "[HOL LIGHT 3.2.0 AXIOMS COUNT] %d (expected 3 standard: ETA_AX, SELECT_AX, INFINITY_AX)\n" (List.length axs);
  if List.length axs <> 3 then failwith "UNEXPECTED AXIOMS";
  Printf.printf "BLINCS-0x67 HOL LIGHT AUDIT PASSED: %d theorems, 3 standard axioms only.\n" (List.length paper3_theorems)
;;
