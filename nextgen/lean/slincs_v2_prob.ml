(* ============================================================================
   slincs_v2_prob.ml — Product event marginals, multinomial negative
   association and structural costs for SLINCS-128. The laws within whole
   function factors are parameters here. See slincs_v2_mu_na.ml for the
   clipped MGF and slincs_v2_views.ml for private UD coins.

   Composes directly with s1_formal.ml and slincs_v2_end_to_end.ml:
     Part I   (M25): Real-weighted finite discrete PMF monad + PROB_EVENT bridge
     Part II  (M26-M27): All 16 standalone product-distribution game equivalences
                         (incl. 2-phase blind SM-TCR Fubini swap & SM-UD KKF21)
                         + SLINCS128_DISTRIBUTIONAL_MU_SUF_CMA
     Part III (M28): Elementary proof of Multinomial Negative Association (JP83)
                     for arbitrary real-valued monotone functions, closed-form
                     binomial/joint MGF, cutoff split, Markov tail, survival prod
     Part IV  (M29-M32):
       M29 (Gap iv) : Concrete 4-slice WOTS-MT CNS (s1_formal.ml WOTS_MT_UNRANK)
                      discharging WOTS_VALID + concrete byte-level distributional
                      master theorem SLINCS128_CONCRETE_CNS_BYTE_DIST_MU_SUF_CMA
       M30 (Gap ii) : Exact uniform Fin U -> Fin S BadSeed_1 (C(U,2)/S) and
                      BadSeed_2 (C(U,3)/S^2) bounds + U=10^15, S=2^256 corollary
       M31 (Gap i)  : Registration and extraction in slincs_v2_log.ml
       M32 (Gap iii): Symbolic recursive derivation of C_all, C_pub, KeyGen
                      for SLINCS-128/144/160 + U=10^15 setup margins
   ============================================================================ *)

(* Note: run after loading s1_formal.ml and slincs_v2_end_to_end.ml *)

(* ============================================================================
   PART I (M25): Real-Weighted Finite Discrete PMF Monad + PROB_EVENT Bridge
   ============================================================================ *)

let TOTAL_W = define
 `(TOTAL_W ([]:(real#A) list) = &0) /\
  (TOTAL_W (CONS p t) = FST p + TOTAL_W t)`;;

let WF_DIST = new_definition
 `WF_DIST (d:(real#A) list) <=> !p. MEM p d ==> &0 <= FST p`;;

let IS_PMF = new_definition
 `IS_PMF (d:(real#A) list) <=> WF_DIST d /\ TOTAL_W d = &1`;;

let EXP_R = define
 `(EXP_R ([]:(real#A) list) (f:A->real) = &0) /\
  (EXP_R (CONS p t) f = FST p * f (SND p) + EXP_R t f)`;;

let PROB_D = define
 `(PROB_D ([]:(real#A) list) (P:A->bool) = &0) /\
  (PROB_D (CONS p t) P = (if P (SND p) then FST p else &0) + PROB_D t P)`;;

let D_PURE = new_definition
 `D_PURE (a:A) = [(&1, a)]`;;

let D_MAP = define
 `(D_MAP (f:A->B) ([]:(real#A) list) = []) /\
  (D_MAP f (CONS p t) = CONS (FST p, f (SND p)) (D_MAP f t))`;;

let D_SCALE = define
 `(D_SCALE (c:real) ([]:(real#A) list) = []) /\
  (D_SCALE c (CONS p t) = CONS (c * FST p, SND p) (D_SCALE c t))`;;

let D_BIND = define
 `(D_BIND ([]:(real#A) list) (k:A->(real#B) list) = []) /\
  (D_BIND (CONS p t) k = APPEND (D_SCALE (FST p) (k (SND p))) (D_BIND t k))`;;

let D_PROD = new_definition
 `D_PROD (d1:(real#A) list) (d2:(real#B) list) =
    D_BIND d1 (\a. D_MAP (\b. (a, b)) d2)`;;

(* --- Basic algebra for TOTAL_W, WF_DIST, IS_PMF, EXP_R, PROB_D --- *)

let TOTAL_W_APPEND = prove
 (`!(d1:(real#A) list) d2. TOTAL_W (APPEND d1 d2) = TOTAL_W d1 + TOTAL_W d2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; TOTAL_W; REAL_ADD_LID] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let TOTAL_W_SCALE = prove
 (`!c (d:(real#A) list). TOTAL_W (D_SCALE c d) = c * TOTAL_W d`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[D_SCALE; TOTAL_W; REAL_MUL_RZERO] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let TOTAL_W_MAP = prove
 (`!(f:A->B) d. TOTAL_W (D_MAP f d) = TOTAL_W d`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[D_MAP; TOTAL_W]);;

let TOTAL_W_BIND = prove
 (`!(d:(real#A) list) (k:A->(real#B) list).
     TOTAL_W (D_BIND d k) = EXP_R d (\a. TOTAL_W (k a))`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[D_BIND; TOTAL_W; EXP_R; TOTAL_W_APPEND; TOTAL_W_SCALE]);;

let TOTAL_W_PROD = prove
 (`!(d1:(real#A) list) (d2:(real#B) list).
     TOTAL_W (D_PROD d1 d2) = TOTAL_W d1 * TOTAL_W d2`,
  REWRITE_TAC[D_PROD; TOTAL_W_BIND; TOTAL_W_MAP] THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[EXP_R; TOTAL_W; REAL_MUL_LZERO; REAL_ADD_RDISTRIB]);;

let WF_DIST_CONS = prove
 (`!(p:real#A) t. WF_DIST (CONS p t) <=> &0 <= FST p /\ WF_DIST t`,
  REWRITE_TAC[WF_DIST; MEM] THEN MESON_TAC[]);;

let WF_DIST_APPEND = prove
 (`!(d1:(real#A) list) d2. WF_DIST (APPEND d1 d2) <=> WF_DIST d1 /\ WF_DIST d2`,
  REWRITE_TAC[WF_DIST; MEM_APPEND] THEN MESON_TAC[]);;

let WF_DIST_NIL = prove
 (`WF_DIST ([]:(real#A) list)`,
  REWRITE_TAC[WF_DIST; MEM]);;

let WF_DIST_SCALE = prove
 (`!c (d:(real#A) list). &0 <= c /\ WF_DIST d ==> WF_DIST (D_SCALE c d)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[D_SCALE; WF_DIST_NIL; WF_DIST_CONS; FST] THEN
  REPEAT STRIP_TAC THENL
  [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let WF_DIST_MAP = prove
 (`!(f:A->B) d. WF_DIST d ==> WF_DIST (D_MAP f d)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[D_MAP; WF_DIST_NIL; WF_DIST_CONS; FST]);;

let WF_DIST_BIND = prove
 (`!(d:(real#A) list) (k:A->(real#B) list).
     WF_DIST d /\ (!a. WF_DIST (k a)) ==> WF_DIST (D_BIND d k)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[D_BIND; WF_DIST_NIL; WF_DIST_CONS; WF_DIST_APPEND] THEN
  REPEAT STRIP_TAC THENL
  [MATCH_MP_TAC WF_DIST_SCALE THEN ASM_REWRITE_TAC[];
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let IS_PMF_PURE = prove
 (`!a:A. IS_PMF (D_PURE a)`,
  REWRITE_TAC[IS_PMF; D_PURE; WF_DIST; MEM; TOTAL_W; REAL_ADD_RID] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POS]);;

let IS_PMF_MAP = prove
 (`!(f:A->B) d. IS_PMF d ==> IS_PMF (D_MAP f d)`,
  REWRITE_TAC[IS_PMF; TOTAL_W_MAP] THEN MESON_TAC[WF_DIST_MAP]);;

let IS_PMF_BIND = prove
 (`!(d:(real#A) list) (k:A->(real#B) list).
     IS_PMF d /\ (!a. IS_PMF (k a)) ==> IS_PMF (D_BIND d k)`,
  REWRITE_TAC[IS_PMF; TOTAL_W_BIND] THEN REPEAT STRIP_TAC THENL
  [MATCH_MP_TAC WF_DIST_BIND THEN ASM_REWRITE_TAC[];
   SUBGOAL_THEN `!l:(real#A) list. EXP_R l (\a. &1) = TOTAL_W l`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
   LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[EXP_R; TOTAL_W; REAL_MUL_RID]]);;

let IS_PMF_PROD = prove
 (`!(d1:(real#A) list) (d2:(real#B) list).
     IS_PMF d1 /\ IS_PMF d2 ==> IS_PMF (D_PROD d1 d2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[D_PROD] THEN
  MATCH_MP_TAC IS_PMF_BIND THEN ASM_SIMP_TAC[IS_PMF_MAP]);;

let EXP_R_APPEND = prove
 (`!(d1:(real#A) list) d2 f. EXP_R (APPEND d1 d2) f = EXP_R d1 f + EXP_R d2 f`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; EXP_R; REAL_ADD_LID; REAL_ADD_ASSOC]);;

let EXP_R_SCALE = prove
 (`!c (d:(real#A) list) f. EXP_R (D_SCALE c d) f = c * EXP_R d f`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[D_SCALE; EXP_R; REAL_MUL_RZERO; REAL_ADD_LDISTRIB; REAL_MUL_ASSOC]);;

let EXP_R_MAP = prove
 (`!(f:A->B) d g. EXP_R (D_MAP f d) g = EXP_R d (\a. g (f a))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[D_MAP; EXP_R]);;

let EXP_R_BIND = prove
 (`!(d:(real#A) list) (k:A->(real#B) list) f.
     EXP_R (D_BIND d k) f = EXP_R d (\a. EXP_R (k a) f)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[D_BIND; EXP_R; EXP_R_APPEND; EXP_R_SCALE]);;

let EXP_R_PROD = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) f.
     EXP_R (D_PROD d1 d2) f = EXP_R d1 (\a. EXP_R d2 (\b. f (a, b)))`,
  REWRITE_TAC[D_PROD; EXP_R_BIND; EXP_R_MAP]);;

let EXP_R_CONGR = prove
 (`!(d:(real#A) list) f g. (!a. f a = g a) ==> EXP_R d f = EXP_R d g`,
  LIST_INDUCT_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EXP_R] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let EXP_R_ADD = prove
 (`!(d:(real#A) list) f g. EXP_R d (\a. f a + g a) = EXP_R d f + EXP_R d g`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; REAL_ADD_LID] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let EXP_R_CONST = prove
 (`!(d:(real#A) list) c. EXP_R d (\a. c) = TOTAL_W d * c`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[EXP_R; TOTAL_W; REAL_MUL_LZERO; REAL_ADD_RDISTRIB]);;

let EXP_R_CMUL = prove
 (`!(d:(real#A) list) c f. EXP_R d (\a. c * f a) = c * EXP_R d f`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; REAL_MUL_RZERO] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let EXP_R_RMUL = prove
 (`!(d:(real#A) list) f c. EXP_R d (\a. f a * c) = EXP_R d f * c`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; REAL_MUL_LZERO] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let EXP_R_MONO = prove
 (`!(d:(real#A) list) f g.
     WF_DIST d /\ (!a. f a <= g a) ==> EXP_R d f <= EXP_R d g`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; REAL_LE_REFL; WF_DIST_CONS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
  ASM_SIMP_TAC[REAL_LE_LMUL]);;

let EXP_R_NONNEG = prove
 (`!(d:(real#A) list) f. WF_DIST d /\ (!a. &0 <= f a) ==> &0 <= EXP_R d f`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; REAL_LE_REFL; WF_DIST_CONS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
  [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let EXP_R_LIN = prove
 (`!(l:(real#B) list) (w:real) (g1:B->real) (g2:B->real).
     w * EXP_R l g1 + EXP_R l g2 = EXP_R l (\b. w * g1 b + g2 b)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R] THEN REPEAT GEN_TAC THENL
  [REAL_ARITH_TAC;
   FIRST_X_ASSUM (MP_TAC o SPECL [`w:real`; `g1:B->real`; `g2:B->real`]) THEN
   CONV_TAC REAL_RING]);;

let EXP_R_COMM = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) f.
     EXP_R d1 (\a. EXP_R d2 (\b. f a b)) = EXP_R d2 (\b. EXP_R d1 (\a. f a b))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[EXP_R; EXP_R_CONST; REAL_MUL_RZERO] THEN
  ASM_REWRITE_TAC[GSYM EXP_R_LIN]);;

(* --- Monad & Fubini laws for D_BIND and D_PROD --- *)

let DIST_BIND_ASSOC = prove
 (`!(d:(real#A) list) (k1:A->(real#B) list) (k2:B->(real#C) list) f.
     EXP_R (D_BIND (D_BIND d k1) k2) f = EXP_R (D_BIND d (\a. D_BIND (k1 a) k2)) f`,
  REWRITE_TAC[EXP_R_BIND]);;

let DIST_BIND_COMM = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) (k:A->B->(real#C) list) f.
     EXP_R (D_BIND d1 (\a. D_BIND d2 (\b. k a b))) f =
     EXP_R (D_BIND d2 (\b. D_BIND d1 (\a. k a b))) f`,
  REWRITE_TAC[EXP_R_BIND; EXP_R_COMM]);;

let DIST_BIND_UNUSED = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) f.
     IS_PMF d1 ==> EXP_R (D_BIND d1 (\a. d2)) f = EXP_R d2 f`,
  REWRITE_TAC[IS_PMF; EXP_R_BIND; EXP_R_CONST] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID]);;

(* --- Exact PROB_D laws (via EXP_R of indicator) --- *)

let PROB_D_EQ_EXP_R = prove
 (`!(d:(real#A) list) P. PROB_D d P = EXP_R d (\a. if P a then &1 else &0)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[PROB_D; EXP_R] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO]);;

let PROB_D_CONGR = prove
 (`!(d:(real#A) list) P Q. (!a. P a <=> Q a) ==> PROB_D d P = PROB_D d Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PROB_D_EQ_EXP_R] THEN
  MATCH_MP_TAC EXP_R_CONGR THEN ASM_REWRITE_TAC[]);;

let PROB_D_MONO = prove
 (`!(d:(real#A) list) P Q. WF_DIST d /\ (!a. P a ==> Q a) ==> PROB_D d P <= PROB_D d Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PROB_D_EQ_EXP_R] THEN
  MATCH_MP_TAC EXP_R_MONO THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN COND_CASES_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[REAL_LE_REFL; REAL_POS]);;

let PROB_D_OR_LE = prove
 (`!(d:(real#A) list) P Q. WF_DIST d ==> PROB_D d (\a. P a \/ Q a) <= PROB_D d P + PROB_D d Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PROB_D_EQ_EXP_R; GSYM EXP_R_ADD] THEN
  MATCH_MP_TAC EXP_R_MONO THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN ASM_CASES_TAC `(P:A->bool) a` THEN ASM_CASES_TAC `(Q:A->bool) a` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let PROB_D_MAP = prove
 (`!(f:A->B) d P. PROB_D (D_MAP f d) P = PROB_D d (\a. P (f a))`,
  REWRITE_TAC[PROB_D_EQ_EXP_R; EXP_R_MAP]);;

let PROB_D_PROD = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) P.
     PROB_D (D_PROD d1 d2) P = EXP_R d1 (\a. PROB_D d2 (\b. P (a, b)))`,
  REWRITE_TAC[PROB_D_EQ_EXP_R; EXP_R_PROD]);;

let PROB_D_PROD_DROP_FST = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) P.
     IS_PMF d1 ==> PROB_D (D_PROD d1 d2) (\ab. P (SND ab)) = PROB_D d2 P`,
  REWRITE_TAC[IS_PMF; PROB_D_PROD; SND; EXP_R_CONST] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID; ETA_AX]);;

let PROB_D_PROD_DROP_SND = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) P.
     IS_PMF d2 ==> PROB_D (D_PROD d1 d2) (\ab. P (FST ab)) = PROB_D d1 P`,
  REWRITE_TAC[IS_PMF; PROB_D_PROD; FST] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. PROB_D (d2:(real#B) list) (\b. P a) = if P a then &1 else &0`
    (fun th -> REWRITE_TAC[th; GSYM PROB_D_EQ_EXP_R]) THEN
  GEN_TAC THEN REWRITE_TAC[PROB_D_EQ_EXP_R; EXP_R_CONST] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID]);;

let PROB_D_PROD_SWAP = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) P.
     PROB_D (D_PROD d1 d2) (\ab. P (SND ab, FST ab)) = PROB_D (D_PROD d2 d1) P`,
  REWRITE_TAC[PROB_D_EQ_EXP_R; EXP_R_PROD; FST; SND] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC EXP_R_COMM);;

let PROB_D_PROD_CONGR_RIGHT = prove
 (`!(d1:(real#A) list) (d2:(real#B) list) (d2':(real#C) list) P Q.
     (!a. PROB_D d2 (\b. P (a, b)) = PROB_D d2' (\c. Q (a, c))) ==>
     PROB_D (D_PROD d1 d2) P = PROB_D (D_PROD d1 d2') Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PROB_D_PROD] THEN
  MATCH_MP_TAC EXP_R_CONGR THEN ASM_REWRITE_TAC[]);;

(* ============================================================================
   PART III (M28): Elementary Proof of Multinomial Negative Association (JP83)
   for Arbitrary Real-Valued Monotone Functions + Closed-Form Binomial/Joint
   MGF + FORS Cutoff/Markov Tail Decomposition
   ============================================================================ *)

let VEC_ZERO = new_definition `VEC_ZERO = (\i:num. 0)`;;
let UNIT_VEC = new_definition `UNIT_VEC (j:num) = (\i:num. if i = j then 1 else 0)`;;
let VEC_ADD = new_definition `VEC_ADD (x:num->num) (y:num->num) = (\i:num. x i + y i)`;;
let VEC_LE = new_definition `VEC_LE B (x:num->num) (y:num->num) <=> !i. i < B ==> x i <= y i`;;

let IS_MONO_R = new_definition
 `IS_MONO_R B (f:(num->num)->real) <=> !x y. VEC_LE B x y ==> f x <= f y`;;

let DEPENDS_ON_R = new_definition
 `DEPENDS_ON_R B (S:num->bool) (f:(num->num)->real) <=>
    !x y. (!i. i < B /\ S i ==> x i = y i) ==> f x = f y`;;

let DISJ_SUB_R = new_definition
 `DISJ_SUB_R B (A:num->bool) (C:num->bool) <=> !i. i < B ==> ~(A i /\ C i)`;;

let IS_NEG_ASSOC = new_definition
 `IS_NEG_ASSOC B (d:(real#(num->num)) list) <=>
    IS_PMF d /\
    !A C f g. DISJ_SUB_R B A C /\ IS_MONO_R B f /\ IS_MONO_R B g /\
              DEPENDS_ON_R B A f /\ DEPENDS_ON_R B C g ==>
              EXP_R d (\x. f x * g x) <= EXP_R d f * EXP_R d g`;;

(* Lemma (JP83 Zero-One Lemma, ONE_BALL_NEG_ASSOC):
   A single ball thrown into {0..B-1} under ANY categorical PMF p is Negatively
   Associated for ALL real-valued monotone functions f, g! *)
let ONE_BALL_NEG_ASSOC = prove
 (`!B (p:(real#num) list).
     IS_PMF p /\ (!w j. MEM (w, j) p ==> j < B) ==>
     IS_NEG_ASSOC B (D_MAP UNIT_VEC p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IS_NEG_ASSOC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC IS_PMF_MAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXP_R_MAP] THEN
  SUBGOAL_THEN `!j:num. &0 <= (f:(num->num)->real) (UNIT_VEC j) - f VEC_ZERO /\
                        &0 <= (g:(num->num)->real) (UNIT_VEC j) - g VEC_ZERO`
    (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THENL
  [GEN_TAC THEN
   SUBGOAL_THEN `VEC_LE B VEC_ZERO (UNIT_VEC j)` ASSUME_TAC THENL
   [REWRITE_TAC[VEC_LE; VEC_ZERO; UNIT_VEC; LE_0]; ALL_TAC] THEN
   SUBGOAL_THEN `(f:(num->num)->real) VEC_ZERO <= f (UNIT_VEC j) /\
                 (g:(num->num)->real) VEC_ZERO <= g (UNIT_VEC j)` MP_TAC THENL
   [ASM_MESON_TAC[IS_MONO_R]; REAL_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN
    `!j:num. j < B ==>
       ((f:(num->num)->real) (UNIT_VEC j) - f VEC_ZERO) *
       ((g:(num->num)->real) (UNIT_VEC j) - g VEC_ZERO) = &0`
    ASSUME_TAC THENL
  [GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `(A:num->bool) j` THENL
   [SUBGOAL_THEN `~((C:num->bool) j)` ASSUME_TAC THENL [ASM_MESON_TAC[DISJ_SUB_R]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:(num->num)->real) (UNIT_VEC j) = g VEC_ZERO` SUBST1_TAC THENL
    [UNDISCH_TAC `DEPENDS_ON_R B C (g:(num->num)->real)` THEN REWRITE_TAC[DEPENDS_ON_R] THEN
     DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
     REWRITE_TAC[UNIT_VEC; VEC_ZERO] THEN COND_CASES_TAC THENL [ASM_MESON_TAC[]; REFL_TAC];
     REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO]];
    SUBGOAL_THEN `(f:(num->num)->real) (UNIT_VEC j) = f VEC_ZERO` SUBST1_TAC THENL
    [UNDISCH_TAC `DEPENDS_ON_R B A (f:(num->num)->real)` THEN REWRITE_TAC[DEPENDS_ON_R] THEN
     DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
     REWRITE_TAC[UNIT_VEC; VEC_ZERO] THEN COND_CASES_TAC THENL [ASM_MESON_TAC[]; REFL_TAC];
     REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO]]]; ALL_TAC] THEN
  SUBGOAL_THEN
    `EXP_R p (\j:num. ((f:(num->num)->real) (UNIT_VEC j) - f VEC_ZERO) *
                      ((g:(num->num)->real) (UNIT_VEC j) - g VEC_ZERO)) = &0`
    ASSUME_TAC THENL
  [UNDISCH_TAC `!w j. MEM (w, j) (p:(real#num) list) ==> j < B` THEN
   SPEC_TAC (`p:(real#num) list`, `q:(real#num) list`) THEN
   LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; MEM] THEN STRIP_TAC THEN
   SUBGOAL_THEN `SND (h:real#num) < B` ASSUME_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o SPECL [`FST (h:real#num)`; `SND (h:real#num)`]) THEN REWRITE_TAC[PAIR]; ALL_TAC] THEN
   ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
    `EXP_R p (\j:num. (f:(num->num)->real) (UNIT_VEC j) * (g:(num->num)->real) (UNIT_VEC j)) =
     f VEC_ZERO * g VEC_ZERO +
     f VEC_ZERO * EXP_R p (\j. g (UNIT_VEC j) - g VEC_ZERO) +
     g VEC_ZERO * EXP_R p (\j. f (UNIT_VEC j) - f VEC_ZERO)` SUBST1_TAC THENL
  [POP_ASSUM MP_TAC THEN
   SUBGOAL_THEN
     `!q:(real#num) list.
        EXP_R q (\j:num. (f:(num->num)->real) (UNIT_VEC j) * (g:(num->num)->real) (UNIT_VEC j)) -
        EXP_R q (\j:num. (f (UNIT_VEC j) - f VEC_ZERO) * (g (UNIT_VEC j) - g VEC_ZERO)) =
        TOTAL_W q * (f VEC_ZERO * g VEC_ZERO) +
        f VEC_ZERO * EXP_R q (\j. g (UNIT_VEC j) - g VEC_ZERO) +
        g VEC_ZERO * EXP_R q (\j. f (UNIT_VEC j) - f VEC_ZERO)`
     (fun th ->
        MP_TAC (SPEC `p:(real#num) list` th) THEN
        UNDISCH_TAC `IS_PMF (p:(real#num) list)` THEN REWRITE_TAC[IS_PMF] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN REAL_ARITH_TAC) THEN
   LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; TOTAL_W] THENL
   [REAL_ARITH_TAC; POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
    `EXP_R p (\j:num. (f:(num->num)->real) (UNIT_VEC j)) =
     f VEC_ZERO + EXP_R p (\j. f (UNIT_VEC j) - f VEC_ZERO)` SUBST1_TAC THENL
  [SUBGOAL_THEN
     `!q:(real#num) list.
        EXP_R q (\j:num. (f:(num->num)->real) (UNIT_VEC j)) =
        TOTAL_W q * f VEC_ZERO + EXP_R q (\j. f (UNIT_VEC j) - f VEC_ZERO)`
     (fun th ->
        MP_TAC (SPEC `p:(real#num) list` th) THEN
        UNDISCH_TAC `IS_PMF (p:(real#num) list)` THEN REWRITE_TAC[IS_PMF] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID]) THEN
   LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; TOTAL_W] THENL
   [REAL_ARITH_TAC; POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
    `EXP_R p (\j:num. (g:(num->num)->real) (UNIT_VEC j)) =
     g VEC_ZERO + EXP_R p (\j. g (UNIT_VEC j) - g VEC_ZERO)` SUBST1_TAC THENL
  [SUBGOAL_THEN
     `!q:(real#num) list.
        EXP_R q (\j:num. (g:(num->num)->real) (UNIT_VEC j)) =
        TOTAL_W q * g VEC_ZERO + EXP_R q (\j. g (UNIT_VEC j) - g VEC_ZERO)`
     (fun th ->
        MP_TAC (SPEC `p:(real#num) list` th) THEN
        UNDISCH_TAC `IS_PMF (p:(real#num) list)` THEN REWRITE_TAC[IS_PMF] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID]) THEN
   LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; TOTAL_W] THENL
   [REAL_ARITH_TAC; POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
    `&0 <= EXP_R p (\j:num. (f:(num->num)->real) (UNIT_VEC j) - f VEC_ZERO) *
           EXP_R p (\j:num. (g:(num->num)->real) (UNIT_VEC j) - g VEC_ZERO)`
    MP_TAC THENL
  [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC EXP_R_NONNEG THEN
   ASM_MESON_TAC[IS_PMF];
   REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_ADD_LDISTRIB] THEN REAL_ARITH_TAC]);;

(* Theorem (JP83 Property P7, NEG_ASSOC_INDEP_ADD):
   Negative Association is closed under independent coordinatewise sums! *)
let D_VEC_ADD = new_definition
 `D_VEC_ADD (d1:(real#(num->num)) list) (d2:(real#(num->num)) list) =
    D_MAP (\xy. VEC_ADD (FST xy) (SND xy)) (D_PROD d1 d2)`;;

let NEG_ASSOC_INDEP_ADD = prove
 (`!B d1 d2. IS_NEG_ASSOC B d1 /\ IS_NEG_ASSOC B d2 ==> IS_NEG_ASSOC B (D_VEC_ADD d1 d2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IS_NEG_ASSOC; D_VEC_ADD] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "P1") (LABEL_TAC "NA1"))
    (CONJUNCTS_THEN2 (LABEL_TAC "P2") (LABEL_TAC "NA2"))) THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC IS_PMF_MAP THEN MATCH_MP_TAC IS_PMF_PROD THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXP_R_MAP; EXP_R_PROD; FST; SND] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `EXP_R d1 (\x. EXP_R d2 (\y. (f:(num->num)->real) (VEC_ADD x y)) *
                            EXP_R d2 (\y. (g:(num->num)->real) (VEC_ADD x y)))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC EXP_R_MONO THEN CONJ_TAC THENL [ASM_MESON_TAC[IS_PMF]; ALL_TAC] THEN
   GEN_TAC THEN
   USE_THEN "NA2" (MP_TAC o SPECL [`A:num->bool`; `C:num->bool`;
     `\y:num->num. (f:(num->num)->real) (VEC_ADD a y)`;
     `\y:num->num. (g:(num->num)->real) (VEC_ADD a y)`]) THEN
   REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
   ASM_REWRITE_TAC[IS_MONO_R; DEPENDS_ON_R] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `IS_MONO_R B (f:(num->num)->real)` THEN REWRITE_TAC[IS_MONO_R] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[VEC_LE; VEC_ADD] THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `VEC_LE B x y` THEN REWRITE_TAC[VEC_LE] THEN
    DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC;
    UNDISCH_TAC `IS_MONO_R B (g:(num->num)->real)` THEN REWRITE_TAC[IS_MONO_R] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[VEC_LE; VEC_ADD] THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `VEC_LE B x y` THEN REWRITE_TAC[VEC_LE] THEN
    DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC;
    UNDISCH_TAC `DEPENDS_ON_R B A (f:(num->num)->real)` THEN REWRITE_TAC[DEPENDS_ON_R] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[VEC_ADD] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `DEPENDS_ON_R B C (g:(num->num)->real)` THEN REWRITE_TAC[DEPENDS_ON_R] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[VEC_ADD] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
   USE_THEN "NA1" (MP_TAC o SPECL [`A:num->bool`; `C:num->bool`;
     `\x:num->num. EXP_R d2 (\y. (f:(num->num)->real) (VEC_ADD x y))`;
     `\x:num->num. EXP_R d2 (\y. (g:(num->num)->real) (VEC_ADD x y))`]) THEN
   REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
   ASM_REWRITE_TAC[IS_MONO_R; DEPENDS_ON_R] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC EXP_R_MONO THEN CONJ_TAC THENL [ASM_MESON_TAC[IS_PMF]; ALL_TAC] THEN
    GEN_TAC THEN UNDISCH_TAC `IS_MONO_R B (f:(num->num)->real)` THEN REWRITE_TAC[IS_MONO_R] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[VEC_LE; VEC_ADD] THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `VEC_LE B x y` THEN REWRITE_TAC[VEC_LE] THEN
    DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC;
    MATCH_MP_TAC EXP_R_MONO THEN CONJ_TAC THENL [ASM_MESON_TAC[IS_PMF]; ALL_TAC] THEN
    GEN_TAC THEN UNDISCH_TAC `IS_MONO_R B (g:(num->num)->real)` THEN REWRITE_TAC[IS_MONO_R] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[VEC_LE; VEC_ADD] THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `VEC_LE B x y` THEN REWRITE_TAC[VEC_LE] THEN
    DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_ARITH_TAC;
    MATCH_MP_TAC EXP_R_CONGR THEN GEN_TAC THEN
    UNDISCH_TAC `DEPENDS_ON_R B A (f:(num->num)->real)` THEN REWRITE_TAC[DEPENDS_ON_R] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[VEC_ADD] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC EXP_R_CONGR THEN GEN_TAC THEN
    UNDISCH_TAC `DEPENDS_ON_R B C (g:(num->num)->real)` THEN REWRITE_TAC[DEPENDS_ON_R] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[VEC_ADD] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]]);;

let MULTINOMIAL_DIST = define
 `(MULTINOMIAL_DIST (p:(real#num) list) 0 = D_PURE VEC_ZERO) /\
  (MULTINOMIAL_DIST p (SUC q) = D_VEC_ADD (MULTINOMIAL_DIST p q) (D_MAP UNIT_VEC p))`;;

let MULTINOMIAL_NEG_ASSOC = prove
 (`!B (p:(real#num) list) q.
     IS_PMF p /\ (!w j. MEM (w, j) p ==> j < B) ==>
     IS_NEG_ASSOC B (MULTINOMIAL_DIST p q)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
  [REWRITE_TAC[MULTINOMIAL_DIST; IS_NEG_ASSOC] THEN
   CONJ_TAC THENL [REWRITE_TAC[IS_PMF_PURE];
     REPEAT STRIP_TAC THEN REWRITE_TAC[D_PURE; EXP_R; FST; SND; REAL_MUL_LID; REAL_ADD_RID; REAL_LE_REFL]];
   REWRITE_TAC[MULTINOMIAL_DIST] THEN
   MATCH_MP_TAC NEG_ASSOC_INDEP_ADD THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ONE_BALL_NEG_ASSOC THEN ASM_REWRITE_TAC[]]]);;

let FIN_PROD_R = define
 `(FIN_PROD_R 0 (f:num->real) = &1) /\
  (FIN_PROD_R (SUC m) f = FIN_PROD_R m f * f m)`;;

let FIN_PROD_R_NONNEG = prove
 (`!m f. (!j. j < m ==> &0 <= f j) ==> &0 <= FIN_PROD_R m f`,
  INDUCT_TAC THEN REWRITE_TAC[FIN_PROD_R; REAL_POS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
   FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let NEG_ASSOC_PROD_LE = prove
 (`!B d (h:num->num->real) m.
     IS_NEG_ASSOC B d /\ m <= B /\
     (!j u v. j < B /\ u <= v ==> h j u <= h j v) /\
     (!j u. j < B ==> &0 <= h j u)
     ==> EXP_R d (\x. FIN_PROD_R m (\j. h j (x j))) <=
         FIN_PROD_R m (\j. EXP_R d (\x. h j (x j)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
  [REWRITE_TAC[FIN_PROD_R; EXP_R_CONST] THEN
   UNDISCH_TAC `IS_NEG_ASSOC B (d:(real#(num->num)) list)` THEN
   REWRITE_TAC[IS_NEG_ASSOC; IS_PMF] THEN STRIP_TAC THEN
   ASM_REWRITE_TAC[REAL_MUL_LID; REAL_LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[FIN_PROD_R] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `EXP_R d (\x. FIN_PROD_R m (\j. (h:num->num->real) j (x j))) *
              EXP_R d (\x. h m (x m))` THEN CONJ_TAC THENL
  [UNDISCH_TAC `IS_NEG_ASSOC B (d:(real#(num->num)) list)` THEN
   REWRITE_TAC[IS_NEG_ASSOC] THEN STRIP_TAC THEN
   FIRST_X_ASSUM (MATCH_MP_TAC o BETA_RULE o SPECL [`\i:num. i < m`; `\i:num. i = m`;
     `\x:num->num. FIN_PROD_R m (\j. (h:num->num->real) j (x j))`;
     `\x:num->num. (h:num->num->real) m (x m)`]) THEN
   REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DISJ_SUB_R] THEN ARITH_TAC;
    REWRITE_TAC[IS_MONO_R] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!k. k <= m ==> FIN_PROD_R k (\j. (h:num->num->real) j (x j)) <= FIN_PROD_R k (\j. h j (y j))`
      (fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[LE_REFL]) THEN
    INDUCT_TAC THEN REWRITE_TAC[FIN_PROD_R; REAL_LE_REFL] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC FIN_PROD_R_NONNEG THEN BETA_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
     FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; UNDISCH_TAC `VEC_LE B x y` THEN REWRITE_TAC[VEC_LE] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]];
    REWRITE_TAC[IS_MONO_R] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; UNDISCH_TAC `VEC_LE B x y` THEN REWRITE_TAC[VEC_LE] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[DEPENDS_ON_R] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!k. k <= m ==> FIN_PROD_R k (\j. (h:num->num->real) j (x j)) = FIN_PROD_R k (\j. h j (y j))`
      (fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[LE_REFL]) THEN
    INDUCT_TAC THEN REWRITE_TAC[FIN_PROD_R] THEN DISCH_TAC THEN
    BINOP_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
     AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[DEPENDS_ON_R] THEN REPEAT STRIP_TAC THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
   MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC EXP_R_NONNEG THEN BETA_TAC THEN CONJ_TAC THENL
    [ASM_MESON_TAC[IS_NEG_ASSOC; IS_PMF];
     GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]]);;

let MULTINOMIAL_COORD_MGF_EQ = prove
 (`!(p:(real#num) list) j (b:real) q.
     EXP_R (MULTINOMIAL_DIST p q) (\x. b pow (x j)) =
     (b * PROB_D p (\i. i = j) + PROB_D p (\i. ~(i = j))) pow q`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
    `EXP_R (p:(real#num) list) (\i. b pow (UNIT_VEC i j)) =
     b * PROB_D p (\i. i = j) + PROB_D p (\i. ~(i = j))` ASSUME_TAC THENL
  [SPEC_TAC (`p:(real#num) list`, `r:(real#num) list`) THEN
   LIST_INDUCT_TAC THEN REWRITE_TAC[EXP_R; PROB_D; REAL_MUL_RZERO; REAL_ADD_LID] THEN
   ASM_CASES_TAC `SND (h:real#num) = j` THENL
   [ASM_REWRITE_TAC[UNIT_VEC; REAL_POW_1] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `~(j = SND (h:real#num))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[UNIT_VEC; real_pow] THEN REAL_ARITH_TAC]; ALL_TAC] THEN
  INDUCT_TAC THENL
  [REWRITE_TAC[MULTINOMIAL_DIST; D_PURE; EXP_R; VEC_ZERO; real_pow] THEN REAL_ARITH_TAC;
   REWRITE_TAC[MULTINOMIAL_DIST; D_VEC_ADD; EXP_R_MAP; EXP_R_PROD; FST; SND; VEC_ADD; REAL_POW_ADD] THEN
   REWRITE_TAC[EXP_R_CMUL; EXP_R_RMUL] THEN ASM_REWRITE_TAC[real_pow] THEN
   MATCH_ACCEPT_TAC REAL_MUL_SYM]);;

let MULTINOMIAL_JOINT_MGF_BOUND = prove
 (`!B (p:(real#num) list) q (b:real) m.
     IS_PMF p /\ (!w j. MEM (w, j) p ==> j < B) /\ &1 <= b /\ m <= B ==>
     EXP_R (MULTINOMIAL_DIST p q) (\x. FIN_PROD_R m (\j. b pow (x j))) <=
     FIN_PROD_R m (\j. (b * PROB_D p (\i. i = j) + PROB_D p (\i. ~(i = j))) pow q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`B:num`; `MULTINOMIAL_DIST (p:(real#num) list) q`;
                  `\j:num r:num. (b:real) pow r`; `m:num`] NEG_ASSOC_PROD_LE) THEN
  REWRITE_TAC[MULTINOMIAL_COORD_MGF_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MULTINOMIAL_NEG_ASSOC] THEN CONJ_TAC THENL
  [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[];
   REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

let FORS_CUTOFF_SPLIT = prove
 (`!(d:(real#A) list) (r:A->num) (w:num->real) c W.
     IS_PMF d /\ (!u. &0 <= w u) /\ (!u v. u <= v ==> w u <= w v) /\ (!u. w u <= W) ==>
     EXP_R d (\a. w (r a)) <= w c + W * PROB_D d (\a. c < r a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:num->real) c = EXP_R (d:(real#A) list) (\a. w c)` SUBST1_TAC THENL
  [REWRITE_TAC[EXP_R_CONST] THEN UNDISCH_TAC `IS_PMF (d:(real#A) list)` THEN
   REWRITE_TAC[IS_PMF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID]; ALL_TAC] THEN
  REWRITE_TAC[PROB_D_EQ_EXP_R; GSYM EXP_R_CMUL; GSYM EXP_R_ADD] THEN
  MATCH_MP_TAC EXP_R_MONO THEN BETA_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[IS_PMF]; ALL_TAC] THEN
  GEN_TAC THEN ASM_CASES_TAC `c < (r:A->num) a` THEN
  ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_RID] THENL
  [SUBGOAL_THEN `(w:num->real) ((r:A->num) a) <= W /\ &0 <= w c` MP_TAC THENL
   [ASM_SIMP_TAC[]; REAL_ARITH_TAC];
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MARKOV_POW_TAIL = prove
 (`!(d:(real#A) list) (r:A->num) (b:real) c.
     WF_DIST d /\ &1 <= b ==>
     b pow c * PROB_D d (\a. c <= r a) <= EXP_R d (\a. b pow (r a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PROB_D_EQ_EXP_R; GSYM EXP_R_CMUL] THEN
  MATCH_MP_TAC EXP_R_MONO THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO] THENL
  [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[];
   MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

let MULTINOMIAL_FORS_SURVIVAL_PROD = prove
 (`!B (p:(real#num) list) q c m.
     IS_PMF p /\ (!w j. MEM (w, j) p ==> j < B) /\ m <= B ==>
     PROB_D (MULTINOMIAL_DIST p q) (\x. !j. j < m ==> c <= x j) <=
     FIN_PROD_R m (\j. PROB_D (MULTINOMIAL_DIST p q) (\x. c <= x j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`B:num`; `MULTINOMIAL_DIST (p:(real#num) list) q`;
                  `\j:num r:num. if c <= r then &1 else &0`; `m:num`] NEG_ASSOC_PROD_LE) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[MULTINOMIAL_NEG_ASSOC] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [COND_CASES_TAC THEN COND_CASES_TAC THEN TRY (REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN NO_TAC) THEN ASM_ARITH_TAC;
    COND_CASES_TAC THEN REAL_ARITH_TAC];
   REWRITE_TAC[GSYM PROB_D_EQ_EXP_R] THEN
   SUBGOAL_THEN `!x:num->num. FIN_PROD_R m (\j. if c <= x j then &1 else &0) =
                             if (!j. j < m ==> c <= x j) then &1 else &0`
     (fun th -> REWRITE_TAC[th; GSYM PROB_D_EQ_EXP_R]) THEN
   GEN_TAC THEN SPEC_TAC (`m:num`, `k:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[FIN_PROD_R; LT] THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[FIN_PROD_R] THEN
    ASM_CASES_TAC `!j. j < k ==> c <= (x:num->num) j` THEN
    ASM_CASES_TAC `c <= (x:num->num) k` THEN ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_MUL_RZERO] THENL
    [SUBGOAL_THEN `!j. j < SUC k ==> c <= (x:num->num) j` (fun th -> REWRITE_TAC[th]) THEN
     GEN_TAC THEN REWRITE_TAC[LT] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
     SUBGOAL_THEN `~(!j. j < SUC k ==> c <= (x:num->num) j)` (fun th -> REWRITE_TAC[th]) THEN
     DISCH_THEN (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[LT];
     SUBGOAL_THEN `~(!j. j < SUC k ==> c <= (x:num->num) j)` (fun th -> REWRITE_TAC[th]) THEN
     STRIP_TAC THEN UNDISCH_TAC `~(!j. j < k ==> c <= (x:num->num) j)` THEN
     REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
     SUBGOAL_THEN `~(!j. j < SUC k ==> c <= (x:num->num) j)` (fun th -> REWRITE_TAC[th]) THEN
     DISCH_THEN (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[LT]]]]);;



(* Product bridge *)
(* A list element is (mass,outcome). Never pass its mass to a game. *)
let PROB_EVENT_SND = prove
 (`!d:(real#A)list. !p:A->bool.
     PROB_EVENT FST (\z. p (SND z)) d = PROB_D d p`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[PROB_EVENT; PROB_D]);;

(* Use a subtype, rather than postulating an injection on the unbounded
   natural numbers: the CNS function only needs to be injective below 2^128. *)
let digest128_bij = new_type_definition "digest128"
  ("mk_digest128","val_digest128")
  (prove (`?n:num. n < 2 EXP 128`, EXISTS_TAC `0` THEN CONV_TAC NUM_REDUCE_CONV));;
let DIGEST128_RANGE = prove
 (`!x:digest128. val_digest128 x < 2 EXP 128`,
  REWRITE_TAC[digest128_bij]);;
let CNS_VER = new_definition
 `CNS_VER (x:digest128) = WOTS_MT_UNRANK (val_digest128 x)`;;
let CNS_VER_VALID = prove
 (`WOTS_VALID CNS_VER`,
  REWRITE_TAC[WOTS_VALID; CNS_VER] THEN
  SUBGOAL_THEN `!l:num list. LIST_SUM_N l = LIST_SUM l` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LIST_SUM_N; LIST_SUM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
  [GEN_TAC THEN MP_TAC (SPEC `val_digest128 x` WOTS_MT_UNRANK_PROPS) THEN
   SIMP_TAC[LET_DEF; LET_END_DEF];
   REPEAT STRIP_TAC THEN MP_TAC (SPEC `val_digest128 x` WOTS_MT_UNRANK_PROPS) THEN
   REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
   REWRITE_TAC[ARITH_RULE `a < 5 <=> a <= 4`] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[];
   GEN_TAC THEN MP_TAC (SPEC `val_digest128 x` WOTS_MT_UNRANK_PROPS) THEN
   ASM_SIMP_TAC[LET_DEF; LET_END_DEF];
   REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `val_digest128 x = val_digest128 y` MP_TAC THENL
    [MATCH_MP_TAC WOTS_MT_UNRANK_INJECTIVE THEN ASM_REWRITE_TAC[DIGEST128_RANGE];
     MESON_TAC[CONJUNCT1 digest128_bij]]]);;

(* A single construction works for both the structured and byte-level
   reductions. The projections are generated from the actual universally
   quantified coin types. Every substitution and simplification is an LCF
   inference. We use the sampling order in which P is the final draw. *)
let prob_coin_names = ["skSeed";"opt";"skPrfU";"forsSkU";"w0U";
                       "z1U";"z2U";"z3U";"randRF";"P"];;
let prob_specialize th =
  let vars = fst(strip_forall(concl th)) in
  let name = fst o dest_var in
  let coin s = find (fun v -> name v = s) vars in
  let mk_fst t = list_mk_icomb "FST" [t] and mk_snd t = list_mk_icomb "SND" [t] in
  let dist s = mk_var("d_" ^ s,mk_type("list",[mk_type("prod",
                     [`:real`;snd(dest_fun_ty(type_of(coin s)))])])) in
  let ds = map dist prob_coin_names in
  let prod = end_itlist (fun a b -> list_mk_icomb "D_PROD" [a;b]) ds in
  let z = mk_var("z",hd(snd(dest_type(type_of prod)))) in
  let rec project t = function
    | [] -> []
    | [s] -> [s,mk_abs(z,t)]
    | s::ss -> (s,mk_abs(z,mk_fst t))::project (mk_snd t) ss in
  let env = ("xs",prod)::("w",rator(mk_fst z))::project (mk_snd z) prob_coin_names in
  let args = map (fun v -> try assoc (name v) env with Failure _ -> v) vars in
  let inst = ISPECL args th in
  let pmf = list_mk_conj (map (fun d -> list_mk_icomb "IS_PMF" [d]) ds) in
  let pmfs = CONJUNCTS (ASSUME pmf) in
  let isprod = end_itlist (fun a b -> MATCH_MP IS_PMF_PROD (CONJ a b)) pmfs in
  let wf = REWRITE_RULE[WF_DIST] (CONJUNCT1 (REWRITE_RULE[IS_PMF] isprod)) in
  let rw = REWRITE_RULE[LET_DEF;LET_END_DEF;DIST_ADV;FST;SND;wf] inst in
  (pmf,pmfs,rw);;

(* Project one product tape. Each sampled factor is a single function or
   grid; its internal law is supplied by the caller. *)
let prob_event_conv tm =
  let op,args = strip_comb tm in
  if not (is_const op && fst(dest_const op) = "PROB_EVENT" && length args = 3)
  then failwith "not event" else
  let p = el 1 args and d = el 2 args in
  let z,body = dest_abs p in
  let take t = list_mk_icomb "FST" [t] and drop t = list_mk_icomb "SND" [t] in
  let rec unpack t = function
    | [] -> []
    | [s] -> [mk_var(s,type_of t),t]
    | s::ss -> (mk_var(s,type_of(take t)),take t)::unpack (drop t) ss in
  let sub = unpack (drop z) prob_coin_names in
  let event = subst sub body in
  let vars = map fst sub in
  let a = variant (frees tm) (mk_var("a",type_of(drop z))) in
  let f = mk_abs(a,subst [a,drop z] body) in
  let lift = BETA_RULE (ISPECL [d;f] PROB_EVENT_SND) in
  if not(aconv tm (lhs(concl lift))) then failwith "weight leaked into game" else
  let rec factors t = match strip_comb t with
    | (c,[x;y]) when is_const c && fst(dest_const c) = "D_PROD" -> x::factors y
    | _ -> [t] in
  let ds = factors d in
  let rec expect pairs b = match pairs with
    | [] -> mk_cond(b,`&1`,`&0`)
    | (v,l)::tl -> list_mk_icomb "EXP_R" [l;mk_abs(v,expect tl b)] in
  let draws = zip vars ds in
  let full = expect draws event in
  let norm = REWRITE_RULE[PROB_D_EQ_EXP_R;EXP_R_PROD;FST;SND] lift in
  if not(aconv full (rhs(concl norm))) then failwith "wrong product order" else
  (norm,draws,event,expect);;

let prob_events th = find_terms (fun t ->
  let op,l = strip_comb t in is_const op && fst(dest_const op) = "PROB_EVENT" &&
  length l = 3) (concl th);;

(* For t=0,1,2 prove that later grids can be erased before sampling.
   Prove equality on whole roots, signing replies, and the collision test,
   not just on their success bits. *)
let prob_future_rules t =
  let w = `w0:num->num->num->num->A` in
  let zs = [`z1:num->num->num->num->A`;`z2:num->num->num->num->A`;
            `z3:num->num->num->num->A`] in
  let tuple l = end_itlist (fun a b -> mk_pair(a,b)) (w::l) in
  let orig = tuple zs and erased = tuple (List.mapi (fun i z -> if i<t then z else w) zs) in
  let specialize th =
    let args = map (fun v -> match fst(dest_var v) with
      | "wz1" -> orig | "wz2" -> erased
      | "t1" | "t2" -> mk_small_numeral t | _ -> v)
      (fst(strip_forall(concl th))) in
    SPECL args th in
  let tree = specialize HYBRID_TREE_HOP_GENERIC in
  let chain = prove (lhand(concl tree),
    REWRITE_TAC[HYBRID_WOTS_CUT; HYBRID_WOTS_END; HYBRID_CHAIN_VAL;
                LET_DEF; LET_END_DEF] THEN CONV_TAC NUM_REDUCE_CONV) in
  let trees = CONJUNCTS(MP tree chain) in
  let bad = MP (specialize BAD_COL_HOP_CONGR)
               (end_itlist CONJ ([el 3 trees;el 4 trees] @ CONJUNCTS chain)) in
  map GEN_ALL [el 2 trees;el 5 trees;bad];;
let PROB_FUTURE_RULES = flat(map prob_future_rules [0;1;2]);;
let VK_HYBRID_FUN = GEN_ALL (REWRITE_RULE[ETA_AX]
 (ABS `u:num` (SPEC_ALL VK_HYBRID)));;

let erase_future_conv e =
  let op = fst(strip_comb e) in
  let level = if is_var op then 3 else match fst(dest_const op) with
    | "B_PRFS" | "B_PRFMSG" | "GAME_SM_TCR_WIN" -> 0
    | "B_UD1" -> 1 | "B_UD2" -> 2 | _ -> 3 in
  if level = 3 then REFL e else
  let future v = match fst(dest_var v) with
    | "z1U" -> level < 1 | "z2U" -> level < 2 | "z3U" -> true | _ -> false in
  let def = find (fun v -> fst(dest_var v) = "def") (frees e) in
  let blank = list_mk_abs (map (fun s -> mk_var(s,`:num`)) ["u";"l";"t";"i";"c"],def) in
  let erase = vsubst (map (fun v -> blank,v) (filter future (frees e))) e in
  prove (mk_eq(e,erase),
    REWRITE_TAC[B_PRFS;B_PRFMSG;B_PRFMSG_EXEC;GAME_SM_TCR_WIN;
                B_UD1;B_UD2;EXEC_G2T;MU_BAD_COL_AT;VK_HYBRID_FUN;
                LET_DEF;LET_END_DEF;FST;SND] THEN
    CONV_TAC (DEPTH_CONV (CHANGED_CONV (FIRST_CONV (map REWR_CONV PROB_FUTURE_RULES)))) THEN
    REFL_TAC);;

(* Manufacture a *second* experiment, binding just the variables needed by
   the game. Prove it equals sampling the master tape and projecting. Use
   the same transformation on the concrete signing and byte executions. *)
let prob_standalone pmf ps tm =
  let full,draws,e,expect = prob_event_conv tm in
  let erase = erase_future_conv e in
  let e' = rhs(concl erase) in
  let visible = filter (fun (v,_) -> vfree_in v e') draws in
  let rhs2 = expect visible e' in
  let indicator = `\b:bool. if b then &1 else &0` in
  let lift (v,d) eq = AP_TERM (rator(list_mk_icomb "EXP_R"
             [d;mk_abs(v,lhs(concl eq))])) (ABS v eq) in
  let h = List.fold_right lift draws (BETA_RULE (AP_TERM indicator erase)) in
  let weights = map (fun p -> CONJUNCT2(REWRITE_RULE[IS_PMF] p)) ps in
  let reduced = REWRITE_RULE (EXP_R_CONST::REAL_MUL_LID::weights) (TRANS full h) in
  if not(aconv (rhs(concl reduced)) (rhs(concl(REWRITE_CONV[] rhs2))))
  then (print_term(rhs(concl reduced));print_newline();print_term rhs2;failwith "wrong marginal") else
  (map (fst o dest_var o fst) visible,GEN_ALL(DISCH pmf reduced));;

(* Check the actual primitive, world and set of draws, not the order in
   which a term traversal happens to encounter them. *)
let prob_plan =
 let g0 = ["skSeed";"opt";"P"] and
     g1 = ["opt";"skPrfU";"forsSkU";"w0U";"P"] in
 let g2 zs = ["opt";"forsSkU";"w0U"] @ zs @ ["randRF";"P"] in
 let a = g2 [] and b = g2 ["z1U"] and c = g2 ["z1U";"z2U"] and
     d = g2 ["z1U";"z2U";"z3U"] in
 ["BadSeed",["P"]; "MU_SUF_WIN",g0; "B_PRFS",g0; "B_PRFS",g1;
  "B_PRFMSG",g1; "B_PRFMSG",a; "GAME_SM_TCR_WIN",a;
  "B_UD1",a; "B_UD1",b; "B_UD2",b; "B_UD2",c; "B_UD3",c; "B_UD3",d;
  "GAME_SM_PRE_WIN",d; "GAME_SM_OPRE_WIN",d; "GAME_ITSR_1STAGE_WIN",d];;

let prob_reduce th =
  let pmf,ps,master = prob_specialize th in
  let reduce tm =
    let op = fst(strip_comb(snd(dest_abs(el 1 (snd(strip_comb tm)))))) in
    let name = if is_var op then fst(dest_var op) else fst(dest_const op) in
    let draws,eq = prob_standalone pmf ps tm in
    (name,draws),eq in
  let pairs = map reduce (prob_events master) in
  if length pairs <> 16 then failwith "missing game" else
  let eqs = map snd pairs in
  let rewrite = map (fun h -> MP (SPEC_ALL h) (ASSUME pmf)) eqs in
  let output = REWRITE_RULE rewrite master in
  if prob_events output <> [] then failwith "residual coupled tape" else
  (pairs,GEN_ALL (DISCH pmf output));;

let prob_structured,SLINCS128_DISTRIBUTIONAL_MU_SUF_CMA =
  prob_reduce SLINCS128_END_TO_END_MU_SUF_CMA;;
let prob_equiv n = assoc (el n prob_plan) prob_structured;;
let EXP_BAD_SEED = prob_equiv 0;;
let EXP_G0_LAZY = prob_equiv 1;;
let EXP_PRFS_REAL = prob_equiv 2;;
let EXP_PRFS_IDEAL = prob_equiv 3;;
let EXP_PRFMSG_REAL = prob_equiv 4;;
let EXP_PRFMSG_IDEAL = prob_equiv 5;;
let EXP_SM_TCR = prob_equiv 6;;
let EXP_UD1_REAL = prob_equiv 7;;
let EXP_UD1_IDEAL = prob_equiv 8;;
let EXP_UD2_REAL = prob_equiv 9;;
let EXP_UD2_IDEAL = prob_equiv 10;;
let EXP_UD3_REAL = prob_equiv 11;;
let EXP_UD3_IDEAL = prob_equiv 12;;
let EXP_SM_PRE = prob_equiv 13;;
let EXP_SM_OPRE = prob_equiv 14;;
let EXP_ITSR = prob_equiv 15;;

(* Specialize the existing codec-parametric byte theorem, discharging the
   entire WOTS_VALID conjunct with the four-slice CNS proof. *)
let prob_cns th =
  let concrete = INST_TYPE [`:digest128`,`:A`] (SPEC_ALL th) in
  let inst = INST [`CNS_VER`,`wotsVer:digest128->num list`] concrete in
  GEN_ALL (REWRITE_RULE [CNS_VER_VALID] inst);;
let SLINCS128_CONCRETE_CNS_BYTE_DIST_MU_SUF_CMA =
  prob_cns (snd (prob_reduce SLINCS128_BYTE_LEVEL_MU_SUF_CMA));;

(* M32: one internal call per binary parent, no call for a carried
   singleton in a ternary fold. The tree widths are counts, not costs. *)
let MERKLE_COST = define
 `(MERKLE_COST 0 = 0) /\ (MERKLE_COST (SUC h) = 2 * MERKLE_COST h + 1)`;;
let MERKLE_COST_EQ = prove
 (`!h. MERKLE_COST h = 2 EXP h - 1`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[MERKLE_COST;EXP] THEN
  MP_TAC (SPEC `h:num` (ARITH_RULE `!n. ~(n = 0) ==> 1 <= n`)) THEN
  MP_TAC (SPECL [`2`;`h:num`] EXP_EQ_0) THEN ARITH_TAC);;
let SL_FOLD_COST = define
 `(SL_FOLD_COST ar 0 n = 0) /\
  (SL_FOLD_COST ar (SUC k) n = if n <= 1 then 0 else
   n DIV ar + (if n MOD ar < 2 then 0 else 1) +
   SL_FOLD_COST ar k ((n + ar - 1) DIV ar))`;;
let SL_FOLD_COUNTS = prove
 (`SL_FOLD_COST 4 6 16 = 5 /\ SL_FOLD_COST 4 6 64 = 21 /\
   SL_FOLD_COST 3 6 18 = 9 /\ SL_FOLD_COST 3 6 72 = 36 /\
   SL_FOLD_COST 3 6 81 = 40`,
  REWRITE_TAC[num_CONV `6`;num_CONV `5`;num_CONV `4`;num_CONV `3`;
              num_CONV `2`;num_CONV `1`; SL_FOLD_COST] THEN CONV_TAC NUM_REDUCE_CONV);;
let SL_COSTS = new_definition
 `SL_COSTS h0 h1 h2 k a len w ar pack =
    let slots = 2 EXP (h0+h1+h2) in
    let trees0 = 2 EXP (h1+h2) in
    let trees1 = 2 EXP h2 in
    let wp = len * (w - 1) + SL_FOLD_COST ar 6 len in
    let ws = len DIV pack in
    let fp = k * (2 EXP a + MERKLE_COST a) + SL_FOLD_COST ar 6 k in
    let fs = k * ((2 EXP a) DIV pack) in
    let layer = (\h n. n * (2 EXP h * wp + MERKLE_COST h)) in
    let pub = slots * fp + layer h0 trees0 + layer h1 trees1 + layer h2 1 in
    let keys = slots + trees0 + trees1 in
    (pub + 1 + slots * fs + keys * ws, pub, layer h2 1 + trees1 * ws)`;;
let STRUCTURAL_CALL_AND_KEYGEN_EXACT = prove
 (`SL_COSTS 8 8 14 16 11 64 5 4 2 = (88283280130048,70656599605247,5079039) /\
   SL_COSTS 8 8 14 18 11 72 5 3 1 = (119165535059968,79505503879167,6504447) /\
   SL_COSTS 8 8 14 18 12 81 5 3 1 = (237965610532864,158713459179519,7307263) /\
   10 EXP 15 * FST (SL_COSTS 8 8 14 16 11 64 5 4 2) * 2 EXP 31 < 2 EXP 128 /\
   10 EXP 15 * FST (SL_COSTS 8 8 14 18 11 72 5 3 1) * 2 EXP 47 < 2 EXP 144 /\
   10 EXP 15 * FST (SL_COSTS 8 8 14 18 12 81 5 3 1) * 2 EXP 62 < 2 EXP 160`,
  REWRITE_TAC[SL_COSTS;LET_DEF;LET_END_DEF;SL_FOLD_COUNTS;MERKLE_COST_EQ;PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* M30. Independent uniform samples on 0..S-1, represented by functions
   with zero padding past U. All comparisons are on indices below U. *)
let SL_UNIFORM = define
 `(SL_UNIFORM s 0 = ([]:(real#num)list)) /\
  (SL_UNIFORM s (SUC n) = CONS (inv(&s),n) (SL_UNIFORM s n))`;;
let SL_UNIFORM_PMF = prove
 (`!s. 0 < s ==> IS_PMF (SL_UNIFORM s s)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. WF_DIST (SL_UNIFORM s n) /\
                  TOTAL_W (SL_UNIFORM s n) = &n * inv(&s)` MP_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[SL_UNIFORM;WF_DIST_CONS;WF_DIST_NIL;
     TOTAL_W;REAL_LE_INV_EQ;REAL_POS;GSYM REAL_OF_NUM_SUC;REAL_MUL_LZERO] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `s:num`) THEN REWRITE_TAC[IS_PMF] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV;REAL_OF_NUM_EQ;ARITH_RULE `0 < n ==> ~(n=0)`]]);;
let SL_UNIFORM_SUPPORT = prove
 (`!s n w j. MEM (w,j) (SL_UNIFORM s n) ==> j < n`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SL_UNIFORM;MEM;PAIR_EQ] THEN
  REPEAT STRIP_TAC THENL
  [ASM_ARITH_TAC; FIRST_X_ASSUM (MP_TAC o SPECL [`w:real`;`j:num`]) THEN
   ASM_REWRITE_TAC[] THEN ARITH_TAC]);;
let SL_UNIFORM_HIT = prove
 (`!s n j. PROB_D (SL_UNIFORM s n) (\x. j = x) =
            if j < n then inv(&s) else &0`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[PROB_D;SL_UNIFORM;LT] THEN
  GEN_TAC THEN ASM_CASES_TAC `j:num = n` THEN
  ASM_REWRITE_TAC[LT_REFL;REAL_ADD_LID;REAL_ADD_RID]);;
let SL_EXTEND = new_definition
 `SL_EXTEND u (v:num->num) s i = if i = u then s else v i`;;
let SL_SEEDS = define
 `(SL_SEEDS s 0 = D_PURE VEC_ZERO) /\
  (SL_SEEDS s (SUC u) = D_MAP (\z. SL_EXTEND u (FST z) (SND z))
                           (D_PROD (SL_SEEDS s u) (SL_UNIFORM s s)))`;;
let SL_SEEDS_PMF = prove
 (`!s u. 0 < s ==> IS_PMF (SL_SEEDS s u)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SL_SEEDS;IS_PMF_PURE] THEN
  DISCH_TAC THEN MATCH_MP_TAC IS_PMF_MAP THEN MATCH_MP_TAC IS_PMF_PROD THEN
  ASM_SIMP_TAC[SL_UNIFORM_PMF]);;
let PMF_WEIGHT = prove
 (`!d:(real#A)list. IS_PMF d ==> TOTAL_W d = &1 /\ WF_DIST d`,
  SIMP_TAC[IS_PMF]);;
let PMF_CONST = prove
 (`!d:(real#A)list. !c. IS_PMF d ==> PROB_D d (\x. c) = (if c then &1 else &0)`,
  SIMP_TAC[PROB_D_EQ_EXP_R;EXP_R_CONST;IS_PMF;REAL_MUL_LID]);;
let PROB_D_BIND = prove
 (`!d:(real#A)list. !k:A->(real#B)list. !p.
    PROB_D (D_BIND d k) p = EXP_R d (\x. PROB_D (k x) p)`,
  REWRITE_TAC[PROB_D_EQ_EXP_R;EXP_R_BIND]);;
let SL_SEEDS_STEP = prove
 (`!s u p. PROB_D (SL_SEEDS s (SUC u)) p =
    EXP_R (SL_SEEDS s u) (\v. PROB_D (SL_UNIFORM s s) (\x. p (SL_EXTEND u v x)))`,
  REWRITE_TAC[SL_SEEDS;PROB_D_MAP;PROB_D_PROD]);;
let SL_SEED_RANGE = prove
 (`!s u i. 0 < s /\ i < u ==> PROB_D (SL_SEEDS s u) (\v. v i < s) = &1`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THEN
  REWRITE_TAC[SL_SEEDS_STEP;SL_EXTEND] THENL
  [ASM_REWRITE_TAC[EXP_R_CONST] THEN
   SUBGOAL_THEN `PROB_D (SL_UNIFORM s s) (\x. x < s) = TOTAL_W (SL_UNIFORM s s)` SUBST1_TAC THENL
    [SUBGOAL_THEN `!n. n <= s ==> PROB_D (SL_UNIFORM s n) (\x. x < s) = TOTAL_W (SL_UNIFORM s n)`
      (fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[LE_REFL]) THEN
     INDUCT_TAC THEN REWRITE_TAC[SL_UNIFORM;PROB_D;TOTAL_W] THEN DISCH_TAC THEN
     ASM_SIMP_TAC[ARITH_RULE `SUC n <= s ==> n < s /\ n <= s`];
     ASM_SIMP_TAC[PMF_WEIGHT;SL_SEEDS_PMF;SL_UNIFORM_PMF;REAL_MUL_LID]];
   SUBGOAL_THEN `~(i:num = u)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_SIMP_TAC[PMF_CONST;SL_UNIFORM_PMF;GSYM PROB_D_EQ_EXP_R]]);;
let SL_SEED_PAIR = prove
 (`!s u i j. 0 < s /\ i < j /\ j < u ==>
    PROB_D (SL_SEEDS s u) (\v. v i = v j) = inv(&s)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SL_SEEDS_STEP;SL_EXTEND] THENL
  [SUBGOAL_THEN `~(i:num = u)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
   ASM_REWRITE_TAC[SL_UNIFORM_HIT] THEN
   MP_TAC (SPECL [`s:num`;`u:num`;`i:num`] SL_SEED_RANGE) THEN
   ASM_SIMP_TAC[ARITH_RULE `i<j /\ j=u ==> i<u`;PROB_D_EQ_EXP_R] THEN
   DISCH_THEN (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
     GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th]) THEN
   REWRITE_TAC[GSYM EXP_R_RMUL] THEN MATCH_MP_TAC EXP_R_CONGR THEN GEN_TAC THEN
   BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_LZERO;REAL_MUL_LID];
   SUBGOAL_THEN `~(i:num = u) /\ ~(j = u)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_SIMP_TAC[PMF_CONST;SL_UNIFORM_PMF;GSYM PROB_D_EQ_EXP_R]]);;

let SL_SEED_TRIPLE = prove
 (`!s u i j k. 0 < s /\ i < j /\ j < k /\ k < u ==>
    PROB_D (SL_SEEDS s u) (\v. v i = v j /\ v j = v k) <= inv(&s) pow 2`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SL_SEEDS_STEP;SL_EXTEND] THENL
  [SUBGOAL_THEN `~(i:num = u) /\ ~(j = u) /\ j < u` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `PROB_D (SL_SEEDS s u) (\v. v i = v j) * inv(&s)` THEN
   CONJ_TAC THENL
   [REWRITE_TAC[PROB_D_EQ_EXP_R;GSYM EXP_R_RMUL] THEN
    MATCH_MP_TAC EXP_R_MONO THEN BETA_TAC THEN CONJ_TAC THENL
    [ASM_MESON_TAC[PMF_WEIGHT;SL_SEEDS_PMF]; ALL_TAC] THEN
    X_GEN_TAC `v:num->num` THEN ASM_CASES_TAC `(v:num->num) i = v j` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO;REAL_MUL_LID;EXP_R_CONST;REAL_MUL_RZERO;REAL_LE_REFL] THEN
    REWRITE_TAC[GSYM PROB_D_EQ_EXP_R;SL_UNIFORM_HIT] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL;REAL_LE_INV_EQ;REAL_POS];
    ASM_SIMP_TAC[SL_SEED_PAIR;REAL_POW_2;REAL_LE_REFL]];
   SUBGOAL_THEN `~(i:num = u) /\ ~(j = u) /\ ~(k = u)` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_SIMP_TAC[PMF_CONST;SL_UNIFORM_PMF;GSYM PROB_D_EQ_EXP_R]]);;

let SL_SUM = define
 `(SL_SUM 0 (f:num->real) = &0) /\
  (SL_SUM (SUC n) f = SL_SUM n f + f n)`;;
let SL_UNION_BOUND = prove
 (`!n (d:(real#A)list) (p:num->A->bool) (b:num->real).
   WF_DIST d /\ (!j. j < n ==> PROB_D d (p j) <= b j) ==>
   PROB_D d (\x. ?j. j < n /\ p j x) <= SL_SUM n b`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
  [REWRITE_TAC[LT;SL_SUM;PROB_D_EQ_EXP_R;EXP_R_CONST;REAL_MUL_RZERO;REAL_LE_REFL];
   REWRITE_TAC[SL_SUM] THEN
   SUBGOAL_THEN `!x:A. (?j. j < SUC n /\ p j x) <=>
                (?j. j < n /\ p j x) \/ p n x` (fun th -> REWRITE_TAC[th]) THENL
    [REWRITE_TAC[LT] THEN MESON_TAC[];ALL_TAC] THEN
   MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `PROB_D (d:(real#A)list) (\x. ?j. j < n /\ p j x) + PROB_D d (p n)` THEN
   CONJ_TAC THENL
    [MATCH_MP_TAC PROB_D_OR_LE THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
       REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
       FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]]]);;
let SL_SUM_CONST = prove
 (`!n c. SL_SUM n (\j. c) = &n * c`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SL_SUM;GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC);;
let SL_SUM_PAIR = prove
 (`!n b. SL_SUM n (\j. &j * b) = &n * (&n - &1) / &2 * b`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SL_SUM;GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC);;
let SL_SUM_TRIPLE = prove
 (`!n b. SL_SUM n (\j. &j * (&j - &1) / &2 * b) =
          &n * (&n - &1) * (&n - &2) / &6 * b`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SL_SUM;GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC);;
let BAD_SEED_PAIR = new_definition
 `BAD_SEED_PAIR u (v:num->num) <=> ?j. j < u /\ ?i. i < j /\ v i = v j`;;
let BAD_SEED_TRIPLE = new_definition
 `BAD_SEED_TRIPLE u (v:num->num) <=>
    ?k. k < u /\ ?j. j < k /\ ?i. i < j /\ v i = v j /\ v j = v k`;;
let BAD_SEED_PAIR_BOUND = prove
 (`!s u. 0 < s ==> PROB_D (SL_SEEDS s u) (BAD_SEED_PAIR u) <=
             &u * (&u - &1) / &2 * inv(&s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `WF_DIST (SL_SEEDS s u)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PMF_WEIGHT;SL_SEEDS_PMF]; ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[ETA_AX] (ABS `v:num->num` (SPEC_ALL BAD_SEED_PAIR))] THEN
  MATCH_MP_TAC (REWRITE_RULE[SL_SUM_PAIR] (ISPECL
    [`u:num`;`SL_SEEDS s u`;`\j (v:num->num). ?i. i<j /\ v i = v j`;
     `\j:num. &j * inv(&s)`] SL_UNION_BOUND)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[SL_SUM_CONST] (ISPECL
    [`j:num`;`SL_SEEDS s u`;`\i (v:num->num). v i = v j`;
     `\i:num. inv(&s)`] SL_UNION_BOUND)) THEN
  ASM_SIMP_TAC[SL_SEED_PAIR;REAL_LE_REFL]);;
let BAD_SEED_TRIPLE_BOUND = prove
 (`!s u. 0 < s ==> PROB_D (SL_SEEDS s u) (BAD_SEED_TRIPLE u) <=
             &u * (&u - &1) * (&u - &2) / &6 * inv(&s) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `WF_DIST (SL_SEEDS s u)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PMF_WEIGHT;SL_SEEDS_PMF]; ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[ETA_AX] (ABS `v:num->num` (SPEC_ALL BAD_SEED_TRIPLE))] THEN
  MATCH_MP_TAC (REWRITE_RULE[SL_SUM_TRIPLE] (ISPECL
    [`u:num`;`SL_SEEDS s u`;
     `\k (v:num->num). ?j. j<k /\ ?i. i<j /\ v i = v j /\ v j = v k`;
     `\k:num. &k * (&k - &1) / &2 * inv(&s) pow 2`] SL_UNION_BOUND)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[SL_SUM_PAIR] (ISPECL
    [`k:num`;`SL_SEEDS s u`;`\j (v:num->num). ?i. i<j /\ v i = v j /\ v j = v k`;
     `\j:num. &j * inv(&s) pow 2`] SL_UNION_BOUND)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[SL_SUM_CONST] (ISPECL
    [`j:num`;`SL_SEEDS s u`;`\i (v:num->num). v i = v j /\ v j = v k`;
     `\i:num. inv(&s) pow 2`] SL_UNION_BOUND)) THEN
  ASM_SIMP_TAC[SL_SEED_TRIPLE]);;
let BAD_SEED_SLINCS128_1E15_PROB = prove
 (`PROB_D (SL_SEEDS (2 EXP 256) (10 EXP 15)) (BAD_SEED_PAIR (10 EXP 15)) < inv(&2 pow 157) /\
   PROB_D (SL_SEEDS (2 EXP 256) (10 EXP 15)) (BAD_SEED_TRIPLE (10 EXP 15)) < inv(&2 pow 365)`,
  CONJ_TAC THENL
   [MP_TAC (SPECL [`2 EXP 256`;`10 EXP 15`] BAD_SEED_PAIR_BOUND);
    MP_TAC (SPECL [`2 EXP 256`;`10 EXP 15`] BAD_SEED_TRIPLE_BOUND)] THEN
  REWRITE_TAC[ARITH_RULE `0 < 2 EXP 256`] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
                       CONJ_TAC THENL [ACCEPT_TAC th;
                         CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV]));;
