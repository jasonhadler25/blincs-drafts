(* Theorem 2, eq. mu_na. Load after slincs_v2_prob.ml. The only
   transcendental input needed is the elementary tangent inequality. *)
needs "Library/transc.ml";;

let SL_EXP_TANGENT = prove
 (`!x. &1 + x <= exp x`,
  GEN_TAC THEN ASM_CASES_TAC `&0 <= x` THENL
   [ASM_SIMP_TAC[REAL_EXP_LE_X];ALL_TAC] THEN
  MP_TAC (SPECL [`exp`;`exp`;`x:real`;`&0`] MVT_ALT) THEN
  ASM_REWRITE_TAC[DIFF_EXP;GSYM REAL_NOT_LE; REAL_EXP_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `exp z <= &1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    ASM_SIMP_TAC[REAL_EXP_MONO_LE;REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC (SPECL [`&0 - x`;`exp z`;`&1`] REAL_LE_LMUL) THEN ASM_REAL_ARITH_TAC);;

let SL_SUM_ADD = prove
 (`!n f g. SL_SUM n (\i. f i + g i) = SL_SUM n f + SL_SUM n g`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SL_SUM] THEN REAL_ARITH_TAC);;
let SL_SUM_LE = prove
 (`!n f g. (!i. i<n ==> f i <= g i) ==> SL_SUM n f <= SL_SUM n g`,
  INDUCT_TAC THEN REWRITE_TAC[SL_SUM;REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;
let SL_SUM_EQ = prove
 (`!n f g. (!i. i<n ==> f i = g i) ==> SL_SUM n f = SL_SUM n g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  CONJ_TAC THEN MATCH_MP_TAC SL_SUM_LE THEN ASM_SIMP_TAC[REAL_LE_REFL]);;
let SL_SUM_NONNEG = prove
 (`!n f. (!i. i<n ==> &0 <= f i) ==> &0 <= SL_SUM n f`,
  INDUCT_TAC THEN REWRITE_TAC[SL_SUM;REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;
let SL_SUM_DOM = prove
 (`!n f j. (!i. i<n ==> &0 <= f i) /\ j<n ==> f j <= SL_SUM n f`,
  INDUCT_TAC THEN REWRITE_TAC[SL_SUM;LT] THEN REPEAT STRIP_TAC THENL
  [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (REAL_ARITH `&0<=a ==> b <= a+b`) THEN
   MATCH_MP_TAC SL_SUM_NONNEG THEN ASM_SIMP_TAC[];
   MATCH_MP_TAC (REAL_ARITH `a<=b /\ &0<=c ==> a<=b+c`) THEN
   CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];ASM_SIMP_TAC[]]]);;
let SL_EXP_SUM = prove
 (`!n d (f:num->A->real). EXP_R d (\x. SL_SUM n (\j. f j x)) =
              SL_SUM n (\j. EXP_R d (f j))`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SL_SUM;EXP_R_CONST;REAL_MUL_RZERO;EXP_R_ADD;ETA_AX]);;
let SL_EXP_MINUS = prove
 (`!d:(real#A)list. !f g. EXP_R d (\x. f x - g x) = EXP_R d f - EXP_R d g`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[EXP_R] THEN REAL_ARITH_TAC);;
let SL_LOG_MGF = prove
 (`!d:(real#A)list. !f c. IS_PMF d /\ &0<c /\ EXP_R d (\x. exp(f x)) <= c
              ==> EXP_R d f <= ln c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `EXP_R (d:(real#A)list) (\x. &1 + (f x - ln c)) <=
                EXP_R d (\x. exp (f x - ln c))` MP_TAC THENL
  [MATCH_MP_TAC EXP_R_MONO THEN ASM_SIMP_TAC[PMF_WEIGHT;SL_EXP_TANGENT];
   ASM_SIMP_TAC[SL_EXP_MINUS;EXP_R_ADD;EXP_R_CONST;PMF_WEIGHT;REAL_MUL_LID;
                REAL_EXP_SUB;EXP_LN;real_div;EXP_R_RMUL;ETA_AX] THEN
   SUBGOAL_THEN `EXP_R (d:(real#A)list) (\x. exp(f x)) * inv c <= &1` MP_TAC THENL
   [SUBGOAL_THEN `&1 = c * inv c` (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC;ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ;REAL_LT_IMP_LE];
    REAL_ARITH_TAC]]);;

(* Independent users; the proof only needs their marginals. *)
let SL_USERS = define
 `(SL_USERS (d:(real#(num->num))list) 0 = D_PURE (\u:num. VEC_ZERO)) /\
  (SL_USERS d (SUC u) = D_MAP (\z i. if i = u then SND z else FST z i)
                         (D_PROD (SL_USERS d u) d))`;;
let SL_USERS_PMF = prove
 (`!d u. IS_PMF d ==> IS_PMF (SL_USERS d u)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SL_USERS;IS_PMF_PURE] THEN
  DISCH_TAC THEN MATCH_MP_TAC IS_PMF_MAP THEN MATCH_MP_TAC IS_PMF_PROD THEN ASM_SIMP_TAC[]);;
let SL_USERS_MARGINAL = prove
 (`!d u i f. IS_PMF d /\ i<u ==>
    EXP_R (SL_USERS d u) (\x. f (x i)) = EXP_R d f`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SL_USERS;EXP_R_MAP;EXP_R_PROD] THENL
   [ASM_SIMP_TAC[EXP_R_CONST;SL_USERS_PMF;PMF_WEIGHT;REAL_MUL_LID;ETA_AX];
    SUBGOAL_THEN `~(i:num = u)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[EXP_R_CONST;PMF_WEIGHT;REAL_MUL_LID]]);;
let SLOT_LAW = new_definition `SLOT_LAW b q = MULTINOMIAL_DIST (SL_UNIFORM b b) q`;;
let SLOT_NA = prove
 (`!b q. 0 < b ==> IS_NEG_ASSOC b (SLOT_LAW b q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SLOT_LAW] THEN
  MATCH_MP_TAC MULTINOMIAL_NEG_ASSOC THEN ASM_SIMP_TAC[SL_UNIFORM_SUPPORT;SL_UNIFORM_PMF]);;
let SLOT_PMF = prove
 (`!b q. 0 < b ==> IS_PMF (SLOT_LAW b q)`, MESON_TAC[IS_NEG_ASSOC;SLOT_NA]);;

(* Binomial test functional: condition on the last Bernoulli trial. *)
let BIN_TEST = define
 `(BIN_TEST b 0 (f:num->real) = f 0) /\
  (BIN_TEST b (SUC q) f = BIN_TEST b q (\r. f r + inv(&b) * (f (SUC r) - f r)))`;;
let SLOT_BINOMIAL = prove
 (`!b q j (f:num->real). j<b ==>
    EXP_R (SLOT_LAW b q) (\x. f (x j)) = BIN_TEST b q f`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL
  [REWRITE_TAC[SLOT_LAW;MULTINOMIAL_DIST;EXP_R;D_PURE;VEC_ZERO;BIN_TEST;REAL_ADD_RID;REAL_MUL_LID];
   REWRITE_TAC[SLOT_LAW; MULTINOMIAL_DIST;D_VEC_ADD;EXP_R_MAP;EXP_R_PROD;VEC_ADD;UNIT_VEC;BIN_TEST] THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`j:num`;`\r:num. (f:num->real) r + inv(&b)*(f (SUC r)-f r)`]) THEN
   ASM_REWRITE_TAC[SLOT_LAW] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN X_GEN_TAC `x:num->num` THEN
   SUBGOAL_THEN `!i:num. (f:num->real) (x j + (if j=i then 1 else 0)) =
          f (x j) + (if j=i then &1 else &0) * (f (SUC (x j)) - f (x j))`
     (fun th -> ONCE_REWRITE_TAC[th]) THENL
    [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ADD_CLAUSES;ADD1] THEN REAL_ARITH_TAC;
     SUBGOAL_THEN `0<b` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
     ASM_SIMP_TAC[EXP_R_ADD;EXP_R_RMUL;EXP_R_CONST;PMF_WEIGHT;SL_UNIFORM_PMF;
                  GSYM PROB_D_EQ_EXP_R;SL_UNIFORM_HIT;REAL_MUL_LID]]]);;
let SL_PROD_CONST = prove
 (`!n c. FIN_PROD_R n (\j. c) = c pow n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[FIN_PROD_R;real_pow] THEN REAL_ARITH_TAC);;
let SL_PROD_EQ = prove
 (`!n f g. (!i. i<n ==> f i = g i) ==> FIN_PROD_R n f = FIN_PROD_R n g`,
  INDUCT_TAC THEN REWRITE_TAC[FIN_PROD_R;LT] THEN REPEAT STRIP_TAC THEN
  BINOP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;
let SL_EXP_SUM_PROD = prove
 (`!n f t. exp(t * SL_SUM n f) = FIN_PROD_R n (\i. exp(t*f i))`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SL_SUM;FIN_PROD_R;REAL_ADD_LDISTRIB;
                                   REAL_EXP_ADD;REAL_MUL_RZERO;REAL_EXP_0]);;
let SLOT_MGF = prove
 (`!b q (h:num->real) t. 0<b /\ &0<t /\ (!r s. r <= s ==> h r <= h s) ==>
   EXP_R (SLOT_LAW b q) (\x. exp(t * SL_SUM b (\j. h (x j)))) <=
    (BIN_TEST b q (\r. exp(t*h r))) pow b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_EXP_SUM_PROD] THEN
  MP_TAC (ISPECL [`b:num`;`SLOT_LAW b q`;`\j:num r:num. exp(t*(h:num->real) r)`;
                  `b:num`] NEG_ASSOC_PROD_LE) THEN BETA_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SLOT_NA;LE_REFL;REAL_EXP_POS_LE;REAL_EXP_MONO_LE;REAL_LE_LMUL;REAL_LT_IMP_LE];
    DISCH_THEN (fun th -> MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
                         CONJ_TAC THENL [ACCEPT_TAC th;ALL_TAC]) THEN
    REWRITE_TAC[GSYM SL_PROD_CONST] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_MP_TAC SL_PROD_EQ THEN BETA_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC (SPECL [`b:num`;`q:num`;`i:num`;`\r:num. exp(t*(h:num->real) r)`] SLOT_BINOMIAL) THEN
    ASM_REWRITE_TAC[]]);;

(* Slot coverage truncated at r0 and the residual, not a constant tail
   penalty. h is any nonnegative, nondecreasing slot payoff. *)
let SL_CLIP = new_definition `SL_CLIP (h:num->real) c r = h (MIN r c)`;;
let SL_TAIL = new_definition `SL_TAIL (h:num->real) c r = if c < r then h r else &0`;;
let SL_PAY = new_definition
 `SL_PAY b h (x:num->num) = SL_SUM b (\j. (h:num->real) (x j))`;;
let SL_MAX = define
 `(SL_MAX 0 (f:num->real) = f 0) /\
  (SL_MAX (SUC n) f = max (SL_MAX n f) (f n))`;;
let SL_MAX_UPPER = prove
 (`!n f a. 0<n /\ (!i. i<n ==> f i <= a) ==> SL_MAX n f <= a`,
  INDUCT_TAC THEN REWRITE_TAC[SL_MAX;LT_REFL;REAL_MAX_LE] THEN REPEAT STRIP_TAC THENL
   [ASM_CASES_TAC `n=0` THENL
     [ASM_REWRITE_TAC[SL_MAX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;
let SL_MAX_DOM = prove
 (`!n f i. i<n ==> f i <= SL_MAX n f`,
  INDUCT_TAC THEN REWRITE_TAC[SL_MAX;LT;REAL_LE_MAX] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL]);;
let SL_MAX_AT = prove
 (`!n f. 0<n ==> ?i. i<n /\ SL_MAX n f = f i`,
  INDUCT_TAC THEN REWRITE_TAC[LT_REFL] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n=0` THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[SL_MAX;real_max;REAL_LE_REFL;LT_0]; ALL_TAC] THEN
  REWRITE_TAC[SL_MAX;real_max] THEN COND_CASES_TAC THENL
   [EXISTS_TAC `n:num` THEN ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `f:num->real`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN STRIP_TAC THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
let SL_CLIP_MONO = prove
 (`!h c. (!r s. r <= s ==> h r <= h s) ==>
         !r s. r<=s ==> SL_CLIP h c r <= SL_CLIP h c s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_CLIP] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;
let SL_MAX_SPLIT = prove
 (`!b u h c (x:num->num->num). 0<u /\ (!r. &0 <= h r) ==>
    SL_MAX u (\i. SL_PAY b h (x i)) <=
     SL_MAX u (\i. SL_PAY b (SL_CLIP h c) (x i)) +
     SL_SUM u (\i. SL_PAY b (SL_TAIL h c) (x i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SL_MAX_UPPER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `SL_PAY b (SL_CLIP h c) (x i) + SL_PAY b (SL_TAIL h c) ((x:num->num->num) i)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SL_PAY;GSYM SL_SUM_ADD] THEN MATCH_MP_TAC SL_SUM_LE THEN
    REWRITE_TAC[SL_CLIP;SL_TAIL;MIN] THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ADD_RID;REAL_LE_REFL] THEN
    TRY ASM_ARITH_TAC THEN ASM_MESON_TAC[REAL_LE_ADDR;REAL_ADD_SYM];
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`u:num`;`\i. SL_PAY b (SL_CLIP h c) ((x:num->num->num) i)`;`i:num`] SL_MAX_DOM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`u:num`;`\i. SL_PAY b (SL_TAIL h c) ((x:num->num->num) i)`;`i:num`] SL_SUM_DOM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[SL_PAY] THEN MATCH_MP_TAC SL_SUM_NONNEG THEN
      REWRITE_TAC[SL_TAIL] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL]]]);;

let SL_USERS_SUM = prove
 (`!u d f. IS_PMF d ==> EXP_R (SL_USERS d u) (\x. SL_SUM u (\i. f (x i))) = &u * EXP_R d f`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`u:num`;`SL_USERS d u`;`\i (x:num->num->num). (f:(num->num)->real) (x i)`] SL_EXP_SUM) THEN
  BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM SL_SUM_CONST] THEN
  MATCH_MP_TAC SL_SUM_EQ THEN ASM_SIMP_TAC[SL_USERS_MARGINAL]);;
let SL_SLOT_MEAN = prove
 (`!b q h. 0<b ==> EXP_R (SLOT_LAW b q) (SL_PAY b h) = &b * BIN_TEST b q h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REWRITE_RULE[ETA_AX]
   (ABS `x:num->num` (SPEC_ALL SL_PAY))] THEN
  MP_TAC (ISPECL [`b:num`;`SLOT_LAW b q`;`\i (x:num->num). (h:num->real) (x i)`] SL_EXP_SUM) THEN
  BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM SL_SUM_CONST] THEN
  MATCH_MP_TAC SL_SUM_EQ THEN ASM_SIMP_TAC[SLOT_BINOMIAL]);;
let SL_MGF_POS = prove
 (`!b q t h. 0 < b /\ &0 < t /\ (!r. &0 <= h r) ==>
     &0 < BIN_TEST b q (\r. exp(t*h r))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&1` THEN
  REWRITE_TAC[REAL_LT_01] THEN
  MP_TAC (SPECL [`b:num`;`q:num`;`0`;`\r:num. exp(t*(h:num->real) r)`] SLOT_BINOMIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `&1 = EXP_R (SLOT_LAW b q) (\x. &1)` (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
  [ASM_SIMP_TAC[EXP_R_CONST;PMF_WEIGHT;SLOT_PMF;REAL_MUL_LID];
   MATCH_MP_TAC EXP_R_MONO THEN ASM_SIMP_TAC[PMF_WEIGHT;SLOT_PMF] THEN GEN_TAC THEN
   GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
   ASM_SIMP_TAC[REAL_EXP_MONO_LE;REAL_LE_MUL;REAL_LT_IMP_LE]]);;

let SL_MAX_MGF = prove
 (`!b q u h t. 0<b /\ 0<u /\ &0<t /\ (!r s. r <= s ==> h r <= h s) ==>
   EXP_R (SL_USERS (SLOT_LAW b q) u)
     (\x. exp(t * SL_MAX u (\i. SL_PAY b h (x i)))) <=
     &u * BIN_TEST b q (\r. exp(t*h r)) pow b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `EXP_R (SL_USERS (SLOT_LAW b q) u)
     (\x. SL_SUM u (\i. exp(t * SL_PAY b h (x i))))` THEN CONJ_TAC THENL
  [MATCH_MP_TAC EXP_R_MONO THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[PMF_WEIGHT;SL_USERS_PMF;SLOT_PMF]; ALL_TAC] THEN
   X_GEN_TAC `x:num->num->num` THEN
   MP_TAC (SPECL [`u:num`; `\i. SL_PAY b h ((x:num->num->num) i)`] SL_MAX_AT) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
   ASM_REWRITE_TAC[] THEN MP_TAC (SPECL [`u:num`;
     `\i. exp(t * SL_PAY b h ((x:num->num->num) i))`; `j:num`] SL_SUM_DOM) THEN
   ASM_REWRITE_TAC[REAL_EXP_POS_LE];
   MP_TAC (SPECL [`u:num`;`SLOT_LAW b q`;`\v. exp(t * SL_PAY b h v)`] SL_USERS_SUM) THEN
   ASM_SIMP_TAC[SLOT_PMF] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
   ASM_SIMP_TAC[SL_PAY;SLOT_MGF;REAL_POS]]);;

let SL_MAX_MEAN = prove
 (`!b q u h t. 0<b /\ 0<u /\ &0<t /\ (!r. &0 <= h r) /\
                (!r s. r <= s ==> h r <= h s) ==>
    t * EXP_R (SL_USERS (SLOT_LAW b q) u) (\x. SL_MAX u (\i. SL_PAY b h (x i))) <=
    ln (&u) + &b * ln (BIN_TEST b q (\r. exp(t*h r)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < BIN_TEST b q (\r. exp(t*h r))` ASSUME_TAC THENL
   [MATCH_MP_TAC SL_MGF_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC (ISPECL [`SL_USERS (SLOT_LAW b q) u`;
    `\x:num->num->num. t * SL_MAX u (\i. SL_PAY b h (x i))`;
    `&u * BIN_TEST b q (\r. exp(t*h r)) pow b`] SL_LOG_MGF) THEN
  ASM_SIMP_TAC[SL_USERS_PMF;SLOT_PMF;REAL_OF_NUM_LT;REAL_LT_MUL;REAL_POW_LT;
               SL_MAX_MGF;LN_MUL;LN_POW;EXP_R_CMUL]);;

let SL_MU_DIV = prove
 (`!y b t z a u w:real. &0<b /\ &0<t /\ t*z <= a /\ y <= z + u*(b*w)
             ==> y/b <= a/(t*b) + u*w`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ;REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `z + u*(b*w):real` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
  SUBGOAL_THEN `a/(t*b)*b = a/t` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* The weighted, clipped single-bin exponential transform and the full
   weighted tail both use the exact Binomial(q,1/b) marginal. *)
let MULTINOMIAL_MU_NA = prove
 (`!b q u h t c. 0<b /\ 0<u /\ &0<t /\ (!r. &0 <= h r) /\
               (!r s. r <= s ==> h r <= h s) ==>
    EXP_R (SL_USERS (SLOT_LAW b q) u) (\x. SL_MAX u (\i. SL_PAY b h (x i))) / &b <=
    (ln (&u) + &b * ln (BIN_TEST b q (\r. exp(t*SL_CLIP h c r)))) / (t * &b) +
    &u * BIN_TEST b q (SL_TAIL h c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`b:num`;`q:num`;`u:num`;`SL_CLIP h c`;`t:real`] SL_MAX_MEAN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SL_CLIP_MONO] THEN ASM_REWRITE_TAC[SL_CLIP];ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `EXP_R (SL_USERS (SLOT_LAW b q) u) (\x. SL_MAX u (\i. SL_PAY b h (x i))) <=
    EXP_R (SL_USERS (SLOT_LAW b q) u) (\x. SL_MAX u (\i. SL_PAY b (SL_CLIP h c) (x i))) +
    &u * (&b * BIN_TEST b q (SL_TAIL h c))` ASSUME_TAC THENL
  [MP_TAC(SPECL [`u:num`;`SLOT_LAW b q`;`SL_PAY b (SL_TAIL h c)`] SL_USERS_SUM) THEN
   ASM_SIMP_TAC[SLOT_PMF;SL_SLOT_MEAN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   REWRITE_TAC[GSYM EXP_R_ADD] THEN MATCH_MP_TAC EXP_R_MONO THEN
   ASM_SIMP_TAC[PMF_WEIGHT;SL_USERS_PMF;SLOT_PMF;SL_MAX_SPLIT]; ALL_TAC] THEN
  MATCH_MP_TAC SL_MU_DIV THEN
  EXISTS_TAC `EXP_R (SL_USERS (SLOT_LAW b q) u)
             (\x. SL_MAX u (\i. SL_PAY b (SL_CLIP h c) (x i)))` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT]);;

(* Conditional on a realization of the openings, draw a fresh independent
   slot and k independent leaf indices. Duplicates in any log are allowed. *)
let SL_COVER = new_definition
 `SL_COVER k s r = min (&1) ((&r * inv(&s)) pow k)`;;
let SL_COVER_PROPS = prove
 (`!k s. (!r. &0 <= SL_COVER k s r) /\
           (!r v. r <= v ==> SL_COVER k s r <= SL_COVER k s v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_COVER] THEN CONJ_TAC THENL
  [SIMP_TAC[REAL_LE_MIN;REAL_POS;REAL_POW_LE;REAL_LE_MUL;REAL_LE_INV_EQ];
   REPEAT STRIP_TAC THEN MATCH_MP_TAC (REAL_ARITH `a <= b ==> min (&1) a <= min (&1) b`) THEN
   MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LE_MUL;REAL_POS;REAL_LE_RMUL;
                                            REAL_LE_INV_EQ;REAL_OF_NUM_LE]]);;
let SL_PMF_LE_1 = prove
 (`!d:(real#A)list. !p. IS_PMF d ==> PROB_D d p <= &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `PROB_D (d:(real#A)list) (\x. T)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC PROB_D_MONO;ALL_TAC] THEN
  ASM_SIMP_TAC[PMF_CONST;PMF_WEIGHT;REAL_LE_REFL]);;
let SL_UNIFORM_MEM = prove
 (`!s l. 0<s ==> PROB_D (SL_UNIFORM s s) (\j. MEM j l) <= &(LENGTH l) * inv(&s)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;MEM;GSYM REAL_OF_NUM_SUC] THENL
   [SIMP_TAC[PROB_D_EQ_EXP_R;EXP_R_CONST;REAL_MUL_RZERO;REAL_MUL_LZERO;REAL_LE_REFL];
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `PROB_D (SL_UNIFORM s s) (\j. h=j) + PROB_D (SL_UNIFORM s s) (\j. MEM j t)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`SL_UNIFORM s s`;`\j:num. h=j`;`\j:num. MEM j t`] PROB_D_OR_LE) THEN
      ASM_SIMP_TAC[PMF_WEIGHT;SL_UNIFORM_PMF;EQ_SYM_EQ];
      REWRITE_TAC[SL_UNIFORM_HIT] THEN COND_CASES_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `&s` REAL_LE_INV_EQ) THEN REWRITE_TAC[REAL_POS] THEN REAL_ARITH_TAC]]);;
let SL_OPENED = new_definition
 `SL_OPENED s k (l:num->num list) = PROB_D (SL_SEEDS s k) (\v. !i. i<k ==> MEM (v i) (l i))`;;
let SL_OPENED_STEP = prove
 (`!s k l. SL_OPENED s (SUC k) l =
           SL_OPENED s k l * PROB_D (SL_UNIFORM s s) (\x. MEM x (l k))`,
  REWRITE_TAC[SL_OPENED;SL_SEEDS_STEP] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[PROB_D_EQ_EXP_R;GSYM EXP_R_RMUL] THEN
  MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN X_GEN_TAC `v:num->num` THEN
  REWRITE_TAC[GSYM EXP_R_CMUL] THEN MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `(!i. i<SUC k ==> MEM (SL_EXTEND k v a i) ((l:num->num list) i)) <=>
                 (!i. i<k ==> MEM (v i) (l i)) /\ MEM a (l k)` SUBST1_TAC THENL
   [REWRITE_TAC[SL_EXTEND;LT] THEN MESON_TAC[LT_REFL];
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RZERO;REAL_MUL_LZERO;REAL_MUL_LID] THEN
    ASM_MESON_TAC[]]);;
let SL_OPENED_BOUND = prove
 (`!s k l r. 0<s /\ (!i. i<k ==> LENGTH (l i) <= r) ==>
     SL_OPENED s k l <= SL_COVER k s r`,
  REWRITE_TAC[SL_COVER;REAL_LE_MIN] THEN GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THEN TRY (REWRITE_TAC[SL_OPENED] THEN
                      MATCH_MP_TAC SL_PMF_LE_1 THEN ASM_SIMP_TAC[SL_SEEDS_PMF] THEN NO_TAC) THENL
  [REWRITE_TAC[real_pow;SL_OPENED] THEN ASM_SIMP_TAC[SL_PMF_LE_1;SL_SEEDS_PMF];
   REWRITE_TAC[SL_OPENED_STEP;real_pow] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
   MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SL_OPENED;PROB_D_EQ_EXP_R] THEN MATCH_MP_TAC EXP_R_NONNEG THEN
    ASM_SIMP_TAC[PMF_WEIGHT;SL_SEEDS_PMF] THEN GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM (MP_TAC o SPECL [`l:num->num list`;`r:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; SIMP_TAC[]];
    REWRITE_TAC[PROB_D_EQ_EXP_R] THEN MATCH_MP_TAC EXP_R_NONNEG THEN
    ASM_SIMP_TAC[PMF_WEIGHT;SL_UNIFORM_PMF] THEN GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&(LENGTH ((l:num->num list) k)) * inv(&s)` THEN
    ASM_SIMP_TAC[SL_UNIFORM_MEM;REAL_LE_RMUL;REAL_LE_INV_EQ;REAL_POS;REAL_OF_NUM_LE;LT]]]);;

let SL_UNIFORM_MEAN = prove
 (`!s n f. EXP_R (SL_UNIFORM s n) f = SL_SUM n f / &s`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[SL_UNIFORM;EXP_R;SL_SUM;real_div] THEN
  REAL_ARITH_TAC);;
let SL_USER_HIT = new_definition
 `SL_USER_HIT b s k l = EXP_R (SL_UNIFORM b b) (\j. SL_OPENED s k (l j))`;;
let SLINCS_FORS_MU_NA = prove
 (`!b q u s k t c (log:(num->num->num)->num->num->num->num list).
    0<b /\ 0<u /\ 0<s /\ &0<t /\
    (!x i j a. i<u /\ j<b /\ a<k ==> LENGTH(log x i j a) <= x i j)
    ==> EXP_R (SL_USERS (SLOT_LAW b q) u)
          (\x. SL_MAX u (\i. SL_USER_HIT b s k (log x i))) <=
        (ln (&u) + &b * ln (BIN_TEST b q (\r. exp(t*SL_CLIP (SL_COVER k s) c r)))) / (t * &b) +
        &u * BIN_TEST b q (SL_TAIL (SL_COVER k s) c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `EXP_R (SL_USERS (SLOT_LAW b q) u)
      (\x. SL_MAX u (\i. SL_PAY b (SL_COVER k s) (x i))) / &b` THEN
  CONJ_TAC THENL
  [REWRITE_TAC[real_div;GSYM EXP_R_RMUL] THEN MATCH_MP_TAC EXP_R_MONO THEN
   ASM_SIMP_TAC[PMF_WEIGHT;SL_USERS_PMF;SLOT_PMF] THEN X_GEN_TAC `x:num->num->num` THEN
   MATCH_MP_TAC SL_MAX_UPPER THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
   REWRITE_TAC[SL_USER_HIT;SL_UNIFORM_MEAN;real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
   REWRITE_TAC[REAL_LE_INV_EQ;REAL_POS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `SL_PAY b (SL_COVER k s) ((x:num->num->num) i)` THEN CONJ_TAC THENL
    [REWRITE_TAC[SL_PAY] THEN MATCH_MP_TAC SL_SUM_LE THEN BETA_TAC THEN
     REPEAT STRIP_TAC THEN MATCH_MP_TAC SL_OPENED_BOUND THEN ASM_SIMP_TAC[];
     MP_TAC(SPECL [`u:num`;`\i. SL_PAY b (SL_COVER k s) ((x:num->num->num) i)`;`i:num`] SL_MAX_DOM) THEN
     ASM_REWRITE_TAC[]];
   MATCH_MP_TAC MULTINOMIAL_MU_NA THEN ASM_REWRITE_TAC[SL_COVER_PROPS]]);;

(* A side distribution conditional on the occupancy vector can encode
   the order of throws, the actual leaf values and any stopping decisions.
   No independence of that side information is required. *)
let SLINCS_FORS_MU_NA_SIDE = prove
 (`!b q u s k t c (side:(num->num->num)->(real#Y)list)
      (log:(num->num->num)->Y->num->num->num->num list).
    0<b /\ 0<u /\ 0<s /\ &0<t /\ (!x. IS_PMF (side x)) /\
    (!x y i j a. i<u /\ j<b /\ a<k ==> LENGTH(log x y i j a) <= x i j)
    ==> EXP_R (SL_USERS (SLOT_LAW b q) u)
          (\x. EXP_R (side x) (\y. SL_MAX u (\i. SL_USER_HIT b s k (log x y i)))) <=
        (ln (&u) + &b * ln (BIN_TEST b q (\r. exp(t*SL_CLIP (SL_COVER k s) c r)))) / (t * &b) +
        &u * BIN_TEST b q (SL_TAIL (SL_COVER k s) c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `EXP_R (SL_USERS (SLOT_LAW b q) u)
      (\x. SL_MAX u (\i. SL_PAY b (SL_COVER k s) (x i))) / &b` THEN
  CONJ_TAC THENL
  [REWRITE_TAC[real_div;GSYM EXP_R_RMUL] THEN MATCH_MP_TAC EXP_R_MONO THEN
   ASM_SIMP_TAC[PMF_WEIGHT;SL_USERS_PMF;SLOT_PMF] THEN X_GEN_TAC `x:num->num->num` THEN
   W(fun (_,goal) -> let rhs = rand goal in
      let d = `(side:(num->num->num)->(real#Y)list) x` in
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (list_mk_icomb "EXP_R" [d;mk_abs(`y:Y`,rhs)])) THEN
   CONJ_TAC THENL [ALL_TAC;ASM_SIMP_TAC[EXP_R_CONST;PMF_WEIGHT;REAL_MUL_LID;REAL_LE_REFL]] THEN
   MATCH_MP_TAC EXP_R_MONO THEN BETA_TAC THEN ASM_SIMP_TAC[PMF_WEIGHT] THEN GEN_TAC THEN
   MATCH_MP_TAC SL_MAX_UPPER THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
   REWRITE_TAC[SL_USER_HIT;SL_UNIFORM_MEAN;real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
   REWRITE_TAC[REAL_LE_INV_EQ;REAL_POS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `SL_PAY b (SL_COVER k s) ((x:num->num->num) i)` THEN CONJ_TAC THENL
    [REWRITE_TAC[SL_PAY] THEN MATCH_MP_TAC SL_SUM_LE THEN BETA_TAC THEN
     REPEAT STRIP_TAC THEN MATCH_MP_TAC SL_OPENED_BOUND THEN ASM_SIMP_TAC[];
     MP_TAC(SPECL [`u:num`;`\i. SL_PAY b (SL_COVER k s) ((x:num->num->num) i)`;`i:num`] SL_MAX_DOM) THEN
     ASM_REWRITE_TAC[]];
   MATCH_MP_TAC MULTINOMIAL_MU_NA THEN ASM_REWRITE_TAC[SL_COVER_PROPS]]);;
