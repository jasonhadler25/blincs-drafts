(* Coordinate sampling. Load after slincs_v2_log.ml and slincs_v2_views.ml.
   Unlike the integer sampler these lists have total weight one. *)
let SL_PUT_AGAIN = prove
 (`!(i:K) (a:A) b x. SL_PUT i a (SL_PUT i b x) = SL_PUT i a x`,
  REWRITE_TAC[FUN_EQ_THM;SL_PUT] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;
let SL_PUT_COMM = prove
 (`!(i:K) j (a:A) b x. ~(i=j) ==>
    SL_PUT i a (SL_PUT j b x) = SL_PUT j b (SL_PUT i a x)`,
  REWRITE_TAC[FUN_EQ_THM;SL_PUT] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;
let SL_TABLE_REFRESH = prove
 (`!(d:(real#A)list) z (ks:K list) i f.
    IS_PMF d /\ MEM i ks ==>
    EXP_R (SL_TABLE d z ks) f = EXP_R d (\y. EXP_R (SL_TABLE d z ks) (\x. f (SL_PUT i y x)))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN
  MAP_EVERY X_GEN_TAC [`i:K`;`f:(K->A)->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "key")) THEN
  REWRITE_TAC[SL_TABLE;EXP_R_MAP;EXP_R_PROD] THEN ASM_CASES_TAC `i:K=h` THENL
   [ASM_SIMP_TAC[SL_PUT_AGAIN;EXP_R_CONST;PMF_WEIGHT;REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (i:K) t` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [EXP_R_COMM])) THEN
  MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN X_GEN_TAC `a:A` THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`i:K`;`\x:K->A. f(SL_PUT h (a:A) x):real`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`i:K`;`h:K`] SL_PUT_COMM) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (REWRITE_RULE[GSYM RIGHT_FORALL_IMP_THM] th)
                                              (ASSUME `~(i:K=h)`)]));;

let SL_SELECT = new_definition
 `SL_SELECT (a:A) b = if b = NONE then a else @x. b = SOME x`;;
let SL_SELECT_CLAUSES = prove
 (`(!a:A. SL_SELECT a NONE = a) /\ (!a b:A. SL_SELECT a (SOME b) = b)`,
  REWRITE_TAC[SL_SELECT;option_INJ;option_DISTINCT;SELECT_REFL;SELECT_UNIQUE] THEN
  MESON_TAC[SELECT_AX]);;
let SL_OVERLAY = new_definition
 `SL_OVERLAY (c:K->A option) x i = SL_SELECT (x i) (c i)`;;
let SL_OVERLAY_HIT = prove
 (`!(i:K) (a:A) c x. SL_OVERLAY (SL_PUT i (SOME a) c) x i = a`,
  REWRITE_TAC[SL_OVERLAY;SL_PUT;SL_SELECT_CLAUSES]);;
let SL_UPDATE_CACHE = prove
 (`!(d:(real#A)list) z (ks:K list) i c f.
    IS_PMF d /\ MEM i ks ==>
    EXP_R (SL_TABLE d z ks) (\x. f (SL_OVERLAY c x)) =
    EXP_R d (\a. EXP_R (SL_TABLE d z ks)
       (\x. f (SL_OVERLAY (SL_PUT i (SOME (SL_SELECT a (c i))) c) x)))`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:A` ASSUME_TAC) (ISPEC `(c:K->A option) i`
    (prove (`!ov:A option. ov = NONE \/ ?b. ov = SOME b`, MATCH_MP_TAC option_INDUCT THEN MESON_TAC[]))) THENL
   [SUBGOAL_THEN `!(x:K->A) a. SL_OVERLAY (SL_PUT i (SOME a) c) x = SL_OVERLAY c (SL_PUT i a x)`
        ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SL_OVERLAY;SL_PUT] THEN REPEAT GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[SL_SELECT_CLAUSES];ALL_TAC] THEN
    ASM_REWRITE_TAC[SL_SELECT_CLAUSES] THEN
    MATCH_ACCEPT_TAC (BETA_RULE(MP (SPECL [`d:(real#A)list`;`z:A`;`ks:K list`;`i:K`;
       `\x:K->A. f(SL_OVERLAY c x):real`] SL_TABLE_REFRESH)
       (CONJ (ASSUME `IS_PMF (d:(real#A)list)`) (ASSUME `MEM (i:K) ks`))));
    SUBGOAL_THEN `SL_PUT (i:K) (SOME b) c = (c:K->A option)` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SL_PUT] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SL_SELECT_CLAUSES;EXP_R_CONST;PMF_WEIGHT;REAL_MUL_LID]]]);;

(* Normalized expectation of the adaptive cache experiment. *)
let SL_CACHE = new_recursive_definition num_RECURSION
 `(SL_CACHE (d:(real#A)list) (fetch:num->Q->K) (resp:num->Q->A->B)
     (next:X->Q) (upd:X->Q->B->X) f 0 s tr c st = f (s,tr,st):real) /\
  (SL_CACHE d fetch resp next upd f (SUC n) s tr c st =
    let req = next st in let i = fetch s req in
    EXP_R d (\a. let b = SL_SELECT a (c i) in let r = resp s req b in
      SL_CACHE d fetch resp next upd f n (SUC s) (CONS (req,r) tr)
        (SL_PUT i (SOME b) c) (upd st req r)))`;;
let SL_CACHE_EXP = prove
 (`!(d:(real#A)list) z (ks:K list) (fetch:num->Q->K) (resp:num->Q->A->B)
      (next:X->Q) (upd:X->Q->B->X) f n s tr c st.
   IS_PMF d /\ (!k x. s <= k /\ k < s+n ==> MEM (fetch k (next x)) ks) ==>
   SL_CACHE d fetch resp next upd f n s tr c st =
   EXP_R (SL_TABLE d z ks) (\x. f (RUN_ORACLE
     (\k req. resp k req (SL_OVERLAY c x (fetch k req))) next upd n (s,tr,st)))`,
  REPLICATE_TAC 8 GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
  [ASM_SIMP_TAC[SL_CACHE;RUN_ORACLE;EXP_R_CONST;PMF_WEIGHT;SL_TABLE_PMF;REAL_MUL_LID];ALL_TAC] THEN
  MP_TAC (ISPECL [`d:(real#A)list`;`z:A`;`ks:K list`;`(fetch:num->Q->K) s ((next:X->Q) st)`;
    `c:K->A option`;`\x:K->A. (f:num#(Q#B)list#X->real) (RUN_ORACLE
      (\k req. (resp:num->Q->A->B) k req (x ((fetch:num->Q->K) k req))) next upd (SUC n) (s,tr,st))`]
      SL_UPDATE_CACHE) THEN BETA_TAC THEN ANTS_TAC THENL
  [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SL_CACHE;LET_DEF;LET_END_DEF;RUN_ORACLE;SL_OVERLAY_HIT] THEN
  MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;
let SL_CACHE_LAW = prove
 (`!(d:(real#A)list) z (ks:K list) (fetch:num->Q->K) (resp:num->Q->A->B)
      (next:X->Q) (upd:X->Q->B->X) f n st.
   IS_PMF d /\ (!k x. k < n ==> MEM (fetch k (next x)) ks) ==>
   SL_CACHE d fetch resp next upd f n 0 [] (\i. NONE) st =
   EXP_R (SL_TABLE d z ks) (\x. f (RUN_ORACLE
     (\k req. resp k req (x (fetch k req))) next upd n (0,[],st)))`,
  REPEAT STRIP_TAC THEN MP_TAC (INST [`0`,`s:num`;`[]:(Q#B) list`,`tr:(Q#B)list`;
   `\i:K. (NONE:A option)`,`c:K->A option`] (SPEC_ALL SL_CACHE_EXP)) THEN
  ASM_SIMP_TAC[SL_OVERLAY;SL_SELECT_CLAUSES;ADD_CLAUSES;LE_0]);;

(* Use bounded words, not an injectivity assumption on all naturals. *)
let sl_seed_bij = new_type_definition "slseed" ("mk_slseed","val_slseed")
  (prove (`?x:num. x < 2 EXP 256`,EXISTS_TAC `0` THEN CONV_TAC NUM_REDUCE_CONV));;
let SL_SEED_RANGE256 = prove
 (`!a:slseed. val_slseed a < 2 EXP 256`,REWRITE_TAC[sl_seed_bij]);;
let SL_WORDS = new_definition
 `SL_WORDS = D_MAP mk_slseed (SL_UNIFORM (2 EXP 256) (2 EXP 256))`;;
let SL_NODES = new_definition
 `SL_NODES = D_MAP mk_digest128 (SL_UNIFORM (2 EXP 128) (2 EXP 128))`;;
let SL_VEC = new_definition
 `SL_VEC u = D_MAP (\v i. mk_slseed (v i)) (SL_SEEDS (2 EXP 256) u)`;;
let SL_WORDS_PMF = prove
 (`IS_PMF SL_WORDS /\ IS_PMF SL_NODES /\ (!u. IS_PMF (SL_VEC u))`,
  REWRITE_TAC[SL_WORDS;SL_NODES;SL_VEC] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IS_PMF_MAP THEN FIRST [MATCH_MP_TAC SL_UNIFORM_PMF;MATCH_MP_TAC SL_SEEDS_PMF] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SL_EXP_ON_UNIFORM = prove
 (`!s n f g. (!i. i<n ==> f i = g i) ==> EXP_R (SL_UNIFORM s n) f = EXP_R (SL_UNIFORM s n) g`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SL_UNIFORM;EXP_R;LT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;
let SL_NODE_HIT = prove
 (`!a. PROB_D SL_NODES (\x. a=x) = inv(&(2 EXP 128))`,
  GEN_TAC THEN REWRITE_TAC[SL_NODES;PROB_D_MAP] THEN
  TRANS_TAC EQ_TRANS `PROB_D (SL_UNIFORM (2 EXP 128) (2 EXP 128)) (\i. val_digest128 a = i)` THEN
  CONJ_TAC THENL [REWRITE_TAC[PROB_D_EQ_EXP_R];REWRITE_TAC[SL_UNIFORM_HIT;DIGEST128_RANGE]] THEN
  MATCH_MP_TAC SL_EXP_ON_UNIFORM THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a = mk_digest128 i <=> val_digest128 a = i` (fun e -> REWRITE_TAC[e]) THEN
  ASM_MESON_TAC[digest128_bij]);;
let SL_WORD_HIT = prove
 (`!a. PROB_D SL_WORDS (\x. a=x) = inv(&(2 EXP 256))`,
  GEN_TAC THEN REWRITE_TAC[SL_WORDS;PROB_D_MAP] THEN
  TRANS_TAC EQ_TRANS `PROB_D (SL_UNIFORM (2 EXP 256) (2 EXP 256)) (\i. val_slseed a = i)` THEN
  CONJ_TAC THENL [REWRITE_TAC[PROB_D_EQ_EXP_R];REWRITE_TAC[SL_UNIFORM_HIT;SL_SEED_RANGE256]] THEN
  MATCH_MP_TAC SL_EXP_ON_UNIFORM THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a = mk_slseed i <=> val_slseed a = i` (fun e -> REWRITE_TAC[e]) THEN
  ASM_MESON_TAC[sl_seed_bij]);;
let SL_JOIN = new_definition
 `SL_JOIN (x,y) = mk_slseed (val_digest128 x + 2 EXP 128 * val_digest128 y)`;;
let SL_HALVES = new_definition
 `SL_HALVES s = (mk_digest128 (val_slseed s MOD 2 EXP 128),
                 mk_digest128 (val_slseed s DIV 2 EXP 128))`;;
let SL_RADIX = prove
 (`!b x y. x < b /\ y < b ==> x + b*y < b*b /\
                (x + b*y) DIV b = y /\ (x + b*y) MOD b = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
  [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `b*SUC y` THEN CONJ_TAC THENL
    [REWRITE_TAC[MULT_SUC] THEN ASM_ARITH_TAC;
     REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC];
   MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_REWRITE_TAC[MULT_SYM;ADD_SYM]]);;
let SL_HALVES_JOIN = prove
 (`!p. SL_HALVES (SL_JOIN p) = p`,
  REWRITE_TAC[FORALL_PAIR_THM;SL_HALVES;SL_JOIN] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`2 EXP 128`;`val_digest128 p1`;`val_digest128 p2`] SL_RADIX) THEN
  REWRITE_TAC[DIGEST128_RANGE;ARITH_RULE `2 EXP 128 * 2 EXP 128 = 2 EXP 256`] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (fun lt -> REWRITE_TAC[EQ_MP (SPEC_ALL (SPEC
   `val_digest128 p1 + 2 EXP 128 * val_digest128 p2` (CONJUNCT2 sl_seed_bij))) lt])
    (fun th -> REWRITE_TAC[th;CONJUNCT1 digest128_bij])));;
let SL_JOIN_HALVES = prove
 (`!s. SL_JOIN (SL_HALVES s) = s`,
  GEN_TAC THEN REWRITE_TAC[SL_HALVES;SL_JOIN] THEN
  MP_TAC(SPEC `s:slseed` SL_SEED_RANGE256) THEN DISCH_TAC THEN
  SUBGOAL_THEN `val_digest128 (mk_digest128 (val_slseed s MOD 2 EXP 128)) = val_slseed s MOD 2 EXP 128 /\
                val_digest128 (mk_digest128 (val_slseed s DIV 2 EXP 128)) = val_slseed s DIV 2 EXP 128`
    STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[GSYM (CONJUNCT2 digest128_bij)] THEN
     ASM_SIMP_TAC[RDIV_LT_EQ;ARITH_RULE `~(2 EXP 128=0)`;
       ARITH_RULE `2 EXP 128 * 2 EXP 128 = 2 EXP 256`;DIVISION];
     ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [GSYM (CONJUNCT1 sl_seed_bij)] THEN
     AP_TERM_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
     MATCH_MP_TAC EQ_SYM THEN ACCEPT_TAC (CONJUNCT1 (MATCH_MP
       (SPECL [`val_slseed s`;`2 EXP 128`] DIVISION) (ARITH_RULE `~(2 EXP 128=0)`)))]);;
let SL_DUAL = new_definition `SL_DUAL = D_MAP SL_JOIN (D_PROD SL_NODES SL_NODES)`;;
let SL_DUAL_SPLIT = prove
 (`!test. EXP_R SL_DUAL (\s. test (FST (SL_HALVES s)) (SND (SL_HALVES s))) =
          EXP_R SL_NODES (\a. EXP_R SL_NODES (test a))`,
  REWRITE_TAC[SL_DUAL;EXP_R_MAP;SL_HALVES_JOIN;EXP_R_PROD;ETA_AX]);;
let SL_DUAL_UNIFORM = prove
 (`IS_PMF SL_DUAL /\ !s. PROB_D SL_DUAL (\x. s=x) = inv(&(2 EXP 256))`,
  CONJ_TAC THENL
  [SIMP_TAC[SL_DUAL;IS_PMF_MAP;IS_PMF_PROD;SL_WORDS_PMF];ALL_TAC] THEN
  SUBGOAL_THEN `!s p. s = SL_JOIN p <=> FST (SL_HALVES s) = FST p /\ SND (SL_HALVES s) = SND p`
   (fun e -> REWRITE_TAC[SL_DUAL;PROB_D_MAP;PROB_D_PROD;e]) THENL
  [MESON_TAC[SL_HALVES_JOIN;SL_JOIN_HALVES;PAIR];ALL_TAC] THEN
  GEN_TAC THEN SUBGOAL_THEN `!(a:digest128) x b. PROB_D SL_NODES (\y. a=x /\ b=y) =
                   (if a=x then &1 else &0) * inv(&(2 EXP 128))` (fun e ->
    REWRITE_TAC[e;EXP_R_RMUL;GSYM PROB_D_EQ_EXP_R;SL_NODE_HIT]) THENL
  [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SL_NODE_HIT;REAL_MUL_LID;
     REAL_MUL_LZERO] THEN REWRITE_TAC[PROB_D_EQ_EXP_R;EXP_R_CONST;REAL_MUL_RZERO];
   CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV]);;

let SL_LANES = define
 `(SL_LANES ([]:(K#K)list) = []) /\
  (SL_LANES (CONS p t) = CONS (FST p) (CONS (SND p) (SL_LANES t)))`;;
let SL_LANES_MEM = prove
 (`!l:(K#K)list. !a. MEM a (SL_LANES l) <=> ?p. MEM p l /\ (a = FST p \/ a = SND p)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SL_LANES;MEM] THEN MESON_TAC[]);;
let SL_LANES_LEN = prove
 (`!l:(K#K)list. LENGTH (SL_LANES l) = 2 * LENGTH l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SL_LANES;LENGTH] THEN ARITH_TAC);;
let SL_DUAL_TABLE = define
 `(SL_DUAL_TABLE z ([]:(K#K)list) = D_PURE (\i:K. z:digest128)) /\
  (SL_DUAL_TABLE z (CONS p l) = D_MAP (\q.
    SL_PUT (FST p) (FST (SL_HALVES (FST q))) (SL_PUT (SND p) (SND (SL_HALVES (FST q))) (SND q)))
     (D_PROD SL_DUAL (SL_DUAL_TABLE z l)))`;;
let SL_DUAL_TABLE_LAW = prove
 (`!z (ps:(K#K) list) test. EXP_R (SL_DUAL_TABLE z ps) test =
             EXP_R (SL_TABLE SL_NODES z (SL_LANES ps)) test`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SL_TABLE;SL_DUAL_TABLE;SL_LANES;EXP_R_MAP;EXP_R_PROD] THEN
  GEN_TAC THEN MATCH_ACCEPT_TAC (BETA_RULE(ISPEC
     `\a b:digest128. EXP_R (SL_TABLE SL_NODES z (SL_LANES (t:(K#K)list)))
       (\x. (test:(K->digest128)->real) (SL_PUT (FST h) a (SL_PUT (SND h) b x)))` SL_DUAL_SPLIT)));;

let SL_SEED_CONGR = prove
 (`!s u f g. 0 < s /\ (!v. (!i. i<u ==> v i < s) ==> f v = g v) ==>
             EXP_R (SL_SEEDS s u) f = EXP_R (SL_SEEDS s u) g`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[SL_SEEDS;D_PURE;EXP_R] THEN ASM_SIMP_TAC[LT];ALL_TAC] THEN
  REWRITE_TAC[SL_SEEDS;EXP_R_MAP;EXP_R_PROD] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:num->num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SL_EXP_ON_UNIFORM THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[SL_EXTEND;LT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;
let SL_REPEAT = new_definition
 `SL_REPEAT U triple (p:num->slseed) <=>
    if triple then ?k. k<U /\ ?j. j<k /\ ?i. i<j /\ p i = p j /\ p j = p k
    else ?j. j<U /\ ?i. i<j /\ p i = p j`;;
let SL_REPEAT_EQ = prove
 (`!U t. PROB_D (SL_VEC U) (SL_REPEAT U t) =
     PROB_D (SL_SEEDS (2 EXP 256) U) (if t then BAD_SEED_TRIPLE U else BAD_SEED_PAIR U)`,
  REWRITE_TAC[SL_VEC;PROB_D_MAP] THEN REWRITE_TAC[PROB_D_EQ_EXP_R] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC SL_SEED_CONGR THEN BETA_TAC THEN CONJ_TAC THENL
  [CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  X_GEN_TAC `v:num->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i j. i<j /\ j<U ==> (mk_slseed (v i) = mk_slseed (v j) <=> v i = v j)`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:num->num) i < 2 EXP 256 /\ v j < 2 EXP 256` MP_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[sl_seed_bij] THEN MESON_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[SL_REPEAT] THEN BOOL_CASES_TAC `t:bool` THEN REWRITE_TAC[BAD_SEED_PAIR;BAD_SEED_TRIPLE] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[LT_TRANS]);;
let SL_EPS = new_definition
 `SL_EPS U t = if t then &U * (&U - &1) * (&U - &2) / &6 * inv(&(2 EXP 256)) pow 2
                         else &U * (&U - &1) / &2 * inv(&(2 EXP 256))`;;
let SL_SETUP = prove
 (`!U t. PROB_D (SL_VEC U) (SL_REPEAT U t) <= SL_EPS U t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_REPEAT_EQ;SL_EPS] THEN BOOL_CASES_TAC `t:bool` THEN REWRITE_TAC[] THEN
  FIRST [MATCH_MP_TAC BAD_SEED_PAIR_BOUND;MATCH_MP_TAC BAD_SEED_TRIPLE_BOUND] THEN
  CONV_TAC NUM_REDUCE_CONV);;
