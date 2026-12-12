(* Independent reduction/challenger randomness at adaptive WOTS cuts.
   Load after slincs_v2_prob.ml. *)
let SL_PUT = new_definition
 `SL_PUT (i:K) (a:A) x j = if j=i then a else x j`;;
let SL_TABLE = define
 `(SL_TABLE (d:(real#A)list) z ([]:K list) = D_PURE (\i:K. z:A)) /\
  (SL_TABLE d z (CONS i ks) = D_MAP (\p. SL_PUT i (FST p) (SND p))
                               (D_PROD d (SL_TABLE d z ks)))`;;
let SL_TABLE_PMF = prove
 (`!(d:(real#A)list) z (ks:K list). IS_PMF d ==> IS_PMF (SL_TABLE d z ks)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[SL_TABLE;IS_PMF_PURE] THEN
  DISCH_TAC THEN MATCH_MP_TAC IS_PMF_MAP THEN MATCH_MP_TAC IS_PMF_PROD THEN ASM_SIMP_TAC[]);;
let SL_OFF = new_definition
 `SL_OFF (i:K) (x:K->A) y <=> !j. ~(j=i) ==> x j = y j`;;
let SL_SEPARATE = new_definition
 `SL_SEPARATE (f:(K->A)->(K->A)->real) <=>
    !i x x' y y'. SL_OFF i x x' /\ SL_OFF i y y' ==>
                    f x y = f x' y \/ f x y = f x y'`;;
let SL_MIXED = prove
 (`!f:(K->A)->(K->A)->real. !i x x' y y'.
    SL_SEPARATE f /\ SL_OFF i x x' /\ SL_OFF i y y' ==>
    f x y + f x' y' = f x y' + f x' y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_SEPARATE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `SL_OFF (i:K) (x':K->A) x /\ SL_OFF i (y':K->A) y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SL_OFF]; ALL_TAC] THEN
  REMOVE_THEN "sep" (fun h -> MAP_EVERY (MP_TAC o (fun vs -> SPECL (`i:K`::vs) h))
   [[`x:K->A`;`x':K->A`;`y:K->A`;`y':K->A`];[`x':K->A`;`x:K->A`;`y:K->A`;`y':K->A`];
    [`x:K->A`;`x':K->A`;`y':K->A`;`y:K->A`];[`x':K->A`;`x:K->A`;`y':K->A`;`y:K->A`]]) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;
let SL_DIAGONAL = prove
 (`!d:(real#A)list. !f:A->A->real. IS_PMF d /\
   (!a b. f a a + f b b = f a b + f b a) ==>
    EXP_R d (\x. f x x) = EXP_R d (\x. EXP_R d (f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `EXP_R d (\a. EXP_R d (\b. (f:A->A->real) a a + f b b)) =
                EXP_R d (\a. EXP_R d (\b. f a b + f b a))` MP_TAC THENL
  [ASM_REWRITE_TAC[];
   SUBGOAL_THEN `TOTAL_W (d:(real#A)list) = &1` (fun wt ->
     REWRITE_TAC[EXP_R_ADD;EXP_R_CONST;wt;REAL_MUL_LID;ETA_AX]) THENL
    [ASM_MESON_TAC[IS_PMF];ALL_TAC] THEN
   MP_TAC(ISPECL [`d:(real#A)list`;`d:(real#A)list`;`f:A->A->real`] EXP_R_COMM) THEN
   REWRITE_TAC[ETA_AX] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
   MATCH_ACCEPT_TAC (REAL_ARITH `!a b:real. a+a=b+b ==> a=b`)]);;
let SL_SEPARATE_TABLES = prove
 (`!(d:(real#A)list) z (ks:K list) f.
   IS_PMF d /\ SL_SEPARATE f ==>
   EXP_R (SL_TABLE d z ks) (\x. f x x) =
   EXP_R (D_PROD (SL_TABLE d z ks) (SL_TABLE d z ks)) (\p. f (FST p) (SND p))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SL_TABLE;EXP_R_PROD;D_PURE;EXP_R;REAL_MUL_LID;REAL_ADD_RID];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. SL_SEPARATE (\x y. (f:(K->A)->(K->A)->real)
                           (SL_PUT h a x) (SL_PUT h a y))` ASSUME_TAC THENL
  [GEN_TAC THEN REWRITE_TAC[SL_SEPARATE] THEN REPEAT STRIP_TAC THEN
   UNDISCH_TAC `SL_SEPARATE (f:(K->A)->(K->A)->real)` THEN REWRITE_TAC[SL_SEPARATE] THEN
   DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `i:K` THEN REWRITE_TAC[SL_OFF;SL_PUT] THEN
   REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[SL_OFF];ALL_TAC] THEN
  REWRITE_TAC[SL_TABLE;EXP_R_PROD;EXP_R_MAP] THEN
  SUBGOAL_THEN `!a:A. EXP_R (SL_TABLE d z t) (\x. (f:(K->A)->(K->A)->real)
     (SL_PUT h a x) (SL_PUT h a x)) =
     EXP_R (SL_TABLE d z t) (\x. EXP_R (SL_TABLE d z t) (\y. f (SL_PUT h a x) (SL_PUT h a y)))`
    (fun th -> ONCE_REWRITE_TAC[th]) THENL
  [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `\x y. (f:(K->A)->(K->A)->real) (SL_PUT h (a:A) x) (SL_PUT h a y)`) THEN
   ASM_SIMP_TAC[EXP_R_PROD]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. EXP_R (SL_TABLE d z t) (\x. EXP_R d (\b. EXP_R (SL_TABLE d z t)
      (\y. (f:(K->A)->(K->A)->real) (SL_PUT h a x) (SL_PUT h b y)))) =
     EXP_R d (\b. EXP_R (SL_TABLE d z t) (\x. EXP_R (SL_TABLE d z t)
      (\y. f (SL_PUT h a x) (SL_PUT h b y))))` (fun th -> REWRITE_TAC[th]) THENL
  [GEN_TAC THEN MATCH_ACCEPT_TAC EXP_R_COMM;ALL_TAC] THEN
  MP_TAC (ISPECL [`d:(real#A)list`;`\a b:A. EXP_R (SL_TABLE d z t) (\x. EXP_R (SL_TABLE d z t)
     (\y. (f:(K->A)->(K->A)->real) (SL_PUT h a x) (SL_PUT h b y)))`] SL_DIAGONAL) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM EXP_R_ADD] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC SL_MIXED THEN EXISTS_TAC `h:K` THEN ASM_SIMP_TAC[SL_OFF;SL_PUT]);;

(* Lower-level message actually signed by a particular key. *)
let SL_SOURCE = new_definition
 `SL_SOURCE wv fn fq ws wq ht (def:A) (p:S) flv x t l tr lf =
   if l=0 then BUILD_FORS_PK fn fq def p flv (tr*256 + lf)
   else if l=1 then BUILD_HT_ROOT0 wv fn fq ws wq ht def p flv x t (tr*256 + lf)
   else BUILD_HT_ROOT1 wv fn fq ws wq ht def p flv x t lf`;;
let SL_SOURCE_AT = prove
 (`!wv fn fq ws wq ht (def:A) (p:S) flv x t J l.
   SL_SOURCE wv fn fq ws wq ht def p flv x t l (HT_TREE J l) (HT_LEAF J l) =
   HONEST_TARGET_MSG wv fn fq ws wq ht def p flv x t J l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_SOURCE;HT_TREE;HT_LEAF;HONEST_TARGET_MSG;ARITH] THEN
  ASM_CASES_TAC `l=0` THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `l=1` THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC (SPECL [`J DIV 256`;`256`] DIVISION) THEN
  REWRITE_TAC[DIV_DIV;ARITH_RULE `256*256=65536`;ARITH] THEN ARITH_TAC);;
let SL_LOCAL_EQ = new_definition
 `SL_LOCAL_EQ wv fn fq ws wq ht (def:A) (p:S) flv x y t <=>
   !l tr lf c. let m = SL_SOURCE wv fn fq ws wq ht def p flv x t l tr lf in
      HYBRID_WOTS_CUT wv ws p x t l tr lf m c = HYBRID_WOTS_CUT wv ws p y t l tr lf m c /\
      HYBRID_WOTS_END wv ws p x t l tr lf m c = HYBRID_WOTS_END wv ws p y t l tr lf m c`;;
let SL_PK_EQ = prove
 (`!wv fn fq ws wq ht (def:A) (p:S) flv x y t.
   SL_LOCAL_EQ wv fn fq ws wq ht def p flv x y t ==>
   !l tr lf. let m = SL_SOURCE wv fn fq ws wq ht def p flv x t l tr lf in
       HYBRID_WOTS_PK wv ws wq def p x t l tr lf m = HYBRID_WOTS_PK wv ws wq def p y t l tr lf m`,
  REWRITE_TAC[SL_LOCAL_EQ;LET_DEF;LET_END_DEF;FORALL_AND_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[HYBRID_WOTS_PK]);;
let SL_ROOT_AUTH_EQ = prove
 (`!wv fn fq ws wq ht (def:A) (p:S) flv x y t.
   SL_LOCAL_EQ wv fn fq ws wq ht def p flv x y t ==>
   BUILD_HT_ROOT2 wv fn fq ws wq ht def p flv y t = BUILD_HT_ROOT2 wv fn fq ws wq ht def p flv x t /\
   (!J l. HONEST_TARGET_MSG wv fn fq ws wq ht def p flv y t J l =
          HONEST_TARGET_MSG wv fn fq ws wq ht def p flv x t J l) /\
   (!J l. BUILD_HT_AUTH wv fn fq ws wq ht def p flv y t J l =
          BUILD_HT_AUTH wv fn fq ws wq ht def p flv x t J l)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun eq ->
   let pk = REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP (SPEC_ALL SL_PK_EQ) eq) in
   MAP_EVERY (fun l -> ASSUME_TAC (REWRITE_RULE[SL_SOURCE;ARITH] (SPEC l pk))) [`0`;`1`;`2`]) THEN
  SUBGOAL_THEN `!tr. BUILD_HT_ROOT0 wv fn fq ws wq ht (def:A) (p:S) flv y t tr =
                      BUILD_HT_ROOT0 wv fn fq ws wq ht def p flv x t tr` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BUILD_HT_ROOT0];ALL_TAC] THEN
  SUBGOAL_THEN `!tr. BUILD_HT_ROOT1 wv fn fq ws wq ht (def:A) (p:S) flv y t tr =
                      BUILD_HT_ROOT1 wv fn fq ws wq ht def p flv x t tr` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BUILD_HT_ROOT1];ALL_TAC] THEN
  ASM_REWRITE_TAC[BUILD_HT_ROOT2;HONEST_TARGET_MSG;BUILD_HT_AUTH]);;
let SL_SIGN_AND_BAD = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) p sk x y t.
   SL_LOCAL_EQ wv fn fq ws wq ht def p (FORS_LEAF_HASHES fl p sk) x y t ==>
   BUILD_HT_ROOT2 wv fn fq ws wq ht def p (FORS_LEAF_HASHES fl p sk) y t =
    BUILD_HT_ROOT2 wv fn fq ws wq ht def p (FORS_LEAF_HASHES fl p sk) x t /\
   (!r m. SIGN_HYBRID hm wv fl fn fq ws wq ht def p sk y t r m =
          SIGN_HYBRID hm wv fl fn fq ws wq ht def p sk x t r m) /\
   (!Q:(M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list))list. !m sig.
      BAD_COL_FOR_USER hm wv fl fn fq ws wq ht def p sk y t Q m sig <=>
      BAD_COL_FOR_USER hm wv fl fn fq ws wq ht def p sk x t Q m sig)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun eq ->
    let pk = MATCH_MP SL_PK_EQ eq and loc = REWRITE_RULE[SL_LOCAL_EQ] eq in
    let atslot th = GEN `J:num` (GEN `l:num` (REWRITE_RULE [LET_DEF;LET_END_DEF;SL_SOURCE_AT]
                   (SPECL [`l:num`;`HT_TREE J l`;`HT_LEAF J l`] th))) in
    STRIP_ASSUME_TAC (MATCH_MP SL_ROOT_AUTH_EQ eq) THEN
    ASSUME_TAC (atslot pk) THEN ASSUME_TAC (REWRITE_RULE[FORALL_AND_THM] (atslot loc))) THEN
  REWRITE_TAC[FORALL_PAIR_THM;SIGN_HYBRID;BAD_COL_FOR_USER;LET_DEF;LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let SL_OBS = new_definition
 `SL_OBS (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
     (p:num->S) sk wz t (rr:num->num#M->R) (init:(num->S#A)->ASt) next update
     (forge:ASt->num#M#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))) q =
    let ex = EXEC_G2T hm wv fl fn fq ws wq ht def p sk wz rr t init next update q in
    (VK_HYBRID wv fl fn fq ws wq ht def p sk wz t,ex,
     MU_BAD_COL_AT hm wv fl fn fq ws wq ht def p sk wz t forge ex)`;;
let SL_OBS_EQ = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
      (p:num->S) sk x y t rr (init:(num->S#A)->ASt) next update forge q.
   (!u. SL_LOCAL_EQ wv fn fq ws wq ht def (p u) (FORS_LEAF_HASHES fl (p u) (sk u)) (x u) (y u) t)
   ==> SL_OBS hm wv fl fn fq ws wq ht def p sk x t rr init next update forge q =
       SL_OBS hm wv fl fn fq ws wq ht def p sk y t rr init next update forge q`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun all ->
    let step = MATCH_MP SL_SIGN_AND_BAD (SPEC `u:num` all) in
    MAP_EVERY (ASSUME_TAC o GEN `u:num`) (CONJUNCTS (SPEC_ALL step))) THEN
  ASM_REWRITE_TAC[SL_OBS;EXEC_G2T;VK_HYBRID_FUN;MU_BAD_COL_AT;LET_DEF;LET_END_DEF]);;

(* u,layer,tree,leaf,chain are the table key; j is the fixed step. *)
let SL_GRID = new_definition
 `SL_GRID (x:num#num#num#num#num->A) u l tr lf c = x(u,l,tr,lf,c)`;;
let SL_REPLY = new_definition
 `SL_REPLY (ws:S->num->num->num->num->num->A->A) p j hid u l tr lf c =
       ws (p u) l tr lf c j (SL_GRID hid u l tr lf c)`;;
let SL_UD_COINS = new_definition
 `SL_UD_COINS j (w:num->num->num->num->num->A) z loc ans u =
    if j=0 then (loc u,ans u,ans u,ans u)
    else if j=1 then (w u,loc u,ans u,ans u)
    else (w u,z u,loc u,ans u)`;;
let SL_ROUTE = prove
 (`!j (wv:A->num list) (ws:S->num->num->num->num->num->A->A) p w z x x' y y' u l tr lf c m.
    j<3 /\ (if j+1 < CUT_POINT_OF wv m c
              then y(u,l,tr,lf,c) = y'(u,l,tr,lf,c)
              else x(u,l,tr,lf,c) = x'(u,l,tr,lf,c)) ==>
    let v = SL_UD_COINS j w z (SL_GRID x) (SL_REPLY ws p j y) u in
    let v' = SL_UD_COINS j w z (SL_GRID x') (SL_REPLY ws p j y') u in
    HYBRID_WOTS_CUT wv ws (p u) v (j+1) l tr lf m c =
       HYBRID_WOTS_CUT wv ws (p u) v' (j+1) l tr lf m c /\
    HYBRID_WOTS_END wv ws (p u) v (j+1) l tr lf m c =
       HYBRID_WOTS_END wv ws (p u) v' (j+1) l tr lf m c`,
  GEN_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `j<3 <=> j=0 \/ j=1 \/ j=2`;IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SL_UD_COINS;LET_DEF;LET_END_DEF;ARITH;HYBRID_WOTS_CUT;HYBRID_WOTS_END;
    HYBRID_CHAIN_VAL;SL_GRID;SL_REPLY] THEN
  COND_CASES_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;
let SL_UD_FRAME = new_definition
 `SL_UD_FRAME (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
     p sk w z j rr (init:(num->S#A)->ASt) next update forge q x ans =
    SL_OBS hm wv fl fn fq ws wq ht def p sk
      (SL_UD_COINS j w z (SL_GRID x) ans) (j+1) rr init next update forge q`;;
let SL_UD_SEPARATE = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
     p sk w z j rr (init:(num->S#A)->ASt) next update forge q test. j<3 ==>
    SL_SEPARATE (\x y. test (SL_UD_FRAME hm wv fl fn fq ws wq ht def p sk w z j rr init next update forge q
                      x (SL_REPLY ws p j y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_SEPARATE;SL_UD_FRAME;FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:num`;`l0:num`;`tr0:num`;`lf0:num`;`c0:num`] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `j+1 < CUT_POINT_OF wv
    (SL_SOURCE wv fn fq ws wq ht (def:A) ((p:num->S) u0) (FORS_LEAF_HASHES (fl:S->num->num->num->A->A) (p u0) (sk u0))
       (SL_UD_COINS j w z (SL_GRID x) (SL_REPLY ws p j y) u0) (j+1) l0 tr0 lf0) c0` THENL
  [DISJ1_TAC;DISJ2_TAC] THEN AP_TERM_TAC THEN MATCH_MP_TAC SL_OBS_EQ THEN
  REWRITE_TAC[SL_LOCAL_EQ;LET_DEF;LET_END_DEF] THEN
  MAP_EVERY X_GEN_TAC [`u:num`;`l:num`;`tr:num`;`lf:num`;`c:num`] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] SL_ROUTE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[SL_OFF]) THEN
  ASM_CASES_TAC `((u:num),(l:num),(tr:num),(lf:num),(c:num)) = (u0,l0,tr0,lf0,c0)` THENL
   [POP_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[COND_ID];
    POP_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[COND_ID]]);;

(* The local grid and the challenge preimages are now independent. The
   observable includes the entire strategy trace and the BadCol decision. *)
let SL_UD_RESAMPLING =
  let sep = UNDISCH (SPEC_ALL SL_UD_SEPARATE) in
  let th = ISPECL [`d:(real#A)list`;`a:A`;`ks:(num#num#num#num#num)list`;
                   rand(concl sep)] SL_SEPARATE_TABLES in
  let pmf = lhand(lhand(concl th)) in
  GEN_ALL (DISCH `j<3` (DISCH pmf (BETA_RULE (MP th (CONJ (ASSUME pmf) sep)))));;
let SL_REPLY_FUN = GEN_ALL (REWRITE_RULE[ETA_AX]
  (itlist ABS [`l:num`;`tr:num`;`lf:num`;`c:num`] (SPEC_ALL SL_REPLY)));;
let SL_OBS_STEP = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
     p sk w z j rr (init:(num->S#A)->ASt) next update forge q x. j<3 ==>
    SL_UD_FRAME hm wv fl fn fq ws wq ht def p sk w z j rr init next update forge q
                      x (SL_REPLY ws p j x) =
    SL_OBS hm wv fl fn fq ws wq ht def p sk
      (SL_UD_COINS j w z (SL_GRID x) (SL_REPLY ws p j x)) j rr init next update forge q`,
  let hop h b wz = map (REWRITE_RULE[LET_DEF;LET_END_DEF;wz]) [h;b] in
  let steps = hop HYBRID_TREE_HOP1_REAL BAD_COL_HOP1_REAL WZ_HOP1_REAL @
              hop HYBRID_TREE_HOP2_REAL BAD_COL_HOP2_REAL WZ_HOP2_REAL @
              hop HYBRID_TREE_HOP3_REAL BAD_COL_HOP3_REAL WZ_HOP3_REAL in
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `j<3 <=> j=0 \/ j=1 \/ j=2`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SL_UD_FRAME;SL_OBS;EXEC_G2T;VK_HYBRID_FUN;MU_BAD_COL_AT;SL_UD_COINS;
              LET_DEF;LET_END_DEF;ARITH;SL_REPLY_FUN] THEN REWRITE_TAC steps THEN
  CONV_TAC (DEPTH_CONV (CHANGED_CONV (FIRST_CONV (map REWR_CONV PROB_FUTURE_RULES)))) THEN
  REFL_TAC);;
let SL_UD_VIEWS_EQUAL =
  let hop = UNDISCH (SPEC_ALL SL_OBS_STEP) in
  let res = UNDISCH (UNDISCH (SPEC_ALL SL_UD_RESAMPLING)) in
  let eq = REWRITE_RULE[GEN `x:num#num#num#num#num->A` hop] res in
  if aconv (concl eq) (concl res) then failwith "step not applied" else
  GEN_ALL (DISCH_ALL eq);;

(* Unpack each PRF distinguisher *before* testing for a forgery. The
   returned objects are the public key vector and the complete run. *)
let sl_prf_frame b eq =
  let e = concl (REWRITE_RULE [b;LET_DEF;LET_END_DEF] (SPEC_ALL eq)) in
  let view t = match strip_comb t with
    | (c,args) when fst(dest_const c) = "MU_SUF_WIN" -> mk_pair(el 9 args,last args)
    | _ -> failwith "expected win predicate" in
  let target = mk_eq(view(lhs e),view(rhs e)) in
  GEN_ALL (prove (target,
    REWRITE_TAC[PAIR_EQ;EXEC_G1;B_PRFMSG_EXEC;EXEC_G2T;EXEC_G0_LAZY;VK_HYBRID_FUN;
      LET_DEF;LET_END_DEF;GSYM KEYGEN_TOP_G0_EQ_FULL;GSYM SIGN_LAZY_G0_EQ_FULL]));;
let SL_PRFS_REAL_FRAME = sl_prf_frame B_PRFS B_PRFS_REAL_IFF_G0;;
let SL_PRFS_IDEAL_FRAME = sl_prf_frame B_PRFS B_PRFS_IDEAL_IFF_G1;;
let SL_PRFMSG_REAL_FRAME = sl_prf_frame B_PRFMSG B_PRFMSG_REAL_IFF_G1;;
let SL_PRFMSG_IDEAL_FRAME = sl_prf_frame B_PRFMSG B_PRFMSG_IDEAL_IFF_G2;;

(* Log all replies of the two terminal simulations in the adversary
   state. The reductions' own opening/digest ledgers remain private. *)
let SL_OPRE_TRACE = prove
 (`!op next (update:X->Q->A->X) q s tr ol st.
   let t = B_OPRE_LOOP (op:num->Q->L list#A) (\z. next (SND z))
     (\z req a. (CONS (req,a) (FST z),update (SND z) req a)) q (s,ol,tr,st) in
   (FST t,FST(SND t),SND(SND(SND t))) = B_OPRE_LOOP op next update q (s,ol,st) /\
   (FST t,SND(SND t)) = RUN_ORACLE (\i x. SND (op i x)) next update q (s,tr,st)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;B_OPRE_LOOP;RUN_ORACLE] THEN
  REPEAT GEN_TAC THEN FIRST_X_ASSUM MATCH_ACCEPT_TAC);;
let SL_ITSR_TRACE = prove
 (`!(op:num->(U#M)->R#A) next (update:X->(U#M)->(R#A)->X) q s tr il st.
   let t = B_ITSR_LOOP op (\z. next (SND z))
     (\z req a. (CONS (req,a) (FST z),update (SND z) req a)) q (s,il,tr,st) in
   (FST t,FST(SND t),SND(SND(SND t))) = B_ITSR_LOOP op next update q (s,il,st) /\
   (FST t,SND(SND t)) = RUN_ORACLE op next update q (s,tr,st)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;B_ITSR_LOOP;RUN_ORACLE] THEN
  REPEAT GEN_TAC THEN FIRST_X_ASSUM MATCH_ACCEPT_TAC);;
let SL_TERMINAL_FRAMES = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
     (p:num->S) sk w z1 z2 z3 rr (init:(num->S#A)->ASt) next update q.
   let wz = (\u. (w u,z1 u,z2 u,z3 u)) in
   let images = (\u. FORS_LEAF_HASHES fl (p u) (sk u)) in
   let trace = (\vk. ([],init vk)) in let ask = (\z. next (SND z)) in
   let put = (\z req a. (CONS (req,a) (FST z),update (SND z) req a)) in
   let i = B_ITSR_RUN hm wv fl fn fq ws wq ht def p sk wz rr trace ask put q in
   let a = B_OPRE_RUN hm wv fn fq ws wq ht def p images wz sk rr trace ask put q in
   let b = B_PRE_EXEC hm wv fl fn fq ws wq ht def p sk (REAL_SM_PRE_CHAL ws p w z1 z2 z3)
      (REAL_SM_PRE_W0_ZERO wv fl fn fq ws wq ht def p sk w z1 z2 z3) rr init next update q in
   let g = EXEC_G2T hm wv fl fn fq ws wq ht def p sk wz rr 3 init next update q in
   ((FST i,SND(SND i)),(FST a,SND(SND a)),b) = (g,g,g)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;B_PRE_EXEC_EQ_G3;B_ITSR_RUN;B_OPRE_RUN;EXEC_G2T;
              VK_HYBRID_FUN;PAIR_EQ] THEN
  REWRITE_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] SL_OPRE_TRACE;
              REWRITE_RULE[LET_DEF;LET_END_DEF] SL_ITSR_TRACE] THEN
  REWRITE_TAC[SIGN_VIA_OPRE_ORACLE;SIGN_HYBRID;LET_DEF;LET_END_DEF]);;

(* Joint distribution of these views. z ranges over a common probability
   space, so it can include the private randomness of a strategy. Project
   each parameter (including the coins shared between wrappers) from z.
   The three UD marginals additionally admit independent resampling above. *)
let SL_JOINT_FRAME_LAW =
  let z = `z:Omega` in
  let reindex i eq =
    let bind v = mk_comb(mk_var("f" ^ string_of_int i ^ "_" ^ fst(dest_var v),
                       mk_fun_ty `:Omega` (type_of v)),z),v in
    INST (map bind (frees(concl eq))) eq in
  let hop j = let n = mk_small_numeral j in
    MP (INST [n,`j:num`] (SPEC_ALL SL_OBS_STEP)) (EQT_ELIM(NUM_LT_CONV(mk_comb(`(<)`,n) |> fun t -> mk_comb(t,`3`)))) in
  let laws = map SPEC_ALL [SL_PRFS_REAL_FRAME;SL_PRFS_IDEAL_FRAME;
    SL_PRFMSG_REAL_FRAME;SL_PRFMSG_IDEAL_FRAME;B_TCR_PHASE1_ROOT_EQ;
    B_TCR_PHASE2_EQ_G2;REWRITE_RULE[LET_DEF;LET_END_DEF] SL_TERMINAL_FRAMES] @
    map hop [0;1;2] in
  let pair e f = MK_COMB(AP_TERM (rator(rator(mk_pair(lhs(concl e),lhs(concl f))))) e,f) in
  let frames = end_itlist pair (List.mapi reindex laws) in
  let test = mk_var("test",mk_fun_ty (type_of(lhs(concl frames))) `:real`) in
  GEN_ALL(AP_TERM `EXP_R (d:(real#Omega)list)` (ABS z (AP_TERM test frames)));;
