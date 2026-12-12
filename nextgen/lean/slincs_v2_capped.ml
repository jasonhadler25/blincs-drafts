(* Capped games: first average over the four inner WOTS grids, then
   over all other draws (including the private strategy seed). Only
   then take the five absolute differences. Requires slincs_v2_targets
   and slincs_v2_registration. *)
let SL_BOOL = new_definition `SL_BOOL b = if b then &1 else &0`;;
let SL_AVG = new_definition
 `SL_AVG (d:(real#X)list) f = EXP_R d (\w. EXP_R d (\a. EXP_R d (\b. EXP_R d (\c. f w a b c))))`;;
let SL_RATE = new_definition
 `SL_RATE (d:(real#X)list) E = SL_AVG d (\w a b c. SL_BOOL (E w a b c))`;;
let SL_AVG4 = prove
 (`!d:(real#X)list. !f. SL_AVG d f = EXP_R (D_PROD d (D_PROD d (D_PROD d d)))
                    (\v. f (FST v) (FST(SND v)) (FST(SND(SND v))) (SND(SND(SND v))))`,
  REWRITE_TAC[SL_AVG;EXP_R_PROD]);;
let SL_RATE4 = prove
 (`!d:(real#X)list. !f. SL_RATE d f = PROB_D (D_PROD d (D_PROD d (D_PROD d d)))
                    (\v. f (FST v) (FST(SND v)) (FST(SND(SND v))) (SND(SND(SND v))))`,
  REWRITE_TAC[SL_RATE;SL_AVG4;PROB_D_EQ_EXP_R;SL_BOOL]);;
let SL_WF4 = prove
 (`!d:(real#X)list. IS_PMF d ==> WF_DIST (D_PROD d (D_PROD d (D_PROD d d)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (MESON[IS_PMF]
    `!d:(real#A)list. IS_PMF d ==> WF_DIST d`) THEN ASM_SIMP_TAC[IS_PMF_PROD]);;
let SL_RATE_UB = prove
 (`!d:(real#X)list. !f. IS_PMF d ==> SL_RATE d f <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SL_AVG (d:(real#X)list) (\w a b c. &1) = &1` (fun e ->
    GEN_REWRITE_TAC RAND_CONV [GSYM e]) THENL
  [ASM_SIMP_TAC[SL_AVG;EXP_R_CONST;PMF_WEIGHT;REAL_MUL_LID];ALL_TAC] THEN
  REWRITE_TAC[SL_RATE;SL_AVG4] THEN MATCH_MP_TAC EXP_R_MONO THEN BETA_TAC THEN CONJ_TAC THENL
  [ASM_SIMP_TAC[SL_WF4];REWRITE_TAC[SL_BOOL] THEN GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC]);;
let SL_RATE_LE = prove
 (`!d:(real#X)list. !f g. IS_PMF d /\ (!w a b c. f w a b c ==> g w a b c) ==>
                   SL_RATE d f <= SL_RATE d g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_RATE4] THEN MATCH_MP_TAC PROB_D_MONO THEN
  ASM_SIMP_TAC[SL_WF4]);;
let SL_RATE_OR = prove
 (`!d:(real#X)list. !f g h. IS_PMF d /\ (!w a b c. f w a b c ==> g w a b c \/ h w a b c) ==>
                   SL_RATE d f <= SL_RATE d g + SL_RATE d h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `SL_RATE (d:(real#X)list) (\w a b c. g w a b c \/ h w a b c)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC SL_RATE_LE THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[SL_RATE4] THEN MATCH_MP_TAC PROB_D_OR_LE THEN ASM_SIMP_TAC[SL_WF4]]);;
let SL_RATE_OR3 = prove
 (`!d:(real#X)list. !f g h i. IS_PMF d /\ (!w a b c. f w a b c ==> g w a b c \/ h w a b c \/ i w a b c) ==>
                   SL_RATE d f <= SL_RATE d g + (SL_RATE d h + SL_RATE d i)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `SL_RATE (d:(real#X)list) g + SL_RATE d (\w a b c. h w a b c \/ i w a b c)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC SL_RATE_OR THEN ASM_REWRITE_TAC[];
   MATCH_MP_TAC REAL_LE_LADD_IMP THEN MATCH_MP_TAC SL_RATE_OR THEN ASM_REWRITE_TAC[]]);;

let SL_CODEC = new_definition
 `SL_CODEC (enc:(S#A)->B) dec (es:(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))->B) ds <=>
    (!v. dec(enc v) = SOME v) /\ (!s t. SIG_COORD_EQ s t ==> es s = es t) /\
    (!b s. ds b = SOME s ==> es s = b)`;;
let SL_INIT = new_definition
 `SL_INIT (enc:V->B) (ib:(num->B)->X) vk = ib (\u. enc (vk u))`;;
let SL_UPD = new_definition
 `SL_UPD (es:Sig->B) (ub:X->Q->B->X) st req s = ub st req (es s)`;;
let SL_FORGE = new_definition
 `SL_FORGE (ds:B->Sig option) d (fb:X->num#M#B) st =
    (FST(fb st),FST(SND(fb st)),SL_SELECT d (ds (SND(SND(fb st)))))`;;
let SL_BYTE_OK = new_definition
 `SL_BYTE_OK (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    (enc:S#A->B) dec ds vk (fb:X->num#M#B) (ex:num#(((num#M)#B)list)#X) <=>
    let out = fb (SND(SND ex)) in
    VERIFY_BYTES hm wv fl fn fq ws wq ht def dec ds (enc (vk (FST out))) (FST(SND out)) (SND(SND out)) /\
    ~(MEM ((FST out,FST(SND out)),SND(SND out)) (FST(SND ex)))`;;
let SL_FRESH_MAP = prove
 (`!tr u m b (es:A->B). ~MEM ((u,(m:M)),b) (MAP (\p. (FST p,es (SND p))) tr) ==>
    !q. MEM q (USER_HISTORY u tr) ==> ~(FST q = m /\ es (SND q) = b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[MEM_USER_HISTORY_IFF] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~MEM ((u:num,m:M),b) (MAP (\p. (FST p,(es:A->B) (SND p))) tr)` THEN
  REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `((u:num,p1:M),p2:A)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]]);;
let SL_LIFT_WIN = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    (enc:S#A->B) dec es ds d vk (fb:X->num#M#B) rb
    (rs:num#(((num#M)#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list)))list)#X).
    SL_CODEC enc dec es ds /\ FST(SND rb) = MAP (\p. (FST p,es (SND p))) (FST(SND rs)) /\
    SND(SND rb) = SND(SND rs) /\ SL_BYTE_OK hm wv fl fn fq ws wq ht def enc dec ds vk fb rb ==>
    MU_SUF_WIN hm wv fl fn fq ws wq ht def vk (SL_FORGE ds d fb) rs`,
  REWRITE_TAC[SL_CODEC;SL_BYTE_OK;MU_SUF_WIN;SL_FORGE;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> CHOOSE_THEN ASSUME_TAC (MATCH_MP VERIFY_BYTES_SOME_SIG th)) THEN
  FIRST_ASSUM(fun th -> if is_eq (concl th) && is_comb (lhs(concl th)) &&
    fst(dest_const(rator(lhs(concl th))))="SND" then RULE_ASSUM_TAC(REWRITE_RULE[th]) else failwith "state") THEN
  ASM_REWRITE_TAC[SL_SELECT_CLAUSES] THEN MATCH_MP_TAC BYTE_FORGERY_IMPLIES_SPEC_FORGERY THEN
  MAP_EVERY EXISTS_TAC [`enc:S#A->B`;`dec:B->(S#A)option`;
    `es:(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))->B`;
    `ds:B->(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))option`;
    `SND(SND((fb:X->num#M#B) (SND(SND(rs:num#(((num#M)#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list)))list)#X)))))`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SL_FRESH_MAP THEN
  FIRST_X_ASSUM (fun th -> ignore(dest_neg(concl th)); MP_TAC th) THEN ASM_REWRITE_TAC[]);;

let SL_INIT_FUN = GEN_ALL(REWRITE_RULE[ETA_AX] (ABS `vk:num->V` (SPEC_ALL SL_INIT)));;
let SL_UPD_FUN = GEN_ALL(REWRITE_RULE[ETA_AX]
   (itlist ABS [`st:X`;`req:Q`;`s:Sig`] (SPEC_ALL SL_UPD)));;
let SL_BYTE_WIN = new_definition
 `SL_BYTE_WIN (ps:S->S->S) pf pw (pm:S->O->M->R) hm wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    (enc:S#A->B) dec es ds key p opt (ib:(num->B)->X) next ub fb q <=>
    let vk = (\i. (p i,KEYGEN_TOP_G0 ws wq ht def (p i) (pw (key i)))) in
    let rb = EXEC_G0_BYTES ps pf pw pm hm wv fl fn fq ws wq ht def enc es key p opt ib next ub q in
    SL_BYTE_OK hm wv fl fn fq ws wq ht def enc dec ds vk fb rb`;;
let SL_BYTE_IMP = prove
 (`!(ps:S->S->S) pf pw (pm:S->O->M->R) hm wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    (enc:S#A->B) dec es ds d key p opt (ib:(num->B)->X) next ub fb q a b c.
   SL_CODEC enc dec es ds /\ SL_BYTE_WIN ps pf pw pm hm wv fl fn fq ws wq ht def enc dec es ds key p opt ib next ub fb q ==>
   B_PRFS pm hm wv fl fn fq ws wq ht def p a b c opt (SL_INIT enc ib) next (SL_UPD es ub)
    (SL_FORGE ds d fb) q ((\i. ps (key i) (p i)),(\i. pf (key i)),(\i. pw (key i)))`,
  REWRITE_TAC[SL_BYTE_WIN;LET_DEF;LET_END_DEF;B_PRFS_REAL_IFF_G0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun h -> if fst(dest_const(fst(strip_comb(concl h))))="SL_BYTE_OK" then
      let rb = last(snd(strip_comb(concl h))) in
      MATCH_MP_TAC SL_LIFT_WIN THEN EXISTS_TAC `enc:S#A->B` THEN EXISTS_TAC `dec:B->(S#A)option` THEN
      EXISTS_TAC `es:(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))->B` THEN EXISTS_TAC rb
      else failwith "byte") THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXEC_G0_BYTES;EXEC_G0_LAZY;LET_DEF;LET_END_DEF;SL_INIT_FUN;SL_UPD_FUN] THEN
  W(fun (_,goal) ->
    let resp = hd(snd(strip_comb(rand(rand(rhs(rand goal)))))) in
    let tr = GEN_ALL (INST [`[]:(Q#R)list`,`tr:(Q#R)list`] (SPEC_ALL RUN_ORACLE_LIFT_BYTE)) in
    let t = PART_MATCH (fun e -> hd(snd(strip_comb(rand(rand(rhs(rand e)))))))
             (GEN_ALL (CONJUNCT2 (REWRITE_RULE[LET_DEF;LET_END_DEF;MAP] (SPEC_ALL tr)))) resp in
    MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE t))));;

(* For an outside draw, the four inner independent grids are the starts
   and the three replacement layers. The next unused grid provides the
   challenge secrets in each real UD game, or uniform answers in ideal. *)
let SL_TEST = new_definition
 `SL_TEST (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
     (forge:X->num#M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list))
     (v:(num->S#A)#(num#(((num#M)#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list)))list)#X)#bool) <=>
   MU_SUF_WIN hm wv fl fn fq ws wq ht def (FST v) forge (FST(SND v)) /\ ~SND(SND v)`;;
let SL_ALL = new_definition
 `SL_ALL (w:num#num#num#num#num->A) (a:num#num#num#num#num->A)
       (b:num#num#num#num#num->A) (c:num#num#num#num#num->A) u =
    (SL_GRID w u,SL_GRID a u,SL_GRID b u,SL_GRID c u)`;;
let SL_ALL_FUN = GEN_ALL(REWRITE_RULE[ETA_AX] (ABS `u:num` (SPEC_ALL SL_ALL)));;
let SL_CLEAN = new_definition
 `SL_CLEAN (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q t w a b c <=>
   SL_TEST hm wv fl fn fq ws wq ht def forge
     (SL_OBS hm wv fl fn fq ws wq ht def p sk (SL_ALL w a b c) t rr init next upd forge q)`;;
let SL_UD = new_definition
 `SL_UD (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q j isreal w a b c <=>
   let x = (if j=0 then w else if j=1 then a else b) in
   let y = (if j=0 then a else if j=1 then b else c) in
   SL_TEST hm wv fl fn fq ws wq ht def forge
     (SL_UD_FRAME hm wv fl fn fq ws wq ht def p sk (SL_GRID w) (SL_GRID a) j rr init next upd forge q
       x (if isreal then SL_REPLY ws p j y else SL_GRID y))`;;
let SL_UD_IDEAL = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q j w a b c. j<3 ==>
   (SL_UD hm wv fl fn fq ws wq ht def p sk rr init next upd forge q j F w a b c <=>
    SL_CLEAN hm wv fl fn fq ws wq ht def p sk rr init next upd forge q (j+1) w a b c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `j<3 <=> j=0 \/ j=1 \/ j=2`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SL_UD;SL_CLEAN;SL_ALL;SL_OBS;SL_UD_FRAME;SL_UD_COINS;ARITH;VK_HYBRID_FUN;
      MU_BAD_COL_AT;EXEC_G2T;LET_DEF;LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV (CHANGED_CONV (FIRST_CONV (map REWR_CONV PROB_FUTURE_RULES)))) THEN REFL_TAC);;
let SL_UD_DIAG = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q j w a b c. j<3 ==>
   (SL_CLEAN hm wv fl fn fq ws wq ht def p sk rr init next upd forge q j w a b c <=>
    SL_UD hm wv fl fn fq ws wq ht def p sk rr init next upd forge q j T
       w (if j=0 then w else a) (if j=1 then a else b) (if j=2 then b else c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `j<3 <=> j=0 \/ j=1 \/ j=2`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  SIMP_TAC[SL_UD;SL_CLEAN;SL_OBS_STEP;LET_DEF;LET_END_DEF;ARITH] THEN
  REWRITE_TAC[SL_ALL;SL_OBS;SL_UD_COINS;ARITH;VK_HYBRID_FUN;MU_BAD_COL_AT;EXEC_G2T;LET_DEF;LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV (CHANGED_CONV (FIRST_CONV (map REWR_CONV PROB_FUTURE_RULES)))) THEN REFL_TAC);;

(* Specialize the every-test law to the actual distinguisher. *)
let sl_test_term =
  let t = lhs(concl(SPEC_ALL SL_TEST)) in
  mk_abs(rand t,mk_comb(`SL_BOOL`,t));;
let SL_UD_TEST_LAW =
  let th = INST_TYPE [`:X`,`:ASt`] (SPEC_ALL SL_UD_RESAMPLING) in
  let test = find (fun v -> fst(dest_var v)="test") (frees(concl th)) in
  let specialized = INST [sl_test_term,test] th in
  GEN_ALL (REWRITE_RULE[EXP_R_PROD] (BETA_RULE specialized));;
let SL_COINS_FUN = GEN_ALL (REWRITE_RULE[ETA_AX] (ABS `u:num` (SPEC_ALL SL_UD_COINS)));;
let SL_UD_RATE = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q j d ks.
    IS_PMF d /\ j < 3 ==>
    let g = SL_TABLE d def ks in let B = SL_UD hm wv fl fn fq ws wq ht def p sk rr init next upd forge q j in
    let keep = SL_CLEAN hm wv fl fn fq ws wq ht def p sk rr init next upd forge q in
    SL_RATE g (B T) = SL_RATE g (keep j) /\ SL_RATE g (B F) = SL_RATE g (keep (j+1))`,
  let rewrite j =
    let n = mk_small_numeral j in
    let th = INST [n,`j:num`] (SPEC_ALL SL_UD_TEST_LAW) in
    GEN_ALL (REWRITE_RULE[SL_UD_FRAME;SL_COINS_FUN;ARITH] (UNDISCH (REWRITE_RULE[ARITH] th))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC;ASM_SIMP_TAC[SL_RATE;SL_AVG;SL_UD_IDEAL]] THEN
  UNDISCH_TAC `j<3` THEN REWRITE_TAC[ARITH_RULE `j<3 <=> j=0 \/ j=1 \/ j=2`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  SIMP_TAC[SL_RATE;SL_AVG;SL_UD_DIAG;ARITH] THEN
  REWRITE_TAC[SL_UD;SL_UD_FRAME;SL_COINS_FUN;LET_DEF;LET_END_DEF;ARITH] THEN
  ASM_SIMP_TAC[EXP_R_CONST;SL_TABLE_PMF;PMF_WEIGHT;REAL_MUL_LID] THEN
  REWRITE_TAC[rewrite 0;rewrite 1;rewrite 2]);;

let SL_PTEST = new_definition
 `SL_PTEST U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S)
     (forge:X->num#M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list))
     (e:(num#num#num#num#num->num#A)#num#(((num#M)#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list)))list)#X) <=>
    SL_W_WIN U hm wv fl fn fq ws wq ht def p (FST e) (forge (SND(SND(SND e))))`;;
let SL_PRE = new_definition
 `SL_PRE U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q w a b c y <=>
   SL_PTEST U hm wv fl fn fq ws wq ht def p forge
     (SL_OFFER hm wv fl fn fq ws wq ht def p sk rr init next upd q (SL_GRID a) (SL_GRID b) (SL_GRID c) w y)`;;
let SL_PRE_RATE = new_definition
 `SL_PRE_RATE (g:(real#Y)list) f = SL_AVG g (\w a b c. EXP_R g (\y. SL_BOOL (f w a b c y)))`;;
let SL_ROTATE = prove
 (`!(g:(real#Y)list) f. SL_AVG g f = SL_AVG g (\a b c w. f w a b c)`,
  REWRITE_TAC[SL_AVG] THEN REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV[EXP_R_COMM])) THEN
                   MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN GEN_TAC) THEN REFL_TAC);;
let SL_PRE_RATE_EQ = prove
 (`!U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q d ks. IS_PMF d ==>
    let g = SL_TABLE d def ks in let f = SL_PRE U hm wv fl fn fq ws wq ht def p sk rr init next upd forge q in
    SL_PRE_RATE g f = SL_RATE g (\w a b c. f w a b c w)`,
  let t = lhs(concl(SPEC_ALL SL_PTEST)) in
  let test = mk_abs(rand t,mk_comb(`SL_BOOL`,t)) in
  let th = INST_TYPE [`:X`,`:ASt`] (SPEC_ALL SL_PRE_RESAMPLING) in
  let var = find (fun v -> fst(dest_var v)="test") (frees(concl th)) in
  let rule = GEN_ALL (REWRITE_RULE[EXP_R_PROD] (BETA_RULE (INST [test,var] th))) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SL_PRE_RATE;SL_RATE] THEN
  ONCE_REWRITE_TAC[SL_ROTATE] THEN ASM_SIMP_TAC[SL_AVG;SL_PRE;rule]);;

let SL_ITSR = new_definition
 `SL_ITSR (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd
    (forge:X->num#M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list)) q w a b c <=>
    let e = B_ITSR_RUN hm wv fl fn fq ws wq ht def p sk (SL_ALL w a b c) rr init next upd q in
    let out = forge (SND(SND e)) in
    GAME_ITSR_1STAGE_WIN hm p (FST(SND e)) (FST out) (FST(SND(SND out))) (FST(SND out))`;;
let SL_OPRE = new_definition
 `SL_OPRE U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q w a b c <=>
    let images = (\u. FORS_LEAF_HASHES fl (p u) (sk u)) in
    let e = B_OPRE_RUN hm wv fn fq ws wq ht def p images (SL_ALL w a b c) sk rr init next upd q in
    SL_O_WIN U hm fl p images (FST(SND e)) (forge (SND(SND e)))`;;
let SL_FINAL = prove
 (`!U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q w a b c.
    HMSG_VALID hm /\ WOTS_VALID wv /\ (!st. FST(forge st)<U) /\
    SL_CLEAN hm wv fl fn fq ws wq ht def p sk rr init next upd forge q 3 w a b c ==>
    SL_ITSR hm wv fl fn fq ws wq ht def p sk rr init next upd forge q w a b c \/
    SL_OPRE U hm wv fl fn fq ws wq ht def p sk rr init next upd forge q w a b c \/
    SL_PRE U hm wv fl fn fq ws wq ht def p sk rr init next upd forge q w a b c w`,
  REWRITE_TAC[SL_CLEAN;SL_TEST;SL_OBS;SL_ITSR;SL_OPRE;SL_PRE;SL_PTEST;SL_OFFER;SL_PFRAME;
              SL_PRE_DIAGONAL;SL_ALL_FUN;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`hm:S->R->M->num#(num->num)`;`wv:A->num list`;`fl:S->num->num->num->A->A`;
    `fn:S->num->num->num->num->A->A->A`;`fq:S->num->num->num->A->A->A->A->A`;
    `ws:S->num->num->num->num->num->A->A`;`wq:S->num->num->num->num->num->A->A->A->A->A`;
    `ht:S->num->num->num->num->A->A->A`;`def:A`;`\p:num->S. F`;`p:num->S`;
    `sk:num->num->num->num->A`;`SL_GRID (w:num#num#num#num#num->A)`;`SL_GRID (a:num#num#num#num#num->A)`;
    `SL_GRID (b:num#num#num#num#num->A)`;`SL_GRID (c:num#num#num#num#num->A)`;
    `rr:num->num#M->R`;`init:(num->S#A)->X`;`next:X->num#M`;
    `upd:X->num#M->(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))->X`;
    `forge:X->num#M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list)`;`q:num`]
     MU_G3_POINTWISE_EXHAUSTION) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;B_PRE_EXEC_EQ_G3] THEN
  DISCH_THEN (DISJ_CASES_THEN2 (fun h -> DISJ1_TAC THEN ACCEPT_TAC h)
    (DISJ_CASES_THEN ASSUME_TAC)) THEN DISJ2_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC SL_O_SOUND THEN ASM_SIMP_TAC[];
    DISJ2_TAC THEN MATCH_MP_TAC SL_W_SOUND THEN ASM_SIMP_TAC[]]);;

let SL_SECRET = new_definition
 `SL_SECRET (pm:S->O->M->R) hm wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p opt (init:(num->S#A)->X) next upd forge q (ps:S->S->S) pf pw key pr sk isreal w a b c <=>
    B_PRFS pm hm wv fl fn fq ws wq ht def p (SL_GRID a) (SL_GRID b) (SL_GRID c) opt init next upd forge q
     (if isreal then ((\u. ps (key u) (p u)),(\u. pf (key u)),(\u. pw (key u))) else (pr,sk,SL_GRID w))`;;
let SL_MSG = new_definition
 `SL_MSG (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk (init:(num->S#A)->X) next upd forge q (rr:num->num#M->R) w a b c <=>
    B_PRFMSG hm wv fl fn fq ws wq ht def p sk (SL_ALL w a b c) init next upd forge q rr`;;
let SL_TCR = new_definition
 `SL_TCR (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q w a b c <=>
    SL_ONLINE_TCR hm wv fl fn fq ws wq ht def p sk (SL_GRID w) (SL_GRID a) (SL_GRID b) (SL_GRID c)
                  rr init next upd forge q`;;
let SL_BEFORE = prove
 (`!(ps:S->S->S) pf pw (pm:S->O->M->R) hm wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    (enc:S#A->B) dec es ds defsig key p opt (ib:(num->B)->X) next ub fb q pr sk g.
    IS_PMF g /\ SL_CODEC enc dec es ds ==>
    let init = SL_INIT enc ib in let upd = SL_UPD es ub in let forge = SL_FORGE ds defsig fb in
    let s = SL_SECRET pm hm wv fl fn fq ws wq ht def p opt init next upd forge q ps pf pw key pr sk in
    let m = SL_MSG hm wv fl fn fq ws wq ht def p sk init next upd forge q in
    SL_BOOL (SL_BYTE_WIN ps pf pw pm hm wv fl fn fq ws wq ht def enc dec es ds key p opt ib next ub fb q)
       <= SL_RATE g (s T) /\
    SL_RATE g (s F) = SL_RATE g (m (\i req. pm (pr (FST req)) (opt i) (SND req)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN CONJ_TAC THENL
   [W(fun (_,goal) -> let k = `w:num#num#num#num#num->A` in
     let d = `g:(real#(num#num#num#num#num->A))list` in
     let f = list_mk_abs([k;k;k;k],rand(lhand goal)) in
     MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (list_mk_icomb "SL_RATE" [d;f])) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SL_RATE;SL_AVG;EXP_R_CONST;PMF_WEIGHT;REAL_MUL_LID;REAL_LE_REFL];
      MATCH_MP_TAC SL_RATE_LE THEN ASM_REWRITE_TAC[SL_SECRET] THEN REPEAT GEN_TAC THEN
      DISCH_TAC THEN MATCH_MP_TAC SL_BYTE_IMP THEN EXISTS_TAC `dec:B->(S#A)option` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SL_RATE;SL_AVG;SL_SECRET;SL_MSG;SL_ALL_FUN;B_PRFS_IDEAL_IFF_G1;B_PRFMSG_REAL_IFF_G1]]);;
let SL_SPLIT = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q w a b c.
    HMSG_VALID hm /\ SL_MSG hm wv fl fn fq ws wq ht def p sk init next upd forge q rr w a b c ==>
      SL_TCR hm wv fl fn fq ws wq ht def p sk rr init next upd forge q w a b c \/
      SL_CLEAN hm wv fl fn fq ws wq ht def p sk rr init next upd forge q 0 w a b c`,
  REWRITE_TAC[SL_MSG;SL_TCR;SL_ONLINE_EQ;SL_CLEAN;SL_TEST;SL_OBS;SL_ALL_FUN;LET_DEF;LET_END_DEF;B_PRFMSG_IDEAL_IFF_G2] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GAME_INDEXED_TCR_EQ] THEN
  MATCH_MP_TAC (TAUT `(b ==> a) ==> a \/ ~b`) THEN DISCH_TAC THEN MATCH_MP_TAC B_TCR_SOUND THEN ASM_REWRITE_TAC[]);;

(* Signed inequalities, still inside the expectation over all non-grid
   coins. This avoids averaging absolute values of conditional gaps. *)
let SL_LATE = prove
 (`!U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->X) next upd forge q d ks.
    IS_PMF d /\ HMSG_VALID hm /\ WOTS_VALID wv /\ (!st. FST(forge st)<U) ==>
    let g = SL_TABLE d def ks in
    let m = SL_RATE g (SL_MSG hm wv fl fn fq ws wq ht def p sk init next upd forge q rr) in
    let t = SL_RATE g (SL_TCR hm wv fl fn fq ws wq ht def p sk rr init next upd forge q) in
    let u = (\j real. SL_RATE g (SL_UD hm wv fl fn fq ws wq ht def p sk rr init next upd forge q j real)) in
    let i = SL_RATE g (SL_ITSR hm wv fl fn fq ws wq ht def p sk rr init next upd forge q) in
    let o1 = SL_RATE g (SL_OPRE U hm wv fl fn fq ws wq ht def p sk rr init next upd forge q) in
    let r = SL_PRE_RATE g (SL_PRE U hm wv fl fn fq ws wq ht def p sk rr init next upd forge q) in
    m <= &1 /\ m + u 0 F + u 1 F + u 2 F <= t + u 0 T + u 1 T + u 2 T + i + o1 + r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SL_RATE_UB;SL_TABLE_PMF];ALL_TAC] THEN
  let rates = REWRITE_RULE[LET_DEF;LET_END_DEF] SL_UD_RATE in
  let terms = REWRITE_RULE[LET_DEF;LET_END_DEF] SL_PRE_RATE_EQ in
  ASM_SIMP_TAC[rates;terms;ARITH] THEN
  W(fun (_,goal) ->
    let rec summands t = match strip_comb t with
    | (c,[a;b]) when is_const c && fst(dest_const c) = "real_add" -> summands a @ summands b
    | _ -> [t] in
    let left = summands(lhand goal) and right = summands(rand goal) in
    let add x y = list_mk_icomb "real_add" [x;y] and le x y = list_mk_icomb "real_le" [x;y] in
    let elim = le (hd left) (add (hd right) (el 1 right)) in
    let term = le (el 3 left) (add (el 4 right) (add (el 5 right) (el 6 right))) in
    SUBGOAL_THEN elim MP_TAC THENL
     [MATCH_MP_TAC SL_RATE_OR THEN ASM_SIMP_TAC[SL_TABLE_PMF] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SL_SPLIT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN term MP_TAC THENL
     [MATCH_MP_TAC SL_RATE_OR3 THEN ASM_SIMP_TAC[SL_TABLE_PMF] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SL_FINAL THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC]));;

let SL_RATE_LB = prove
 (`!d:(real#X)list. !f. IS_PMF d ==> &0 <= SL_RATE d f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_RATE;SL_AVG4] THEN MATCH_MP_TAC EXP_R_NONNEG THEN
  ASM_SIMP_TAC[SL_WF4;SL_BOOL] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC);;
let SL_KEEP = new_definition
 `SL_KEEP (d:(real#X)list) bad f = EXP_R d (\x. if bad x then &0 else f x)`;;
let SL_GOOD = new_definition
 `SL_GOOD (d:(real#X)list) bad = PROB_D d (\x. ~bad x)`;;
let SL_COND = new_definition
 `SL_COND (d:(real#X)list) bad f = SL_KEEP d bad f / SL_GOOD d bad`;;
let SL_COMPLEMENT = prove
 (`!(d:(real#X)list) bad. IS_PMF d ==>
    &0 <= PROB_D d bad /\ PROB_D d bad + SL_GOOD d bad = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_GOOD;PROB_D_EQ_EXP_R] THENL
  [MATCH_MP_TAC EXP_R_NONNEG THEN ASM_SIMP_TAC[PMF_WEIGHT] THEN GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
   SUBGOAL_THEN `EXP_R (d:(real#X)list) (\x. &1) = &1` (fun e -> GEN_REWRITE_TAC RAND_CONV [GSYM e]) THENL
    [ASM_SIMP_TAC[EXP_R_CONST;PMF_WEIGHT;REAL_MUL_LID];ALL_TAC] THEN
   REWRITE_TAC[GSYM EXP_R_ADD] THEN MATCH_MP_TAC EXP_R_CONGR THEN BETA_TAC THEN
   X_GEN_TAC `x:X` THEN ASM_CASES_TAC `(bad:X->bool) x` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;
let SL_COND_MONO = prove
 (`!(d:(real#X)list) bad f g. IS_PMF d /\ &0 < SL_GOOD d bad /\ (!x. f x <= g x) ==>
    SL_COND d bad f <= SL_COND d bad g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_COND;real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ;REAL_LT_IMP_LE] THEN REWRITE_TAC[SL_KEEP] THEN
  MATCH_MP_TAC EXP_R_MONO THEN ASM_SIMP_TAC[PMF_WEIGHT] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL]);;
let SL_COND_ADD = prove
 (`!(d:(real#X)list) bad f g. SL_COND d bad (\x. f x + g x) = SL_COND d bad f + SL_COND d bad g`,
  REWRITE_TAC[SL_COND;SL_KEEP;real_div;GSYM REAL_ADD_RDISTRIB;GSYM EXP_R_ADD] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC EXP_R_CONGR THEN
  BETA_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_ADD_LID]);;
let SL_ABORT = prove
 (`!(d:(real#X)list) bad f. IS_PMF d /\ &0 < SL_GOOD d bad /\ SL_GOOD d bad <= &1 /\
     (!x. &0 <= f x) /\ (!x. f x <= &1) ==>
    EXP_R d f <= PROB_D d bad + SL_COND d bad f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `PROB_D (d:(real#X)list) bad + SL_KEEP d bad f` THEN CONJ_TAC THENL
  [REWRITE_TAC[SL_KEEP;PROB_D_EQ_EXP_R;GSYM EXP_R_ADD] THEN
   MATCH_MP_TAC EXP_R_MONO THEN ASM_SIMP_TAC[PMF_WEIGHT] THEN GEN_TAC THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_ADD_LID;REAL_ADD_RID;REAL_LE_REFL];
   MATCH_MP_TAC REAL_LE_LADD_IMP THEN REWRITE_TAC[SL_COND] THEN
   ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[SL_KEEP] THEN
   MATCH_MP_TAC EXP_R_NONNEG THEN ASM_SIMP_TAC[PMF_WEIGHT] THEN GEN_TAC THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL]]);;
let SL_MIX = prove
 (`!(d:(real#X)list) bad eps win sr si mr mi t r0 i0 r1 i1 r2 i2 it op pr.
   IS_PMF d /\ PROB_D d bad <= eps /\ eps < &1 /\
   (!x. win x <= sr x /\ si x = mr x /\ &0 <= mi x /\ mi x <= &1 /\
     mi x + i0 x + i1 x + i2 x <= t x + r0 x + r1 x + r2 x + it x + op x + pr x) ==>
   let c = SL_COND d bad in
   &0 < SL_GOOD d bad /\ EXP_R d win <= eps + abs(EXP_R d sr - EXP_R d si) + abs(EXP_R d mr - EXP_R d mi) +
     c t + abs(c r0 - c i0) + abs(c r1 - c i1) + abs(c r2 - c i2) + c it + c op + c pr`,
  REWRITE_TAC[FORALL_AND_THM;LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`d:(real#X)list`;`bad:X->bool`] SL_COMPLEMENT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < SL_GOOD (d:(real#X)list) bad /\ SL_GOOD d bad <= &1` STRIP_ASSUME_TAC THENL
    [ASM_REAL_ARITH_TAC;ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `EXP_R (d:(real#X)list) win <= EXP_R d sr /\ EXP_R d si = EXP_R d mr` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL [MATCH_MP_TAC EXP_R_MONO;MATCH_MP_TAC EXP_R_CONGR] THEN ASM_SIMP_TAC[PMF_WEIGHT];ALL_TAC] THEN
  MP_TAC(ISPECL [`d:(real#X)list`;`bad:X->bool`;`mi:X->real`] SL_ABORT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC (ISPECL [`d:(real#X)list`;`bad:X->bool`;
    `\x:X. mi x + i0 x + i1 x + i2 x:real`;`\x:X. t x + r0 x + r1 x + r2 x + it x + op x + pr x:real`]
     SL_COND_MONO) THEN BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];REWRITE_TAC[SL_COND_ADD] THEN DISCH_TAC THEN ASM_REAL_ARITH_TAC]);;

(* A fixed-length state machine. The remaining signing budget at each
   user must be respected even when the answers are arbitrary. *)
let SL_BUDGET = new_recursive_definition num_RECURSION
 `(SL_BUDGET (next:X->num#M) (upd:X->num#M->B->X) 0 allow st <=> T) /\
  (SL_BUDGET next upd (SUC q) allow st <=>
    let u = FST (next st) in 0 < allow u /\
     !a. SL_BUDGET next upd q (SL_PUT u (allow u - 1) allow) (upd st (next st) a))`;;
let SL_BUDGET_UPD = prove
 (`!(next:X->num#M) (ub:X->num#M->B->X) (es:Sig->B) q allow st.
    SL_BUDGET next ub q allow st ==> SL_BUDGET next (SL_UPD es ub) q allow st`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[SL_BUDGET;SL_UPD;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let SL_HISTORY_BUDGET = prove
 (`!(next:X->num#M) (upd:X->num#M->B->X) (resp:num->num#M->B) q allow st s tr u.
    SL_BUDGET next upd q allow st ==>
    LENGTH (USER_HISTORY u (FST(SND(RUN_ORACLE resp next upd q (s,tr,st))))) <=
      LENGTH (USER_HISTORY u tr) + allow u`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[RUN_ORACLE;LE_ADD];ALL_TAC] THEN
  REWRITE_TAC[SL_BUDGET;RUN_ORACLE;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
     [`SL_PUT (FST ((next:X->num#M) st)) ((allow:num->num) (FST (next st)) - 1) allow`;
      `(upd:X->num#M->B->X) st (next st) ((resp:num->num#M->B) s (next st))`;
      `SUC s`;`CONS ((next:X->num#M) st,(resp:num->num#M->B) s (next st)) tr`;`u:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (fun h -> MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC (rand(concl h)) THEN CONJ_TAC THENL [ACCEPT_TAC h;ALL_TAC]) THEN
  UNDISCH_TAC `0 < (allow:num->num) (FST ((next:X->num#M) st))` THEN
  SPEC_TAC (`(next:X->num#M) st`,`req:num#M`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;USER_HISTORY;SL_PUT] THEN REPEAT GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH]) THEN ASM_ARITH_TAC);;

(* The concrete mixed bound is obtained by instantiating this interface
   pointwise and substituting its actual rates into SL_MIX. *)
let SL_LOCAL_RATES = prove
 (`!U (ps:S->S->S) pf pw (pm:S->O->M->R) hm wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    (enc:S#A->B) dec es ds defsig key p opt (ib:(num->B)->X) next ub fb q pr sk rr d ks.
    IS_PMF d /\ SL_CODEC enc dec es ds /\ HMSG_VALID hm /\ WOTS_VALID wv /\ (!st. FST(fb st)<U) ==>
    let g = SL_TABLE d def ks in
    let init = SL_INIT enc ib in let upd = SL_UPD es ub in let forge = SL_FORGE ds defsig fb in
    let byte = SL_BOOL (SL_BYTE_WIN ps pf pw pm hm wv fl fn fq ws wq ht def enc dec es ds key p opt ib next ub fb q) in
    let s = (\r. SL_RATE g (SL_SECRET pm hm wv fl fn fq ws wq ht def p opt init next upd forge q ps pf pw key pr sk r)) in
    let m = (\r. SL_RATE g (SL_MSG hm wv fl fn fq ws wq ht def p sk init next upd forge q r)) in
    let t = SL_RATE g (SL_TCR hm wv fl fn fq ws wq ht def p sk rr init next upd forge q) in
    let u = (\j r. SL_RATE g (SL_UD hm wv fl fn fq ws wq ht def p sk rr init next upd forge q j r)) in
    let i = SL_RATE g (SL_ITSR hm wv fl fn fq ws wq ht def p sk rr init next upd forge q) in
    let o1 = SL_RATE g (SL_OPRE U hm wv fl fn fq ws wq ht def p sk rr init next upd forge q) in
    let r = SL_PRE_RATE g (SL_PRE U hm wv fl fn fq ws wq ht def p sk rr init next upd forge q) in
    byte <= s T /\ s F = m (\i req. pm (pr (FST req)) (opt i) (SND req)) /\
    &0 <= m rr /\ m rr <= &1 /\ m rr + u 0 F + u 1 F + u 2 F <= t + u 0 T + u 1 T + u 2 T + i + o1 + r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  let left = REWRITE_RULE[LET_DEF;LET_END_DEF] SL_BEFORE
  and right = REWRITE_RULE[LET_DEF;LET_END_DEF] SL_LATE in
  W(fun (_,goal) ->
    let g1,g2,_,g4,g5 = match conjuncts goal with
      | [l;r;m;s;t] -> l,r,m,s,t | _ -> failwith "number of rates" in
    let early = PART_MATCH rand left (mk_conj(g1,g2)) and late = PART_MATCH rand right (mk_conj(g4,g5)) in
    SUBGOAL_THEN (mk_conj(g1,g2)) STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC early THEN ASM_SIMP_TAC[SL_TABLE_PMF];ALL_TAC] THEN
    SUBGOAL_THEN (mk_conj(g4,g5)) STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC late THEN ASM_SIMP_TAC[SL_FORGE];ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC SL_RATE_LB THEN ASM_SIMP_TAC[SL_TABLE_PMF]]));;
