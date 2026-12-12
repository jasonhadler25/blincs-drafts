(* One pair of ideal lanes per two adjacent FORS leaves / WOTS chains. *)
let SL_F_PAIRS = new_definition
 `SL_F_PAIRS U = SL_BLOCKS U (\u. SL_BLOCKS (2 EXP 30) (\j. SL_BLOCKS 16 (\i.
    LIST_TAB 1024 (\g. ((u,j,i,2*g),(u,j,i,2*g+1))))))`;;
let SL_W_LAYER = new_definition
 `SL_W_LAYER (u:num) l = SL_BLOCKS (SL_TREE_COUNT l) (\tr. SL_BLOCKS (2 EXP HT_HEIGHT l) (\lf.
    LIST_TAB 32 (\c. ((u,l,tr,lf,2*c),(u,l,tr,lf,2*c+1)))))`;;
let SL_W_PAIRS = new_definition
 `SL_W_PAIRS U = SL_BLOCKS U (\u. SL_BLOCKS 3 (SL_W_LAYER u))`;;
let SL_PAIR_COUNTS = prove
 (`!U. LENGTH (SL_F_PAIRS U) = U * (2 EXP 30 * (16 * 1024)) /\
       LENGTH (SL_W_PAIRS U) = U * ((2 EXP 30 + 2 EXP 22 + 2 EXP 14) * 32)`,
  GEN_TAC THEN REWRITE_TAC[SL_F_PAIRS;SL_W_PAIRS] THEN CONJ_TAC THENL
  [REPLICATE_TAC 3 (MATCH_MP_TAC SL_LEN_BLOCK THEN BETA_TAC THEN REPEAT STRIP_TAC) THEN
   REWRITE_TAC[LENGTH_LIST_TAB];
   MATCH_MP_TAC SL_LEN_BLOCK THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
   SUBGOAL_THEN `!l. LENGTH (SL_W_LAYER u l) = SL_TREE_COUNT l * (2 EXP HT_HEIGHT l * 32)`
       ASSUME_TAC THENL
   [REWRITE_TAC[SL_W_LAYER] THEN GEN_TAC THEN
    REPLICATE_TAC 2 (MATCH_MP_TAC SL_LEN_BLOCK THEN BETA_TAC THEN REPEAT STRIP_TAC) THEN
    REWRITE_TAC[LENGTH_LIST_TAB];ALL_TAC] THEN
   ASM_REWRITE_TAC[num_CONV `3`;num_CONV `2`;num_CONV `1`;SL_BLOCKS;LENGTH_APPEND;LENGTH] THEN
   REWRITE_TAC[HT_HEIGHT;SL_TREE_COUNT] THEN CONV_TAC NUM_REDUCE_CONV]);;
let SL_NODUP = define
 `(SL_NODUP ([]:A list) <=> T) /\
  (SL_NODUP (CONS a t) <=> ~(MEM a t) /\ SL_NODUP t)`;;
let SL_UNIQ = define
 `(SL_UNIQ ([]:A list) = []) /\
  (SL_UNIQ (CONS a t) = if MEM a t then SL_UNIQ t else CONS a (SL_UNIQ t))`;;
let SL_UNIQ_SPEC = prove
 (`!l:A list. SL_NODUP (SL_UNIQ l) /\ LENGTH (SL_UNIQ l) <= LENGTH l /\
              (!a. MEM a (SL_UNIQ l) <=> MEM a l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SL_UNIQ;SL_NODUP;MEM;LENGTH;LE_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SL_NODUP;LENGTH;MEM;LE_SUC] THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC;ASM_MESON_TAC[]]);;
let SL_F_BOOK = new_definition `SL_F_BOOK U = SL_UNIQ (SL_LANES (SL_F_PAIRS U))`;;
let SL_W_BOOK = new_definition
 `SL_W_BOOK U keep = SL_UNIQ (FILTER keep (SL_LANES (SL_W_PAIRS U)))`;;
let SL_BOOK_COUNTS = prove
 (`!U keep. SL_NODUP (SL_F_BOOK U) /\ SL_NODUP (SL_W_BOOK U keep) /\
   LENGTH (SL_F_BOOK U) <= U * (2 EXP 30 * 16 * 2048) /\
   LENGTH (SL_W_BOOK U keep) <= U * ((2 EXP 30 + 2 EXP 22 + 2 EXP 14) * 64)`,
  REWRITE_TAC[SL_F_BOOK;SL_W_BOOK;SL_UNIQ_SPEC] THEN REPEAT GEN_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THENL
   [EXISTS_TAC `LENGTH(SL_LANES(SL_F_PAIRS U))`;
    EXISTS_TAC `LENGTH(FILTER keep (SL_LANES(SL_W_PAIRS U)))`] THEN
  REWRITE_TAC[SL_UNIQ_SPEC;SL_LANES_LEN;SL_PAIR_COUNTS] THENL
   [ARITH_TAC;
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (SL_LANES(SL_W_PAIRS U))` THEN
    REWRITE_TAC[LENGTH_FILTER;SL_LANES_LEN;SL_PAIR_COUNTS] THEN ARITH_TAC]);;
let SL_F_ISSUED = prove
 (`!U u j i g. u<U /\ j<2 EXP 30 /\ i<16 /\ g<2048 ==> MEM (u,j,i,g) (SL_F_BOOK U)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_F_BOOK;SL_UNIQ_SPEC;SL_LANES_MEM;SL_F_PAIRS] THEN
  EXISTS_TAC `(((u:num),(j:num),(i:num),2*(g DIV 2)),(u,j,i,2*(g DIV 2)+1))` THEN CONJ_TAC THENL
  [MAP_EVERY (fun k -> MATCH_MP_TAC SL_MEM_BLOCK THEN EXISTS_TAC k THEN BETA_TAC THEN ASM_REWRITE_TAC[])
    [`u:num`;`j:num`;`i:num`] THEN
   REWRITE_TAC[MEM_LIST_TAB] THEN EXISTS_TAC `g DIV 2` THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
   REWRITE_TAC[PAIR_EQ] THEN ARITH_TAC]);;
let SL_W_ISSUED = prove
 (`!U u j l c keep. u<U /\ j<2 EXP 30 /\ l<3 /\ c<64 /\ keep(u,l,HT_TREE j l,HT_LEAF j l,c)
      ==> MEM (u,l,HT_TREE j l,HT_LEAF j l,c) (SL_W_BOOK U keep)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SL_W_BOOK;SL_UNIQ_SPEC;MEM_FILTER;SL_LANES_MEM;SL_W_PAIRS] THEN
  EXISTS_TAC `(((u:num),l,HT_TREE j l,HT_LEAF j l,2*(c DIV 2)),(u,l,HT_TREE j l,HT_LEAF j l,2*(c DIV 2)+1))` THEN
  CONJ_TAC THENL
  [MAP_EVERY (fun k -> MATCH_MP_TAC SL_MEM_BLOCK THEN EXISTS_TAC k THEN BETA_TAC THEN
                       ASM_SIMP_TAC[SL_HT_LIMITS;SL_W_LAYER])
    [`u:num`;`l:num`;`HT_TREE j l`;`HT_LEAF j l`] THEN
   REWRITE_TAC[MEM_LIST_TAB] THEN EXISTS_TAC `c DIV 2` THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
   REWRITE_TAC[PAIR_EQ] THEN ARITH_TAC]);;

(* PRE: the cut, and hence the one issued step, depends on lower layers. *)
let SL_PLOW = new_definition
 `SL_PLOW wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S) sk y z u l tr lf =
    let images = FORS_LEAF_HASHES fl (p u) (sk u) in
    if l=0 then BUILD_FORS_PK fn fq def (p u) images (tr*256+lf)
    else if l=1 then PRE_HT_ROOT0 wv fn fq ws wq ht def (p u) images (y u) (z u) (tr*256+lf)
    else PRE_HT_ROOT1 wv fn fq ws wq ht def (p u) images (y u) (z u) lf`;;
let SL_PLOW_AT = prove
 (`!wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S) sk y z u l j.
    SL_PLOW wv fl fn fq ws wq ht def p sk y z u l (HT_TREE j l) (HT_LEAF j l) =
    (if l=0 then BUILD_FORS_PK fn fq def (p u) (FORS_LEAF_HASHES fl (p u) (sk u)) j
     else if l=1 then PRE_HT_ROOT0 wv fn fq ws wq ht def (p u) (FORS_LEAF_HASHES fl (p u) (sk u))
          (y u) (z u) (HT_TREE j 0)
     else PRE_HT_ROOT1 wv fn fq ws wq ht def (p u) (FORS_LEAF_HASHES fl (p u) (sk u))
          (y u) (z u) (HT_TREE j 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_PLOW;LET_DEF;LET_END_DEF;HT_TREE;HT_LEAF;ARITH] THEN
  ASM_CASES_TAC `l=0` THEN ASM_REWRITE_TAC[] THENL [AP_TERM_TAC THEN ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `l=1` THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`j DIV 256`;`256`] DIVISION) THEN REWRITE_TAC[DIV_DIV;ARITH] THEN ARITH_TAC);;
let SL_GRANT = new_definition
 `SL_GRANT wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S) sk y z (u,l,tr,lf,c) =
    let m = SL_PLOW wv fl fn fq ws wq ht def p sk y z u l tr lf in
    (CUT_POINT_OF wv m c,PRE_CUT_VAL wv def (y u) (z u) l tr lf m c)`;;
let SL_PAGREE = new_definition
 `SL_PAGREE wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S) sk y z v r <=>
    !u l tr lf c. let m = SL_PLOW wv fl fn fq ws wq ht def p sk y z u l tr lf in
    PRE_CUT_VAL wv def (y u) (z u) l tr lf m c = PRE_CUT_VAL wv def (v u) (r u) l tr lf m c`;;
let SL_PPK_EQ = prove
 (`!wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S) sk y z v r.
   SL_PAGREE wv fl fn fq ws wq ht def p sk y z v r ==>
   !u l tr lf. let m = SL_PLOW wv fl fn fq ws wq ht def p sk y z u l tr lf in
   PRE_WOTS_PK wv ws wq def (p u) (y u) (z u) l tr lf m =
   PRE_WOTS_PK wv ws wq def (p u) (v u) (r u) l tr lf m`,
  REWRITE_TAC[SL_PAGREE;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[PRE_WOTS_PK;LET_DEF;LET_END_DEF]);;
let SL_PFRAME = new_definition
 `SL_PFRAME (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->ASt) next upd q y z =
    (SL_GRANT wv fl fn fq ws wq ht def p sk y z,
     B_PRE_EXEC hm wv fl fn fq ws wq ht def p sk y z rr init next upd q)`;;
let SL_PFRAME_EQ = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->ASt) next upd q y z v r.
   SL_PAGREE wv fl fn fq ws wq ht def p sk y z v r ==>
   SL_PFRAME hm wv fl fn fq ws wq ht def p sk rr init next upd q y z =
   SL_PFRAME hm wv fl fn fq ws wq ht def p sk rr init next upd q v r`,
  let low = `SL_PLOW wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S) sk y z` in
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let pk = REWRITE_RULE[LET_DEF;LET_END_DEF] (MATCH_MP SL_PPK_EQ h) in
    let cut = REWRITE_RULE[SL_PAGREE;LET_DEF;LET_END_DEF] h in
    ASSUME_TAC cut THEN
    ASSUME_TAC (GEN_ALL (REWRITE_RULE[SL_PLOW_AT] (SPECL [`u:num`;`l:num`;`HT_TREE j l`;`HT_LEAF j l`] cut))) THEN
    MAP_EVERY (fun l -> ASSUME_TAC (GEN_ALL (REWRITE_RULE[SL_PLOW;LET_DEF;LET_END_DEF;ARITH]
      (SPECL [`u:num`;l] pk)))) [`0`;`1`;`2`]) THEN
  let root n = let a = snd(strip_comb low) in
    let k = fun v -> el v a in let u = `u:num` in let pu = mk_comb(k 8,u) in
    let flv = list_mk_icomb "FORS_LEAF_HASHES" [k 1;pu;mk_comb(k 9,u)] in
    let make y z = list_mk_icomb ("PRE_HT_ROOT" ^ n)
        (map k [0;2;3;4;5;6;7] @ [pu;flv;mk_comb(y,u);mk_comb(z,u);`tr:num`]) in
    mk_eq(make (mk_var("v",type_of(k 10))) (mk_var("r",type_of(k 11))),make (k 10) (k 11)) in
  SUBGOAL_THEN (list_mk_forall([`u:num`;`tr:num`],root "0")) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PRE_HT_ROOT0];ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_forall([`u:num`;`tr:num`],root "1")) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PRE_HT_ROOT1];ALL_TAC] THEN
  SUBGOAL_THEN `!u l tr lf. SL_PLOW wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S) sk v r u l tr lf =
        SL_PLOW wv fl fn fq ws wq ht def p sk y z u l tr lf` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SL_PLOW;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  REWRITE_TAC[SL_PFRAME;PAIR_EQ] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM;FORALL_PAIR_THM;SL_GRANT;LET_DEF;LET_END_DEF];
    ASM_REWRITE_TAC[B_PRE_EXEC;LET_DEF;LET_END_DEF;PRE_HT_ROOT2]]);;

let SL_PFRAME_MASK = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->ASt) next upd q y z.
    let d = (\u l tr lf c. CUT_POINT_OF wv (SL_PLOW wv fl fn fq ws wq ht def p sk y z u l tr lf) c) in
    SL_PFRAME hm wv fl fn fq ws wq ht def p sk rr init next upd q y z =
    SL_PFRAME hm wv fl fn fq ws wq ht def p sk rr init next upd q
       (\u l tr lf c s. if s+1 = d u l tr lf c then y u l tr lf c s else def)
       (\u l tr lf c. if d u l tr lf c = 0 then z u l tr lf c else NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN MATCH_MP_TAC SL_PFRAME_EQ THEN
  REWRITE_TAC[SL_PAGREE;PRE_CUT_VAL;LET_DEF;LET_END_DEF] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[ARITH_RULE `~(d=0) ==> d-1+1=d`]);;
let SL_START = new_definition
 `SL_START (w:num->num->num->num->num->A) u l tr lf c = SOME (w u l tr lf c)`;;
let SL_OFFER = new_definition
 `SL_OFFER (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->ASt) next upd q a b c x y =
    SL_PFRAME hm wv fl fn fq ws wq ht def p sk rr init next upd q
      (REAL_SM_PRE_CHAL ws p (SL_GRID y) a b c) (SL_START (SL_GRID x))`;;
let SL_PRE_SEPARATE = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->ASt) next upd q a b c test.
    SL_SEPARATE (\x y. test (SL_OFFER hm wv fl fn fq ws wq ht def p sk rr init next upd q a b c x y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_SEPARATE;SL_OFFER;FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:num`;`l0:num`;`tr0:num`;`lf0:num`;`c0:num`] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `CUT_POINT_OF wv
       (SL_PLOW wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) (p:num->S) sk
         (REAL_SM_PRE_CHAL ws p (SL_GRID y) a b c) (SL_START (SL_GRID x)) u0 l0 tr0 lf0) c0 = 0` THENL
  [DISJ2_TAC;DISJ1_TAC] THEN AP_TERM_TAC THEN MATCH_MP_TAC SL_PFRAME_EQ THEN
  REWRITE_TAC[SL_PAGREE;LET_DEF;LET_END_DEF;PRE_CUT_VAL] THEN
  MAP_EVERY X_GEN_TAC [`u:num`;`l:num`;`tr:num`;`lf:num`;`i:num`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[SL_OFF]) THEN
  ASM_CASES_TAC `((u:num),(l:num),(tr:num),(lf:num),(i:num)) = (u0,l0,tr0,lf0,c0)` THENL
  [POP_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[];
   ASM_SIMP_TAC[SL_START;SL_GRID;REAL_SM_PRE_CHAL;LET_DEF;LET_END_DEF];
   POP_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[];
   ASM_SIMP_TAC[SL_START;SL_GRID]]);;
let SL_PRE_RESAMPLING =
  let sep = SPEC_ALL SL_PRE_SEPARATE in
  let th = ISPECL [`d:(real#A)list`;`v:A`;`ks:(num#num#num#num#num)list`;
                   rand(concl sep)] SL_SEPARATE_TABLES in
  let pmf = lhand(lhand(concl th)) in
  GEN_ALL (DISCH pmf (BETA_RULE(MP th (CONJ (ASSUME pmf) sep))));;

(* With unmasked local starts the diagonal identity holds even at a
   counterfactual message; no such query is needed by the simulation. *)
let SL_PRE_CUT = prove
 (`!(wv:A->num list) (ws:S->num->num->num->num->num->A->A) def p w a b c u l tr lf m i.
   PRE_CUT_VAL wv def (REAL_SM_PRE_CHAL ws p w a b c u) (SL_START w u) l tr lf m i =
   HYBRID_WOTS_CUT wv ws (p u) (w u,a u,b u,c u) 3 l tr lf m i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PRE_CUT_VAL;SL_START;REAL_SM_PRE_CHAL;HYBRID_WOTS_CUT;
    LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `CUT_POINT_OF (wv:A->num list) m i <= 4` MP_TAC THENL
   [REWRITE_TAC[CUT_POINT_OF] THEN ARITH_TAC;ALL_TAC] THEN
  SPEC_TAC (`CUT_POINT_OF (wv:A->num list) m i`,`d:num`) THEN
  REWRITE_TAC[ARITH_RULE `d <= 4 <=> d=0 \/ d=1 \/ d=2 \/ d=3 \/ d=4`] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[HYBRID_CHAIN_VAL;ARITH;CHAIN_ITER] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ONE;CHAIN_ITER]);;
let SL_PRE_PK = prove
 (`!(wv:A->num list) (ws:S->num->num->num->num->num->A->A) wq def p w a b c u l tr lf m.
   PRE_WOTS_PK wv ws wq def (p u) (REAL_SM_PRE_CHAL ws p w a b c u) (SL_START w u) l tr lf m =
   HYBRID_WOTS_PK wv ws wq def (p u) (w u,a u,b u,c u) 3 l tr lf m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PRE_WOTS_PK;SL_PRE_CUT;HYBRID_WOTS_PK;HYBRID_WOTS_END;HYBRID_WOTS_CUT;LET_DEF;LET_END_DEF] THEN
  SIMP_TAC[HYBRID_CHAIN_COMPLETE_EQ_PK;CUT_POINT_OF;ARITH_RULE `4-x <= 4`]);;
let SL_PRE_DIAGONAL = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk rr (init:(num->S#A)->ASt) next upd q w a b c.
   B_PRE_EXEC hm wv fl fn fq ws wq ht def p sk (REAL_SM_PRE_CHAL ws p w a b c)
       (SL_START w) rr init next upd q =
   EXEC_G2T hm wv fl fn fq ws wq ht def p sk (\u. (w u,a u,b u,c u)) rr 3 init next upd q`,
  REWRITE_TAC[B_PRE_EXEC;EXEC_G2T;VK_HYBRID_FUN;SIGN_HYBRID;BUILD_HT_AUTH;HONEST_TARGET_MSG;
        PRE_HT_ROOT2;PRE_HT_ROOT1;PRE_HT_ROOT0;BUILD_HT_ROOT2;BUILD_HT_ROOT1;BUILD_HT_ROOT0;
        LET_DEF;LET_END_DEF;SL_PRE_CUT;SL_PRE_PK]);;
let SL_GRANT_REAL = prove
 (`!wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A) p sk w a b c u l j i.
    SL_GRANT wv fl fn fq ws wq ht def p sk (REAL_SM_PRE_CHAL ws p w a b c) (SL_START w)
          (u,l,HT_TREE j l,HT_LEAF j l,i) =
    let m = HONEST_TARGET_MSG wv fn fq ws wq ht def (p u) (FORS_LEAF_HASHES fl (p u) (sk u))
              (w u,a u,b u,c u) 3 j l in
    (CUT_POINT_OF wv m i, HYBRID_WOTS_CUT wv ws (p u) (w u,a u,b u,c u) 3 l (HT_TREE j l) (HT_LEAF j l) m i)`,
  REWRITE_TAC[SL_GRANT;SL_PLOW_AT;PRE_HT_ROOT1;PRE_HT_ROOT0;BUILD_HT_ROOT1;BUILD_HT_ROOT0;
    HONEST_TARGET_MSG;LET_DEF;LET_END_DEF;SL_PRE_PK;SL_PRE_CUT]);;

(* Search only public trials. Submit a numeric row and a candidate, and
   check against EL at that row, not against a trial-supplied address. *)
let SL_SEND = new_definition
 `SL_SEND (book:K list) (ok:K->A->bool) (trials:(bool#K#A)list) =
    let passes = (\t. FST t /\ MEM (FST(SND t)) book /\ ok (FST(SND t)) (SND(SND t))) in
    if EX passes trials then
      let a = SND (EL (SL_FIRST passes trials) trials) in
      SOME (SL_FIRST (\k. k = FST a) book,SND a)
    else NONE`;;
let SL_ACCEPT = new_definition
 `SL_ACCEPT (book:K list) (ok:K->A->bool) trials <=>
    ?z. SL_SEND book ok trials = SOME z /\
        FST z < LENGTH book /\ ok (EL (FST z) book) (SND z)`;;
let SL_NO_HIT = prove
 (`!book (ok:K->A->bool) trials. (!t. MEM t trials ==> ~FST t) ==>
    SL_SEND book ok trials = NONE /\ ~SL_ACCEPT book ok trials`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `SL_SEND (book:K list) (ok:K->A->bool) trials = NONE` ASSUME_TAC THENL
   [REWRITE_TAC[SL_SEND;LET_DEF;LET_END_DEF;SL_EX_MEM] THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[SL_ACCEPT;option_DISTINCT]]);;
let SL_SEND_HIT = prove
 (`!book (ok:K->A->bool) trials. (?t. MEM t trials /\ FST t /\ MEM (FST(SND t)) book /\
    ok (FST(SND t)) (SND(SND t))) ==> SL_ACCEPT book ok trials`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t:bool#K#A. FST t /\ MEM (FST(SND t)) book /\ ok (FST(SND t)) (SND(SND t))`;
    `trials:(bool#K#A)list`] SL_FIRST_SOUND) THEN REWRITE_TAC[SL_EX_MEM] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SL_ACCEPT;SL_SEND;SL_EX_MEM;LET_DEF;LET_END_DEF;option_INJ;UNWIND_THM1;UNWIND_THM2] THEN
  ABBREV_TAC `t:bool#K#A = EL (SL_FIRST (\t. FST t /\ MEM (FST(SND t)) book /\
                            ok (FST(SND t)) (SND(SND t))) trials) trials` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\k:K. k = FST(SND(t:bool#K#A))`;`book:K list`] SL_FIRST_SOUND) THEN
  REWRITE_TAC[SL_EX_MEM] THEN ANTS_TAC THENL [ASM_MESON_TAC[];SIMP_TAC[] THEN ASM_REWRITE_TAC[]]);;
let SL_O_CHECK = new_definition
 `SL_O_CHECK (fl:S->num->num->num->A->A) (p:num->S) images log (u,j,i,g) x <=>
      ~(MEM (u,j,i,g) log) /\ fl (p u) j i g x = images u j i g`;;
let SL_O_WIN = new_definition
 `SL_O_WIN U (hm:S->R->M->num#(num->num)) (fl:S->num->num->num->A->A) p images log
      (u,m,r,fsk,fa:num->A list,ss:num->num->A,ha:num->A list) <=>
    let J = FST (hm (p u) r m) in let fi = SND (hm (p u) r m) in
    SL_ACCEPT (SL_F_BOOK U) (SL_O_CHECK fl p images log)
       (LIST_TAB 16 (\i. (T,(u,J,i,fi i),fsk i)))`;;
let SL_O_SOUND = prove
 (`!U (hm:S->R->M->num#(num->num)) (fl:S->num->num->num->A->A) (p:num->S) images log
     (out:num#M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list)).
    HMSG_VALID hm /\ FST out < U /\
    GAME_SM_OPRE_WIN hm fl (\p. F) p images log (FST out) (FST(SND out)) (SND(SND out))
    ==> SL_O_WIN U hm fl p images log out`,
  REWRITE_TAC[FORALL_PAIR_THM;HMSG_VALID;GAME_SM_OPRE_WIN;SL_O_WIN;LET_DEF;LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SL_SEND_HIT THEN REWRITE_TAC[MEM_LIST_TAB] THEN
  ONCE_REWRITE_TAC[MESON[] `(?t. (?i. (P:num->bool) i /\ (f:num->X) i = t) /\ Q t) <=> (?i. P i /\ Q (f i))`] THEN
  EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[SL_O_CHECK;SL_F_ISSUED;ARITH_RULE `2048=2 EXP 11`]);;

let SL_ACTIVE = new_definition
 `SL_ACTIVE (g:K->num#A) k <=> 0 < FST (g k)`;;
let SL_W_CHECK = new_definition
 `SL_W_CHECK (ws:S->num->num->num->num->num->A->A) (p:num->S) g (u,l,tr,lf,c) x <=>
    SL_ACTIVE g (u,l,tr,lf,c) /\ ws (p u) l tr lf c (FST(g(u,l,tr,lf,c))-1) x = SND(g(u,l,tr,lf,c))`;;
let SL_W_TRIAL = new_definition
 `SL_W_TRIAL (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    (p:num->S) (g:num#num#num#num#num->num#A)
    (out:num#M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list)) l c =
    let u = FST out in let sig = SND(SND out) in let hv = hm (p u) (FST sig) (FST (SND out)) in
    let tr = HT_TREE (FST hv) l in let lf = HT_LEAF (FST hv) l in
    let k = (u,l,tr,lf,c) in let dc = FST(g k) in
    let df = CUT_POINT_OF wv (FORGED_LAYER_MSG wv fl fn fq ws wq ht def (p u) (FST hv) (SND hv) sig l) c in
    ((df < dc),k,CHAIN_ITER (ws (p u) l tr lf c) df (dc-1-df) (SIG_WSIG sig l c))`;;
let SL_W_WIN = new_definition
 `SL_W_WIN U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p g out <=>
    SL_ACCEPT (SL_W_BOOK U (SL_ACTIVE g)) (SL_W_CHECK ws p g)
      (SL_BLOCKS 3 (\l. LIST_TAB 64 (SL_W_TRIAL hm wv fl fn fq ws wq ht def p g out l)))`;;
let SL_W_HIT = prove
 (`!U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p g out l c. HMSG_VALID hm /\ FST out < U /\ l < 3 /\ c < 64 /\
    (let t = SL_W_TRIAL hm wv fl fn fq ws wq ht def p g out l c in
       FST t /\ SL_W_CHECK ws p g (FST(SND t)) (SND(SND t))) ==>
    SL_W_WIN U hm wv fl fn fq ws wq ht def p g out`,
  REWRITE_TAC[HMSG_VALID;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SL_W_WIN] THEN MATCH_MP_TAC SL_SEND_HIT THEN
  EXISTS_TAC `SL_W_TRIAL (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p g out l c` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [MATCH_MP_TAC SL_MEM_BLOCK THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[MEM_LIST_TAB] THEN
   EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[];
   RULE_ASSUM_TAC(REWRITE_RULE[SL_W_TRIAL;SL_W_CHECK;LET_DEF;LET_END_DEF]) THEN
   REWRITE_TAC[SL_W_TRIAL;LET_DEF;LET_END_DEF] THEN MATCH_MP_TAC SL_W_ISSUED THEN ASM_REWRITE_TAC[]]);;
let SL_W_SOUND = prove
 (`!U (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk w a b c out. HMSG_VALID hm /\ FST out < U /\
    GAME_SM_PRE_WIN hm wv fl fn fq ws wq ht def (\p. F) p sk w a b c
      (FST out) (FST(SND out)) (SND(SND out)) ==>
    SL_W_WIN U hm wv fl fn fq ws wq ht def p
      (SL_GRANT wv fl fn fq ws wq ht def p sk (REAL_SM_PRE_CHAL ws p w a b c) (SL_START w)) out`,
  REWRITE_TAC[GAME_SM_PRE_WIN;LET_DEF;LET_END_DEF;FORGED_WOTS_PRE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC SL_W_HIT THEN MAP_EVERY EXISTS_TAC [`l:num`;`i:num`] THEN
  REWRITE_TAC[SL_W_TRIAL;SL_W_CHECK;SL_ACTIVE;SL_GRANT_REAL;LET_DEF;LET_END_DEF;HYBRID_WOTS_CUT] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [ASM_ARITH_TAC; CONV_TAC SYM_CONV THEN MATCH_MP_TAC HYBRID_CHAIN_G3_CUT_IS_PRE_TARGET THEN
    CONJ_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[CUT_POINT_OF] THEN ARITH_TAC]]);;
