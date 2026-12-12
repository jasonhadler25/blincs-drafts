(* Online realization of the blind registration ledger. If two
   evaluators have answered a prefix identically, the next request
   must be the same. SL_FLOW carries this invariant compositionally.
   Load after slincs_v2_log.ml. *)
let SL_CALL = new_definition
 `SL_CALL (e:num list->A list->A) r = e (FST r) (SND r)`;;
let SL_FLOW = new_recursive_definition list_RECURSION
 `(SL_FLOW (e:num list->A list->A) g [] ys post <=> ys=[] /\ post) /\
  (SL_FLOW e g (CONS x xs) ys post <=> ~(ys=[]) /\ x=HD ys /\
     (SL_CALL e x = SL_CALL g x ==> SL_FLOW e g xs (TL ys) post))`;;
let SL_FLOW_POST = prove
 (`!(e:num list->A list->A) g l r p q.
    SL_FLOW e g l r p /\ (p ==> q) ==> SL_FLOW e g l r q`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[SL_FLOW] THEN ASM_MESON_TAC[]);;
let SL_FLOW_APPEND = prove
 (`!(e:num list->A list->A) g a b c d p q.
    SL_FLOW e g a b p /\ (p ==> SL_FLOW e g c d q) ==>
    SL_FLOW e g (APPEND a c) (APPEND b d) q`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[SL_FLOW;APPEND] THENL
  [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[APPEND];ALL_TAC] THEN
  X_GEN_TAC `b:(num list#A list)list` THEN STRUCT_CASES_TAC (ISPEC `b:(num list#A list)list` list_CASES) THEN
  REWRITE_TAC[APPEND;NOT_CONS_NIL;HD;TL] THEN ASM_MESON_TAC[]);;
let SL_FLOW_BLOCKS = prove
 (`!(e:num list->A list->A) g n f h p.
    (!i. i<n ==> SL_FLOW e g (f i) (h i) (p i)) ==>
    SL_FLOW e g (SL_BLOCKS n f) (SL_BLOCKS n h) (!i. i<n ==> p i)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[SL_BLOCKS;SL_FLOW;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SL_BLOCKS] THEN MATCH_MP_TAC SL_FLOW_APPEND THEN
  EXISTS_TAC `!i. i<n ==> (p:num->bool) i` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT];
    DISCH_TAC THEN MATCH_MP_TAC SL_FLOW_POST THEN EXISTS_TAC `(p:num->bool) n` THEN
    ASM_MESON_TAC[LT]]);;
let SL_FLOW_FIXED = prove
 (`!(e:num list->A list->A) g rows p.
    ((!x. MEM x rows ==> SL_CALL e x = SL_CALL g x) ==> p) ==>
    SL_FLOW e g rows rows p`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[SL_FLOW;HD;TL;MEM;NOT_CONS_NIL] THEN ASM_MESON_TAC[]);;
let SL_FLOW_TAB = prove
 (`!(e:num list->A list->A) g n f h p.
    (!i. i<n ==> f i=h i) /\ ((!i. i<n ==> SL_CALL e (f i)=SL_CALL g (f i)) ==> p)
    ==> SL_FLOW e g (LIST_TAB n f) (LIST_TAB n h) p`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun e -> REWRITE_TAC[GSYM (MATCH_MP LIST_TAB_EXT e)]) ASSUME_TAC) THEN
  MATCH_MP_TAC SL_FLOW_FIXED THEN REWRITE_TAC[MEM_LIST_TAB] THEN ASM_MESON_TAC[]);;

let SL_FLOW_BIN = prove
 (`!(e:num list->A list->A) g tag H K x y n lv.
   (!h i a b. e (tag h i) [a;b]=H h i a b /\ g (tag h i) [a;b]=K h i a b) /\
   (!i. i<2 EXP n ==> MERKLE_BUILD H x lv i = MERKLE_BUILD K y lv i) ==>
   SL_FLOW e g (SL_BIN_ROWS H x tag lv n) (SL_BIN_ROWS K y tag lv n)
     (MERKLE_BUILD H x (lv+n) 0 = MERKLE_BUILD K y (lv+n) 0)`,
  REPLICATE_TAC 7 GEN_TAC THEN INDUCT_TAC THENL
  [SIMP_TAC[SL_BIN_ROWS;SL_FLOW;ADD_CLAUSES;EXP;ARITH];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[SL_BIN_ROWS;FORALL_AND_THM;ARITH_RULE `lv+SUC n=(lv+1)+n`] THEN
  STRIP_TAC THEN MATCH_MP_TAC SL_FLOW_APPEND THEN
  EXISTS_TAC `!i. i<2 EXP n ==> MERKLE_BUILD H (x:num->A) (lv+1) i = MERKLE_BUILD K y (lv+1) i` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `!i. i<2 EXP n ==> 2*i < 2 EXP (SUC n) /\ 2*i+1 < 2 EXP (SUC n)` ASSUME_TAC THENL
      [REWRITE_TAC[EXP] THEN ARITH_TAC;ALL_TAC] THEN
    MATCH_MP_TAC SL_FLOW_TAB THEN BETA_TAC THEN ASM_SIMP_TAC[SL_CALL] THEN
    ASM_SIMP_TAC[SL_BINARY_NEXT] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN
    ASM_SIMP_TAC[GSYM SL_BINARY_NEXT];
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[FORALL_AND_THM]]);;
let SL_FLOW_ROOT = prove
 (`!(e:num list->A list->A) g tag H K x y n.
   (!h i a b. e (tag h i) [a;b]=H h i a b /\ g (tag h i) [a;b]=K h i a b) /\
   (!i. i<2 EXP n ==> x i=y i) ==>
   SL_FLOW e g (SL_BIN_ROWS H x tag 0 n) (SL_BIN_ROWS K y tag 0 n)
      (MERKLE_BUILD H x n 0 = MERKLE_BUILD K y n 0)`,
  MATCH_ACCEPT_TAC (GEN_ALL (REWRITE_RULE[MERKLE_BUILD;ADD_CLAUSES]
    (INST [`0`,`lv:num`] (SPEC_ALL SL_FLOW_BIN)))));;
let SL_FLOW_CHAIN = prove
 (`!(e:num list->A list->A) g tag f h n s x.
   (!i a. e (tag i) [a]=f i a /\ g (tag i) [a]=h i a) ==>
    SL_FLOW e g (SL_CHAIN_ROWS f tag s n x) (SL_CHAIN_ROWS h tag s n x)
       (CHAIN_ITER f s n x=CHAIN_ITER h s n x)`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SL_CHAIN_ROWS;CHAIN_ITER;SL_FLOW;
    SL_CALL;HD;TL;NOT_CONS_NIL] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;
let SL_FLOW_QUAD = prove
 (`!(e:num list->A list->A) g tag H K lv n start xs.
    (!i a b c d. e (tag i) [a;b;c;d] = H lv i a b c d /\ g (tag i) [a;b;c;d] = K lv i a b c d) /\
    LENGTH xs = 4*n ==>
    SL_FLOW e g (SL_QROWS tag start xs) (SL_QROWS tag start xs)
      (QUAD_GROUP H lv start xs = QUAD_GROUP K lv start xs)`,
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[MULT_CLAUSES;LENGTH_EQ_NIL;SL_QROWS;QUAD_GROUP;SL_FLOW];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP SL_FOUR)) THEN
  ASM_SIMP_TAC[SL_QROWS;QUAD_GROUP;SL_FLOW;SL_CALL;NOT_CONS_NIL;HD;TL;CONS_11]);;

let SL_FLOW_FOLD = prove
 (`!(e:num list->A list->A) g tag H K big xs d.
    (!l i a b c z. e (tag l i) [a;b;c;z] = H l i a b c z /\ g (tag l i) [a;b;c;z] = K l i a b c z) /\
    LENGTH xs=(if big then 64 else 16) ==>
    SL_FLOW e g (SL_FOLD_ROWS H tag big xs) (SL_FOLD_ROWS K tag big xs)
        ((if big then QUAD_FOLD64 else QUAD_FOLD16) H d xs =
         (if big then QUAD_FOLD64 else QUAD_FOLD16) K d xs)`,
  let row lv n xs last =
    let a = mk_comb(`tag:num->num->num list`,lv) in
    let proof = BETA_RULE (ISPECL [`e:num list->A list->A`;`g:num list->A list->A`;a;
       `H:num->num->A->A->A->A->A`;`K:num->num->A->A->A->A->A`;lv;n;`0`;xs] SL_FLOW_QUAD) in
    (if last then MATCH_MP_TAC SL_FLOW_POST else MATCH_MP_TAC SL_FLOW_APPEND) THEN
    EXISTS_TAC(rand(rand(concl proof))) THEN CONJ_TAC THENL
     [MATCH_MP_TAC proof THEN ASM_SIMP_TAC[SL_QUAD_SIZE] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN (fun h -> REWRITE_TAC[GSYM h])] in
  let x = `xs:A list` and y = `QUAD_GROUP H 0 0 (xs:A list)` and
    z = `QUAD_GROUP H 1 0 (QUAD_GROUP H 0 0 (xs:A list))` in
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `big:bool` THEN REWRITE_TAC[SL_FOLD_ROWS;QUAD_FOLD64;QUAD_FOLD16;
    LET_DEF;LET_END_DEF;APPEND_NIL] THEN STRIP_TAC THENL
  [row `0` `16` x false THEN row `1` `4` y false THEN row `2` `1` z true;
   row `0` `4` x false THEN row `1` `1` y true]);;

let SL_FLE = new_definition `SL_FLE (e:num list->A list->A) j i g x = e [5;j;i;g] [x]`;;
let SL_FNE = new_definition `SL_FNE (e:num list->A list->A) j i h p x y = e [6;j;i;h;p] [x;y]`;;
let SL_FQE = new_definition `SL_FQE (e:num list->A list->A) j h p x y z w = e [7;j;h;p] [x;y;z;w]`;;
let SL_WSE = new_definition `SL_WSE (e:num list->A list->A) l t b c s x = e [9;l;t;b;c;s] [x]`;;
let SL_WQE = new_definition `SL_WQE (e:num list->A list->A) l t b h p x y z w = e [10;l;t;b;h;p] [x;y;z;w]`;;
let SL_HTE = new_definition `SL_HTE (e:num list->A list->A) l t h p x y = e [11;l;t;h;p] [x;y]`;;
let SL_PLAN = new_definition
 `SL_PLAN (def:A) sk w e = SL_REGISTER (SL_FLE e) (SL_FNE e) (SL_FQE e) (SL_WSE e) (SL_WQE e) (SL_HTE e) def sk w`;;

let SL_FLOW_FTOR = prove
 (`!(e:num list->A list->A) g sk j i.
   let rows = (\h. APPEND (LIST_TAB 2048 (\v. ([5;j;i;v],[sk j i v])))
         (SL_BIN_ROWS (SL_FNE h j i) (\v. SL_FLE h j i v (sk j i v)) (\z p. [6;j;i;z;p]) 0 11)) in
   let root = (\h. MERKLE_BUILD (SL_FNE h j i) (\v. SL_FLE h j i v (sk j i v)) 11 0) in
   SL_FLOW e g (rows e) (rows g) (root e = root g)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SL_FLOW_APPEND THEN
  EXISTS_TAC `!v. v<2048 ==> SL_FLE (e:num list->A list->A) j i v (sk j i v) = SL_FLE g j i v (sk j i v)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SL_FLOW_TAB THEN REWRITE_TAC[SL_FLE;SL_CALL];
    DISCH_TAC THEN MATCH_MP_TAC SL_FLOW_ROOT THEN ASM_SIMP_TAC[SL_FNE;ARITH_RULE `2 EXP 11 = 2048`]]);;
let SL_FLOW_FREG = prove
 (`!(e:num list->A list->A) g sk j.
   SL_FLOW e g (SL_FREG (SL_FLE e) (SL_FNE e) (SL_FQE e) sk j)
               (SL_FREG (SL_FLE g) (SL_FNE g) (SL_FQE g) sk j) T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_FREG] THEN MATCH_MP_TAC SL_FLOW_APPEND THEN
  let eq = `!i. i<16 ==> MERKLE_BUILD (SL_FNE (e:num list->A list->A) j i) (\v. SL_FLE e j i v (sk j i v)) 11 0 =
    MERKLE_BUILD (SL_FNE g j i) (\v. SL_FLE g j i v (sk j i v)) 11 0` in
  EXISTS_TAC eq THEN CONJ_TAC THENL
  [MATCH_MP_TAC SL_FLOW_BLOCKS THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
   MATCH_ACCEPT_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] SL_FLOW_FTOR);
   DISCH_THEN (fun h -> REWRITE_TAC[SL_FROOTS;GSYM(MATCH_MP LIST_TAB_EXT h)]) THEN
   let th = ISPECL [`e:num list->A list->A`;`g:num list->A list->A`;`\h p. [7;j;h;p]`;
     `SL_FQE (e:num list->A list->A) j`;`SL_FQE (g:num list->A list->A) j`;`F`;
     `SL_FROOTS (SL_FLE e) (SL_FNE e) (sk:num->num->num->A) j`;`(sk:num->num->num->A) j 0 0`] SL_FLOW_FOLD in
   let t = REWRITE_RULE[SL_FROOTS;SL_FQE;LENGTH_LIST_TAB] th in
   MATCH_MP_TAC SL_FLOW_POST THEN EXISTS_TAC(rand(concl t)) THEN REWRITE_TAC[t]]);;

let SL_FLOW_WREG = prove
 (`!(e:num list->A list->A) g d w l t b.
    SL_FLOW e g (SL_WREG (SL_WSE e) (SL_WQE e) w l t b) (SL_WREG (SL_WSE g) (SL_WQE g) w l t b)
       (SL_WPK (SL_WSE e) (SL_WQE e) d w l t b = SL_WPK (SL_WSE g) (SL_WQE g) d w l t b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_WREG;SL_WPK;SL_ENDS] THEN MATCH_MP_TAC SL_FLOW_APPEND THEN
  EXISTS_TAC `!c. c<64 ==>
      CHAIN_ITER (SL_WSE (e:num list->A list->A) l t b c) 0 4 (w l t b c) =
      CHAIN_ITER (SL_WSE g l t b c) 0 4 (w l t b c)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SL_FLOW_BLOCKS THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SL_FLOW_CHAIN THEN REWRITE_TAC[SL_WSE];
    DISCH_THEN (fun h -> REWRITE_TAC[GSYM(MATCH_MP LIST_TAB_EXT h)]) THEN
    MATCH_MP_TAC (REWRITE_RULE[SL_ENDS] (ISPECL
     [`e:num list->A list->A`;`g:num list->A list->A`;`\h p. [10;l;t;b;h;p]`;
      `SL_WQE (e:num list->A list->A) l t b`;`SL_WQE (g:num list->A list->A) l t b`;`T`;
      `SL_ENDS (SL_WSE e) (w:num->num->num->num->A) l t b`;`d:A`] SL_FLOW_FOLD)) THEN
    REWRITE_TAC[SL_WQE;LENGTH_LIST_TAB]]);;
let SL_FLOW_TREG = prove
 (`!(e:num list->A list->A) g d w l t.
    SL_FLOW e g (SL_TREG (SL_WSE e) (SL_WQE e) (SL_HTE e) d w l t)
                (SL_TREG (SL_WSE g) (SL_WQE g) (SL_HTE g) d w l t) T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_TREG] THEN MATCH_MP_TAC SL_FLOW_APPEND THEN
  EXISTS_TAC `!b. b < 2 EXP HT_HEIGHT l ==>
     SL_WPK (SL_WSE e) (SL_WQE e) (d:A) w l t b = SL_WPK (SL_WSE g) (SL_WQE g) d w l t b` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SL_FLOW_BLOCKS THEN REWRITE_TAC[SL_FLOW_WREG];
    DISCH_TAC THEN MATCH_MP_TAC SL_FLOW_POST THEN
    EXISTS_TAC `MERKLE_BUILD (SL_HTE e l t) (SL_WPK (SL_WSE e) (SL_WQE e) (d:A) w l t) (HT_HEIGHT l) 0 =
                MERKLE_BUILD (SL_HTE g l t) (SL_WPK (SL_WSE g) (SL_WQE g) d w l t) (HT_HEIGHT l) 0` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SL_FLOW_ROOT THEN ASM_REWRITE_TAC[SL_HTE]]);;
let SL_FLOW_EACH = prove
 (`!(e:num list->A list->A) g n f h.
    (!i. SL_FLOW e g (f i) (h i) T) ==> SL_FLOW e g (SL_BLOCKS n f) (SL_BLOCKS n h) T`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`e:num list->A list->A`;`g:num list->A list->A`;`n:num`;
    `f:num->(num list#A list)list`;`h:num->(num list#A list)list`;`\i:num. T`] SL_FLOW_BLOCKS) THEN
  ASM_REWRITE_TAC[]);;
let SL_BLIND_CAUSAL = prove
 (`!(d:A) sk w e g. SL_FLOW e g (SL_PLAN d sk w e) (SL_PLAN d sk w g) T`,
  REWRITE_TAC[SL_PLAN;SL_REGISTER] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC SL_FLOW_APPEND THEN EXISTS_TAC `T` THEN REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SL_FLOW_EACH THEN REWRITE_TAC[SL_FLOW_FREG] THEN GEN_TAC THEN
  MATCH_MP_TAC SL_FLOW_EACH THEN REWRITE_TAC[SL_FLOW_TREG]);;

(* Recover the next request with no knowledge of future answers: run the
   pure plan with the stored prefix as evaluator and a fixed filler. This
   proves an access bound, not a time bound for evaluating the pure plan. *)
let SL_NEXT_ROW = prove
 (`!(e:num list->A list->A) g pre r t ys.
    SL_FLOW e g (APPEND pre (CONS r t)) ys T /\
    (!x. MEM x pre ==> SL_CALL e x = SL_CALL g x) ==> EL (LENGTH pre) ys = r`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SL_FLOW;LENGTH;EL;APPEND] THEN MESON_TAC[];
    REWRITE_TAC[SL_FLOW;LENGTH;EL;APPEND;MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `t':(num list#A list)list` THEN ASM_MESON_TAC[]]);;
let SL_CACHE_READ = new_recursive_definition list_RECURSION
 `(SL_CACHE_READ (d:A) [] (a:num list) (x:A list) = d) /\
  (SL_CACHE_READ d (CONS r rs) a x = if FST r=(a,x) then SND r else SL_CACHE_READ d rs a x)`;;
let SL_CACHE_RECORDED = prove
 (`!(d:A) e l x. MEM x l ==>
     SL_CALL (SL_CACHE_READ d (MAP (\t. (t,SL_CALL e t)) l)) x = SL_CALL e x`,
  REWRITE_TAC[SL_CALL] THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;MAP;SL_CACHE_READ;PAIR] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;
let SL_ISSUE = new_recursive_definition num_RECURSION
 `(SL_ISSUE (d:A) sk w e 0 = []) /\
  (SL_ISSUE d sk w e (SUC n) =
    let old = SL_ISSUE d sk w e n in
    let row = EL n (SL_PLAN d sk w (SL_CACHE_READ d old)) in
    APPEND old [(row,SL_CALL e row)])`;;
let SL_ISSUE_PREFIX = prove
 (`!(d:A) sk w e n pre tail. LENGTH pre = n /\ SL_PLAN d sk w e = APPEND pre tail ==>
     SL_ISSUE d sk w e n = MAP (\t. (t,SL_CALL e t)) pre`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[LENGTH_EQ_NIL;SL_ISSUE;MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `pre:(num list#A list)list` LIST_SNOC_EXISTS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LENGTH;NOT_SUC];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(num list#A list)list` (X_CHOOSE_THEN `h:num list#A list`
      (SUBST_ALL_TAC o CONJUNCT1))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND;LENGTH;ADD_CLAUSES;SUC_INJ;GSYM APPEND_ASSOC;APPEND]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:(num list#A list)list`;`CONS (h:num list#A list) tail`]) THEN
  ASM_REWRITE_TAC[SL_ISSUE;LET_DEF;LET_END_DEF;MAP_APPEND;MAP] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `EL n (SL_PLAN (d:A) sk w (SL_CACHE_READ d (MAP (\t. (t,SL_CALL e t)) l))) = h`
   (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`d:A`;`sk:num->num->num->A`;`w:num->num->num->num->A`;`e:num list->A list->A`;
     `SL_CACHE_READ (d:A) (MAP (\t. (t,SL_CALL e t)) l)`] SL_BLIND_CAUSAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun h ->
     let th = MATCH_MP (REWRITE_RULE[IMP_CONJ] SL_NEXT_ROW) h in
     MP_TAC th THEN ASM_SIMP_TAC[SL_CACHE_RECORDED]));;

let SL_ISSUE_COMPLETE = prove
 (`!(d:A) sk w e. SL_ISSUE d sk w e 70656599605247 = MAP (\t. (t,SL_CALL e t)) (SL_PLAN d sk w e)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SL_ISSUE_PREFIX THEN EXISTS_TAC `[]:(num list#A list)list` THEN
  REWRITE_TAC[APPEND_NIL;SL_PLAN;SL_REGISTER_LEN]);;
let SL_ISSUED = new_definition
 `SL_ISSUED fl fn fq ws wq ht (d:A) sk w =
   MAP FST (SL_ISSUE d sk w (SL_EVAL fl fn fq ws wq ht) 70656599605247)`;;
let SL_ISSUED_ROWS = prove
 (`!fl fn fq ws wq ht (d:A) sk w.
    SL_ISSUED fl fn fq ws wq ht d sk w = SL_REGISTER fl fn fq ws wq ht d sk w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_ISSUED;SL_ISSUE_COMPLETE;MAP_o;SL_PLAN] THEN
  let eq = prove (`!(l:A list) (f:A->B). MAP FST (MAP (\t. (t,f t)) l)=l`,
       LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP]) in
  let wrappers = [SL_FLE;SL_FNE;SL_FQE;SL_WSE;SL_WQE;SL_HTE] in
  let rules = map (fun th ->
    let vs = snd(strip_comb(lhs(concl(SPEC_ALL th)))) in
    GEN_ALL (REWRITE_RULE[ETA_AX] (itlist ABS (tl vs) (SPEC_ALL th)))) wrappers in
  REWRITE_TAC[eq;MAP_ID;o_DEF;SL_EVAL_DOMAINS;ETA_AX] THEN
  REWRITE_TAC(rules @ [SL_EVAL_DOMAINS;ETA_AX]));;

(* Phase 2 has no target-oracle argument. The same roots and signing
   trace can be recomputed with the public functions after revelation. *)
let SL_ONLINE_TCR = new_definition
 `SL_ONLINE_TCR (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    (p:num->S) sk w a b c rr (init:(num->S#A)->X) next upd
    (forge:X->num#M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list)) q <=>
    let log = (\i. SL_ISSUED (fl (p i)) (fn (p i)) (fq (p i)) (ws (p i)) (wq (p i)) (ht (p i)) def (sk i) (w i)) in
    let wz = (\i. w i,a i,b i,c i) in
    let ex = EXEC_G2T hm wv fl fn fq ws wq ht def p sk wz rr 0 init next upd q in
    let out = forge (SND(SND ex)) in let u = FST out in let k = p u in
    MU_BAD_COL_AT hm wv fl fn fq ws wq ht def p sk wz 0 forge ex /\
    SL_SUBMIT_OK (SL_EVAL (fl k) (fn k) (fq k) (ws k) (wq k) (ht k)) (log u)
       (SL_TRIALS hm wv fl fn fq ws wq ht def k (sk u) (wz u) (FST(SND out)) (SND(SND out)))`;;
let SL_ONLINE_EQ = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p sk w a b c rr (init:(num->S#A)->X) next upd forge q.
   SL_ONLINE_TCR hm wv fl fn fq ws wq ht def p sk w a b c rr init next upd forge q <=>
   GAME_INDEXED_TCR hm wv fl fn fq ws wq ht def (\p. F) p sk (\i. w i,a i,b i,c i) rr init next upd forge q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_ONLINE_TCR;GAME_INDEXED_TCR;SL_INDEX_AT;
     LET_DEF;LET_END_DEF;ETA_AX;SL_ISSUED_ROWS] THEN
  let th = INST_TYPE [`:X`,`:ASt`] (SPEC_ALL B_TCR_PHASE2_EQ_G2) in
  let tab = `:num->num->num->num->num->A` in
  let sub = map (fun (x,y) -> mk_var(x,tab),mk_var(y,tab)) ["a","z1";"b","z2";"c","z3"] in
  REWRITE_TAC[GEN_ALL (INST sub th)]);;
