(* Recorded-target extraction. A log for each user, in a fixed bottom-up
   order. Each row is (domain :: tweak, input). Phase 2 uses the revealed
   public evaluator; recomputing a recorded response gives that same value.
   Load after slincs_v2_prob.ml. *)
let SL_BLOCKS = define
 `(SL_BLOCKS 0 (f:num->A list) = []) /\
  (SL_BLOCKS (SUC n) f = APPEND (SL_BLOCKS n f) (f n))`;;
let SL_MEM_BLOCK = prove
 (`!n (f:num->A list) i a. i<n /\ MEM a (f i) ==> MEM a (SL_BLOCKS n f)`,
  INDUCT_TAC THEN REWRITE_TAC[SL_BLOCKS;MEM_APPEND;LT] THEN ASM_MESON_TAC[]);;
let SL_LEN_BLOCK = prove
 (`!n (f:num->A list) k. (!i. i<n ==> LENGTH (f i) = k) ==>
         LENGTH (SL_BLOCKS n f) = n*k`,
  INDUCT_TAC THEN REWRITE_TAC[SL_BLOCKS;LENGTH;LENGTH_APPEND;MULT_CLAUSES;LT] THEN
  REPEAT STRIP_TAC THEN BINOP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;
let SL_TRY = new_definition
 `SL_TRY (ev:num list->A list->A) (a,x) z <=>
    LENGTH z = LENGTH x /\ ~(x=z) /\ ev a x = ev a z`;;
let SL_MATCH = new_definition
 `SL_MATCH (ev:num list->A list->A) r t <=> FST r = FST t /\ SL_TRY ev r (SND t)`;;
let SL_CROSS = new_definition
 `SL_CROSS (ev:num list->A list->A) rows trials <=>
    ?r z. MEM r rows /\ MEM z trials /\ SL_MATCH ev r z`;;
let SL_CROSS_APPEND = prove
 (`!ev:num list->A list->A. !a b c d.
    SL_CROSS ev (APPEND a b) (APPEND c d) <=>
    SL_CROSS ev a c \/ SL_CROSS ev b d \/ SL_CROSS ev a d \/ SL_CROSS ev b c`,
  REWRITE_TAC[SL_CROSS;MEM_APPEND] THEN MESON_TAC[]);;
let SL_CROSS_L = prove
 (`!ev:num list->A list->A. !a b c d.
   SL_CROSS ev a c ==> SL_CROSS ev (APPEND a b) (APPEND c d)`,
  SIMP_TAC[SL_CROSS_APPEND]);;
let SL_CROSS_R = prove
 (`!ev:num list->A list->A. !a b c d.
   SL_CROSS ev b d ==> SL_CROSS ev (APPEND a b) (APPEND c d)`,
  SIMP_TAC[SL_CROSS_APPEND]);;
let SL_CROSS_BLOCK = prove
 (`!ev:num list->A list->A. !n f g i.
   i<n /\ SL_CROSS ev (f i) (g i) ==> SL_CROSS ev (SL_BLOCKS n f) (SL_BLOCKS n g)`,
  REWRITE_TAC[SL_CROSS] THEN MESON_TAC[SL_MEM_BLOCK]);;
let SL_CROSS_TAB = prove
 (`!ev:num list->A list->A. !n f i t.
   i<n /\ SL_CROSS ev (f i) t ==> SL_CROSS ev (SL_BLOCKS n f) t`,
  REWRITE_TAC[SL_CROSS] THEN MESON_TAC[SL_MEM_BLOCK]);;
let SL_CROSS_HEAD = prove
 (`!ev:num list->A list->A. !r z a b.
    SL_MATCH ev r z \/ SL_CROSS ev a b ==> SL_CROSS ev (CONS r a) (CONS z b)`,
  REWRITE_TAC[SL_CROSS;MEM] THEN MESON_TAC[]);;

(* Compare the public address first. Only the row at the trial's exact
   address is eligible. The linear searches specify which match to take;
   no cost claim is made about the list representation. *)
let SL_FIRST = define
 `(SL_FIRST (p:A->bool) [] = 0) /\
  (SL_FIRST p (CONS a l) = if p a then 0 else SUC (SL_FIRST p l))`;;
let SL_FIRST_SOUND = prove
 (`!p:A->bool. !l. EX p l ==>
       SL_FIRST p l < LENGTH l /\ p (EL (SL_FIRST p l) l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX;SL_FIRST;LENGTH] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[EL;HD;TL;LT_SUC;LT_0]);;
let SL_EX_MEM = prove
 (`!p:A->bool. !l. EX p l <=> ?x. MEM x l /\ p x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[EX;MEM] THEN MESON_TAC[]);;
let B_TCR_EXTRACT_INDEX = new_definition
 `B_TCR_EXTRACT_INDEX (ev:num list->A list->A) rows trials =
    let i = SL_FIRST (\r. EX (SL_MATCH ev r) trials) rows in
    (i,SND (EL (SL_FIRST (SL_MATCH ev (EL i rows)) trials) trials))`;;
let SL_INDEX_SOUND = prove
 (`!ev:num list->A list->A. !rows trials. SL_CROSS ev rows trials ==>
    let z = B_TCR_EXTRACT_INDEX ev rows trials in
    FST z < LENGTH rows /\ SL_TRY ev (EL (FST z) rows) (SND z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[B_TCR_EXTRACT_INDEX;LET_DEF;LET_END_DEF] THEN
  MP_TAC (ISPECL [`\r. EX (SL_MATCH (ev:num list->A list->A) r) trials`;
                  `rows:(num list#A list)list`] SL_FIRST_SOUND) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [UNDISCH_TAC `SL_CROSS (ev:num list->A list->A) rows trials` THEN
    REWRITE_TAC[SL_EX_MEM;SL_CROSS] THEN MESON_TAC[];
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP SL_FIRST_SOUND)) THEN
    ASM_SIMP_TAC[SL_MATCH]]);;

(* Binary parent rows and the forged verifier's successive pairs. *)
let SL_BIN_ROWS = define
 `(SL_BIN_ROWS (H:num->num->A->A->A) (leaf:num->A) (tag:num->num->num list) lvl 0 = []) /\
  (SL_BIN_ROWS H leaf tag lvl (SUC n) =
    APPEND (LIST_TAB (2 EXP n) (\p. (tag (lvl+1) p,
             [MERKLE_BUILD H leaf lvl (2*p);MERKLE_BUILD H leaf lvl (2*p+1)])))
           (SL_BIN_ROWS H leaf tag (lvl+1) n))`;;
let SL_BIN_TRY = define
 `(SL_BIN_TRY (H:num->num->A->A->A) (tag:num->num->num list) lvl idx x [] = []) /\
  (SL_BIN_TRY H tag lvl idx x (CONS s t) =
    let l = if EVEN idx then x else s in
    let r = if EVEN idx then s else x in
    CONS (tag (lvl+1) (idx DIV 2),[l;r]) (SL_BIN_TRY H tag (lvl+1) (idx DIV 2) (H (lvl+1) (idx DIV 2) l r) t))`;;
let SL_BIN_LEN = prove
 (`!H leaf tag n lvl. LENGTH (SL_BIN_ROWS (H:num->num->A->A->A) leaf tag lvl n) = 2 EXP n - 1`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SL_BIN_ROWS;LENGTH;EXP;LENGTH_APPEND;LENGTH_LIST_TAB] THEN
  MP_TAC (SPECL [`2`;`n:num`] EXP_EQ_0) THEN ARITH_TAC);;

let SL_BINARY_NEXT = prove
 (`!(H:num->num->A->A->A) leaf lvl p.
    H (lvl+1) p (MERKLE_BUILD H leaf lvl (2*p)) (MERKLE_BUILD H leaf lvl (2*p+1)) =
      MERKLE_BUILD H leaf (lvl+1) p`,
  REWRITE_TAC[GSYM ADD1;MERKLE_BUILD]);;
let SL_BINARY_LR = prove
 (`!(H:num->num->A->A->A) leaf lvl i.
    let cur = MERKLE_BUILD H leaf lvl i in
    let sib = MERKLE_BUILD H leaf lvl (if EVEN i then i+1 else i-1) in
    (if EVEN i then cur else sib) = MERKLE_BUILD H leaf lvl (2*(i DIV 2)) /\
    (if EVEN i then sib else cur) = MERKLE_BUILD H leaf lvl (2*(i DIV 2)+1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
  [SUBGOAL_THEN `2*(i DIV 2) = i` (fun th -> REWRITE_TAC[th]) THEN
   POP_ASSUM MP_TAC THEN REWRITE_TAC[EVEN_EXISTS] THEN STRIP_TAC THEN
   ASM_REWRITE_TAC[] THEN SIMP_TAC[DIV_MULT; ARITH_RULE `~(2 = 0)`];
   SUBGOAL_THEN `2*(i DIV 2) = i-1 /\ 2*(i DIV 2)+1 = i` STRIP_ASSUME_TAC THENL
    [POP_ASSUM MP_TAC THEN REWRITE_TAC[NOT_EVEN; ODD_EXISTS] THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[ARITH_RULE `SUC (2*m) = 1+m*2`] THEN
     SIMP_TAC[DIV_MULT_ADD;ARITH_RULE `~(2=0)`;ARITH_RULE `1 DIV 2 = 0`] THEN ARITH_TAC;
     ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_ARITH_TAC]]);;
let SL_CROSS_BIN_STEP = prove
 (`!ev:num list->A list->A. !f n p z rows trials.
    p<n /\ (SL_MATCH ev (f p) z \/ SL_CROSS ev rows trials) ==>
    SL_CROSS ev (APPEND (LIST_TAB n f) rows) (CONS z trials)`,
  REWRITE_TAC[SL_CROSS;MEM_LIST_TAB;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let SL_BIN_CROSS_FROM = prove
 (`!(H:num->num->A->A->A) leaf tag (ev:num list->A list->A) n lvl idx x path.
    (!h p a b. ev (tag h p) [a;b] = H h p a b) /\ idx < 2 EXP n /\
    MERKLE_PATH_HAS_COL H lvl idx (MERKLE_BUILD H leaf lvl idx)
      (MERKLE_AUTH_FROM H leaf lvl n idx) x path ==>
    SL_CROSS ev (SL_BIN_ROWS H leaf tag lvl n) (SL_BIN_TRY H tag lvl idx x path)`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `path:A list` list_CASES) THEN
  REWRITE_TAC[MERKLE_AUTH_FROM;MERKLE_PATH_HAS_COL;LET_DEF;LET_END_DEF;
     SL_BIN_ROWS;SL_BIN_TRY; REWRITE_RULE[LET_DEF;LET_END_DEF] SL_BINARY_LR;
     SL_BINARY_NEXT] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `idx DIV 2 < 2 EXP n` ASSUME_TAC THENL
   [REWRITE_TAC[RDIV_LT_EQ;ARITH_RULE `~(2=0)`] THEN
    UNDISCH_TAC `idx < 2 EXP SUC n` THEN REWRITE_TAC[EXP] THEN ARITH_TAC;ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC SL_CROSS_BIN_STEP THEN EXISTS_TAC `idx DIV 2` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[SL_MATCH;SL_TRY;LENGTH;CONS_11;PAIR_EQ;SL_BINARY_NEXT] THEN
    ASM_MESON_TAC[PAIR_EQ];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
let SL_BIN_CROSS = REWRITE_RULE[MERKLE_BUILD;GSYM MERKLE_AUTH]
 (GEN_ALL (INST [`0`,`lvl:num`] (SPEC_ALL SL_BIN_CROSS_FROM)));;

(* Quad group rows; the two vectors always have the same length, divisible
   by four. No reasoning about underspecified malformed group shapes. *)
let SL_QROWS = define
 `(SL_QROWS (tag:num->num list) g [] = ([]:(num list#A list)list)) /\
  (SL_QROWS tag g (CONS a (CONS b (CONS c (CONS d t)))) =
     CONS (tag g,[a;b;c;d]) (SL_QROWS tag (g+1) t))`;;
let SL_FOUR = prove
 (`!n (xs:A list). LENGTH xs = 4*(SUC n) ==>
   ?a b c d t. xs=CONS a (CONS b (CONS c (CONS d t))) /\ LENGTH t=4*n`,
  let peel x h t = DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN h (X_CHOOSE_THEN t SUBST1_TAC)) (ISPEC x list_CASES) THEN
     REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `4*SUC n=SUC(SUC(SUC(SUC(4*n))))`] THEN
  peel `xs:A list` `a:A` `r1:A list` THEN peel `r1:A list` `b:A` `r2:A list` THEN
  peel `r2:A list` `c:A` `r3:A list` THEN peel `r3:A list` `d:A` `t:A list` THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`;`b:A`;`c:A`;`d:A`;`t:A list`] THEN
  ASM_REWRITE_TAC[]);;
let SL_QCROSS = prove
 (`!H:num->num->A->A->A->A->A. !tag ev lv n g xs ys.
    (!p a b c d. ev (tag p) [a;b;c;d] = H lv p a b c d) /\
    LENGTH xs = 4*n /\ LENGTH ys = 4*n /\ QUAD_GROUP_HAS_COL H lv g xs ys ==>
    SL_CROSS ev (SL_QROWS tag g xs) (SL_QROWS tag g ys)`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THENL
  [REWRITE_TAC[MULT_CLAUSES;LENGTH_EQ_NIL] THEN STRIP_TAC THEN
   ASM_MESON_TAC[QUAD_GROUP_HAS_COL];
   DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 MP_TAC MP_TAC))) THEN
   DISCH_THEN (LABEL_TAC "col") THEN
   REPEAT (DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP SL_FOUR)) THEN
   REMOVE_THEN "col" MP_TAC THEN ASM_REWRITE_TAC[QUAD_GROUP_HAS_COL;SL_QROWS] THEN
   DISCH_TAC THEN MATCH_MP_TAC SL_CROSS_HEAD THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL
    [DISJ1_TAC THEN ASM_REWRITE_TAC[SL_MATCH;SL_TRY;CONS_11;LENGTH;PAIR_EQ] THEN ASM_MESON_TAC[PAIR_EQ];
     DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;
let SL_QLEN = prove
 (`!tag n g (xs:A list). LENGTH xs = 4*n ==> LENGTH(SL_QROWS tag g xs) = n`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [SIMP_TAC[MULT_CLAUSES;LENGTH_EQ_NIL;SL_QROWS;LENGTH];
    DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP SL_FOUR) THEN ASM_SIMP_TAC[SL_QROWS;LENGTH]]);;

(* Honest chain inputs are registered in full. The forged suffix starts
   at the honest cut, which is known after the reveal. *)
let SL_CHAIN_ROWS = define
 `(SL_CHAIN_ROWS (step:num->A->A) (tag:num->num list) s 0 x = []) /\
  (SL_CHAIN_ROWS step tag s (SUC n) x =
     CONS (tag s,[x]) (SL_CHAIN_ROWS step tag (s+1) n (step s x)))`;;
let SL_CHAIN_CROSS = prove
 (`!step:num->A->A. !tag ev n s x y.
   (!p a. ev (tag p) [a] = step p a) /\ CHAIN_SUFFIX_HAS_COL step s n x y ==>
   SL_CROSS ev (SL_CHAIN_ROWS step tag s n x) (SL_CHAIN_ROWS step tag s n y)`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[CHAIN_SUFFIX_HAS_COL;SL_CHAIN_ROWS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THEN
  MATCH_MP_TAC SL_CROSS_HEAD THENL
  [DISJ1_TAC THEN ASM_REWRITE_TAC[SL_MATCH;SL_TRY;CONS_11;LENGTH] THEN ASM_MESON_TAC[];
   DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
let SL_CROSS_TL = prove
 (`!ev:num list->A list->A. !rows trials h. SL_CROSS ev rows trials ==>
     SL_CROSS ev (CONS h rows) trials`,
  REWRITE_TAC[SL_CROSS;MEM] THEN MESON_TAC[]);;
let SL_CHAIN_ALL = prove
 (`!step:num->A->A. !tag ev m n s x y.
   (!p a. ev (tag p) [a] = step p a) /\
   CHAIN_SUFFIX_HAS_COL step (s+m) n (CHAIN_ITER step s m x) y ==>
   SL_CROSS ev (SL_CHAIN_ROWS step tag s (m+n) x) (SL_CHAIN_ROWS step tag (s+m) n y)`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;CHAIN_ITER] THEN MESON_TAC[SL_CHAIN_CROSS];
    REWRITE_TAC[CHAIN_ITER;SL_CHAIN_ROWS;ARITH_RULE `SUC m+n=SUC(m+n)`;
     ARITH_RULE `s+SUC m=(s+1)+m`] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SL_CROSS_TL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
let SL_CHAIN_AT = prove
 (`!step:num->A->A. !tag ev dc x y.
   (!p a. ev (tag p) [a] = step p a) /\ dc <= 4 /\
   CHAIN_SUFFIX_HAS_COL step dc (4-dc) (CHAIN_ITER step 0 dc x) y ==>
   SL_CROSS ev (SL_CHAIN_ROWS step tag 0 4 x) (SL_CHAIN_ROWS step tag dc (4-dc) y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`step:num->A->A`;`tag:num->num list`;`ev:num list->A list->A`;
                `dc:num`;`4-dc`;`0`;`x:A`;`y:A`] SL_CHAIN_ALL) THEN
  ASM_SIMP_TAC[ADD_CLAUSES;ARITH_RULE `dc<=4 ==> dc+(4-dc)=4`]);;
let SL_CHAIN_LEN = prove
 (`!step:num->A->A. !tag n s x. LENGTH(SL_CHAIN_ROWS step tag s n x) = n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[SL_CHAIN_ROWS;LENGTH]);;

let SL_FOLD_ROWS = new_definition
 `SL_FOLD_ROWS (H:num->num->A->A->A->A->A) tag big xs =
    let v = QUAD_GROUP H 0 0 xs in
    APPEND (SL_QROWS (tag 0) 0 xs)
      (APPEND (SL_QROWS (tag 1) 0 v)
        (if big then SL_QROWS (tag 2) 0 (QUAD_GROUP H 1 0 v) else []))`;;
let SL_QUAD_SIZE = GEN_ALL (MATCH_MP (SPEC_ALL QUAD_GROUP_LENGTH |> GEN `n:num` |>
    SPEC `LENGTH (xs:A list)`) (REFL `LENGTH (xs:A list)`));;
let SL_FOLD_LEN = prove
 (`!H:num->num->A->A->A->A->A. !tag big xs.
    LENGTH xs = (if big then 64 else 16) ==>
    LENGTH (SL_FOLD_ROWS H tag big xs) = if big then 21 else 5`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_FOLD_ROWS;LET_DEF;LET_END_DEF;LENGTH_APPEND] THEN
  BOOL_CASES_TAC `big:bool` THEN REWRITE_TAC[LENGTH] THEN DISCH_TAC THENL
  [SUBGOAL_THEN `LENGTH (SL_QROWS (tag 0) 0 (xs:A list)) = 16 /\
      LENGTH (SL_QROWS (tag 1) 0 (QUAD_GROUP H 0 0 xs)) = 4 /\
      LENGTH (SL_QROWS (tag 2) 0 (QUAD_GROUP H 1 0 (QUAD_GROUP H 0 0 xs))) = 1`
      (fun th -> REWRITE_TAC[th] THEN ARITH_TAC);
   SUBGOAL_THEN `LENGTH (SL_QROWS (tag 0) 0 (xs:A list)) = 4 /\
      LENGTH (SL_QROWS (tag 1) 0 (QUAD_GROUP H 0 0 xs)) = 1`
      (fun th -> REWRITE_TAC[th] THEN ARITH_TAC)] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SL_QLEN THEN ASM_REWRITE_TAC[SL_QUAD_SIZE] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SL_FOLD_CROSS = prove
 (`!H:num->num->A->A->A->A->A. !tag ev big xs ys.
    (!lv g a b c d. ev (tag lv g) [a;b;c;d] = H lv g a b c d) /\
    LENGTH xs = (if big then 64 else 16) /\ LENGTH ys = LENGTH xs /\
    (if big then QUAD_FOLD64_HAS_COL H xs ys else QUAD_FOLD16_HAS_COL H xs ys) ==>
    SL_CROSS ev (SL_FOLD_ROWS H tag big xs) (SL_FOLD_ROWS H tag big ys)`,
  let group lv n = MATCH_MP_TAC SL_QCROSS THEN MAP_EVERY EXISTS_TAC [`H:num->num->A->A->A->A->A`;lv;n] THEN
    ASM_REWRITE_TAC[SL_QUAD_SIZE] THEN CONV_TAC NUM_REDUCE_CONV in
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_FOLD_ROWS;LET_DEF;LET_END_DEF] THEN
  BOOL_CASES_TAC `big:bool` THEN REWRITE_TAC[QUAD_FOLD64_HAS_COL;QUAD_FOLD16_HAS_COL] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SL_CROSS_L THEN group `0` `16`;
    MATCH_MP_TAC SL_CROSS_R THEN MATCH_MP_TAC SL_CROSS_L THEN group `1` `4`;
    MATCH_MP_TAC SL_CROSS_R THEN MATCH_MP_TAC SL_CROSS_R THEN group `2` `1`;
    MATCH_MP_TAC SL_CROSS_L THEN group `0` `4`;
    MATCH_MP_TAC SL_CROSS_R THEN MATCH_MP_TAC SL_CROSS_L THEN group `1` `1`]);;

(* Domain and arity dispatch at the public primitive interface. *)
let SL_EVAL = new_definition
 `SL_EVAL fl fn fq ws wq ht (a:num list) (xs:A list) : A =
   let j = EL 1 a in let i = EL 2 a in let g = EL 3 a in let l = EL 4 a in let p = EL 5 a in
   let x = HD xs in let y = EL 1 xs in let z = EL 2 xs in let w = EL 3 xs in
   if HD a = 5 then fl j i g x else
   if HD a = 6 then fn j i g l x y else
   if HD a = 7 then fq j i g x y z w else
   if HD a = 9 then ws j i g l p x else
   if HD a = 10 then wq j i g l p x y z w else ht j i g l x y`;;
let SL_FROOTS = new_definition
 `SL_FROOTS (fl:num->num->num->A->A) fn (sk:num->num->num->A) j =
    LIST_TAB 16 (\i. MERKLE_BUILD (fn j i) (\g. fl j i g (sk j i g)) 11 0)`;;
let SL_ENDS = new_definition
 `SL_ENDS ws (w0:num->num->num->num->A) l tr lf =
    LIST_TAB 64 (\c. CHAIN_ITER (ws l tr lf c) 0 4 (w0 l tr lf c))`;;
let SL_WPK = new_definition
 `SL_WPK ws wq (def:A) w0 l tr lf = QUAD_FOLD64 (wq l tr lf) def (SL_ENDS ws w0 l tr lf)`;;
let SL_TREE_COUNT = new_definition
 `SL_TREE_COUNT l = if l = 0 then 2 EXP 22 else if l = 1 then 2 EXP 14 else 1`;;
let SL_FREG = new_definition
 `SL_FREG fl fn fq (sk:num->num->num->A) j =
    APPEND (SL_BLOCKS 16 (\i.
      APPEND (LIST_TAB 2048 (\g. ([5;j;i;g],[sk j i g])))
        (SL_BIN_ROWS (fn j i) (\g. fl j i g (sk j i g)) (\h p. [6;j;i;h;p]) 0 11)))
      (SL_FOLD_ROWS (fq j) (\h p. [7;j;h;p]) F (SL_FROOTS fl fn sk j))`;;
let SL_WREG = new_definition
 `SL_WREG ws wq (w0:num->num->num->num->A) l tr lf =
   APPEND (SL_BLOCKS 64 (\c. SL_CHAIN_ROWS (ws l tr lf c) (\s. [9;l;tr;lf;c;s]) 0 4 (w0 l tr lf c)))
      (SL_FOLD_ROWS (wq l tr lf) (\h p. [10;l;tr;lf;h;p]) T (SL_ENDS ws w0 l tr lf))`;;
let SL_TREG = new_definition
 `SL_TREG ws wq ht (def:A) w0 l tr =
   APPEND (SL_BLOCKS (2 EXP HT_HEIGHT l) (SL_WREG ws wq w0 l tr))
          (SL_BIN_ROWS (ht l tr) (SL_WPK ws wq def w0 l tr) (\h p. [11;l;tr;h;p]) 0 (HT_HEIGHT l))`;;
let SL_REGISTER = new_definition
 `SL_REGISTER fl fn fq ws wq ht (def:A) sk w0 =
   APPEND (SL_BLOCKS (2 EXP 30) (SL_FREG fl fn fq sk))
          (SL_BLOCKS 3 (\l. SL_BLOCKS (SL_TREE_COUNT l) (SL_TREG ws wq ht def w0 l)))`;;

let SL_TRIALS = new_definition
 `SL_TRIALS (hMsg:S->R->M->num#(num->num)) wotsVer (fl:S->num->num->num->A->A)
    fn fq ws wq ht (def:A) P sk wz msg
    (rand:R, fsk:num->A, fauth:num->A list, wsig:num->num->A, hauth:num->A list) =
    let J = FST (hMsg P rand msg) in let fi = SND (hMsg P rand msg) in
    let sig = (rand, fsk, fauth, wsig, hauth) in
    let v = (\i. fl P J i (fi i) (fsk i)) in
    let vh = (\i. MERKLE_EVAL (fn P J i) 0 (fi i) (v i) (fauth i)) in
    APPEND
      (APPEND (SL_BLOCKS 16 (\i. APPEND [([5;J;i;fi i],[fsk i])]
                (SL_BIN_TRY (fn P J i) (\h p. [6;J;i;h;p]) 0 (fi i) (v i) (fauth i))))
              (SL_FOLD_ROWS (fq P J) (\h p. [7;J;h;p]) F (LIST_TAB 16 vh)))
      (SL_BLOCKS 3 (\l.
        let tr = HT_TREE J l in let lf = HT_LEAF J l in
        let mHon = HONEST_TARGET_MSG wotsVer fn fq ws wq ht def P (FORS_LEAF_HASHES fl P sk) wz 0 J l in
        let mF = FORGED_LAYER_MSG wotsVer fl fn fq ws wq ht def P J fi sig l in
        let ends = LIST_TAB 64 (\c. CHAIN_ITER (ws P l tr lf c)
                   (CUT_POINT_OF wotsVer mF c) (VER_STEP_OF wotsVer mF c) (wsig l c)) in
        APPEND
          (APPEND (SL_BLOCKS 64 (\c.
            let dc = CUT_POINT_OF wotsVer mHon c in let df = CUT_POINT_OF wotsVer mF c in
            SL_CHAIN_ROWS (ws P l tr lf c) (\s. [9;l;tr;lf;c;s]) dc (4-dc)
              (CHAIN_ITER (ws P l tr lf c) df (dc-df) (wsig l c))))
           (SL_FOLD_ROWS (wq P l tr lf) (\h p. [10;l;tr;lf;h;p]) T ends))
          (SL_BIN_TRY (ht P l tr) (\h p. [11;l;tr;h;p]) 0 lf (VERIFY_WOTS_PK wotsVer ws wq def P l tr lf mF (wsig l)) (hauth l))))`;;
let SL_HT_LIMITS = prove
 (`!J l. J < 2 EXP 30 ==> HT_TREE J l < SL_TREE_COUNT l /\ HT_LEAF J l < 2 EXP HT_HEIGHT l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TREE;HT_LEAF;HT_HEIGHT;SL_TREE_COUNT] THEN
  BOOL_CASES_TAC `l=0` THEN BOOL_CASES_TAC `l=1` THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
let SL_HT_ZERO = prove
 (`!wv fn fq ws wq ht (def:A) (P:S) flv w0 z1 z2 z3 J l. l < 3 ==>
    BUILD_HT_AUTH wv fn fq ws wq ht def P flv (w0,z1,z2,z3) 0 J l =
      MERKLE_AUTH (ht P l (HT_TREE J l)) (SL_WPK (ws P) (wq P) def w0 l (HT_TREE J l))
         (HT_HEIGHT l) (HT_LEAF J l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `l<3 <=> l=0 \/ l=1 \/ l=2`] THEN
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[BUILD_HT_AUTH;HT_HEIGHT;HT_TREE;HYBRID_WOTS_PK;HYBRID_WOTS_END;
    HYBRID_CHAIN_VAL;LET_DEF;LET_END_DEF;ARITH;GSYM SL_ENDS;GSYM SL_WPK] THEN REWRITE_TAC[ETA_AX]);;
let SL_LEAF_CROSS = prove
 (`!ev:num list->A list->A. !j i sk g x.
    g<2048 /\ ~(x=sk g) /\ ev [5;j;i;g] x = ev [5;j;i;g] (sk g) /\
    LENGTH x = LENGTH(sk g) ==>
    SL_CROSS ev (LIST_TAB 2048 (\p. ([5;j;i;p],sk p))) [([5;j;i;g],x)]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_CROSS] THEN
  MAP_EVERY EXISTS_TAC [`[5;j;i;g],(sk:num->A list) g`;`[5;j;i;g],(x:A list)`] THEN
  REWRITE_TAC[MEM_LIST_TAB;MEM;SL_MATCH;SL_TRY] THEN ASM_MESON_TAC[]);;
let sl_eval_tac =
  REWRITE_TAC[SL_EVAL;LET_DEF;LET_END_DEF;HD;TL;EL;num_CONV `5`;num_CONV `4`;
              num_CONV `3`;num_CONV `2`;num_CONV `1`] THEN CONV_TAC NUM_REDUCE_CONV;;
let SL_FREG_LEN = prove
 (`!fl:num->num->num->A->A. !fn fq sk j. LENGTH (SL_FREG fl fn fq sk j) = 65525`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_FREG;LENGTH_APPEND] THEN
  MP_TAC (ISPECL [`fq (j:num):num->num->A->A->A->A->A`;`\h p. [7;j;h;p]`;`F`;
     `SL_FROOTS (fl:num->num->num->A->A) fn sk j`] SL_FOLD_LEN) THEN
  REWRITE_TAC[SL_FROOTS;LENGTH_LIST_TAB] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `65525=16*(2048+(2 EXP 11-1))+5`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SL_LEN_BLOCK THEN
  REWRITE_TAC[LENGTH_APPEND;LENGTH_LIST_TAB;SL_BIN_LEN]);;
let SL_WREG_LEN = prove
 (`!ws wq (w0:num->num->num->num->A) l tr lf.
     LENGTH (SL_WREG ws wq w0 l tr lf) = 277`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_WREG;LENGTH_APPEND] THEN
  MP_TAC (ISPECL [`(wq:num->num->num->num->num->A->A->A->A->A) l tr lf`;`\h p. [10;l;tr;lf;h;p]`;`T`;
      `SL_ENDS ws (w0:num->num->num->num->A) l tr lf`] SL_FOLD_LEN) THEN
  REWRITE_TAC[SL_ENDS;LENGTH_LIST_TAB] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `277 = 64*4+21`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SL_LEN_BLOCK THEN REWRITE_TAC[SL_CHAIN_LEN]);;
let SL_TREG_LEN = prove
 (`!ws wq ht (def:A) w0 l tr. LENGTH (SL_TREG ws wq ht def w0 l tr) =
         2 EXP HT_HEIGHT l * 277 + (2 EXP HT_HEIGHT l - 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_TREG;LENGTH_APPEND;SL_BIN_LEN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SL_LEN_BLOCK THEN REWRITE_TAC[SL_WREG_LEN]);;
let SL_REGISTER_LEN = prove
 (`!fl fn fq ws wq ht (def:A) sk w0.
    LENGTH (SL_REGISTER fl fn fq ws wq ht def sk w0) = 70656599605247`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `LENGTH (SL_BLOCKS (2 EXP 30) (SL_FREG (fl:num->num->num->A->A) fn fq sk))
               = 2 EXP 30 * 65525` ASSUME_TAC THENL
    [MATCH_MP_TAC SL_LEN_BLOCK THEN REWRITE_TAC[SL_FREG_LEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!l. LENGTH (SL_BLOCKS (SL_TREE_COUNT l) (SL_TREG ws wq ht (def:A) w0 l))
        = SL_TREE_COUNT l * (2 EXP HT_HEIGHT l * 277 + (2 EXP HT_HEIGHT l - 1))` ASSUME_TAC THENL
    [GEN_TAC THEN MATCH_MP_TAC SL_LEN_BLOCK THEN REWRITE_TAC[SL_TREG_LEN];ALL_TAC] THEN
  ASM_REWRITE_TAC[SL_REGISTER;LENGTH_APPEND] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o LAND_CONV) [num_CONV `3`] THEN
  ASM_REWRITE_TAC[SL_BLOCKS;LENGTH_APPEND;num_CONV `2`;num_CONV `1`;LENGTH] THEN
  REWRITE_TAC[HT_HEIGHT;SL_TREE_COUNT] THEN CONV_TAC NUM_REDUCE_CONV);;

let SL_EVAL_DOMAINS = prove
 (`!fl fn fq ws wq ht j i g l p (x:A) y z w.
   SL_EVAL fl fn fq ws wq ht [5;j;i;g] [x] = fl j i g x /\
   SL_EVAL fl fn fq ws wq ht [6;j;i;g;l] [x;y] = fn j i g l x y /\
   SL_EVAL fl fn fq ws wq ht [7;j;i;g] [x;y;z;w] = fq j i g x y z w /\
   SL_EVAL fl fn fq ws wq ht [9;j;i;g;l;p] [x] = ws j i g l p x /\
   SL_EVAL fl fn fq ws wq ht [10;j;i;g;l;p] [x;y;z;w] = wq j i g l p x y z w /\
   SL_EVAL fl fn fq ws wq ht [11;j;i;g;l] [x;y] = ht j i g l x y`,
  REPEAT GEN_TAC THEN sl_eval_tac);;
let SL_LEAF_AT = prove
 (`!fl fn fq ws wq ht (sk:num->num->num->A) j i g x.
    g < 2048 /\ ~(x = sk j i g) /\ fl j i g x = fl j i g (sk j i g) ==>
    SL_CROSS (SL_EVAL fl fn fq ws wq ht) (LIST_TAB 2048 (\p. ([5;j;i;p],[sk j i p]))) [([5;j;i;g],[x])]`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPECL
   [`SL_EVAL fl fn fq ws wq ht:num list->A list->A`;`j:num`;`i:num`;
    `\p. [(sk:num->num->num->A) j i p]`; `g:num`;`[x:A]`] SL_LEAF_CROSS) THEN
  ASM_REWRITE_TAC[SL_EVAL_DOMAINS;CONS_11;LENGTH]);;
let SL_FQ_ROWS = prove
 (`!fl:S->num->num->num->A->A. !fn P sk J.
    SL_FROOTS (fl P) (fn P) sk J =
    LIST_TAB 16 (\i. BUILD_FORS_ROOT fn P (FORS_LEAF_HASHES fl P sk) J i)`,
  REWRITE_TAC[SL_FROOTS;BUILD_FORS_ROOT;FORS_LEAF_HASHES_ETA]);;
let SL_CHAIN_ZERO = prove
 (`!(wv:A->num list) ws wq def (P:S) (w0:num->num->num->num->A) z1 z2 z3 l tr lf m c.
    HYBRID_WOTS_CUT wv ws P (w0,z1,z2,z3) 0 l tr lf m c =
      CHAIN_ITER (ws P l tr lf c) 0 (CUT_POINT_OF wv m c) (w0 l tr lf c) /\
    HYBRID_WOTS_END wv ws P (w0,z1,z2,z3) 0 l tr lf m c =
      CHAIN_ITER (ws P l tr lf c) 0 4 (w0 l tr lf c) /\
    HYBRID_WOTS_PK wv ws wq (def:A) P (w0,z1,z2,z3) 0 l tr lf m =
      SL_WPK (ws P) (wq P) def w0 l tr lf`,
  REWRITE_TAC[HYBRID_WOTS_PK;HYBRID_WOTS_CUT;HYBRID_WOTS_END;HYBRID_CHAIN_VAL;
              LET_DEF;LET_END_DEF;SL_WPK;SL_ENDS;ARITH]);;

(* The six cases of BAD_COL_FOR_USER at t=0. Both the FORS slots and
   hypertree keys are registered, not just the entries seen by signing. *)
let SL_FULL_CROSS = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A)
    fn fq ws wq ht (def:A) P sk w0 z1 z2 z3
    (Q:(M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list))list)
    msg rand fsk fauth wsig hauth.
    HMSG_VALID hm /\ BAD_COL_FOR_USER hm wv fl fn fq ws wq ht def P sk
       (w0,z1,z2,z3) 0 Q msg (rand,fsk,fauth,wsig,hauth) ==>
    SL_CROSS (SL_EVAL (fl P) (fn P) (fq P) (ws P) (wq P) (ht P))
      (SL_REGISTER (fl P) (fn P) (fq P) (ws P) (wq P) (ht P) def sk w0)
      (SL_TRIALS hm wv fl fn fq ws wq ht def P sk (w0,z1,z2,z3) msg (rand,fsk,fauth,wsig,hauth))`,
  let slot = MATCH_MP_TAC SL_CROSS_L THEN MATCH_MP_TAC SL_CROSS_TAB THEN
    EXISTS_TAC `FST ((hm:S->R->M->num#(num->num)) P rand msg)` THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[SL_FREG] in
  let layer = MATCH_MP_TAC SL_CROSS_R THEN MATCH_MP_TAC SL_CROSS_BLOCK THEN
    EXISTS_TAC `l:num` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SL_CROSS_TAB THEN
    EXISTS_TAC `HT_TREE (FST ((hm:S->R->M->num#(num->num)) P rand msg)) l` THEN
    ASM_SIMP_TAC[SL_HT_LIMITS] THEN REWRITE_TAC[SL_TREG] in
  let wots = layer THEN MATCH_MP_TAC SL_CROSS_L THEN MATCH_MP_TAC SL_CROSS_TAB THEN
    EXISTS_TAC `HT_LEAF (FST ((hm:S->R->M->num#(num->num)) P rand msg)) l` THEN
    ASM_SIMP_TAC[SL_HT_LIMITS] THEN REWRITE_TAC[SL_WREG] in
  let fors = slot THEN MATCH_MP_TAC SL_CROSS_L THEN MATCH_MP_TAC SL_CROSS_BLOCK THEN
    EXISTS_TAC `i:num` THEN BETA_TAC THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BAD_COL_FOR_USER;SL_TRIALS;SL_REGISTER;HMSG_VALID;LET_DEF;LET_END_DEF] THEN
  REPEAT STRIP_TAC THENL
  [fors THEN MATCH_MP_TAC SL_CROSS_L THEN MATCH_MP_TAC SL_LEAF_AT THEN
   RULE_ASSUM_TAC(REWRITE_RULE[FORS_LEAF_HASHES;ARITH_RULE `2 EXP 11 = 2048`]) THEN ASM_SIMP_TAC[];
   fors THEN MATCH_MP_TAC SL_CROSS_R THEN REWRITE_TAC[FORS_LEAF_HASHES_ETA] THEN
   MATCH_MP_TAC SL_BIN_CROSS THEN ASM_SIMP_TAC[SL_EVAL_DOMAINS;GSYM BUILD_FORS_AUTH];
   slot THEN MATCH_MP_TAC SL_CROSS_R THEN REWRITE_TAC[SL_FQ_ROWS] THEN
   MATCH_MP_TAC SL_FOLD_CROSS THEN ASM_REWRITE_TAC[SL_EVAL_DOMAINS;LENGTH_LIST_TAB];
   layer THEN MATCH_MP_TAC SL_CROSS_R THEN MATCH_MP_TAC SL_BIN_CROSS THEN
   RULE_ASSUM_TAC(SIMP_RULE[ASSUME `l < 3`;SL_HT_ZERO;SL_CHAIN_ZERO]) THEN ASM_SIMP_TAC[SL_HT_LIMITS;SL_EVAL_DOMAINS];
   wots THEN MATCH_MP_TAC SL_CROSS_R THEN MATCH_MP_TAC SL_FOLD_CROSS THEN
   RULE_ASSUM_TAC(REWRITE_RULE[SL_CHAIN_ZERO]) THEN ASM_REWRITE_TAC[SL_ENDS;SL_EVAL_DOMAINS;LENGTH_LIST_TAB];
   wots THEN MATCH_MP_TAC SL_CROSS_L THEN MATCH_MP_TAC SL_CROSS_BLOCK THEN EXISTS_TAC `c:num` THEN
   BETA_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SL_CHAIN_AT THEN
   RULE_ASSUM_TAC(REWRITE_RULE[SL_CHAIN_ZERO]) THEN ASM_REWRITE_TAC[SL_EVAL_DOMAINS;CUT_POINT_OF;
       ARITH_RULE `4-x <= 4`]]);;

let SL_SUBMIT_OK = new_definition
 `SL_SUBMIT_OK (ev:num list->A list->A) rows trials <=>
    let z = B_TCR_EXTRACT_INDEX ev rows trials in
    LENGTH rows = 70656599605247 /\ FST z < LENGTH rows /\
    SL_TRY ev (EL (FST z) rows) (SND z)`;;
let B_TCR_INDEX_SOUND = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A)
    fn fq ws wq ht (def:A) P sk wz
    (Q:(M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list))list) msg sig.
    HMSG_VALID hm /\ BAD_COL_FOR_USER hm wv fl fn fq ws wq ht def P sk wz 0 Q msg sig ==>
    SL_SUBMIT_OK (SL_EVAL (fl P) (fn P) (fq P) (ws P) (wq P) (ht P))
        (SL_REGISTER (fl P) (fn P) (fq P) (ws P) (wq P) (ht P) def sk (FST wz))
        (SL_TRIALS hm wv fl fn fq ws wq ht def P sk wz msg sig)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SL_SUBMIT_OK;LET_DEF;LET_END_DEF] THEN
  CONJ_TAC THENL [REWRITE_TAC[SL_REGISTER_LEN];ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] SL_INDEX_SOUND) THEN
  MATCH_MP_TAC SL_FULL_CROSS THEN
  EXISTS_TAC `Q:(M#R#(num->A)#(num->A list)#(num->num->A)#(num->A list))list` THEN
  ASM_REWRITE_TAC[]);;

(* Use the two-phase execution already in GAME_SM_TCR_WIN. Preserve the
   user index in the output, hence a collision of seeds cannot change
   which user's registration is checked. *)
let SL_INDEX_AT = new_definition
 `SL_INDEX_AT (hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A)
    fn fq ws wq ht (def:A) (P:num->S) sk wz
    (forge:ASt->num#M#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list)))
    (ex:num#(((num#M)#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list)))list)#ASt) <=>
    let logs = (\i. SL_REGISTER (fl (P i)) (fn (P i)) (fq (P i)) (ws (P i)) (wq (P i)) (ht (P i))
                          def (sk i) (FST (wz i))) in
    let out = forge (SND(SND ex)) in let u = FST out in let p = P u in
    SL_SUBMIT_OK (SL_EVAL (fl p) (fn p) (fq p) (ws p) (wq p) (ht p)) (logs u)
       (SL_TRIALS hm wv fl fn fq ws wq ht def p (sk u) (wz u) (FST(SND out)) (SND(SND out)))`;;
let MU_TCR_INDEX = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A)
    fn fq ws wq ht (def:A) (P:num->S) sk wz
    (forge:ASt->num#M#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))) ex.
    HMSG_VALID hm /\ MU_BAD_COL_AT hm wv fl fn fq ws wq ht def P sk wz 0 forge ex ==>
    SL_INDEX_AT hm wv fl fn fq ws wq ht def P sk wz forge ex`,
  REWRITE_TAC[MU_BAD_COL_AT;SL_INDEX_AT;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC B_TCR_INDEX_SOUND THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (fun th ->
    let op,args = strip_comb(concl th) in
    if fst(dest_const op) = "BAD_COL_FOR_USER" then
      EXISTS_TAC (el 13 args) THEN ACCEPT_TAC th else failwith "expected collision"));;

let GAME_INDEXED_TCR = new_definition
 `GAME_INDEXED_TCR (hMsg:S->R->M->num#(num->num)) wotsVer (forsLeaf:S->num->num->num->A->A)
    forsNode forsQuad wotsStep wotsQuad htNode (def:A)
    BadSeed (P:num->S) (forsSk:num->num->num->num->A) wz (randR:num->num#M->R)
    (initA:(num->S#A)->ASt) (nextQ:ASt->num#M)
    (update:ASt->num#M->(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))->ASt)
    (forge:ASt->num#M#(R#(num->A)#(num->A list)#(num->num->A)#(num->A list))) q <=>
    let p1 = B_TCR_PHASE1 wotsVer (\u. forsLeaf (P u)) (\u. forsNode (P u)) (\u. forsQuad (P u))
               (\u. wotsStep (P u)) (\u. wotsQuad (P u)) (\u. htNode (P u)) def forsSk (\u. FST (wz u)) in
    let ex = B_TCR_PHASE2_EXEC hMsg P p1 forsSk randR initA nextQ update q in
    ~(BadSeed P) /\
    MU_BAD_COL_AT hMsg wotsVer forsLeaf forsNode forsQuad wotsStep wotsQuad htNode def P forsSk wz 0 forge ex /\
    SL_INDEX_AT hMsg wotsVer forsLeaf forsNode forsQuad wotsStep wotsQuad htNode def P forsSk wz forge ex`;;
let GAME_INDEXED_TCR_EQ = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A)
    fn fq ws wq ht (def:A) bad (P:num->S) sk wz rr
    (init:(num->S#A)->ASt) next update forge q. HMSG_VALID hm ==>
   (GAME_SM_TCR_WIN hm wv fl fn fq ws wq ht def bad P sk wz rr init next update forge q <=>
    GAME_INDEXED_TCR hm wv fl fn fq ws wq ht def bad P sk wz rr init next update forge q)`,
  REWRITE_TAC[GAME_SM_TCR_WIN;GAME_INDEXED_TCR;LET_DEF;LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MU_TCR_INDEX THEN ASM_REWRITE_TAC[]);;

(* Substitute the checked two-phase event into the byte/product reduction.
   All quantifiers and both antecedents of the original theorem survive. *)
let SLINCS128_INDEXED_BYTE_DIST_MU_SUF_CMA =
  let old = SPEC_ALL SLINCS128_CONCRETE_CNS_BYTE_DIST_MU_SUF_CMA in
  let pmf,body = dest_imp (concl old) in
  let pre = lhand body in
  let imp = UNDISCH (UNDISCH old) in
  let hm = CONJUNCT1 (ASSUME pre) in
  let eq = MATCH_MP (SPEC_ALL GAME_INDEXED_TCR_EQ) hm in
  let newth = REWRITE_RULE[eq] imp in
  if aconv (concl newth) (concl imp) then failwith "TCR substitution not applied" else
  GEN_ALL(DISCH pmf (DISCH pre newth));;
