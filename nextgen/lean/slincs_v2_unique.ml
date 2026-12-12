(* Structural uniqueness of the TCR register. Work on abstract domain
   and coordinate tuples, then on packed integer counters. Load after
   slincs_v2_registration.ml and slincs_v2_targets.ml. *)
let SL_KEYS = new_definition
 `SL_KEYS (rows:(num list#A list)list) p <=>
    SL_NODUP (MAP FST rows) /\ (!a. MEM a (MAP FST rows) ==> p a)`;;
let SL_NODUP_APP = prove
 (`!l k:A list. SL_NODUP l /\ SL_NODUP k /\ (!x. MEM x l ==> ~MEM x k) ==>
                SL_NODUP (APPEND l k)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SL_NODUP;MEM;APPEND;MEM_APPEND] THEN ASM_MESON_TAC[]);;
let SL_MERGE = prove
 (`!(l:(num list#A list)list) r p q.
   SL_KEYS l p /\ SL_KEYS r q /\ (!a. p a ==> ~q a) ==>
   SL_KEYS (APPEND l r) (\a. p a \/ q a)`,
  REWRITE_TAC[SL_KEYS;MAP_APPEND;MEM_APPEND] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SL_NODUP_APP]);;
let SL_WEAKEN = prove
 (`!(l:(num list#A list)list) p q. SL_KEYS l p /\ (!a. p a ==> q a) ==> SL_KEYS l q`,
  REWRITE_TAC[SL_KEYS] THEN MESON_TAC[]);;
let SL_MERGE_IN = prove
 (`!(l:(num list#A list)list) r p q h.
   SL_KEYS l p /\ SL_KEYS r q /\ (!a. p a ==> ~q a) /\
      (!a. p a ==> h a) /\ (!a. q a ==> h a) ==> SL_KEYS (APPEND l r) h`,
  MESON_TAC[SL_WEAKEN;SL_MERGE]);;
let SL_PARTITION = prove
 (`!n (f:num->(num list#A list)list) p.
    (!i. i<n ==> SL_KEYS (f i) (p i)) /\
    (!i j a. i<n /\ j<n /\ p i a /\ p j a ==> i=j) ==>
    SL_KEYS (SL_BLOCKS n f) (\a. ?i. i<n /\ p i a)`,
  INDUCT_TAC THEN REWRITE_TAC[SL_BLOCKS] THENL
  [REWRITE_TAC[SL_KEYS;SL_NODUP;MAP;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SL_MERGE_IN THEN
  MAP_EVERY EXISTS_TAC [`\a:num list. ?i. i<n /\ p i a`;`(p:num->num list->bool) n`] THEN
  BETA_TAC THEN CONJ_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[LT];
   REWRITE_TAC[LT] THEN ASM_MESON_TAC[LT;LT_REFL]]);;
let SL_TABS = prove
 (`!n (tag:num->num list) (x:num->A list).
   (!i j. tag i = tag j ==> i=j) ==>
   SL_KEYS (LIST_TAB n (\i. (tag i,x i))) (\a. ?i. i<n /\ a=tag i)`,
  SUBGOAL_THEN `!n (tag:num->num list) k. (!i j. tag i=tag j ==> i=j) ==>
       SL_NODUP (LIST_TAB_FROM tag k n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[LIST_TAB_FROM;SL_NODUP] THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MEM_EXISTS_EL;LENGTH_LIST_TAB_FROM]) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`;`(k+1)+i`]) THEN
      POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[EL_LIST_TAB_FROM;ARITH_RULE `~(k=(k+1)+i)`];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `!n tag (x:num->A list) k.
     MAP FST (LIST_TAB_FROM (\i. ((tag:num->num list) i,x i)) k n) = LIST_TAB_FROM tag k n`
    ASSUME_TAC THENL [INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;LIST_TAB_FROM];ALL_TAC] THEN
  REWRITE_TAC[SL_KEYS;LIST_TAB] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[GSYM LIST_TAB;MEM_LIST_TAB] THEN MESON_TAC[]]);;
let SL_BIN_KEYS = prove
 (`!(H:num->num->A->A->A) leaf tag n lv.
    (!h i k j. tag h i = tag k j ==> h=k /\ i=j) ==>
    SL_KEYS (SL_BIN_ROWS H leaf tag lv n) (\a. ?h i. lv<h /\ h<=lv+n /\ i<2 EXP n /\ a=tag h i)`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SL_BIN_ROWS] THENL
  [REWRITE_TAC[SL_KEYS;MAP;SL_NODUP;MEM];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SL_MERGE_IN THEN
  MAP_EVERY EXISTS_TAC [`\a. ?i. i<2 EXP n /\ a=(tag:num->num->num list) (lv+1) i`;
   `\a. ?h i. lv+1<h /\ h<=(lv+1)+n /\ i<2 EXP n /\ a=(tag:num->num->num list) h i`] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SL_TABS THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[LT_REFL];
    REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`lv+1`;`i:num`] THEN ASM_REWRITE_TAC[EXP] THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`h:num`;`i:num`] THEN ASM_REWRITE_TAC[EXP] THEN ASM_ARITH_TAC]);;
let SL_CHAIN_KEYS = prove
 (`!(step:num->A->A) tag n s x. (!i j. tag i = tag j ==> i=j) ==>
    SL_KEYS (SL_CHAIN_ROWS step tag s n x) (\a. ?i. s<=i /\ i<s+n /\ a=tag i)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SL_CHAIN_ROWS] THENL
  [REWRITE_TAC[SL_KEYS;MAP;SL_NODUP;MEM];ALL_TAC] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s+1`;`(step:num->A->A) s x`]) THEN
  ASM_REWRITE_TAC[SL_KEYS;MAP;SL_NODUP;MEM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
  [ASM_MESON_TAC[ARITH_RULE `~(s+1<=s)`];
   REPEAT STRIP_TAC THENL
    [EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
     FIRST_X_ASSUM (MP_TAC o SPEC `a:num list`) THEN ASM_REWRITE_TAC[] THEN
     STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;
let SL_QUAD_KEYS = prove
 (`!tag n g (xs:A list). (!i j. tag i = tag j ==> i=j) /\ LENGTH xs=4*n ==>
    SL_KEYS (SL_QROWS tag g xs) (\a. ?i. g<=i /\ i<g+n /\ a=tag i)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[SL_KEYS;MULT_CLAUSES;LENGTH_EQ_NIL;SL_QROWS;MAP;SL_NODUP;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP SL_FOUR)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g+1`;`t:A list`]) THEN
  ASM_REWRITE_TAC[SL_QROWS;SL_KEYS;MAP;SL_NODUP;MEM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
  [ASM_MESON_TAC[ARITH_RULE `~(g+1<=g)`];
   X_GEN_TAC `z:num list` THEN DISCH_THEN DISJ_CASES_TAC THENL
    [EXISTS_TAC `g:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
     FIRST_X_ASSUM (MP_TAC o SPEC `z:num list`) THEN ASM_REWRITE_TAC[] THEN
     STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let SL_FOLD_KEYS = prove
 (`!(H:num->num->A->A->A->A->A) tag big xs.
   (!l i k j. tag l i = tag k j ==> l=k /\ i=j) /\ LENGTH xs=(if big then 64 else 16)
   ==> SL_KEYS (SL_FOLD_ROWS H tag big xs)
      (\a. ?l i. l<4 /\ i<(if big then 16 else 4) /\ a=tag l i)`,
  let q = MATCH_MP_TAC SL_QUAD_KEYS THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[SL_QUAD_SIZE] THEN CONV_TAC NUM_REDUCE_CONV] in
  let sub k = REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [k;`i:num`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC in
  let dis = REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[ARITH_RULE `~(0=1) /\ ~(0=2) /\ ~(1=2)`] in
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `big:bool` THEN REWRITE_TAC[SL_FOLD_ROWS;LET_DEF;LET_END_DEF;APPEND_NIL] THEN
  STRIP_TAC THEN MATCH_MP_TAC SL_MERGE_IN THENL
  [MAP_EVERY EXISTS_TAC [`\a. ?i. 0<=i /\ i<0+16 /\ a=(tag:num->num->num list) 0 i`;
     `\a. (?i. 0<=i /\ i<0+4 /\ a=(tag:num->num->num list) 1 i) \/
          (?i. 0<=i /\ i<0+1 /\ a=tag 2 i)`] THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [q; MATCH_MP_TAC SL_MERGE THEN REPEAT CONJ_TAC THENL [q;q;dis];dis;sub `0`;
    X_GEN_TAC `a:num list` THEN DISCH_THEN DISJ_CASES_TAC THENL
     [FIRST_X_ASSUM MP_TAC THEN sub `1`;FIRST_X_ASSUM MP_TAC THEN sub `2`]];
   MAP_EVERY EXISTS_TAC [`\a. ?i. 0<=i /\ i<0+4 /\ a=(tag:num->num->num list) 0 i`;
      `\a. ?i. 0<=i /\ i<0+1 /\ a=(tag:num->num->num list) 1 i`] THEN BETA_TAC THEN
   REPEAT CONJ_TAC THENL [q;q;dis;sub `0`;sub `1`]]);;

let SL_FKEY = new_definition
 `SL_FKEY j i a <=> (?g. g<2048 /\ a=[5;j;i;g]) \/
                   (?h v. 0<h /\ h<=11 /\ v<2048 /\ a=[6;j;i;h;v])`;;
let SL_FKEYS = new_definition
 `SL_FKEYS j a <=> (?i. i<16 /\ SL_FKEY j i a) \/ (?h v. h<4 /\ v<4 /\ a=[7;j;h;v])`;;
let SL_FREG_KEYS = prove
 (`!(fl:num->num->num->A->A) fn fq sk j. SL_KEYS (SL_FREG fl fn fq sk j) (SL_FKEYS j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_FREG] THEN
  GEN_REWRITE_TAC RAND_CONV [GEN_ALL (REWRITE_RULE[ETA_AX] (ABS `a:num list` (SPEC_ALL SL_FKEYS)))] THEN
  MATCH_MP_TAC SL_MERGE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SL_PARTITION THEN BETA_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[SL_FKEY] THEN
      MATCH_MP_TAC SL_MERGE THEN REPEAT CONJ_TAC THENL
      [MATCH_MP_TAC (BETA_RULE(ISPECL [`2048`;`\g. [5;j;i;g]`;`\g. [(sk:num->num->num->A) j i g]`] SL_TABS)) THEN
       REWRITE_TAC[CONS_11] THEN MESON_TAC[];
       MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES;ARITH_RULE `2 EXP 11 = 2048`]
          (ISPECL [`(fn:num->num->num->num->A->A->A) j i`;
           `\g. (fl:num->num->num->A->A) j i g (sk j i g)`;`\h p. [6;j;i;h;p]`;`11`;`0`] SL_BIN_KEYS)) THEN
       REWRITE_TAC[CONS_11] THEN MESON_TAC[];
       REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11;ARITH_RULE `~(5=6)`]];
      REWRITE_TAC[SL_FKEY] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11]];
    MATCH_MP_TAC (REWRITE_RULE[] (ISPECL [`(fq:num->num->num->A->A->A->A->A) j`;
      `\h p. [7;j;h;p]`;`F`;`SL_FROOTS (fl:num->num->num->A->A) fn sk j`] SL_FOLD_KEYS)) THEN
    REWRITE_TAC[SL_FROOTS;LENGTH_LIST_TAB;CONS_11];
    REWRITE_TAC[SL_FKEY] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11;ARITH_RULE `~(5=7) /\ ~(6=7)`]]);;

let SL_WKEYS = new_definition
 `SL_WKEYS l t b a <=>
     (?c. c<64 /\ ?s. 0<=s /\ s<4 /\ a=[9;l;t;b;c;s]) \/
     (?h g. h<4 /\ g<16 /\ a=[10;l;t;b;h;g])`;;
let SL_TKEYS = new_definition
 `SL_TKEYS l t a <=>
     (?b. b<2 EXP HT_HEIGHT l /\ SL_WKEYS l t b a) \/
     (?h g. 0<h /\ h<=HT_HEIGHT l /\ g<2 EXP HT_HEIGHT l /\ a=[11;l;t;h;g])`;;
let SL_WREG_KEYS = prove
 (`!ws wq (w:num->num->num->num->A) l tr lf.
     SL_KEYS (SL_WREG ws wq w l tr lf) (SL_WKEYS l tr lf)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_WREG] THEN
  GEN_REWRITE_TAC RAND_CONV [GEN_ALL(REWRITE_RULE[ETA_AX] (ABS `a:num list` (SPEC_ALL SL_WKEYS)))] THEN
  MATCH_MP_TAC SL_MERGE THEN REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC SL_PARTITION THEN BETA_TAC THEN CONJ_TAC THENL
    [GEN_TAC THEN DISCH_TAC THEN
     W(fun (_,goal) -> let args = snd(strip_comb(lhand goal)) in
         MATCH_MP_TAC (REWRITE_RULE[ADD_CLAUSES]
             (ISPECL [el 0 args;el 1 args;el 3 args;el 2 args;el 4 args] SL_CHAIN_KEYS))) THEN
     REWRITE_TAC[CONS_11];
     REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11]];
   W(fun (_,goal) -> MATCH_MP_TAC (REWRITE_RULE[] (ISPECL (snd(strip_comb(lhand goal))) SL_FOLD_KEYS))) THEN
   REWRITE_TAC[SL_ENDS;LENGTH_LIST_TAB;CONS_11];
   REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11;ARITH_RULE `~(9=10)`]]);;
let SL_TREG_KEYS = prove
 (`!ws wq ht (def:A) w l tr. SL_KEYS (SL_TREG ws wq ht def w l tr) (SL_TKEYS l tr)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_TREG] THEN
  GEN_REWRITE_TAC RAND_CONV [GEN_ALL(REWRITE_RULE[ETA_AX] (ABS `a:num list` (SPEC_ALL SL_TKEYS)))] THEN
  MATCH_MP_TAC SL_MERGE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SL_PARTITION THEN BETA_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX;SL_WREG_KEYS];REWRITE_TAC[SL_WKEYS] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11]];
    W(fun (_,goal) -> let args = snd(strip_comb(lhand goal)) in
       MATCH_MP_TAC (REWRITE_RULE[ADD_CLAUSES]
         (ISPECL [el 0 args;el 1 args;el 2 args;el 4 args;el 3 args] SL_BIN_KEYS))) THEN
    REWRITE_TAC[CONS_11];
    REWRITE_TAC[SL_WKEYS] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[CONS_11;ARITH_RULE `~(9=11) /\ ~(10=11)`]]);;
let SL_VALID_ADDR = new_definition
 `SL_VALID_ADDR a <=>
    (?j. j<2 EXP 30 /\ SL_FKEYS j a) \/
    (?l. l<3 /\ ?t. t<SL_TREE_COUNT l /\ SL_TKEYS l t a)`;;
let SL_REGISTER_KEYS = prove
 (`!fl fn fq ws wq ht (def:A) sk w.
     SL_KEYS (SL_REGISTER fl fn fq ws wq ht def sk w) SL_VALID_ADDR`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_REGISTER] THEN
  GEN_REWRITE_TAC RAND_CONV [GEN_ALL(REWRITE_RULE[ETA_AX] (ABS `a:num list` (SPEC_ALL SL_VALID_ADDR)))] THEN
  MATCH_MP_TAC SL_MERGE THEN REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC SL_PARTITION THEN BETA_TAC THEN CONJ_TAC THENL
    [REWRITE_TAC[ETA_AX;SL_FREG_KEYS];
     REWRITE_TAC[SL_FKEYS;SL_FKEY] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11]];
   MATCH_MP_TAC SL_PARTITION THEN BETA_TAC THEN CONJ_TAC THENL
    [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SL_PARTITION THEN BETA_TAC THEN CONJ_TAC THENL
      [REWRITE_TAC[ETA_AX;SL_TREG_KEYS];
       REWRITE_TAC[SL_TKEYS;SL_WKEYS] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11]];
     REWRITE_TAC[SL_TKEYS;SL_WKEYS] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[CONS_11]];
   REWRITE_TAC[SL_TKEYS;SL_WKEYS;SL_FKEYS;SL_FKEY] THEN REPEAT STRIP_TAC THEN
   ASM_MESON_TAC[CONS_11;ARITH_RULE `~(5=9) /\ ~(5=10) /\ ~(5=11) /\ ~(6=9) /\ ~(6=10) /\ ~(6=11) /\
       ~(7=9) /\ ~(7=10) /\ ~(7=11)`]]);;

let SL_PACK_ADDR = new_definition
 `SL_PACK_ADDR a =
   let j = EL 1 a in let i = EL 2 a in let g = EL 3 a in let l = EL 4 a in let p = EL 5 a in
   if HD a = 5 then T_FORS_LEAF j i g else
   if HD a = 6 then T_FORS_NODE j i g l else
   if HD a = 7 then T_FORS_QUAD j i g else
   if HD a = 9 then T_WOTS_CH j i g l p else
   if HD a = 10 then T_WOTS_QUAD j i g l p else T_HT_NODE j i g l`;;
let SL_PACK_CLAUSES = prove
 (`!j i g l p.
    SL_PACK_ADDR [5;j;i;g] = T_FORS_LEAF j i g /\
    SL_PACK_ADDR [6;j;i;g;l] = T_FORS_NODE j i g l /\
    SL_PACK_ADDR [7;j;i;g] = T_FORS_QUAD j i g /\
    SL_PACK_ADDR [9;j;i;g;l;p] = T_WOTS_CH j i g l p /\
    SL_PACK_ADDR [10;j;i;g;l;p] = T_WOTS_QUAD j i g l p /\
    SL_PACK_ADDR [11;j;i;g;l] = T_HT_NODE j i g l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_PACK_ADDR;LET_DEF;LET_END_DEF;HD;TL;EL;num_CONV `5`;num_CONV `4`;
              num_CONV `3`;num_CONV `2`;num_CONV `1`] THEN CONV_TAC NUM_REDUCE_CONV);;
let SL_W_LIMITS = prove
 (`(!l. SL_TREE_COUNT l <= 2 EXP 22) /\ (!l. 2 EXP HT_HEIGHT l <= 2 EXP 14) /\ (!l. HT_HEIGHT l < 16)`,
  REWRITE_TAC[SL_TREE_COUNT;HT_HEIGHT] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;
let SL_ENVELOPE = prove
 (`!a. SL_VALID_ADDR a ==>
    (?j i g. j<2 EXP 30 /\ i<16 /\ g<2048 /\ a=[5;j;i;g]) \/
    (?j i h p. j<2 EXP 30 /\ i<16 /\ h<16 /\ p<2048 /\ a=[6;j;i;h;p]) \/
    (?j h p. j<2 EXP 30 /\ h<4 /\ p<4 /\ a=[7;j;h;p]) \/
    (?l t b c s. l<3 /\ t<2 EXP 22 /\ b<2 EXP 14 /\ c<64 /\ s<4 /\ a=[9;l;t;b;c;s]) \/
    (?l t b h g. l<3 /\ t<2 EXP 22 /\ b<2 EXP 14 /\ h<4 /\ g<16 /\ a=[10;l;t;b;h;g]) \/
    (?l t h g. l<3 /\ t<2 EXP 22 /\ h<16 /\ g<2 EXP 14 /\ a=[11;l;t;h;g])`,
  REWRITE_TAC[SL_VALID_ADDR;SL_FKEYS;SL_FKEY;SL_TKEYS;SL_WKEYS] THEN REPEAT STRIP_TAC THENL
  [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`j:num`;`i:num`;`g:num`];
   DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`j:num`;`i:num`;`h:num`;`v:num`];
   REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`j:num`;`h:num`;`v:num`];
   REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`l:num`;`t:num`;`b:num`;`c:num`;`s:num`];
   REPLICATE_TAC 4 DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`l:num`;`t:num`;`b:num`;`h:num`;`g:num`];
   REPLICATE_TAC 5 DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`l:num`;`t:num`;`h:num`;`g:num`]] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY (fun th -> MP_TAC(SPEC `l:num` th)) (CONJUNCTS SL_W_LIMITS) THEN ASM_ARITH_TAC);;
let sl_pack_rules = [SL_PACK_CLAUSES;CONS_11;T_FORS_LEAF;T_FORS_NODE;T_FORS_QUAD;T_WOTS_CH;T_WOTS_QUAD;T_HT_NODE;
    PAY_FORS_LEAF;PAY_FORS_NODE;PAY_FORS_QUAD;PAY_WOTS_CH;PAY_WOTS_QUAD;PAY_HT_NODE];;
let SL_PACK_INJ = prove
 (`!a b. SL_VALID_ADDR a /\ SL_VALID_ADDR b ==> (SL_PACK_ADDR a = SL_PACK_ADDR b ==> a=b)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN (STRIP_ASSUME_TAC o MATCH_MP SL_ENVELOPE)) THEN
  ASM_REWRITE_TAC[SL_PACK_CLAUSES;CONS_11] THEN
  FIRST [(DISCH_TAC THEN FIRST (map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC)
    [T_FORS_LEAF_INJECTIVE;T_FORS_NODE_INJECTIVE;T_FORS_QUAD_INJECTIVE;
     T_WOTS_CH_INJECTIVE;T_WOTS_QUAD_INJECTIVE;T_HT_NODE_INJECTIVE]));
    REWRITE_TAC sl_pack_rules THEN ASM_ARITH_TAC]);;
let SL_PACK_RANGE = prove
 (`!a. SL_VALID_ADDR a ==> 2 EXP 54 <= SL_PACK_ADDR a /\ SL_PACK_ADDR a < 2 EXP 58`,
  GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SL_ENVELOPE) THEN
  ASM_REWRITE_TAC sl_pack_rules THEN ASM_ARITH_TAC);;
let SL_PACK_BOOK = prove
 (`!(l:(num list)list). SL_NODUP l /\ (!a. MEM a l ==> SL_VALID_ADDR a) ==>
      SL_NODUP (MAP SL_PACK_ADDR l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SL_NODUP;MAP;MEM;MEM_MAP] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SL_PACK_INJ]);;
let SL_PACKED_REGISTER = prove
 (`!fl fn fq ws wq ht (def:A) sk w.
    let rows = SL_ISSUED fl fn fq ws wq ht def sk w in
    let book = MAP SL_PACK_ADDR (MAP FST rows) in
    SL_NODUP book /\ LENGTH book = 70656599605247 /\
    (!t. MEM t book ==> 2 EXP 54 <= t /\ t < 2 EXP 58)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;LENGTH_MAP;SL_ISSUED_ROWS;SL_REGISTER_LEN] THEN
  MP_TAC (REWRITE_RULE[SL_KEYS] (SPEC_ALL SL_REGISTER_KEYS)) THEN
  DISCH_THEN (fun th -> REWRITE_TAC[MATCH_MP SL_PACK_BOOK th] THEN
    GEN_TAC THEN ONCE_REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN (X_CHOOSE_THEN `a:num list` (CONJUNCTS_THEN2
     (fun mem -> MP_TAC(MATCH_MP SL_PACK_RANGE (MATCH_MP (CONJUNCT2 th) mem))) SUBST1_TAC)) THEN
    SIMP_TAC[]));;

let SL_FULL_SETUP = prove
 (`!U fl fn fq ws wq ht (def:A) sk w.
    U * LENGTH (SL_ISSUED fl fn fq ws wq ht def sk w) +
    LENGTH (SL_F_PAIRS U) + LENGTH (SL_W_PAIRS U) + U =
     U * FST (SL_COSTS 8 8 14 16 11 64 5 4 2)`,
  REWRITE_TAC[SL_ISSUED_ROWS;SL_REGISTER_LEN;SL_PAIR_COUNTS;STRUCTURAL_CALL_AND_KEYGEN_EXACT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;
