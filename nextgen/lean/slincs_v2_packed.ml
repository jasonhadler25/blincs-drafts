(* The byte interface: natural-valued octets, little endian. A malformed
   list must fail the exact re-encoding check. Use after slincs_v2_capped. *)
let SL_ENCODE = new_definition
 `SL_ENCODE n f = LIST_TAB (16*n) (\i.
      (val_digest128 (f (i DIV 16)) DIV (256 EXP (i MOD 16))) MOD 256)`;;
let SL_READ_N = new_recursive_definition num_RECURSION
 `(SL_READ_N (b:num list) j 0 = 0) /\
  (SL_READ_N b j (SUC n) = 256 EXP n * EL (16*j+n) b + SL_READ_N b j n)`;;
let SL_AT = new_definition `SL_AT b j = mk_digest128 (SL_READ_N b j 16)`;;
let SL_READ_N_EQ = prove
 (`!n f j h. j<n /\ h<=16 ==>
   SL_READ_N (SL_ENCODE n f) j h = val_digest128(f j) MOD (256 EXP h)`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[SL_READ_N;EXP;MOD_1];ALL_TAC] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `h<=16 /\ 16*j+h < 16*n /\ (16*j+h) DIV 16 = j /\ (16*j+h) MOD 16 = h`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[SL_READ_N] THEN REWRITE_TAC[SL_ENCODE] THEN ASM_SIMP_TAC[EL_LIST_TAB] THEN
  REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[ARITH_RULE `256*x=x*256`] THEN REWRITE_TAC[MOD_MULT_MOD]);;
let SL_AT_ENCODE = prove
 (`!n f j. j<n ==> SL_AT (SL_ENCODE n f) j = f j`,
  SIMP_TAC[SL_AT;SL_READ_N_EQ;LE_REFL;ARITH_RULE `256 EXP 16=2 EXP 128`;
      MOD_LT;DIGEST128_RANGE;CONJUNCT1 digest128_bij]);;
let SL_OCTETS = prove
 (`!n f. LENGTH (SL_ENCODE n f) = 16*n /\ (!i. i<16*n ==> EL i (SL_ENCODE n f) < 256)`,
  SIMP_TAC[SL_ENCODE;LENGTH_LIST_TAB;EL_LIST_TAB;MOD_LT_EQ;ARITH]);;
let SL_VK_WRITE = new_definition
 `SL_VK_WRITE (p,y) = SL_ENCODE 3 (\i. if i=0 then FST(SL_HALVES p) else if i=1 then SND(SL_HALVES p) else y)`;;
let SL_VK_READ = new_definition
 `SL_VK_READ b = (SL_JOIN (SL_AT b 0,SL_AT b 1),SL_AT b 2)`;;
let SL_VK_RT = prove
 (`!v. SL_VK_READ (SL_VK_WRITE v) = v`,
  REWRITE_TAC[FORALL_PAIR_THM;SL_VK_READ;SL_VK_WRITE] THEN
  SIMP_TAC[SL_AT_ENCODE;ARITH;PAIR;SL_JOIN_HALVES]);;
let SL_VK_DECODE = new_definition
 `SL_VK_DECODE b = if SL_VK_WRITE (SL_VK_READ b) = b then SOME (SL_VK_READ b) else NONE`;;

(* Two salt words, sixteen 12-word FORS records, WOTS/auth records
   starting at words 194, 266, 338. *)
let SL_SLOT = new_definition
 `SL_SLOT (r,f:num->digest128,fa:num->digest128 list,
             w:num->num->digest128,ha:num->digest128 list) j =
   if j=0 then FST (SL_HALVES r) else if j=1 then SND (SL_HALVES r)
   else if j<194 then
     let i = (j-2) DIV 12 in let k = (j-2) MOD 12 in
     if k=0 then f i else EL (k-1) (fa i)
   else let l = MIN 2 ((j-194) DIV 72) in let k = j-(194+72*l) in
     if k<64 then w l k else EL (k-64) (ha l)`;;
let SL_SIG_WRITE = new_definition `SL_SIG_WRITE s = SL_ENCODE 416 (SL_SLOT s)`;;
let SL_SIG_READ = new_definition
 `SL_SIG_READ b =
    (SL_JOIN (SL_AT b 0,SL_AT b 1),
     (\i. SL_AT b (2+12*i)),(\i. LIST_TAB 11 (\k. SL_AT b (3+12*i+k))),
     (\l c. SL_AT b (194+72*l+c)),(\l. LIST_TAB (HT_HEIGHT l) (\k. SL_AT b (258+72*l+k))))`;;
let SL_SIG_DECODE = new_definition
 `SL_SIG_DECODE b = if SL_SIG_WRITE (SL_SIG_READ b) = b then SOME (SL_SIG_READ b) else NONE`;;
let SL_SLOT_COORD = prove
 (`!s t. SIG_COORD_EQ s t ==> SL_SIG_WRITE s = SL_SIG_WRITE t`,
  REWRITE_TAC[FORALL_PAIR_THM;SL_SIG_WRITE;SIG_COORD_EQ;SL_ENCODE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LIST_TAB_EXT THEN BETA_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(i DIV 16 - 2) DIV 12 < 16 \/ 194 <= i DIV 16` ASSUME_TAC THENL
   [ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[SL_SLOT;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
  [SUBGOAL_THEN `(i DIV 16 - 2) DIV 12 < 16` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[]];
   SUBGOAL_THEN `MIN 2 ((i DIV 16 - 194) DIV 72) < 3` ASSUME_TAC THENL [ARITH_TAC;ALL_TAC] THEN
   COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;
let SL_SIG_LENGTHS = prove
 (`(!v. LENGTH(SL_VK_WRITE v)=48) /\ (!s. LENGTH(SL_SIG_WRITE s)=6656)`,
  REWRITE_TAC[FORALL_PAIR_THM;SL_VK_WRITE;SL_SIG_WRITE;SL_OCTETS] THEN CONV_TAC NUM_REDUCE_CONV);;
let SL_CODEC_OK = prove
 (`SL_CODEC SL_VK_WRITE SL_VK_DECODE SL_SIG_WRITE SL_SIG_DECODE`,
  REWRITE_TAC[SL_CODEC;SL_VK_DECODE;SL_SIG_DECODE;SL_VK_RT;SL_SLOT_COORD] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[option_INJ;option_DISTINCT] THEN ASM_MESON_TAC[]);;

let SL_FORS_OFFSETS = prove
 (`(!i. i<16 ==> 1<2+12*i /\ 2+12*i<194 /\ 2+12*i<416 /\
                      ((2+12*i)-2) DIV 12 = i /\ ((2+12*i)-2) MOD 12 = 0) /\
   (!i k. i<16 /\ k<11 ==> 1<3+12*i+k /\ 3+12*i+k<194 /\ 3+12*i+k<416 /\
                    ((3+12*i+k)-2) DIV 12=i /\ ((3+12*i+k)-2) MOD 12=k+1)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPLICATE_TAC 3 (CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) THEN
  MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_ARITH_TAC);;
let SL_HT_OFFSETS = prove
 (`!l k. l<3 /\ k<64+HT_HEIGHT l ==>
      194 <= 194+72*l+k /\ 194+72*l+k < 416 /\ MIN 2 (((194+72*l+k)-194) DIV 72) = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `l<3 <=> l=0 \/ l=1 \/ l=2`;IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[HT_HEIGHT;MIN;ARITH] THEN REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN ASM_ARITH_TAC);;
let SL_SIG_RT = prove
 (`!s. SIG_WF s ==> SIG_COORD_EQ (SL_SIG_READ (SL_SIG_WRITE s)) s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:slseed`;`f:num->digest128`;`fa:num->digest128 list`;
                       `w:num->num->digest128`;`ha:num->digest128 list`] THEN
  REWRITE_TAC[SIG_WF;SL_SIG_READ;SL_SIG_WRITE;SIG_COORD_EQ;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
  [SIMP_TAC[SL_AT_ENCODE;SL_SLOT;ARITH;PAIR;SL_JOIN_HALVES];
   GEN_TAC THEN DISCH_TAC THEN
   MP_TAC(SPEC `i:num` (CONJUNCT1 SL_FORS_OFFSETS)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[SL_AT_ENCODE;SL_SLOT;LET_DEF;LET_END_DEF;ARITH_RULE `1<j ==> ~(j=0) /\ ~(j=1)`];
   GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIST_EQ] THEN ASM_SIMP_TAC[LENGTH_LIST_TAB] THEN
   X_GEN_TAC `k:num` THEN DISCH_TAC THEN MP_TAC(SPECL [`i:num`;`k:num`] (CONJUNCT2 SL_FORS_OFFSETS)) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[EL_LIST_TAB;SL_AT_ENCODE;SL_SLOT;LET_DEF;LET_END_DEF;
       ARITH_RULE `1<j ==> ~(j=0) /\ ~(j=1)`;ARITH_RULE `~(k+1=0) /\ (k+1)-1=k`];
   REPEAT STRIP_TAC THEN MP_TAC(SPECL [`l:num`;`c:num`] SL_HT_OFFSETS) THEN
   ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] THEN
   ASM_SIMP_TAC[SL_AT_ENCODE;SL_SLOT;LET_DEF;LET_END_DEF;ARITH_RULE `194<=j ==> ~(j=0) /\ ~(j=1) /\ ~(j<194)`;
               ARITH_RULE `(a+b)-a=b`;ARITH_RULE `(194+72*l+c)-(194+72*l)=c`];
   GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIST_EQ] THEN ASM_SIMP_TAC[LENGTH_LIST_TAB] THEN
   X_GEN_TAC `k:num` THEN DISCH_TAC THEN MP_TAC(SPECL [`l:num`;`64+k`] SL_HT_OFFSETS) THEN
   ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] THEN
   ASM_SIMP_TAC[EL_LIST_TAB;ARITH_RULE `258+72*l+k=194+72*l+(64+k)`;SL_AT_ENCODE;SL_SLOT;
      LET_DEF;LET_END_DEF;ARITH_RULE `194<=j ==> ~(j=0) /\ ~(j=1) /\ ~(j<194)`;
      ARITH_RULE `(64+k)-64=k`;ARITH_RULE `(194+72*l+c)-(194+72*l)=c`;ARITH_RULE `~(64+k<64)`]]);;
let SL_SIG_ACCEPTED = prove
 (`!s. SIG_WF s ==> SL_SIG_DECODE (SL_SIG_WRITE s) = SOME(SL_SIG_READ (SL_SIG_WRITE s))`,
  GEN_TAC THEN DISCH_THEN (fun th -> REWRITE_TAC[SL_SIG_DECODE;MATCH_MP SL_SLOT_COORD (MATCH_MP SL_SIG_RT th)]));;

(* The short primitive takes a key, 0, 1, 2 or 4 little-endian node
   words and the packed counter; the message primitive takes a key and
   a message. No behavioral assumptions on either function. *)
let SL_TWO = new_definition `SL_TWO k = [FST(SL_HALVES k);SND(SL_HALVES k)]`;;
let SL_LANE = new_definition
 `SL_LANE k i = if i MOD 2=0 then FST(SL_HALVES k) else SND(SL_HALVES k)`;;
let SL_PS = new_definition
 `SL_PS (h:slseed->digest128 list->num->slseed) k p = h k (SL_TWO p) T_SK_PRF`;;
let SL_PF = new_definition
 `SL_PF (h:slseed->digest128 list->num->slseed) k j i g = SL_LANE (h k [] (T_FORS_PRF j i (g DIV 2))) g`;;
let SL_PW = new_definition
 `SL_PW (h:slseed->digest128 list->num->slseed) k l t b c = SL_LANE (h k [] (T_WOTS_PRF l t b (c DIV 2))) c`;;
let SL_PM = new_definition
 `SL_PM (h:slseed->digest128 list->num->slseed) (m:slseed->M->slseed) k a s = m (h k (SL_TWO a) T_KDF_SALT) s`;;
let SL_HM = new_definition
 `SL_HM (h:slseed->digest128 list->num->slseed) (m:slseed->M->slseed) p r s =
   let z = m (h p (SL_TWO r) T_K_MSG) s in
   let x = val_slseed (h p (SL_TWO z) T_H_MSG_FIN) in
   ((x DIV (2 EXP 176)) MOD (2 EXP 30),(\i. (x DIV (2 EXP (11*i))) MOD (2 EXP 11)))`;;
let SL_HM_VALID = prove
 (`!h (m:slseed->M->slseed). HMSG_VALID (SL_HM h m)`,
  REWRITE_TAC[HMSG_VALID;SL_HM;LET_DEF;LET_END_DEF] THEN
  SIMP_TAC[MOD_LT_EQ;EXP_EQ_0;ARITH]);;
let SL_HASH = new_definition
 `SL_HASH (h:slseed->digest128 list->num->slseed) p t b = FST(SL_HALVES (h p b t))`;;
let SL_FL = new_definition `SL_FL h p j i g x = SL_HASH h p (T_FORS_LEAF j i g) [x]`;;
let SL_FN = new_definition `SL_FN h p j i l u x y = SL_HASH h p (T_FORS_NODE j i l u) [x;y]`;;
let SL_FQ = new_definition `SL_FQ h p j l g a b c d = SL_HASH h p (T_FORS_QUAD j l g) [a;b;c;d]`;;
let SL_WS = new_definition `SL_WS h p l t b c s x = SL_HASH h p (T_WOTS_CH l t b c s) [x]`;;
let SL_WQ = new_definition `SL_WQ h p l t b i g x y z v = SL_HASH h p (T_WOTS_QUAD l t b i g) [x;y;z;v]`;;
let SL_HT = new_definition `SL_HT h p l t i u x y = SL_HASH h p (T_HT_NODE l t i u) [x;y]`;;

let SL_RF_KEYS = new_definition
 `SL_RF_KEYS U (msgs:M list) = SL_BLOCKS U (\u. SL_BLOCKS (2 EXP 256) (\v.
    MAP (\m. (u,mk_slseed v,m)) msgs))`;;
let SL_RF_MEMBER = prove
 (`!U (msgs:M list) u v m. u<U /\ MEM m msgs ==> MEM (u,v,m) (SL_RF_KEYS U msgs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_RF_KEYS] THEN
  MATCH_MP_TAC SL_MEM_BLOCK THEN EXISTS_TAC `u:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SL_MEM_BLOCK THEN EXISTS_TAC `val_slseed v` THEN
  ASM_REWRITE_TAC[SL_SEED_RANGE256;sl_seed_bij;MEM_MAP] THEN EXISTS_TAC `m:M` THEN ASM_REWRITE_TAC[]);;
let SL_RF = new_definition
 `SL_RF U (msgs:M list) = SL_TABLE SL_WORDS (mk_slseed 0) (SL_RF_KEYS U msgs)`;;
let SL_RF_LAW = prove
 (`!U (msgs:M list) (next:X->num#M) (opt:num->slseed) (resp:num->num#M->slseed->B) upd f n st.
    (!x. FST (next x) < U /\ MEM (SND(next x)) msgs) ==>
    SL_CACHE SL_WORDS (\k req. (FST req,opt k,SND req)) resp next upd f n 0 [] (\i. NONE) st =
    EXP_R (SL_RF U msgs) (\v. f (RUN_ORACLE (\k req. resp k req (v (FST req,opt k,SND req)))
                                       next upd n (0,[],st)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_RF] THEN
  MP_TAC (ISPECL [`SL_WORDS`;`mk_slseed 0`;`SL_RF_KEYS U (msgs:M list)`;
     `\k (req:num#M). FST req,(opt:num->slseed) k,SND req`;`resp:num->num#M->slseed->B`;
     `next:X->num#M`;`upd:X->num#M->B->X`;`f:num#(((num#M)#B)list)#X->real`;`n:num`;`st:X`] SL_CACHE_LAW) THEN
  ASM_SIMP_TAC[SL_WORDS_PMF;SL_RF_MEMBER]);;
let SL_OPT = new_definition
 `SL_OPT q = SL_TABLE SL_WORDS (mk_slseed 0) (LIST_TAB q (\i. i))`;;
let SL_FS = new_definition
 `SL_FS U = SL_TABLE SL_NODES (mk_digest128 0) (SL_LANES (SL_F_PAIRS U))`;;
let SL_SKIP = new_definition
 `SL_SKIP U q (msgs:M list) (coins:(real#C)list) =
    D_PROD coins (D_PROD (SL_VEC U) (D_PROD (SL_VEC U)
          (D_PROD (SL_OPT q) (D_PROD (SL_FS U) (SL_RF U msgs)))))`;;
let SL_RUNS = new_definition
 `SL_RUNS U q (msgs:M list) (coins:(real#C)list) = D_PROD (SL_VEC U) (SL_SKIP U q msgs coins)`;;
let SL_SKIP_PMF = prove
 (`!U q (msgs:M list) (coins:(real#C)list). IS_PMF coins ==> IS_PMF (SL_SKIP U q msgs coins)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_SKIP;SL_OPT;SL_FS;SL_RF] THEN
  REPEAT (MATCH_MP_TAC IS_PMF_PROD THEN CONJ_TAC) THEN ASM_SIMP_TAC[SL_WORDS_PMF;SL_TABLE_PMF]);;
let SL_RUNS_PMF = prove
 (`!U q (msgs:M list) (coins:(real#C)list). IS_PMF coins ==> IS_PMF (SL_RUNS U q msgs coins)`,
  SIMP_TAC[SL_RUNS;SL_SKIP_PMF;IS_PMF_PROD;SL_WORDS_PMF]);;
let SL_RUNS_SETUP = prove
 (`!U q (msgs:M list) (coins:(real#C)list) t. IS_PMF coins ==>
    PROB_D (SL_RUNS U q msgs coins) (\z. SL_REPEAT U t (FST z)) <= SL_EPS U t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_RUNS] THEN ASM_SIMP_TAC[PROB_D_PROD_DROP_SND;SL_SKIP_PMF;ETA_AX;SL_SETUP]);;
let SL_ROOM = prove
 (`!U t. 1<=U /\ U<=10 EXP 15 ==> SL_EPS U t < &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &U /\ &U <= &(10 EXP 15)` STRIP_ASSUME_TAC THENL
  [ASM_REWRITE_TAC[REAL_OF_NUM_LE];ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &U * (&U - &1) /\ &U * (&U - &1) <= &(10 EXP 15) * &(10 EXP 15)`
    STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL;MATCH_MP_TAC REAL_LE_MUL2] THEN ASM_REAL_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `U=1` THENL
  [BOOL_CASES_TAC `t:bool` THEN ASM_REWRITE_TAC[SL_EPS] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV;ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= &U` ASSUME_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[SL_EPS] THEN COND_CASES_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THENL
  [EXISTS_TAC `&(10 EXP 15) * &(10 EXP 15) * &(10 EXP 15) / &6 * inv(&(2 EXP 256)) pow 2`;
   EXISTS_TAC `&(10 EXP 15) * &(10 EXP 15) / &2 * inv(&(2 EXP 256))`] THEN
  CONJ_TAC THENL
  [ALL_TAC;CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV;
   ALL_TAC;CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV] THEN
  REWRITE_TAC[real_div;REAL_MUL_ASSOC] THEN
  REPEAT (MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC;CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV]) THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]);;

(* Restrict the public key input to U users. Both next and forge operate
   on private state, not on the projection of the challenger's tape. *)
let SL_INPUT = new_definition
 `SL_INPUT U (ib:C->(num->num list)->X) seed vk = ib seed (\u. if u<U then vk u else [])`;;
let SL_LEGAL = new_definition
 `SL_LEGAL U q per (msgs:M list) (ib:C->(num->num list)->X) (next:X->num#M)
           (ub:X->num#M->num list->X) (fb:X->num#M#(num list)) <=>
    q <= U * per /\ (!x. FST (next x) < U /\ MEM (SND (next x)) msgs) /\
    (!x. FST(fb x)<U /\ MEM (FST(SND(fb x))) msgs) /\
    (!seed vk. SL_BUDGET next ub q (\u. per) (SL_INPUT U ib seed vk))`;;
let SL_PLAYER_LOG = prove
 (`!U q per (msgs:M list) (ib:C->(num->num list)->X) next ub fb seed vk resp u.
    SL_LEGAL U q per msgs ib next ub fb ==>
    let run = RUN_ORACLE resp next (SL_UPD SL_SIG_WRITE ub) q
                   (0,[],SL_INIT SL_VK_WRITE (SL_INPUT U ib seed) vk) in
    LENGTH (FST(SND run)) = q /\ LENGTH (USER_HISTORY u (FST(SND run))) <= per`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL_LEGAL;SL_INIT;LET_DEF;LET_END_DEF;RUN_ORACLE_LEN;LENGTH;ADD_CLAUSES] THEN
  STRIP_TAC THEN W(fun (_,goal) ->
    let t = PART_MATCH (lhand o rand) SL_HISTORY_BUDGET (lhand goal) in
    let v = find (fun v -> fst(dest_var v)="allow") (frees(concl t)) in
    let rule = REWRITE_RULE[USER_HISTORY;LENGTH;ADD_CLAUSES] (INST [`\u:num. per:num`,v] t) in
    MATCH_MP_TAC rule THEN MATCH_MP_TAC SL_BUDGET_UPD THEN ASM_REWRITE_TAC[]));;
let SL_LEAF_TABLE = new_definition
 `SL_LEAF_TABLE (sk:num#num#num#num->digest128) u j i g = sk(u,j,i,g)`;;
let SL_RF_AT = new_definition
 `SL_RF_AT (v:num#slseed#M->slseed) (opt:num->slseed) k (req:num#M) = v (FST req,opt k,SND req)`;;
let SL_FALLBACK = new_definition
 `SL_FALLBACK = (mk_slseed 0,(\i:num. mk_digest128 0),(\i:num. []:digest128 list),
                 (\l:num c:num. mk_digest128 0),(\l:num. []:digest128 list))`;;

(* Apply the local inequalities to the actual seven independent outer
   draws and the four inner WOTS grids. Extract the rate terms from the
   kernel theorem and specialize the signed averaging lemma to them.
   An incorrect ordering or projection fails at MP, not at a print check. *)
let SLINCS128_PACKED_CAPPED_MU_SUF_CMA =
  let dist = `SL_RUNS U q (msgs:M list) (coins:(real#C)list)` in
  let ty = snd(dest_type(hd(snd(dest_type(type_of dist))))) in
  let z = mk_var("z",el 1 ty) in
  let fstt t = list_mk_icomb "FST" [t] and sndt t = list_mk_icomb "SND" [t] in
  let rec unpack n t = if n=1 then [t] else fstt t :: unpack (n-1) (sndt t) in
  let p,seed,key,pr,opt,fs,rf = match unpack 7 z with
    | [a;b;c;d;e;f;g] -> a,b,c,d,e,f,g | _ -> failwith "outer tape" in
  let init = list_mk_icomb "SL_INPUT" [`U:num`;`ib:C->(num->num list)->X`;seed] in
  let local = ISPECL [`U:num`;`SL_PS h`;`SL_PF h`;`SL_PW h`;`SL_PM h (m:slseed->M->slseed)`;
    `SL_HM h (m:slseed->M->slseed)`;`CNS_VER`;`SL_FL h`;`SL_FN h`;`SL_FQ h`;`SL_WS h`;`SL_WQ h`;`SL_HT h`;
    `mk_digest128 0`;`SL_VK_WRITE`;`SL_VK_DECODE`;`SL_SIG_WRITE`;`SL_SIG_DECODE`;`SL_FALLBACK`;
     key;p;opt;init;`next:X->num#M`;`ub:X->num#M->num list->X`;`fb:X->num#M#(num list)`;`q:num`;pr;
     list_mk_icomb "SL_LEAF_TABLE" [fs];list_mk_icomb "SL_RF_AT" [rf;opt];`SL_NODES`;`SL_LANES (SL_W_PAIRS U)`]
    SL_LOCAL_RATES in
  let pre = `1 <= U /\ U <= 10 EXP 15 /\ IS_PMF (coins:(real#C)list) /\
        SL_LEGAL U q per (msgs:M list) (ib:C->(num->num list)->X) next ub fb` in
  let hyps = CONJUNCTS (ASSUME pre) in
  let ok = CONJUNCTS(REWRITE_RULE[SL_LEGAL;FORALL_AND_THM] (el 3 hyps)) in
  let point = REWRITE_RULE[LET_DEF;LET_END_DEF]
     (MP local (end_itlist CONJ [el 1 (CONJUNCTS SL_WORDS_PMF);SL_CODEC_OK;
        SPEC_ALL SL_HM_VALID;CNS_VER_VALID;el 3 ok])) in
  let plus t = let rec parts t = match strip_comb t with
     | (op,[a;b]) when is_const op && fst(dest_const op)="real_add" -> parts a @ parts b
     | _ -> [t] in parts t in
  let a,b,c,e = match conjuncts(concl point) with [a;b;c;_;e] -> a,b,c,e | _ -> failwith "rates" in
  let ideals = plus(lhand e) and reals = plus(rand e) in
  let rates = [lhand a;rand a;lhs b;rhs b;rand c;hd reals;el 1 reals;el 1 ideals;
               el 2 reals;el 2 ideals;el 3 reals;el 3 ideals;el 4 reals;el 5 reals;el 6 reals] in
  let arg = [`U:num`;`q:num`;`msgs:M list`;`coins:(real#C)list`] in
  let pmf = MP (ISPECL arg SL_RUNS_PMF) (el 2 hyps) in
  let setup = MP (ISPECL (arg @ [`t:bool`]) SL_RUNS_SETUP) (el 2 hyps) in
  let small = MP (SPECL [`U:num`;`t:bool`] SL_ROOM) (CONJ (hd hyps) (el 1 hyps)) in
  let avg = BETA_RULE(ISPECL ([dist;mk_abs(z, list_mk_icomb "SL_REPEAT" [`U:num`;`t:bool`;p]);
             `SL_EPS U t`] @ map (fun r -> mk_abs(z,r)) rates) SL_MIX) in
  let bound = MP avg (end_itlist CONJ [pmf;setup;small;GEN z point]) in
  GEN_ALL(DISCH pre bound);;

(* Verification reads only the coordinates on the wire. *)
let SL_VERIFY_F_EQ = prove
 (`!(fl:S->num->num->num->A->A) fn fq (def:A) p j fi
    (s:R#(num->A)#(num->A list)#(num->num->A)#(num->A list)) t.
    SIG_COORD_EQ s t ==> VERIFY_FORS_PK fl fn fq def p j fi s = VERIFY_FORS_PK fl fn fq def p j fi t`,
  REWRITE_TAC[FORALL_PAIR_THM;VERIFY_FORS_PK;SIG_COORD_EQ] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC LIST_TAB_EXT THEN ASM_SIMP_TAC[]);;
let SL_VERIFY_W_EQ = prove
 (`!(wv:A->num list) (ws:S->num->num->num->num->num->A->A) wq ht (def:A) p j l m
    (s:R#(num->A)#(num->A list)#(num->num->A)#(num->A list)) t.
    SIG_COORD_EQ s t /\ l<3 ==>
      VERIFY_HT_LAYER wv ws wq ht def p j l m s = VERIFY_HT_LAYER wv ws wq ht def p j l m t`,
  REWRITE_TAC[FORALL_PAIR_THM;VERIFY_HT_LAYER;SIG_COORD_EQ;VERIFY_WOTS_PK] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC LIST_TAB_EXT THEN
  ASM_SIMP_TAC[]);;
let SL_VERIFY_COORD = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
    p root m s t. SIG_COORD_EQ s t ==>
    (SLINCS_VERIFY hm wv fl fn fq ws wq ht def (p,root) m s <=>
     SLINCS_VERIFY hm wv fl fn fq ws wq ht def (p,root) m t)`,
  let sig_eq = prove
   (`!(s:R#(num->A)#(num->A list)#(num->num->A)#(num->A list)) t.
      SIG_COORD_EQ s t ==> (FST s=FST t /\ (SIG_WF s <=> SIG_WF t))`,
    REWRITE_TAC[FORALL_PAIR_THM;SIG_COORD_EQ;SIG_WF] THEN MESON_TAC[]) in
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let f = MATCH_MP SL_VERIFY_F_EQ h and e = MATCH_MP sig_eq h in
    let w l = MATCH_MP SL_VERIFY_W_EQ (CONJ h (ARITH_RULE l)) in
    REWRITE_TAC[SLINCS_VERIFY;VERIFY_ROOT;FORGED_LAYER_MSG;LET_DEF;LET_END_DEF;ARITH;e;f;
                w `0<3`;w `1<3`;w `2<3`]));;
let SL_WIRE_CORRECT = prove
 (`!(hm:slseed->slseed->M->num#(num->num)) wv (fl:slseed->num->num->num->digest128->digest128)
    fn fq ws wq ht (def:digest128) p root m s.
    SLINCS_VERIFY hm wv fl fn fq ws wq ht def (p,root) m s ==>
    VERIFY_BYTES hm wv fl fn fq ws wq ht def SL_VK_DECODE SL_SIG_DECODE
      (SL_VK_WRITE (p,root)) m (SL_SIG_WRITE s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    let wf = CONJUNCT1 (REWRITE_RULE[SLINCS_VERIFY] h) in
    let eq = MATCH_MP SL_VERIFY_COORD (MATCH_MP SL_SIG_RT wf) in
    REWRITE_TAC[VERIFY_BYTES;SL_VK_DECODE;SL_VK_RT;MATCH_MP SL_SIG_ACCEPTED wf;eq;h]));;
let SL_HONEST_BYTES = prove
 (`!(hm:slseed->slseed->M->num#(num->num)) wv (fl:slseed->num->num->num->digest128->digest128)
    fn fq ws wq ht (def:digest128) p sk wz j r m. HMSG_VALID hm /\ WOTS_VALID wv ==>
    let vk = (p, BUILD_HT_ROOT2 wv fn fq ws wq ht def p (FORS_LEAF_HASHES fl p sk) wz j) in
    let s = SIGN_HYBRID hm wv fl fn fq ws wq ht def p sk wz j r m in
    VERIFY_BYTES hm wv fl fn fq ws wq ht def SL_VK_DECODE SL_SIG_DECODE
      (SL_VK_WRITE vk) m (SL_SIG_WRITE s)`,
  REWRITE_TAC[FORALL_PAIR_THM;LET_DEF;LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SL_WIRE_CORRECT THEN
  MATCH_MP_TAC SIGN_HYBRID_VERIFY_TRUE THEN ASM_REWRITE_TAC[]);;

(* Conversely the round-trip guard accepts every octet string of the
   specified length, not just encodings returned by a signer. *)
let SL_RADIX_EXT = prove
 (`!p x y. 0<p /\ x<p /\ y<256 ==>
   p*y+x < 256*p /\ (p*y+x) DIV p = y /\ (p*y+x) MOD p = x`,
  REPEAT STRIP_TAC THEN TRY (MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `x:num` THEN ASM_ARITH_TAC) THEN
  TRY (MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `y:num` THEN ASM_ARITH_TAC) THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p*SUC y` THEN CONJ_TAC THENL
  [REWRITE_TAC[MULT_SUC] THEN ASM_ARITH_TAC;
   GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;
let SL_DIGIT = prove
 (`!x h i. i<h ==> (x DIV (256 EXP i)) MOD 256 =
           ((x MOD (256 EXP h)) DIV (256 EXP i)) MOD 256`,
  let radix = prove (`!i. 256 EXP i * 256 = 256 EXP (i+1)`,REWRITE_TAC[EXP_ADD;EXP_1]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_MOD;radix;MOD_MOD_EXP_MIN] THEN
  ASM_SIMP_TAC[ARITH_RULE `i<h ==> MIN h (i+1) = i+1`]);;
let SL_READ_EXACT = prove
 (`!b j n. (!i. i<n ==> EL (16*j+i) b < 256) ==>
    SL_READ_N b j n < 256 EXP n /\
    (!i. i<n ==> ((SL_READ_N b j n) DIV (256 EXP i)) MOD 256 = EL (16*j+i) b)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[SL_READ_N;EXP;LT;ARITH];ALL_TAC] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (fun h -> if is_imp(concl h) then MP_TAC h else failwith "ih") THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LT];ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`256 EXP n`;`SL_READ_N b j n`;`EL (16*j+n) (b:num list)`] SL_RADIX_EXT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LT;EXP_LT_0;ARITH];ALL_TAC] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SL_READ_N;EXP;LT] THEN GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[MOD_LT;LT];
    GEN_REWRITE_TAC LAND_CONV [MATCH_MP (SPEC_ALL SL_DIGIT |> GEN `x:num`)
       (ASSUME `i<n`)] THEN ASM_SIMP_TAC[]]);;
let SL_REENCODE = prove
 (`!n b f. LENGTH b=16*n /\ (!i. i<16*n ==> EL i b<256) /\
              (!i. i<n ==> f i=SL_AT b i) ==> SL_ENCODE n f=b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SL_ENCODE;LIST_EQ;LENGTH_LIST_TAB] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i DIV 16 < n /\ i MOD 16 < 16 /\ 16*(i DIV 16) + i MOD 16 = i` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`i:num`;`16`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`b:num list`;`i DIV 16`;`16`] SL_READ_EXACT) THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `256 EXP 16 = 2 EXP 128`;digest128_bij] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `i MOD 16`)) THEN
  ASM_SIMP_TAC[EL_LIST_TAB;SL_AT]);;
let SL_SLOT_READ = prove
 (`!b i. i<416 ==> SL_SLOT (SL_SIG_READ b) i = SL_AT b i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SL_SIG_READ;SL_SLOT;SL_HALVES_JOIN;LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `i=0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i=1` THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL [`i-2`;`12`] DIVISION) THEN REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [AP_TERM_TAC THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `(i-2) MOD 12 - 1 < 11` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      ASM_SIMP_TAC[EL_LIST_TAB] THEN AP_TERM_TAC THEN ASM_ARITH_TAC];
    ABBREV_TAC `l = MIN 2 ((i-194) DIV 72)` THEN
    SUBGOAL_THEN `194+72*l <= i /\ i < 258+72*l+HT_HEIGHT l` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN REWRITE_TAC[HT_HEIGHT;MIN] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    COND_CASES_TAC THENL
     [AP_TERM_TAC THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `i-(194+72*l)-64 < HT_HEIGHT l` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      ASM_SIMP_TAC[EL_LIST_TAB] THEN AP_TERM_TAC THEN ASM_ARITH_TAC]]);;
let SL_WIRE_LENGTH_CHECK = prove
 (`(!b. ~(SL_VK_DECODE b=NONE) <=> LENGTH b=48 /\ (!i. i<48 ==> EL i b < 256)) /\
   (!b. ~(SL_SIG_DECODE b=NONE) <=> LENGTH b=6656 /\ (!i. i<6656 ==> EL i b < 256))`,
  let packed = REWRITE_RULE[ARITH_RULE `16*3=48 /\ 16*416=6656`] in
  REWRITE_TAC[SL_VK_DECODE;SL_SIG_DECODE;SL_VK_READ;SL_VK_WRITE;SL_SIG_WRITE] THEN
  CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THENL
   [POP_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM (ARITH_RULE `16*3=48`);SL_OCTETS];
    STRIP_TAC THEN FIRST_X_ASSUM (MATCH_MP_TAC o NOT_ELIM) THEN MATCH_MP_TAC (packed (SPEC `3` SL_REENCODE)) THEN
    ASM_REWRITE_TAC[SL_HALVES_JOIN;ARITH_RULE `i<3 <=> i=0 \/ i=1 \/ i=2`] THEN
    GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[ARITH];
    POP_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM (ARITH_RULE `16*416=6656`);SL_OCTETS];
    STRIP_TAC THEN FIRST_X_ASSUM (MATCH_MP_TAC o NOT_ELIM) THEN MATCH_MP_TAC (packed (SPEC `416` SL_REENCODE)) THEN
    ASM_SIMP_TAC[SL_SLOT_READ]]);;
