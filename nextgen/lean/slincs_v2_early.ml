(* Early stopping for the fixed-length HOL state machine. After a halt
   save the forgery, use a user with remaining budget and a message
   different from the forgery message, and ignore the answer. *)
let SL_LEFT = new_recursive_definition num_RECURSION
 `(SL_LEFT 0 (r:num->num) = 0) /\
  (SL_LEFT (SUC n) r = SL_LEFT n r + r n)`;;
let SL_NEXT_USER = new_recursive_definition num_RECURSION
 `(SL_NEXT_USER 0 (r:num->num) = 0) /\
  (SL_NEXT_USER (SUC n) r = if 0 < r n then n else SL_NEXT_USER n r)`;;
let SL_LEFT_CONST = prove
 (`!U per. SL_LEFT U (\i. per) = U * per`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SL_LEFT;MULT_CLAUSES]);;
let SL_NEXT_IN_RANGE = prove
 (`!U r. 0<U ==> SL_NEXT_USER U r < U`,
  INDUCT_TAC THEN REWRITE_TAC[LT_REFL;SL_NEXT_USER] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THENL [ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `U=0` THENL [ASM_REWRITE_TAC[SL_NEXT_USER;LT];
    FIRST_X_ASSUM(MP_TAC o SPEC `r:num->num`) THEN ASM_ARITH_TAC]);;
let SL_NEXT_POS = prove
 (`!U r. 0 < SL_LEFT U r ==> 0 < r (SL_NEXT_USER U r)`,
  INDUCT_TAC THEN REWRITE_TAC[SL_LEFT;SL_NEXT_USER;LT_REFL] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;
let SL_TICK = new_definition
 `SL_TICK (r:num->num) u = SL_PUT u (r u - 1) r`;;
let SL_LEFT_TICK = prove
 (`!U r u. 0 < r u ==>
    SL_LEFT U (SL_TICK r u) = (if u<U then SL_LEFT U r - 1 else SL_LEFT U r) /\
    (u<U ==> 0 < SL_LEFT U r)`,
  INDUCT_TAC THEN REWRITE_TAC[SL_LEFT;LT] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:num->num`;`u:num`]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SL_TICK;SL_PUT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC);;

let SL_E_BUDGET = new_recursive_definition num_RECURSION
 `(SL_E_BUDGET (stop:X->bool) (next:X->num#M) (upd:X->num#M->B->X) 0 r st <=> T) /\
  (SL_E_BUDGET stop next upd (SUC n) r st <=> stop st \/
     (0 < r (FST(next st)) /\
      !a. SL_E_BUDGET stop next upd n (SL_TICK r (FST(next st))) (upd st (next st) a)))`;;
let SL_PAD_NEXT = new_definition
 `SL_PAD_NEXT U (m:M) alt (stop:X->bool) (next:X->num#M) (fb:X->num#M#B) z =
   let st = SND z in if stop st then
    (SL_NEXT_USER U (FST z),if FST(SND(fb st))=m then alt else m) else next st`;;
let SL_PAD_UPD = new_definition
 `SL_PAD_UPD (stop:X->bool) (upd:X->num#M->B->X) z req ans =
   (SL_TICK (FST z) (FST req),if stop (SND z) then SND z else upd (SND z) req ans)`;;
let SL_PAD_INIT = new_definition
 `SL_PAD_INIT per (ib:C->(num->num list)->X) seed vk = ((\i:num. per:num),ib seed vk)`;;
let SL_PAD_FB = new_definition
 `SL_PAD_FB (fb:X->num#M#B) (z:(num->num)#X) = fb (SND z)`;;
let SL_PAD_BUDGET = prove
 (`!U (m:M) alt (stop:X->bool) (next:X->num#M) (fb:X->num#M#B) (upd:X->num#M->B->X) q r st.
   0<U /\ (!s. FST(next s)<U) /\ q <= SL_LEFT U r /\ SL_E_BUDGET stop next upd q r st ==>
   SL_BUDGET (SL_PAD_NEXT U m alt stop next fb) (SL_PAD_UPD stop upd) q r (r,st)`,
  REPLICATE_TAC 7 GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[SL_BUDGET];ALL_TAC] THEN
  REWRITE_TAC[SL_BUDGET;SL_E_BUDGET;SL_PAD_NEXT;SL_PAD_UPD;LET_DEF;LET_END_DEF;GSYM SL_TICK] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(stop:X->bool) st` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `0 < (r:num->num) (SL_NEXT_USER U r)` ASSUME_TAC THENL
     [MATCH_MP_TAC SL_NEXT_POS THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SL_LEFT_TICK;SL_NEXT_IN_RANGE] THEN
    SUBGOAL_THEN `!n r. SL_E_BUDGET (stop:X->bool) (next:X->num#M) (upd:X->num#M->B->X) n r st`
      (fun e -> REWRITE_TAC[e] THEN ASM_ARITH_TAC) THEN INDUCT_TAC THEN ASM_REWRITE_TAC[SL_E_BUDGET];
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SL_LEFT_TICK] THEN ASM_ARITH_TAC]);;
let SL_E_LEGAL = new_definition
 `SL_E_LEGAL U q per (msgs:M list) (m:M) alt (stop:X->bool) (ib:C->(num->num list)->X)
    (next:X->num#M) (ub:X->num#M->num list->X) (fb:X->num#M#(num list)) <=>
    ~(m=alt) /\ MEM m msgs /\ MEM alt msgs /\ q<=U*per /\
    (!x. FST(next x)<U /\ MEM (SND(next x)) msgs) /\
    (!x. FST(fb x)<U /\ MEM (FST(SND(fb x))) msgs) /\
    (!seed vk. SL_E_BUDGET stop next ub q (\u. per) (SL_INPUT U ib seed vk))`;;
let SL_PAD_LEGAL = prove
 (`!U q per (msgs:M list) m alt (stop:X->bool) (ib:C->(num->num list)->X) next ub fb.
    1<=U /\ SL_E_LEGAL U q per msgs m alt stop ib next ub fb ==>
    SL_LEGAL U q per msgs (SL_PAD_INIT per ib) (SL_PAD_NEXT U m alt stop next fb)
                   (SL_PAD_UPD stop ub) (SL_PAD_FB fb)`,
  REWRITE_TAC[SL_LEGAL;SL_E_LEGAL;SL_PAD_FB;FORALL_AND_THM;ARITH_RULE `1<=U <=> 0<U`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
  [GEN_TAC THEN REWRITE_TAC[SL_PAD_NEXT;LET_DEF;LET_END_DEF] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[SL_NEXT_IN_RANGE];
   GEN_TAC THEN REWRITE_TAC[SL_PAD_NEXT;LET_DEF;LET_END_DEF] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[SL_INPUT;SL_PAD_INIT] THEN MATCH_MP_TAC SL_PAD_BUDGET THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SL_INPUT]) THEN ASM_SIMP_TAC[SL_LEFT_CONST]]);;

let SL_E_RUN = new_recursive_definition num_RECURSION
 `(SL_E_RUN (stop:X->bool) (resp:num->num#M->B) (next:X->num#M) (upd:X->num#M->B->X)
      0 s tr st = (s,tr,st)) /\
  (SL_E_RUN stop resp next upd (SUC q) s tr st = if stop st then (s,tr,st) else
    let req = next st in let ans = resp s req in
    SL_E_RUN stop resp next upd q (SUC s) (CONS (req,ans) tr) (upd st req ans))`;;
let SL_STOP = prove
 (`!(stop:X->bool) (resp:num->num#M->B) next upd q s tr st. stop st ==>
   SL_E_RUN stop resp next upd q s tr st = (s,tr,st)`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN SIMP_TAC[SL_E_RUN]);;
let SL_SAVED = new_definition
 `SL_SAVED (fb:X->num#M#B) (e:num#(((num#M)#B)list)#X) =
    let out = fb (SND(SND e)) in
    (out,MEM ((FST out,FST(SND out)),SND(SND out)) (FST(SND e)))`;;
let SL_PAD_EQ = prove
 (`!U (m:M) alt (stop:X->bool) (resp:num->num#M->B) next upd fb q s tr st r.
   ~(m=alt) ==>
   SL_SAVED (SL_PAD_FB fb) (RUN_ORACLE resp (SL_PAD_NEXT U m alt stop next fb) (SL_PAD_UPD stop upd)
                        q (s,tr,r,st)) = SL_SAVED fb (SL_E_RUN stop resp next upd q s tr st)`,
  REPLICATE_TAC 8 GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[SL_E_RUN;RUN_ORACLE;SL_PAD_FB;SL_SAVED;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  REWRITE_TAC[SL_E_RUN;RUN_ORACLE;LET_DEF;LET_END_DEF] THEN
  ASM_SIMP_TAC[SL_PAD_UPD;LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `(stop:X->bool) st` THEN ASM_SIMP_TAC[SL_PAD_NEXT;SL_STOP;LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[SL_SAVED;LET_DEF;LET_END_DEF;PAIR_EQ;MEM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SL_BYTE_VIEW = prove
 (`!(hm:S->R->M->num#(num->num)) wv (fl:S->num->num->num->A->A) fn fq ws wq ht (def:A)
     (enc:S#A->B) dec ds vk (fb:X->num#M#B) ex.
    SL_BYTE_OK hm wv fl fn fq ws wq ht def enc dec ds vk fb ex <=>
    let v = SL_SAVED fb ex in
    VERIFY_BYTES hm wv fl fn fq ws wq ht def dec ds (enc (vk (FST(FST v))))
       (FST(SND(FST v))) (SND(SND(FST v))) /\ ~SND v`,
  REWRITE_TAC[SL_BYTE_OK;SL_SAVED;LET_DEF;LET_END_DEF]);;
let SL_EARLY_WIN = new_definition
 `SL_EARLY_WIN (h:slseed->digest128 list->num->slseed) (m:slseed->M->slseed)
     (key:num->slseed) (p:num->slseed) (opt:num->slseed)
     (stop:X->bool) (ib:(num->num list)->X) next ub fb q <=>
   let vk = (\u. (p u,KEYGEN_TOP_G0 (SL_WS h) (SL_WQ h) (SL_HT h) (mk_digest128 0)
                       (p u) (SL_PW h (key u)))) in
   let resp = (\i req. let u = FST req in let msg = SND req in
     SL_SIG_WRITE (SIGN_LAZY_G0 (SL_HM h m) CNS_VER (SL_FL h) (SL_FN h) (SL_FQ h)
       (SL_WS h) (SL_WQ h) (SL_HT h) (mk_digest128 0) (p u) (SL_PF h (key u)) (SL_PW h (key u))
        (SL_PM h m (SL_PS h (key u) (p u)) (opt i) msg) msg)) in
   let ex = SL_E_RUN stop resp next ub q 0 [] (ib (\u. SL_VK_WRITE(vk u))) in
   SL_BYTE_OK (SL_HM h m) CNS_VER (SL_FL h) (SL_FN h) (SL_FQ h) (SL_WS h) (SL_WQ h) (SL_HT h)
      (mk_digest128 0) SL_VK_WRITE SL_VK_DECODE SL_SIG_DECODE vk fb ex`;;
let SL_PAD_BYTE_WIN = prove
 (`!U (a:M) alt per (h:slseed->digest128 list->num->slseed) (m:slseed->M->slseed)
     key p opt (stop:X->bool) (ib:C->(num->num list)->X) seed next ub fb q. ~(a=alt) ==>
    (SL_BYTE_WIN (SL_PS h) (SL_PF h) (SL_PW h) (SL_PM h m) (SL_HM h m) CNS_VER
       (SL_FL h) (SL_FN h) (SL_FQ h) (SL_WS h) (SL_WQ h) (SL_HT h) (mk_digest128 0)
       SL_VK_WRITE SL_VK_DECODE SL_SIG_WRITE SL_SIG_DECODE key p opt
       (SL_INPUT U (SL_PAD_INIT per ib) seed) (SL_PAD_NEXT U a alt stop next fb)
       (SL_PAD_UPD stop ub) (SL_PAD_FB fb) q <=>
     SL_EARLY_WIN h m key p opt stop (SL_INPUT U ib seed) next ub fb q)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SL_BYTE_WIN;SL_EARLY_WIN;SL_BYTE_VIEW;EXEC_G0_BYTES;
               LET_DEF;LET_END_DEF;SL_INPUT;SL_PAD_INIT;SL_PAD_EQ]);;

(* Reuse the nine fixed-length reductions on the totalized machine,
   replacing the LHS only by the early-stopping forgery experiment. *)
let SLINCS128_EARLY_CAPPED_MU_SUF_CMA =
  let pre = `1<=U /\ U<=10 EXP 15 /\ IS_PMF (coins:(real#C)list) /\
    SL_E_LEGAL U q per (msgs:M list) a alt (stop:X->bool) (ib:C->(num->num list)->X) next ub fb` in
  let hs = CONJUNCTS (ASSUME pre) in
  let game = ISPECL [`per:num`;`m:slseed->M->slseed`;`h:slseed->digest128 list->num->slseed`;
    `SL_PAD_INIT per (ib:C->(num->num list)->X)`;
    `SL_PAD_NEXT U (a:M) alt (stop:X->bool) next (fb:X->num#M#(num list))`;
    `SL_PAD_UPD (stop:X->bool) (ub:X->num#M->num list->X)`;`SL_PAD_FB (fb:X->num#M#(num list))`;
    `q:num`;`msgs:M list`;`coins:(real#C)list`;`U:num`;`t:bool`] SLINCS128_PACKED_CAPPED_MU_SUF_CMA in
  let legal = MATCH_MP SL_PAD_LEGAL (CONJ (hd hs) (el 3 hs)) in
  let diff = CONJUNCT1 (REWRITE_RULE[SL_E_LEGAL] (el 3 hs)) in
  let padded = MP game (end_itlist CONJ [hd hs;el 1 hs;el 2 hs;legal]) in
  let out = REWRITE_RULE[MATCH_MP SL_PAD_BYTE_WIN diff] padded in
  if can (find_term (fun t -> is_const t && fst(dest_const t)="SL_BYTE_WIN")) (concl out)
  then failwith "fixed-length game did not rewrite" else GEN_ALL (DISCH pre out);;
