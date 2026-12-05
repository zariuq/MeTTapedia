(* ========================================================================= *)
(* The compiled leaf of Micromath's substitute2 rule, proved on the x86-64    *)
(* model of s2n-bignum. The bytes are those of mm_sub2_leaf.o, which the     *)
(* compiler emits from the theory and Cesta exports; the gate checks that    *)
(* the linked program carries them unchanged.                                *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;

(* The runner binds mm_sub2_leaf_object to the path of mm_sub2_leaf.o; the byte
   list below is checked against that object.                                *)

let mm_sub2_leaf_mc =
  define_assert_from_elf "mm_sub2_leaf_mc" mm_sub2_leaf_object
[
  0xf3; 0x0f; 0x1e; 0xfa;                   (* endbr64 *)
  0x55;                                     (* push %rbp *)
  0x48; 0x89; 0xf5;                         (* mov %rsi,%rbp *)
  0x48; 0x8d; 0x47; 0x10;                   (* lea 0x10(%rdi),%rax *)
  0x48; 0x89; 0xd6;                         (* mov %rdx,%rsi *)
  0x53;                                     (* push %rbx *)
  0x4c; 0x8b; 0x17;                         (* mov (%rdi),%r10 *)
  0x48; 0x89; 0xca;                         (* mov %rcx,%rdx *)
  0x48; 0x89; 0xf1;                         (* mov %rsi,%rcx *)
  0x4c; 0x8b; 0x5f; 0x08;                   (* mov 0x8(%rdi),%r11 *)
  0x48; 0x89; 0xef;                         (* mov %rbp,%rdi *)
  0x4c; 0x89; 0xcb;                         (* mov %r9,%rbx *)
  0x48; 0xc1; 0xe7; 0x05;                   (* shl $0x5,%rdi *)
  0x4c; 0x01; 0xd7;                         (* add %r10,%rdi *)
  0x4c; 0x39; 0xdd;                         (* cmp %r11,%rbp *)
  0x48; 0x0f; 0x43; 0xf8;                   (* cmovae %rax,%rdi *)
  0x48; 0xc1; 0xe1; 0x05;                   (* shl $0x5,%rcx *)
  0x4c; 0x01; 0xd1;                         (* add %r10,%rcx *)
  0x4c; 0x39; 0xde;                         (* cmp %r11,%rsi *)
  0x48; 0x89; 0xd6;                         (* mov %rdx,%rsi *)
  0x48; 0x0f; 0x43; 0xc8;                   (* cmovae %rax,%rcx *)
  0x48; 0xc1; 0xe6; 0x05;                   (* shl $0x5,%rsi *)
  0x4c; 0x01; 0xd6;                         (* add %r10,%rsi *)
  0x4c; 0x39; 0xda;                         (* cmp %r11,%rdx *)
  0x4c; 0x89; 0xc2;                         (* mov %r8,%rdx *)
  0x48; 0x0f; 0x43; 0xf0;                   (* cmovae %rax,%rsi *)
  0x48; 0xc1; 0xe2; 0x05;                   (* shl $0x5,%rdx *)
  0x4c; 0x8b; 0x49; 0x10;                   (* mov 0x10(%rcx),%r9 *)
  0x4c; 0x01; 0xd2;                         (* add %r10,%rdx *)
  0x4d; 0x39; 0xd8;                         (* cmp %r11,%r8 *)
  0x4c; 0x8b; 0x41; 0x18;                   (* mov 0x18(%rcx),%r8 *)
  0x48; 0x0f; 0x42; 0xc2;                   (* cmovb %rdx,%rax *)
  0x48; 0x8b; 0x57; 0x18;                   (* mov 0x18(%rdi),%rdx *)
  0x48; 0x39; 0x56; 0x08;                   (* cmp %rdx,0x8(%rsi) *)
  0x0f; 0x95; 0xc2;                         (* setne %dl *)
  0x4c; 0x39; 0x4e; 0x10;                   (* cmp %r9,0x10(%rsi) *)
  0x40; 0x0f; 0x95; 0xc5;                   (* setne %bpl *)
  0x09; 0xea;                               (* or %ebp,%edx *)
  0x48; 0x8b; 0x6f; 0x10;                   (* mov 0x10(%rdi),%rbp *)
  0x48; 0x39; 0x69; 0x08;                   (* cmp %rbp,0x8(%rcx) *)
  0x40; 0x0f; 0x95; 0xc5;                   (* setne %bpl *)
  0x48; 0x8b; 0x09;                         (* mov (%rcx),%rcx *)
  0x09; 0xea;                               (* or %ebp,%edx *)
  0x4c; 0x39; 0x46; 0x18;                   (* cmp %r8,0x18(%rsi) *)
  0x40; 0x0f; 0x95; 0xc5;                   (* setne %bpl *)
  0x09; 0xea;                               (* or %ebp,%edx *)
  0x48; 0x8b; 0x6f; 0x08;                   (* mov 0x8(%rdi),%rbp *)
  0x48; 0x39; 0x68; 0x08;                   (* cmp %rbp,0x8(%rax) *)
  0x40; 0x0f; 0x95; 0xc5;                   (* setne %bpl *)
  0x09; 0xea;                               (* or %ebp,%edx *)
  0x48; 0x39; 0x48; 0x10;                   (* cmp %rcx,0x10(%rax) *)
  0x0f; 0x95; 0xc1;                         (* setne %cl *)
  0x08; 0xca;                               (* or %cl,%dl *)
  0x75; 0x3b;                               (* jne ed <mm_sub2_leaf+0xed> *)
  0x48; 0x8b; 0x36;                         (* mov (%rsi),%rsi *)
  0x48; 0x39; 0x70; 0x18;                   (* cmp %rsi,0x18(%rax) *)
  0x75; 0x32;                               (* jne ed <mm_sub2_leaf+0xed> *)
  0xba; 0x02; 0x00; 0x00; 0x00;             (* mov $0x2,%edx *)
  0x4c; 0x39; 0xdb;                         (* cmp %r11,%rbx *)
  0x73; 0x22;                               (* jae e7 <mm_sub2_leaf+0xe7> *)
  0x48; 0x8b; 0x10;                         (* mov (%rax),%rdx *)
  0x48; 0x8b; 0x07;                         (* mov (%rdi),%rax *)
  0x48; 0xc1; 0xe3; 0x05;                   (* shl $0x5,%rbx *)
  0x4d; 0x89; 0x4c; 0x1a; 0x10;             (* mov %r9,0x10(%r10,%rbx,1) *)
  0x49; 0x89; 0x44; 0x1a; 0x08;             (* mov %rax,0x8(%r10,%rbx,1) *)
  0x4d; 0x89; 0x44; 0x1a; 0x18;             (* mov %r8,0x18(%r10,%rbx,1) *)
  0x49; 0x89; 0x14; 0x1a;                   (* mov %rdx,(%r10,%rbx,1) *)
  0xba; 0x01; 0x00; 0x00; 0x00;             (* mov $0x1,%edx *)
  0x48; 0x89; 0xd0;                         (* mov %rdx,%rax *)
  0x5b;                                     (* pop %rbx *)
  0x5d;                                     (* pop %rbp *)
  0xc3;                                     (* ret *)
  0x31; 0xd2;                               (* xor %edx,%edx *)
  0x5b;                                     (* pop %rbx *)
  0x5d;                                     (* pop %rbp *)
  0x48; 0x89; 0xd0;                         (* mov %rdx,%rax *)
  0xc3                                      (* ret *)
];;

let MM_SUB2_LEAF_EXEC = X86_MK_EXEC_RULE mm_sub2_leaf_mc;;

(* The body premise k is read from: its slot when inside the table, otherwise
   the table's unset body, stored at offset 16 of the table record.          *)
let mm_sub2_ref = new_definition
 `mm_sub2_ref (t:int64) (sl:int64) n (k:int64) =
    if val k < n then word_add sl (word (32 * val k)) else word_add t (word 16)`;;

(* ------------------------------------------------------------------------- *)
(* Rewriting lemmas the simulation needs.                                     *)
(* ------------------------------------------------------------------------- *)

let MM_SUB2_REF_SELECT = prove
 (`!t sl n (k:int64).
     n < 2 EXP 64
     ==> (if val (word n:int64) <= val k then word_add t (word 16)
          else word_add (word_shl k 5) sl) = mm_sub2_ref t sl n k /\
         (if val k < val (word n:int64) then word_add (word_shl k 5) sl
          else word_add t (word 16)) = mm_sub2_ref t sl n k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[mm_sub2_ref; VAL_WORD_EQ; DIMINDEX_64; GSYM NOT_LT] THEN
  REWRITE_TAC[word_shl] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let MM_SUB2_BYTE_OF_MOD = prove
 (`!x:N word. (word (val x MOD 256):byte) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let MM_SUB2_SHL5 = prove
 (`!x:int64. word_shl x 5 = word (32 * val x)`,
  REWRITE_TAC[word_shl] THEN CONV_TAC WORD_RULE);;

let MM_SUB2_STACK1 = prove
 (`!sp:int64. word_add (word_sub (word_sub sp (word 8)) (word 8)) (word 8) =
              word_sub sp (word 8)`,
  CONV_TAC WORD_RULE);;

let MM_SUB2_STACK2 = prove
 (`!sp:int64. word_add (word_sub sp (word 8)) (word 8) = sp`,
  CONV_TAC WORD_RULE);;

let MM_SUB2_STACK3 = prove
 (`word_sub (word_sub stackpointer (word 8)) (word 8):int64 =
   word_sub stackpointer (word 16)`,
  CONV_TAC WORD_RULE);;

let MM_SUB2_STACK4 = prove
 (`word_sub stackpointer (word 8):int64 =
   word_add (word_sub stackpointer (word 16)) (word 8)`,
  CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* Tactics shared by the two theorems.                                        *)
(* ------------------------------------------------------------------------- *)

let MM_SUB2_FLIP_REFS_TAC =
  RULE_ASSUM_TAC (fun th ->
    let c = concl th in
    if is_eq c && is_var(lhs c) && mem (fst(dest_var(lhs c))) ["a0";"a1";"a2";"a3"]
    then GSYM th else th);;

let MM_SUB2_RENAME_TAC =
  let pat = `read (r:(x86state,int64)component) (s:x86state)` in
  fun g ->
    let ths = MATCH_MP MM_SUB2_REF_SELECT (ASSUME `n < 2 EXP 64`) ::
              map ASSUME [`mm_sub2_ref t sl n k0 = a0`; `mm_sub2_ref t sl n k1 = a1`;
                          `mm_sub2_ref t sl n k2 = a2`; `mm_sub2_ref t sl n k3 = a3`] in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if is_eq c && can (term_match [] pat) (lhs c) then REWRITE_RULE ths th else th) g;;

let MM_SUB2_POP_TAC n =
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC [n] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MM_SUB2_STACK1; MM_SUB2_STACK2]);;

let MM_SUB2_FRAME_TAC =
  RULE_ASSUM_TAC (fun th -> if maychange_term (concl th)
    then REWRITE_RULE[MM_SUB2_STACK4] (REWRITE_RULE[MM_SUB2_STACK3] th) else th) THEN
  MONOTONE_MAYCHANGE_TAC;;

let MM_SUB2_G6 = `(f2:int64) = y0 /\ (x2:int64) = x1 /\ (f1:int64) = x0 /\
                  (y2:int64) = y1 /\ (f3:int64) = f0 /\ (x3:int64) = o1`;;
let MM_SUB2_ZF6 = mk_iff(`read ZF s53`, MM_SUB2_G6);;
let MM_SUB2_G7 = `(f1:int64) = x0 /\ (f2:int64) = y0 /\ (x2:int64) = x1 /\ (y2:int64) = y1 /\
                  (f3:int64) = f0 /\ (x3:int64) = o1 /\ (y3:int64) = o2`;;

(* Entry to the first branch: the four premises selected, the first six guards
   computed into ZF at state s53.                                            *)
let MM_SUB2_PREFIX_TAC =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; fst MM_SUB2_LEAF_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MM_SUB2_FLIP_REFS_TAC THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
            (dest_list `[RBX; RBP]`) THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `n < 2 EXP 58` THEN ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC (1--16) THEN MM_SUB2_RENAME_TAC THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC (17--21) THEN MM_SUB2_RENAME_TAC THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC (22--26) THEN MM_SUB2_RENAME_TAC THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC (27--32) THEN MM_SUB2_RENAME_TAC THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC (33--53) THEN
  SUBGOAL_THEN MM_SUB2_ZF6 MP_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; MM_SUB2_BYTE_OF_MOD] THEN
    MAP_EVERY ASM_CASES_TAC
      [`f2:int64 = y0`; `x2:int64 = x1`; `f1:int64 = x0`; `y2:int64 = y1`;
       `f3:int64 = f0`; `x3:int64 = o1`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    DISCARD_MATCHING_ASSUMPTIONS [`read ZF s <=> y`] THEN DISCH_TAC];;

(* The refusing exit at offset 0xed: xor edx,edx; pop rbx; pop rbp;
   mov rax,rdx; ret.                                                         *)
let MM_SUB2_RET0_TAC n0 =
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC [n0] THEN
  MM_SUB2_POP_TAC (n0+1) THEN MM_SUB2_POP_TAC (n0+2) THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC [n0+3] THEN MM_SUB2_POP_TAC (n0+4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN MM_SUB2_FRAME_TAC;;

(* The refusing paths: a first-six guard fails (jump at state 54), or the
   seventh does (jump at state 57).                                          *)
let MM_SUB2_REFUSE6_TAC =
  SUBGOAL_THEN `~read ZF s53` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME MM_SUB2_ZF6] THEN ASM_REWRITE_TAC[];
    DISCARD_MATCHING_ASSUMPTIONS [`read ZF s <=> y`]] THEN
  SUBGOAL_THEN (mk_neg MM_SUB2_G7) ASSUME_TAC THENL
   [UNDISCH_TAC (mk_neg MM_SUB2_G6) THEN CONV_TAC TAUT; ALL_TAC] THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC [54] THEN MM_SUB2_RET0_TAC 55;;

let MM_SUB2_PASS6_TAC =
  SUBGOAL_THEN `read ZF s53` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME MM_SUB2_ZF6] THEN ASM_REWRITE_TAC[];
    DISCARD_MATCHING_ASSUMPTIONS [`read ZF s <=> y`]] THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC (54--56) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0; WORD_SUB_EQ_0]);;

let MM_SUB2_REFUSE7_TAC =
  SUBGOAL_THEN `~read ZF s56` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; DISCARD_MATCHING_ASSUMPTIONS [`read ZF s <=> y`]] THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC [57] THEN MM_SUB2_RET0_TAC 58;;

(* All seven guards hold: through the destination check at state 59.        *)
let MM_SUB2_PASS7_TAC =
  SUBGOAL_THEN `read ZF s56` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; DISCARD_MATCHING_ASSUMPTIONS [`read ZF s <=> y`]] THEN
  X86_STEPS_TAC MM_SUB2_LEAF_EXEC (57--59) THEN
  SUBGOAL_THEN `val (word n:int64) = n` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_64]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The destination inside the table: on a firing the slot is written.        *)
(* ------------------------------------------------------------------------- *)

let MM_SUB2_LEAF_INSIDE = prove
 (`!t sl n k0 k1 k2 k3 dest a0 a1 a2 a3
    o0 f0 x0 y0 o1 f1 x1 y1 o2 f2 x2 y2 o3 f3 x3 y3 pc stackpointer returnaddress.
     n < 2 EXP 58 /\ val dest < n /\
     a0 = mm_sub2_ref t sl n k0 /\ a1 = mm_sub2_ref t sl n k1 /\
     a2 = mm_sub2_ref t sl n k2 /\ a3 = mm_sub2_ref t sl n k3 /\
     ALLPAIRS nonoverlapping
       [(word_sub stackpointer (word 16),24)]
       [(word pc,LENGTH mm_sub2_leaf_mc); (t,16); (a0,32); (a1,32); (a2,32); (a3,32);
        (word_add sl (word (32 * val dest)),32)] /\
     nonoverlapping (word pc,LENGTH mm_sub2_leaf_mc) (word_add sl (word (32 * val dest)),32)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mm_sub2_leaf_mc /\
               read RIP s = word pc /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [t; k0; k1; k2; k3; dest] s /\
               read (memory :> bytes64 t) s = sl /\
               read (memory :> bytes64 (word_add t (word 8))) s = word n /\
               read (memory :> bytes64 a0) s = o0 /\
               read (memory :> bytes64 (word_add a0 (word 8))) s = f0 /\
               read (memory :> bytes64 (word_add a0 (word 16))) s = x0 /\
               read (memory :> bytes64 (word_add a0 (word 24))) s = y0 /\
               read (memory :> bytes64 a1) s = o1 /\
               read (memory :> bytes64 (word_add a1 (word 8))) s = f1 /\
               read (memory :> bytes64 (word_add a1 (word 16))) s = x1 /\
               read (memory :> bytes64 (word_add a1 (word 24))) s = y1 /\
               read (memory :> bytes64 a2) s = o2 /\
               read (memory :> bytes64 (word_add a2 (word 8))) s = f2 /\
               read (memory :> bytes64 (word_add a2 (word 16))) s = x2 /\
               read (memory :> bytes64 (word_add a2 (word 24))) s = y2 /\
               read (memory :> bytes64 a3) s = o3 /\
               read (memory :> bytes64 (word_add a3 (word 8))) s = f3 /\
               read (memory :> bytes64 (word_add a3 (word 16))) s = x3 /\
               read (memory :> bytes64 (word_add a3 (word 24))) s = y3)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               C_RETURN s = (if f1 = x0 /\ f2 = y0 /\ x2 = x1 /\ y2 = y1 /\ f3 = f0 /\ x3 = o1 /\ y3 = o2 then word 1 else word 0) /\
               (f1 = x0 /\ f2 = y0 /\ x2 = x1 /\ y2 = y1 /\ f3 = f0 /\ x3 = o1 /\ y3 = o2
                ==> read (memory :> bytes64 (word_add sl (word (32 * val dest)))) s = o3 /\
                    read (memory :> bytes64 (word_add sl (word (32 * val dest + 8)))) s = o0 /\
                    read (memory :> bytes64 (word_add sl (word (32 * val dest + 16)))) s = x1 /\
                    read (memory :> bytes64 (word_add sl (word (32 * val dest + 24)))) s = y1))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_add sl (word (32 * val dest)),32);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MM_SUB2_PREFIX_TAC THEN ASM_CASES_TAC MM_SUB2_G6 THENL
   [MM_SUB2_PASS6_TAC THEN ASM_CASES_TAC `(y3:int64) = o2` THENL
     [MM_SUB2_PASS7_TAC THEN
      X86_STEPS_TAC MM_SUB2_LEAF_EXEC (60--63) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MM_SUB2_SHL5]) THEN
      X86_STEPS_TAC MM_SUB2_LEAF_EXEC (64--69) THEN
      MM_SUB2_POP_TAC 70 THEN MM_SUB2_POP_TAC 71 THEN MM_SUB2_POP_TAC 72 THEN
      SUBGOAL_THEN `val (word (32 * val (dest:int64)):int64) = 32 * val dest`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; MULT_CLAUSES])) THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        UNDISCH_TAC `val (dest:int64) < n` THEN UNDISCH_TAC `n < 2 EXP 58` THEN ARITH_TAC;
        ALL_TAC] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN MM_SUB2_FRAME_TAC;
      MM_SUB2_REFUSE7_TAC];
    MM_SUB2_REFUSE6_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The destination past the table: nothing but the stack frame is written.   *)
(* ------------------------------------------------------------------------- *)

let MM_SUB2_LEAF_OUTSIDE = prove
 (`!t sl n k0 k1 k2 k3 dest a0 a1 a2 a3
    o0 f0 x0 y0 o1 f1 x1 y1 o2 f2 x2 y2 o3 f3 x3 y3 pc stackpointer returnaddress.
     n < 2 EXP 58 /\ n <= val dest /\
     a0 = mm_sub2_ref t sl n k0 /\ a1 = mm_sub2_ref t sl n k1 /\
     a2 = mm_sub2_ref t sl n k2 /\ a3 = mm_sub2_ref t sl n k3 /\
     ALLPAIRS nonoverlapping
       [(word_sub stackpointer (word 16),24)]
       [(word pc,LENGTH mm_sub2_leaf_mc); (t,16); (a0,32); (a1,32); (a2,32); (a3,32)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mm_sub2_leaf_mc /\
               read RIP s = word pc /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [t; k0; k1; k2; k3; dest] s /\
               read (memory :> bytes64 t) s = sl /\
               read (memory :> bytes64 (word_add t (word 8))) s = word n /\
               read (memory :> bytes64 a0) s = o0 /\
               read (memory :> bytes64 (word_add a0 (word 8))) s = f0 /\
               read (memory :> bytes64 (word_add a0 (word 16))) s = x0 /\
               read (memory :> bytes64 (word_add a0 (word 24))) s = y0 /\
               read (memory :> bytes64 a1) s = o1 /\
               read (memory :> bytes64 (word_add a1 (word 8))) s = f1 /\
               read (memory :> bytes64 (word_add a1 (word 16))) s = x1 /\
               read (memory :> bytes64 (word_add a1 (word 24))) s = y1 /\
               read (memory :> bytes64 a2) s = o2 /\
               read (memory :> bytes64 (word_add a2 (word 8))) s = f2 /\
               read (memory :> bytes64 (word_add a2 (word 16))) s = x2 /\
               read (memory :> bytes64 (word_add a2 (word 24))) s = y2 /\
               read (memory :> bytes64 a3) s = o3 /\
               read (memory :> bytes64 (word_add a3 (word 8))) s = f3 /\
               read (memory :> bytes64 (word_add a3 (word 16))) s = x3 /\
               read (memory :> bytes64 (word_add a3 (word 24))) s = y3)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               C_RETURN s = (if f1 = x0 /\ f2 = y0 /\ x2 = x1 /\ y2 = y1 /\ f3 = f0 /\ x3 = o1 /\ y3 = o2 then word 2 else word 0))
          (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)])`,
  MM_SUB2_PREFIX_TAC THEN ASM_CASES_TAC MM_SUB2_G6 THENL
   [MM_SUB2_PASS6_TAC THEN ASM_CASES_TAC `(y3:int64) = o2` THENL
     [MM_SUB2_PASS7_TAC THEN
      SUBGOAL_THEN `~(val (dest:int64) < n)` ASSUME_TAC THENL
       [UNDISCH_TAC `n <= val (dest:int64)` THEN ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC MM_SUB2_LEAF_EXEC [60] THEN
      X86_STEPS_TAC MM_SUB2_LEAF_EXEC [61] THEN
      MM_SUB2_POP_TAC 62 THEN MM_SUB2_POP_TAC 63 THEN MM_SUB2_POP_TAC 64 THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN MM_SUB2_FRAME_TAC;
      MM_SUB2_REFUSE7_TAC];
    MM_SUB2_REFUSE6_TAC]);;
