module

public import Mettapedia.Machines.TIsa.TypeAdmission
public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceTIsa

/-!
# The word programs of the store instructions are admitted

Each word program proved in the store-instruction development is admitted by
`TypeAdmission.admitStmt`, with `v0` locked, from the typing that its
readiness establishes:

* the frame transfer, for every number of slots, from its source and
  destination pointers (`transfer_admits`);
* the condition cursor, from its header pointer (`cursor_admits`);
* the installation of a choice frame, from the dispatch tag (`choice_admits`);
* the staged register dispatch, for every list of bank offsets, from the
  registers holding zero, one and the match (`dispatch_admits`).

Each readiness predicate implies its typing (`transfer_typed`,
`cursor_typed`, `dispatch_typed`), so admission's soundness covers every run
that these programs' theorems describe. Every pointer the programs use comes
from a capability: a frame load of a descriptor word, or an address formed
from one. The controls refuse the same steps written with `v0` as a pointer
or value, and with a bank pointer formed from an immediate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.WordProgramAdmission

open SourceSyntax WordExecution TypeAdmission

/-- The regions of the condition-frame and dispatch programs: the active frame or header
(region 0, writable), the reply tape (1), the saved frame (2) and the operand banks (3). -/
def decls : List RegionDecl :=
  [⟨.readWrite, 32, 8⟩, ⟨.readOnly, 0, 8⟩, ⟨.readOnly, 32, 8⟩, ⟨.readOnly, 32, 8⟩]

theorem Ty.join_self (ty : Ty) : ty.join ty = ty := by
  simp [Ty.join]

theorem joinTyping_self (typing : Typing) : joinTyping typing typing = typing := by
  funext register
  cases found : typing register <;> simp [joinTyping, found, Ty.join_self]

/-! ## The frame transfer -/

section Transfer

open WordFrameTransfer.TIsa

/-- The frame transfer's typing: the source and destination pointers. -/
def transferTyping : Typing := fun r =>
  if r = sourceReg then some (.pointer sourceRegion)
  else if r = targetReg then some (.pointer targetRegion) else none

private theorem code_admits {slots : Nat} :
    ∀ (fields : List (Fin slots)) (typing : Typing),
      typing sourceReg = some (.pointer sourceRegion) → typing targetReg = some (.pointer targetRegion) →
      Admits decls typing (code fields)
  | [], typing, _, _ => ⟨typing, rfl⟩
  | slot :: rest, typing, source, target => by
    have load : admitInstr decls [0] typing
        (.load .u64 .word64 sourceRegion scratch sourceReg (BitVec.ofNat 32 (WordRegion.offset slot))) =
          some (Function.update typing scratch (some .u64)) := by
      simp only [admitInstr, source]
      rfl
    have store : admitInstr decls [0] (Function.update typing scratch (some .u64))
        (.store .word64 targetRegion targetReg (BitVec.ofNat 32 (WordRegion.offset slot)) scratch) =
          some (Function.update typing scratch (some .u64)) := by
      have kept : Function.update typing scratch (some .u64) targetReg = some (.pointer targetRegion) := by
        rw [Function.update_of_ne (by decide)]
        exact target
      simp only [admitInstr, kept]
      rfl
    obtain ⟨output, admitted⟩ := code_admits rest (Function.update typing scratch (some .u64))
      (by rw [Function.update_of_ne (by decide)]; exact source)
      (by rw [Function.update_of_ne (by decide)]; exact target)
    exact ⟨output, admitStmt_seq (admitStmt_seq (admitStmt_instruction load) (admitStmt_instruction store))
      admitted⟩

/-- **The frame transfer is admitted**, for every number of slots. -/
theorem transfer_admits (slots : Nat) : Admits decls transferTyping (program slots) :=
  code_admits _ _ rfl rfl

/-- A ready frame transfer satisfies its typing. -/
theorem transfer_typed {slots : Nat} {layout : WordFrameTransfer.Layout slots}
    {words : WordFrameTransfer.Words slots} {state : WordExecution.State}
    (ready : Ready layout words state) : Inv transferTyping state := by
  intro register ty typed
  by_cases isSource : register = sourceReg
  · subst isSource
    simp only [transferTyping, ↓reduceIte, Option.some.injEq] at typed
    subst typed
    simp only [Ty.Holds, ready.source, ← ready.sourceBase]
    omega
  · by_cases isTarget : register = targetReg
    · subst isTarget
      simp only [transferTyping, show targetReg ≠ sourceReg by decide, ↓reduceIte,
        Option.some.injEq] at typed
      subst typed
      simp only [Ty.Holds, ready.target, ← ready.targetBase]
      omega
    · simp [transferTyping, isSource, isTarget] at typed

end Transfer

/-! ## The condition cursor -/

section Cursor

open ConditionCursorProgram

/-- The cursor's typing: the header pointer. -/
def cursorTyping : Typing := fun r => if r = headerReg then some (.pointer headerRegion) else none

/-- **The condition cursor is admitted.** -/
theorem cursor_admits : Admits decls cursorTyping program :=
  (admits_iff _ _ _).mp (by decide)

/-- A ready cursor satisfies its typing. -/
theorem cursor_typed {words : List Word} {pos : Nat} {state : WordExecution.State}
    (ready : Ready words pos state) : Inv cursorTyping state := by
  intro register ty typed
  by_cases isHeader : register = headerReg
  · subst isHeader
    simp only [cursorTyping, ↓reduceIte, Option.some.injEq] at typed
    subst typed
    simp only [Ty.Holds, ready.pointer]
    omega
  · simp [cursorTyping, isHeader] at typed

end Cursor

/-! ## Installing a choice frame -/

/-- The choice program's typing: the dispatch tag in `v11`. -/
def choiceTyping : Typing := fun r => if r = 11 then some .u64 else none

/-- **The installation of a choice frame is admitted.** -/
theorem choice_admits : Admits decls choiceTyping RegisterChoiceFrame.TIsa.program :=
  (admits_iff _ _ _).mp (by decide)

theorem choice_typed (state : WordExecution.State) : Inv choiceTyping state := by
  intro register ty typed
  by_cases isTag : register = 11
  · subst isTag
    simp only [choiceTyping, ↓reduceIte, Option.some.injEq] at typed
    subst typed
    exact True.intro
  · simp [choiceTyping, isTag] at typed

/-! ## The staged register dispatch -/

section Dispatch

open WordDecisionProgram

/-- **A decision tree is admitted** whenever its inputs are typed and none is the comparison
scratch: it writes a BOOL scratch and a `U64` tag, and keeps every other register's type. -/
theorem tisa_admits (decls : List RegionDecl) (locked : List Reg) (free : scratch ∉ locked)
    (tagFree : destination ∉ locked) :
    ∀ (tree : NativeDecisions.Tree) (typing : Typing),
      (∀ r ∈ tree.reads, wire r ≠ scratch ∧ typing (wire r) ≠ none) →
      ∃ output, admitStmt decls locked typing (tisa tree) = some (output, false) ∧
        output destination = some .u64 ∧ ∀ r, r ≠ scratch → r ≠ destination → output r = typing r
  | .leaf tag, typing, _ => by
    refine ⟨Function.update typing destination (some .u64), ?_, by simp,
      fun r _ other => Function.update_of_ne other _ _⟩
    apply admitStmt_instruction
    simp only [admitInstr, tagFree, ↓reduceIte, valueType]
    rfl
  | .test condition left right yes no, typing, inputs => by
    have leftIn := inputs left (by simp [NativeDecisions.Tree.reads])
    have rightIn := inputs right (by simp [NativeDecisions.Tree.reads])
    have compared : admitInstr decls locked typing
        (.compare condition .u64 scratch (wire left) (.register (wire right))) =
          some (Function.update typing scratch (some .boolean)) := by
      simp only [admitInstr, free, leftIn.2, rightIn.2, false_or, ↓reduceIte]
    have below : ∀ subtree : NativeDecisions.Tree, (∀ r ∈ subtree.reads, r ∈ (NativeDecisions.Tree.test
        condition left right yes no).reads) → ∀ r ∈ subtree.reads,
          wire r ≠ scratch ∧ Function.update typing scratch (some .boolean) (wire r) ≠ none := by
      intro subtree inside r member
      obtain ⟨apart, typed⟩ := inputs r (inside r member)
      exact ⟨apart, by rw [Function.update_of_ne apart]; exact typed⟩
    obtain ⟨outYes, admittedYes, tagYes, keepYes⟩ := tisa_admits decls locked free tagFree yes _
      (below yes (fun r member => by simp [NativeDecisions.Tree.reads, member]))
    obtain ⟨outNo, admittedNo, tagNo, keepNo⟩ := tisa_admits decls locked free tagFree no _
      (below no (fun r member => by simp [NativeDecisions.Tree.reads, member]))
    refine ⟨joinTyping outYes outNo, ?_, ?_, ?_⟩
    · apply admitStmt_seq (admitStmt_instruction compared)
      simp only [admitStmt, Function.update_self, ne_eq, not_true_eq_false, ↓reduceIte, admittedYes,
        admittedNo, Bool.false_eq_true, Bool.and_self]
    · simp [joinTyping, tagYes, tagNo, Ty.join_self]
    · intro r apart other
      have same : outYes r = typing r := (keepYes r apart other).trans (Function.update_of_ne apart _ _)
      have same' : outNo r = typing r := (keepNo r apart other).trans (Function.update_of_ne apart _ _)
      cases found : typing r <;> simp [joinTyping, same, same', found, Ty.join_self]

/-- The dispatch's typing: the constants one and zero in `v1` and `v4`, and the match in `v9`. -/
def dispatchTyping : Typing := fun r => if r = 1 ∨ r = 4 ∨ r = 9 then some .u64 else none

private theorem stage_admits (offset : Nat) (rest : Stmt) (typing : Typing)
    (one : typing 1 = some .u64) (zero : typing 4 = some .u64) (seed : typing 9 = some .u64)
    (later : ∀ next : Typing, next 1 = some .u64 → next 4 = some .u64 → next 9 = some .u64 →
      Admits decls next rest) :
    Admits decls typing (RegisterPlan.TIsa.stage offset rest) := by
  -- the bank pointer: a descriptor word, then an address in its region
  have framed : admitInstr decls [0] typing
      (.loadFrame .pointer 3 (FrameWords.pointerSlot RegisterDispatch.TIsa.operandRegion)) =
        some (Function.update typing 3 (some (.pointer 3))) := rfl
  have counted : admitInstr decls [0] (Function.update typing 3 (some (.pointer 3)))
      (.immediate .u64 6 (BitVec.ofNat 64 offset)) =
        some (Function.update (Function.update typing 3 (some (.pointer 3))) 6 (some .u64)) := by
    simp only [admitInstr, valueType]
    rfl
  have addressed : admitInstr decls [0]
      (Function.update (Function.update typing 3 (some (.pointer 3))) 6 (some .u64))
      (.address RegisterDispatch.TIsa.operandRegion 3 3 (some 6) 0 0) =
        some (Function.update (Function.update (Function.update typing 3 (some (.pointer 3))) 6
          (some .u64)) 3 (some (.pointer 3))) := rfl
  have pointer := admitStmt_seq (admitStmt_instruction framed)
    (admitStmt_seq (admitStmt_instruction counted) (admitStmt_instruction addressed))
  -- the operand loads
  generalize hBank : Function.update (Function.update (Function.update typing 3 (some (.pointer 3))) 6
    (some .u64)) 3 (some (.pointer 3)) = bank at pointer
  have bankPointer : bank 3 = some (.pointer 3) := by rw [← hBank]; rfl
  have bankOne : bank 1 = some .u64 := by rw [← hBank]; simpa using one
  have bankZero : bank 4 = some .u64 := by rw [← hBank]; simpa using zero
  have bankSeed : bank 9 = some .u64 := by rw [← hBank]; simpa using seed
  have loadAt (t : Typing) (target : Reg) (slot : Fin 4) (base : t 3 = some (.pointer 3))
      (unlocked : target ∉ [(0 : Reg)]) :
      admitInstr decls [0] t (.load .u64 .word64 RegisterDispatch.TIsa.operandRegion target 3
        (BitVec.ofNat 32 (WordRegion.offset slot))) = some (Function.update t target (some .u64)) := by
    simp only [admitInstr, unlocked, base]
    rfl
  let l1 := Function.update bank 7 (some .u64)
  let l2 := Function.update l1 8 (some .u64)
  let l3 := Function.update l2 10 (some .u64)
  let l4 := Function.update l3 2 (some .u64)
  have operands : admitStmt decls [0] bank RegisterDispatch.TIsa.operands = some (l4, false) :=
    admitStmt_seq (admitStmt_instruction (loadAt bank 7 0 bankPointer (by decide)))
      (admitStmt_seq (admitStmt_instruction (loadAt l1 8 1 (by simpa [l1] using bankPointer) (by decide)))
        (admitStmt_seq (admitStmt_instruction (loadAt l2 10 2 (by simpa [l2, l1] using bankPointer) (by decide)))
          (admitStmt_instruction (loadAt l3 2 3 (by simpa [l3, l2, l1] using bankPointer) (by decide)))))
  -- the decision tree
  have inputs : ∀ r ∈ RegisterDispatch.tree.reads, wire r ≠ scratch ∧ l4 (wire r) ≠ none := by
    intro r member
    refine ⟨readable_scratch RegisterDispatch.readable r member, ?_⟩
    rcases RegisterDispatch.reads r member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show wire 0 = 4 by decide]; simp [l4, l3, l2, l1, bankZero]
    · rw [show wire 1 = 1 by decide]; simp [l4, l3, l2, l1, bankOne]
    · rw [show wire 2 = 2 by decide]; simp [l4]
    · rw [show wire 7 = 7 by decide]; simp [l4, l3, l2, l1]
    · rw [show wire 8 = 8 by decide]; simp [l4, l3, l2]
    · rw [show wire 9 = 9 by decide]; simp [l4, l3, l2, l1, bankSeed]
    · rw [show wire 10 = 10 by decide]; simp [l4, l3]
  obtain ⟨decided, decides, tag, kept⟩ := tisa_admits decls [0] (by decide) (by decide)
    RegisterDispatch.tree l4 inputs
  have dispatch := admitStmt_seq operands decides
  -- the advance test and the branch
  have tested : admitInstr decls [0] decided (.compare .equal .u64 5 11 (.immediate 3)) =
      some (Function.update decided 5 (some .boolean)) := by
    have tagged : decided 11 = some .u64 := tag
    simp [admitInstr, tagged]
  have moved : admitInstr decls [0] (Function.update decided 5 (some .boolean)) (.move .u64 9 10) =
      some (Function.update (Function.update decided 5 (some .boolean)) 9 (some .u64)) := by
    have reply : Function.update decided 5 (some .boolean) 10 = some .u64 := by
      rw [Function.update_of_ne (by decide), kept 10 (by decide) (by decide)]
      simp [l4, l3]
    simp only [admitInstr, reply]
    rfl
  have keptAt (r : Reg) (notScratch : r ≠ 5) (notTag : r ≠ 11) (notLoaded : r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 10 ∧ r ≠ 2) :
      Function.update decided 5 (some .boolean) r = bank r := by
    rw [Function.update_of_ne notScratch, kept r notScratch notTag]
    simp [l4, l3, l2, l1, notLoaded.1, notLoaded.2.1, notLoaded.2.2.1, notLoaded.2.2.2]
  obtain ⟨afterRest, restAdmitted⟩ := later (Function.update (Function.update decided 5 (some .boolean)) 9
      (some .u64))
    (by rw [Function.update_of_ne (by decide), keptAt 1 (by decide) (by decide) (by decide)]; exact bankOne)
    (by rw [Function.update_of_ne (by decide), keptAt 4 (by decide) (by decide) (by decide)]; exact bankZero)
    (by simp)
  have yes := admitStmt_seq (admitStmt_instruction moved) restAdmitted
  have branch : admitStmt decls [0] (Function.update decided 5 (some .boolean))
      (.branch 5 (.seq RegisterPlan.TIsa.moveReply rest) .skip) =
        some (joinTyping afterRest (Function.update decided 5 (some .boolean)), false) := by
    simp only [admitStmt, Function.update_self, ne_eq, not_true_eq_false, ↓reduceIte,
      RegisterPlan.TIsa.moveReply] at yes ⊢
    rw [yes]
    rfl
  exact ⟨_, admitStmt_seq pointer (admitStmt_seq dispatch
    (admitStmt_seq (admitStmt_instruction tested) branch))⟩

private theorem emit_admits :
    ∀ (offsets : List Nat) (typing : Typing), typing 1 = some .u64 → typing 4 = some .u64 →
      typing 9 = some .u64 → Admits decls typing (RegisterPlan.TIsa.emit offsets)
  | [], typing, _, _, _ => ⟨typing, rfl⟩
  | offset :: rest, typing, one, zero, seed =>
    stage_admits offset _ typing one zero seed fun next one' zero' seed' =>
      emit_admits rest next one' zero' seed'

/-- **The staged register dispatch is admitted**, for every list of bank offsets. -/
theorem dispatch_admits (offsets : List Nat) : Admits decls dispatchTyping (RegisterPlan.TIsa.emit offsets) :=
  emit_admits offsets _ rfl rfl rfl

/-- The dispatch's typing holds of every state: its three registers are `U64`. -/
theorem dispatch_typed (state : WordExecution.State) : Inv dispatchTyping state := by
  intro register ty typed
  simp only [dispatchTyping] at typed
  split_ifs at typed
  cases typed
  exact True.intro

end Dispatch

namespace Controls

/-- With `v0` locked and untyped, the old steps are refused: a store through `v0` as the
destination pointer, writing a pointer into `v0`, a comparison reading `v0`, and a load through
a bank pointer formed from an immediate. -/
theorem frame_register_refused :
    (admitInstr decls [0] (Function.update transferTyping 10 (some .u64))
      (.store .word64 0 0 0 10)).isNone = true ∧
    (admitInstr decls [0] transferTyping (.immediate .u64 0 4096)).isNone = true ∧
    (admitInstr decls [0] dispatchTyping (.compare .equal .u64 5 8 (.register 0))).isNone = true ∧
    (admitStmt decls [0] dispatchTyping
      (.seq (.instruction (.immediate .u64 3 4096))
        (.instruction (.load .u64 .word64 3 7 3 0)))).isNone = true := by
  decide

end Controls

end Mettapedia.Machines.TIsa.StoreInstructions.WordProgramAdmission
