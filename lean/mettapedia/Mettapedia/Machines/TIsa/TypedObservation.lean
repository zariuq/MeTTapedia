module

public import Mettapedia.Machines.TIsa.EntryValidity
public import Mettapedia.Machines.TIsa.WordLiveness

/-!
# Admitted programs observe only their typed registers

A typing types some registers (`typed`). Runs of an admitted statement from two states that agree
on the registers its typing types, and on their storage (memory, capabilities, frame, allowance and
receipt), are observationally equal (`admitStmt_observes`): when one continues, both continue, in
states agreeing on the registers of the output typing; when one returns, both return with the same
status, the same payload and the same storage. The simulation is by induction on admission:

* an admitted instruction reads only typed registers (`admitInstr_inputs`) and changes the typing
  only at its destination (`admitInstr_frame`);
* a branch is decided by a register typed BOOL, and joining two typings types fewer registers;
* a statement admitted as always returning never continues (`admitStmt_returns`);
* a loop runs under the invariant typing admission computes (`fixpoint_closed`): it types no
  register its start leaves untyped, and the body's output types every register it types. The loop
  index stays typed: admission locks it in the body, and an admitted statement keeps the types of
  its locked registers (`admitStmt_locked`). Loops are not approximated by reading every register.

For an admitted program, runs from two states agreeing on the registers its entry typing types and
on their storage return with the same status, payload and storage (`program_observes`).

**The frame register.** The entry typing leaves `v0` untyped, so the result of an admitted program
does not depend on `v0`'s word (`frame_register_unread`): from a state and the same state with any
other word in `v0`, the runs return the same status, payload and storage, and each keeps its own
`v0` (`EntryValidity.frame_register_kept`).

The controls: a program returning `v0` is refused, and its payload is `v0`'s word; a counted loop is
admitted although register liveness (`WordLiveness.liveBefore`) counts `v0` as read before it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.TypedObservation

open SourceSyntax WordExecution WordLiveness TypeAdmission EntryValidity

/-- The registers a typing types. -/
def typed (typing : Typing) : Finset Reg := Finset.univ.filter fun register => typing register ≠ none

theorem mem_typed {typing : Typing} {register : Reg} : register ∈ typed typing ↔ typing register ≠ none := by
  unfold typed
  rw [Finset.mem_filter]
  exact ⟨fun member => member.2, fun typed => ⟨Finset.mem_univ _, typed⟩⟩

/-! ## Joins of typings -/

theorem join_self (a : Ty) : a.join a = a := by
  simp [Ty.join]

theorem joinTyping_same {left right : Typing} {register : Reg} (sameLeft : left register = right register) :
    joinTyping left right register = left register := by
  simp only [joinTyping, sameLeft]
  cases right register with
  | none => rfl
  | some a => simp [join_self]

theorem typed_join_left {left right : Typing} : typed (joinTyping left right) ⊆ typed left := by
  intro register member
  rw [mem_typed] at member ⊢
  intro untyped
  apply member
  simp [joinTyping, untyped]

theorem typed_join_right {left right : Typing} : typed (joinTyping left right) ⊆ typed right := by
  intro register member
  rw [mem_typed] at member ⊢
  intro untyped
  apply member
  cases known : left register <;> simp [joinTyping, known, untyped]

/-! ## Admitted instructions -/

/-- **An admitted instruction reads only typed registers.** -/
theorem admitInstr_inputs {decls : List RegionDecl} {locked : List Reg} {typing next : Typing} {code : Instr}
    (admitted : admitInstr decls locked typing code = some next) :
    ∀ register ∈ inputs code, typing register ≠ none := by
  intro register member untyped
  cases code with
  | immediate ty dst value => simp [inputs, Instruction.reads] at member
  | loadFrame ty dst slot => simp [inputs] at member
  | move ty dst source =>
      simp only [inputs, Instruction.reads, List.mem_singleton] at member
      subst member
      simp [admitInstr, untyped] at admitted
  | shift operation ty dst source amount =>
      simp only [inputs, Instruction.reads, List.mem_singleton] at member
      subst member
      simp [admitInstr, untyped] at admitted
  | extract ty dst source low width =>
      simp only [inputs, Instruction.reads, List.mem_singleton] at member
      subst member
      simp [admitInstr, untyped] at admitted
  | binary operation ty dst left right =>
      simp only [inputs, Instruction.reads, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · simp [admitInstr, untyped] at admitted
      · cases known : typing left <;> simp [admitInstr, untyped, known] at admitted
  | checked operation dst left right =>
      simp only [inputs, Instruction.reads, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp [admitInstr, untyped] at admitted
  | compare test ty dst left right =>
      cases right with
      | register other =>
          simp only [inputs, Instruction.reads, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl <;> simp [admitInstr, untyped] at admitted
      | immediate value =>
          simp only [inputs, Instruction.reads, List.mem_singleton] at member
          subst member
          simp [admitInstr, untyped] at admitted
  | select ty dst condition yes no =>
      simp only [inputs, Instruction.reads, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · simp [admitInstr, untyped] at admitted
      · simp [admitInstr, untyped] at admitted
      · cases known : typing yes <;> simp [admitInstr, untyped, known] at admitted
  | address region dst base index scale displacement =>
      simp only [inputs, Instruction.reads, List.mem_cons] at member
      rcases member with rfl | inIndex
      · simp [admitInstr, untyped] at admitted
      · cases index with
        | none => simp at inIndex
        | some other =>
            simp only [Option.toList_some, List.mem_singleton] at inIndex
            subst inIndex
            simp [admitInstr, untyped] at admitted
  | load ty width region dst base displacement =>
      simp only [inputs, Instruction.reads, List.mem_singleton] at member
      subst member
      simp [admitInstr, untyped] at admitted
  | store width region base displacement source =>
      simp only [inputs, Instruction.reads, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp [admitInstr, untyped] at admitted

/-- An admitted instruction keeps the typing, or types its destination. -/
theorem admitInstr_shape {decls : List RegionDecl} {locked : List Reg} {typing next : Typing} {code : Instr}
    (admitted : admitInstr decls locked typing code = some next) :
    (code.destination? = none ∧ next = typing) ∨
      ∃ destination t, code.destination? = some destination ∧
        next = Function.update typing destination (some t) := by
  cases code <;> simp only [admitInstr] at admitted <;> (repeat' split at admitted) <;>
    first
    | (cases admitted; done)
    | (cases admitted; first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl⟩)
    | (obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp admitted; exact .inr ⟨_, _, rfl, rfl⟩)

/-- **An admitted instruction changes the typing only at its destination.** -/
theorem admitInstr_frame {decls : List RegionDecl} {locked : List Reg} {typing next : Typing} {code : Instr}
    (admitted : admitInstr decls locked typing code = some next) (register : Reg)
    (other : code.destination? ≠ some register) : next register = typing register := by
  rcases admitInstr_shape admitted with ⟨_, rfl⟩ | ⟨destination, t, named, rfl⟩
  · rfl
  · apply Function.update_of_ne
    intro same
    subst same
    exact other named

/-! ## Statements admitted as returning, and locked registers -/

/-- **A statement admitted as always returning never continues.** -/
theorem admitStmt_returns (decls : List RegionDecl) :
    ∀ (statement : Stmt) (locked : List Reg) (typing output : Typing),
      admitStmt decls locked typing statement = some (output, true) →
        ∀ state, ∃ status payload after, execute state statement = .returned status payload after := by
  intro statement
  induction statement with
  | skip =>
    intro locked typing output admitted
    simp [admitStmt] at admitted
  | instruction code =>
    intro locked typing output admitted
    simp [admitStmt] at admitted
  | seq first second ihFirst ihSecond =>
    intro locked typing output admitted state
    simp only [admitStmt] at admitted
    split at admitted
    · cases admitted
    · rename_i middle one firstAdmitted
      split at admitted
      · cases admitted
      · rename_i final two secondAdmitted
        simp only [Option.some.injEq, Prod.mk.injEq, Bool.or_eq_true] at admitted
        obtain ⟨rfl, ended⟩ := admitted
        rw [execute_seq]
        rcases ended with rfl | rfl
        · obtain ⟨status, payload, after, ran⟩ := ihFirst locked typing middle firstAdmitted state
          rw [ran]
          exact ⟨status, payload, after, rfl⟩
        · cases ran : execute state first with
          | continuing reached => exact ihSecond locked middle final secondAdmitted reached
          | returned status payload after => exact ⟨status, payload, after, rfl⟩
  | branch condition yes no ihYes ihNo =>
    intro locked typing output admitted state
    simp only [admitStmt] at admitted
    split_ifs at admitted
    split at admitted
    · rename_i yesOutput one noOutput two yesAdmitted noAdmitted
      simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true] at admitted
      obtain ⟨_, rfl, rfl⟩ := admitted
      rw [execute_branch]
      split
      · exact ihYes locked typing yesOutput yesAdmitted state
      · split
        · exact ihNo locked typing noOutput noAdmitted state
        · exact ⟨_, _, _, rfl⟩
    · cases admitted
  | counted index bound cap body _ =>
    intro locked typing output admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted
    obtain ⟨_, _, found⟩ := Option.map_eq_some_iff.mp admitted
    simp at found
  | early index bound continuation cap body _ =>
    intro locked typing output admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted
    split at admitted
    · rename_i invariant _
      by_cases closed : invariant continuation = some .boolean <;> simp [closed] at admitted
    · cases admitted
  | ret outcome source =>
    intro locked typing output admitted state
    exact ⟨outcome, state.registers source, state, rfl⟩
  | fund units =>
    intro locked typing output admitted
    simp only [admitStmt] at admitted
    split_ifs at admitted
    simp at admitted

/-- The invariant of a loop keeps the type of a register every body keeps. -/
theorem fixpoint_keeps {admitBody : Typing → Option (Typing × Bool)} (register : Reg)
    (keeps : ∀ start after returns, admitBody start = some (after, returns) → after register = start register) :
    ∀ (fuel : ℕ) (start invariant : Typing), fixpoint admitBody fuel start = some invariant →
      invariant register = start register
  | 0, _, _, found => by cases found
  | fuel + 1, start, invariant, found => by
      simp only [fixpoint] at found
      split at found
      · cases found
      · rename_i after returns body
        split_ifs at found
        · cases found
          rfl
        · cases found
          rfl
        · rw [fixpoint_keeps register keeps fuel _ _ found]
          exact joinTyping_same (keeps start after returns body).symm

/-- **The invariant of a loop**: it types no register its start leaves untyped, and the body admitted
from it returns always or types every register the invariant types. -/
theorem fixpoint_closed {admitBody : Typing → Option (Typing × Bool)} :
    ∀ (fuel : ℕ) (start invariant : Typing), fixpoint admitBody fuel start = some invariant →
      typed invariant ⊆ typed start ∧
        ∃ after returns, admitBody invariant = some (after, returns) ∧
          (returns = true ∨ typed invariant ⊆ typed after)
  | 0, _, _, found => by cases found
  | fuel + 1, start, invariant, found => by
      simp only [fixpoint] at found
      split at found
      · cases found
      · rename_i after returns body
        split_ifs at found with ended same
        · cases found
          exact ⟨subset_rfl, after, returns, body, .inl ended⟩
        · cases found
          refine ⟨subset_rfl, after, returns, body, .inr fun register member => typed_join_right (left := start) ?_⟩
          rw [sameTyping_eq same]
          exact member
        · obtain ⟨shrinks, rest⟩ := fixpoint_closed fuel _ _ found
          exact ⟨shrinks.trans typed_join_left, rest⟩

/-- **An admitted statement keeps the types of its locked registers.** -/
theorem admitStmt_locked (decls : List RegionDecl) :
    ∀ (statement : Stmt) (locked : List Reg) (typing output : Typing) (returns : Bool),
      admitStmt decls locked typing statement = some (output, returns) →
        ∀ register ∈ locked, output register = typing register := by
  intro statement
  induction statement with
  | skip =>
    intro locked typing output returns admitted register _
    simp only [admitStmt, Option.some.injEq, Prod.mk.injEq] at admitted
    rw [admitted.1]
  | instruction code =>
    intro locked typing output returns admitted register member
    simp only [admitStmt] at admitted
    obtain ⟨next, admittedCode, found⟩ := Option.map_eq_some_iff.mp admitted
    simp only [Prod.mk.injEq] at found
    rw [← found.1]
    exact admitInstr_frame admittedCode register
      (fun named => admitInstr_unlocked admittedCode register named member)
  | seq first second ihFirst ihSecond =>
    intro locked typing output returns admitted register member
    simp only [admitStmt] at admitted
    split at admitted
    · cases admitted
    · rename_i middle one firstAdmitted
      split at admitted
      · cases admitted
      · rename_i final two secondAdmitted
        simp only [Option.some.injEq, Prod.mk.injEq] at admitted
        rw [← admitted.1, ihSecond locked middle final two secondAdmitted register member,
          ihFirst locked typing middle one firstAdmitted register member]
  | branch condition yes no ihYes ihNo =>
    intro locked typing output returns admitted register member
    simp only [admitStmt] at admitted
    split_ifs at admitted
    split at admitted
    · rename_i yesOutput one noOutput two yesAdmitted noAdmitted
      simp only [Option.some.injEq, Prod.mk.injEq] at admitted
      rw [← admitted.1]
      have yesKept := ihYes locked typing yesOutput one yesAdmitted register member
      have noKept := ihNo locked typing noOutput two noAdmitted register member
      split_ifs
      · exact noKept
      · exact yesKept
      · rw [joinTyping_same (yesKept.trans noKept.symm)]
        exact yesKept
    · cases admitted
  | counted index bound cap body ih =>
    intro locked typing output returns admitted register member
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    obtain ⟨invariant, found, named⟩ := Option.map_eq_some_iff.mp admitted
    simp only [Prod.mk.injEq] at named
    rw [← named.1, fixpoint_keeps register (fun start after bodyReturns bodyAdmitted =>
      ih _ start after bodyReturns bodyAdmitted register (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)))
      rounds _ _ found]
    apply Function.update_of_ne
    intro same
    exact refused (.inl (same ▸ member))
  | early index bound continuation cap body ih =>
    intro locked typing output returns admitted register member
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    split at admitted
    · rename_i invariant found
      split_ifs at admitted
      simp only [Option.some.injEq, Prod.mk.injEq] at admitted
      rw [← admitted.1, fixpoint_keeps register (fun start after bodyReturns bodyAdmitted =>
        ih _ start after bodyReturns bodyAdmitted register (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)))
        rounds _ _ found]
      apply Function.update_of_ne
      intro same
      exact refused (.inl (same ▸ member))
    · cases admitted
  | ret outcome source =>
    intro locked typing output returns admitted register _
    simp only [admitStmt] at admitted
    split_ifs at admitted
    simp only [Option.some.injEq, Prod.mk.injEq] at admitted
    rw [admitted.1]
  | fund units =>
    intro locked typing output returns admitted register _
    simp only [admitStmt] at admitted
    split_ifs at admitted
    simp only [Option.some.injEq, Prod.mk.injEq] at admitted
    rw [admitted.1]

/-! ## Observation -/

theorem observes_mono {small large : Finset Reg} {first second : Flow} (same : Observes large first second)
    (kept : small ⊆ large) : Observes small first second := by
  cases same with
  | continuing agrees => exact .continuing (agrees.mono kept)
  | returned storage => exact .returned storage

theorem observes_returned {live live' : Finset Reg} {first second : Flow} (same : Observes live first second)
    (ended : ∃ status payload after, first = .returned status payload after) : Observes live' first second := by
  obtain ⟨status, payload, after, rfl⟩ := ended
  cases same with
  | returned storage => exact .returned storage

theorem then_observes {inside outside : Finset Reg} {first second : Flow} (same : Observes inside first second)
    (next : State → Flow) (later : ∀ left right, Agree inside left right → Observes outside (next left) (next right)) :
    Observes outside (first.thenContinue next) (second.thenContinue next) := by
  cases same with
  | continuing related => exact later _ _ related
  | returned storage => exact .returned storage

theorem continueLoop_observes {head live : Finset Reg} {left right : State} (guard : Option Reg)
    (agrees : Agree head left right) (visible : live ⊆ head) (observed : ∀ register ∈ guard, register ∈ head)
    (action : State → Flow) (related : Observes live (action left) (action right)) :
    Observes live (continueLoop left guard action) (continueLoop right guard action) := by
  cases guard with
  | none => exact related
  | some register =>
    have equal := agrees.registers register (observed register (by simp))
    simp only [continueLoop, equal]
    split
    · exact related
    · split
      · exact .continuing (agrees.mono visible)
      · exact .returned agrees.toStorage

/-- **A loop whose body keeps agreement on a set of registers holding the index and the guard keeps
it.** -/
theorem loop_simulates {head : Finset Reg} (body : State → Flow) (index : Reg) (guard : Option Reg)
    (observed : ∀ register ∈ guard, register ∈ head) (advances : index ∈ head)
    (steps : ∀ left right, Agree head left right → Observes head (body left) (body right)) :
    ∀ (count : ℕ) (left right : State), Agree head left right →
      Observes head (loop body index guard count left) (loop body index guard count right) := by
  intro count
  induction count with
  | zero =>
    intro left right agrees
    rw [loop_zero, loop_zero]
    exact .continuing agrees
  | succ count ih =>
    intro left right agrees
    rw [loop_succ, loop_succ]
    apply continueLoop_observes guard agrees subset_rfl observed
    apply then_observes (steps left right agrees)
    intro left right reached
    apply continueLoop_observes guard reached subset_rfl observed
    rw [reached.registers index advances]
    exact ih _ _ ((reached.mono (Finset.erase_subset index head)).write _)

/-- The loop of an admitted counted or early-exit loop keeps agreement on the registers its invariant
types, from the entry of the loop on. -/
theorem admitted_loop_observes (decls : List RegionDecl) (locked : List Reg) (typing : Typing)
    (index bound : Reg) (guard : Option Reg) (body : Stmt) (invariant : Typing)
    (found : fixpoint (fun start => admitStmt decls (index :: bound :: locked) start body) rounds
      (Function.update typing index (some .u64)) = some invariant)
    (observed : ∀ register ∈ guard, register ∈ typed invariant)
    (ih : ∀ (typing output : Typing) (returns : Bool),
      admitStmt decls (index :: bound :: locked) typing body = some (output, returns) →
        ∀ left right, Agree (typed typing) left right →
          Observes (typed output) (execute left body) (execute right body))
    (count : ℕ) (left right : State) (same : Agree (typed typing) left right) :
    Observes (typed invariant) (loop (fun next => execute next body) index guard count (left.write index 0))
      (loop (fun next => execute next body) index guard count (right.write index 0)) := by
  obtain ⟨shrinks, after, bodyReturns, bodyAdmitted, closed⟩ := fixpoint_closed rounds _ _ found
  have indexTyped : index ∈ typed invariant := by
    rw [mem_typed, fixpoint_keeps index (fun start after' returns' admitted' =>
      admitStmt_locked decls body _ start after' returns' admitted' index List.mem_cons_self) rounds _ _ found]
    simp
  apply loop_simulates _ index guard observed indexTyped
  · intro left right agrees
    have observes := ih invariant after bodyReturns bodyAdmitted left right agrees
    rcases closed with ended | kept
    · subst ended
      exact observes_returned observes (admitStmt_returns decls body _ invariant after bodyAdmitted left)
    · exact observes_mono observes kept
  · apply Agree.mono _ shrinks
    apply Agree.write
    apply same.mono
    intro register member
    obtain ⟨apart, typedStart⟩ := Finset.mem_erase.mp member
    rw [mem_typed] at typedStart ⊢
    rwa [Function.update_of_ne apart] at typedStart

/-- **Typed simulation through admission.** Runs of an admitted statement from states agreeing on
the registers its typing types, and on their storage, are observationally equal: both continue in
states agreeing on the registers its output typing types, or both return with the same status,
payload and storage. -/
theorem admitStmt_observes (decls : List RegionDecl) :
    ∀ (statement : Stmt) (locked : List Reg) (typing output : Typing) (returns : Bool),
      admitStmt decls locked typing statement = some (output, returns) →
        ∀ left right, Agree (typed typing) left right →
          Observes (typed output) (execute left statement) (execute right statement) := by
  intro statement
  induction statement with
  | skip =>
    intro locked typing output returns admitted left right same
    simp only [admitStmt, Option.some.injEq, Prod.mk.injEq] at admitted
    obtain ⟨rfl, -⟩ := admitted
    exact .continuing same
  | instruction code =>
    intro locked typing output returns admitted left right same
    simp only [admitStmt] at admitted
    obtain ⟨next, admittedCode, found⟩ := Option.map_eq_some_iff.mp admitted
    simp only [Prod.mk.injEq] at found
    obtain ⟨rfl, -⟩ := found
    apply instruction_observes code (typed next) left right
    apply same.mono
    intro register member
    rcases Finset.mem_union.mp member with input | kept
    · exact mem_typed.mpr (admitInstr_inputs admittedCode register (List.mem_toFinset.mp input))
    · rw [mem_typed]
      cases named : code.destination? with
      | none =>
        rw [named] at kept
        rw [← admitInstr_frame admittedCode register (by rw [named]; simp)]
        exact mem_typed.mp kept
      | some destination =>
        rw [named] at kept
        obtain ⟨apart, typedOutput⟩ := Finset.mem_erase.mp kept
        rw [← admitInstr_frame admittedCode register (by
          rw [named]
          intro same
          exact apart (Option.some.inj same).symm)]
        exact mem_typed.mp typedOutput
  | seq first second ihFirst ihSecond =>
    intro locked typing output returns admitted left right same
    simp only [admitStmt] at admitted
    split at admitted
    · cases admitted
    · rename_i middle one firstAdmitted
      split at admitted
      · cases admitted
      · rename_i final two secondAdmitted
        simp only [Option.some.injEq, Prod.mk.injEq] at admitted
        obtain ⟨rfl, -⟩ := admitted
        rw [execute_seq, execute_seq]
        exact then_observes (ihFirst locked typing middle one firstAdmitted left right same) _
          fun left right agrees => ihSecond locked middle final two secondAdmitted left right agrees
  | branch condition yes no ihYes ihNo =>
    intro locked typing output returns admitted left right same
    simp only [admitStmt] at admitted
    split_ifs at admitted with untyped
    split at admitted
    · rename_i yesOutput one noOutput two yesAdmitted noAdmitted
      simp only [Option.some.injEq, Prod.mk.injEq] at admitted
      obtain ⟨rfl, -⟩ := admitted
      have flag : left.registers condition = right.registers condition := by
        apply same.registers condition
        rw [mem_typed, not_not.mp untyped]
        simp
      have yesObserves := ihYes locked typing yesOutput one yesAdmitted left right same
      have noObserves := ihNo locked typing noOutput two noAdmitted left right same
      have yesCase : Observes (typed (if one then noOutput else if two then yesOutput else joinTyping yesOutput noOutput))
          (execute left yes) (execute right yes) := by
        cases one
        · cases two
          · show Observes (typed (joinTyping yesOutput noOutput)) _ _
            exact observes_mono yesObserves typed_join_left
          · show Observes (typed yesOutput) _ _
            exact yesObserves
        · exact observes_returned yesObserves (admitStmt_returns decls yes locked typing yesOutput yesAdmitted left)
      have noCase : Observes (typed (if one then noOutput else if two then yesOutput else joinTyping yesOutput noOutput))
          (execute left no) (execute right no) := by
        cases one
        · cases two
          · show Observes (typed (joinTyping yesOutput noOutput)) _ _
            exact observes_mono noObserves typed_join_right
          · exact observes_returned noObserves (admitStmt_returns decls no locked typing noOutput noAdmitted left)
        · show Observes (typed noOutput) _ _
          exact noObserves
      rw [execute_branch, execute_branch, flag]
      by_cases isOne : right.registers condition = 1
      · rw [ite_eq_left isOne, ite_eq_left isOne]
        exact yesCase
      · rw [ite_eq_right isOne, ite_eq_right isOne]
        by_cases isZero : right.registers condition = 0
        · rw [ite_eq_left isZero, ite_eq_left isZero]
          exact noCase
        · rw [ite_eq_right isZero, ite_eq_right isZero]
          exact .returned same.toStorage
    · cases admitted
  | counted index bound cap body ih =>
    intro locked typing output returns admitted left right same
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    obtain ⟨invariant, found, named⟩ := Option.map_eq_some_iff.mp admitted
    simp only [Prod.mk.injEq] at named
    obtain ⟨rfl, -⟩ := named
    have integral : integerTyped typing bound := by
      by_contra untyped
      exact refused (.inr (.inl untyped))
    have bounded : left.registers bound = right.registers bound := by
      apply same.registers bound
      rw [mem_typed]
      rcases integral with known | known | known <;> simp [known]
    rw [execute_counted, execute_counted, bounded]
    split
    · exact .returned same.toStorage
    · exact admitted_loop_observes decls locked typing index bound none body invariant found (by simp)
        (fun typing output returns admitted => ih _ typing output returns admitted) _ left right same
  | early index bound continuation cap body ih =>
    intro locked typing output returns admitted left right same
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    split at admitted
    · rename_i invariant found
      split_ifs at admitted with guarded
      simp only [Option.some.injEq, Prod.mk.injEq] at admitted
      obtain ⟨rfl, -⟩ := admitted
      have integral : integerTyped typing bound := by
        by_contra untyped
        exact refused (.inr (.inl untyped))
      have bounded : left.registers bound = right.registers bound := by
        apply same.registers bound
        rw [mem_typed]
        rcases integral with known | known | known <;> simp [known]
      rw [execute_early, execute_early, bounded]
      split
      · exact .returned same.toStorage
      · refine admitted_loop_observes decls locked typing index bound (some continuation) body invariant found ?_
          (fun typing output returns admitted => ih _ typing output returns admitted) _ left right same
        intro register member
        simp only [Option.mem_def, Option.some.injEq] at member
        subst member
        rw [mem_typed, guarded]
        simp
    · cases admitted
  | ret outcome source =>
    intro locked typing output returns admitted left right same
    simp only [admitStmt] at admitted
    split_ifs at admitted with refused
    have read : left.registers source = right.registers source :=
      same.registers source (mem_typed.mpr fun untyped => refused (.inl untyped))
    rw [execute_ret, execute_ret, read]
    exact .returned same.toStorage
  | fund units =>
    intro locked typing output returns admitted left right same
    simp only [admitStmt] at admitted
    split_ifs at admitted
    simp only [Option.some.injEq, Prod.mk.injEq] at admitted
    obtain ⟨rfl, -⟩ := admitted
    simp only [execute, fund, same.budget, same.spent]
    split
    · exact .returned same.toStorage
    · exact .continuing ⟨⟨same.regions, same.frame, same.memory, rfl, rfl⟩, same.registers⟩

/-! ## Programs -/

/-- **An admitted program observes only its typed entry registers.** Runs from two states agreeing
on the registers its entry typing types, and on their storage, return with the same status, the same
payload and the same storage. -/
theorem program_observes (program : Program) (admitted : admitProgram program = true) (left right : State)
    (same : Agree (typed (entryTyping program)) left right) :
    ∃ status payload leftAfter rightAfter,
      execute left program.body = .returned status payload leftAfter ∧
        execute right program.body = .returned status payload rightAfter ∧ Storage leftAfter rightAfter := by
  simp only [admitProgram, Bool.and_eq_true] at admitted
  obtain ⟨_, body⟩ := admitted
  split at body
  · rename_i output found
    obtain ⟨status, payload, leftAfter, ran⟩ :=
      admitStmt_returns program.regions program.body [0] _ output found left
    have observed := admitStmt_observes program.regions program.body [0] _ output true found left right same
    rw [ran] at observed
    generalize ranRight : execute right program.body = rightFlow at observed
    cases observed with
    | returned storage => exact ⟨status, payload, leftAfter, _, ran, rfl, storage⟩
  · cases body

/-- **The result of an admitted program does not depend on `v0`'s word.** From a state and the same
state with any word in `v0`, the runs return the same status, the same payload and the same storage,
and each keeps its own `v0`. -/
theorem frame_register_unread (program : Program) (admitted : admitProgram program = true) (state : State)
    (word : Word) :
    ∃ status payload after after',
      execute state program.body = .returned status payload after ∧
        execute (state.write 0 word) program.body = .returned status payload after' ∧
        Storage after after' ∧ after.registers 0 = state.registers 0 ∧ after'.registers 0 = word := by
  have agrees : Agree (typed (entryTyping program)) state (state.write 0 word) := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun register member => ?_⟩
    have apart : register ≠ 0 := by
      intro same
      subst same
      exact mem_typed.mp member (by simp [entryTyping])
    simp [State.write, Function.update_of_ne apart]
  obtain ⟨status, payload, after, after', ran, ran', storage⟩ :=
    program_observes program admitted state (state.write 0 word) agrees
  refine ⟨status, payload, after, after', ran, ran', storage, ?_, ?_⟩
  · have kept := frame_register_kept program admitted state
    rw [ran] at kept
    exact kept
  · have kept := frame_register_kept program admitted (state.write 0 word)
    rw [ran'] at kept
    exact kept.trans (by simp [State.write])

namespace Controls

/-- A program returning the frame register. -/
def returnsFrame : Program := ⟨[], [], .ret .completed 0⟩

/-- **Reading `v0` is what admission refuses**: the program returning `v0` is not admitted, and its
payload is `v0`'s word. -/
theorem returnsFrame_refused :
    admitProgram returnsFrame = false ∧
      ∀ (state : State) (word : Word), ∃ after,
        execute (state.write 0 word) returnsFrame.body = .returned .completed word after := by
  refine ⟨by decide, fun state word => ⟨state.write 0 word, ?_⟩⟩
  rw [show returnsFrame.body = .ret .completed 0 from rfl, execute_ret]
  simp [State.write]

/-- A loop adding its indices below `v1` into `v2`, returning `v2`. -/
def sumBelow : Program :=
  ⟨[], [⟨1, .u64, 0⟩],
    .seq (.instruction (.immediate .u64 2 0))
      (.seq (.counted 3 1 8#32 (.instruction (.binary .add .u64 2 2 3))) (.ret .completed 2))⟩

/-- **A loop is admitted although liveness counts `v0` as read before it**, so its result does not
depend on `v0`'s word by `frame_register_unread`, which liveness alone does not give. -/
theorem sumBelow_admitted : admitProgram sumBelow = true ∧ (0 : Reg) ∈ liveBefore sumBelow.body ∅ := by
  decide

end Controls

end Mettapedia.Machines.TIsa.TypedObservation
