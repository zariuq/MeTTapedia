module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-!
# The configured depth guard at source entry

At an enabled limit, the source inspects the head of the pending
expression. A `metta` head produces a language diagnostic; an empty
expression has no head to inspect. A finished child bypasses the
inspection, and an unknown depth is not an unlimited run.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawStackDepth

open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Entry (Value)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

inductive Decision where
  | enter
  | overflow
  | emptyHeadAbort
  | unlocated
  deriving DecidableEq

def mettaHead : Value → Bool
  | .expression _ (.symbol "metta" :: _) => true
  | _ => false

def emptyHead : Value → Bool
  | .expression _ [] => true
  | _ => false

theorem empty_head_exact (instruction : Value) :
    emptyHead instruction = true ↔ ∃ status, instruction = .expression status [] := by
  constructor
  · intro empty
    cases instruction with
    | symbol | var | grounded => cases empty
    | expression status children =>
      cases children with
      | nil => exact ⟨status,rfl⟩
      | cons => cases empty
  · rintro ⟨_,rfl⟩
    rfl

theorem empty_head_not_metta {instruction : Value} (empty : emptyHead instruction = true) :
    mettaHead instruction = false := by
  obtain ⟨_,rfl⟩ := (empty_head_exact instruction).mp empty
  rfl

def atInstruction (maximum : Nat) (located : Option Nat) (pending : Bool) (instruction : Value) : Decision :=
  if pending && (mettaHead instruction || emptyHead instruction) && maximum != 0 then
    match located with
    | none => .unlocated
    | some depth =>
      if maximum ≤ depth then
        if mettaHead instruction then .overflow else .emptyHeadAbort
      else .enter
  else .enter

def diagnostic (instruction : Value) : Value :=
  .expression .active [.symbol "Error",instruction,.symbol "StackOverflow"]

theorem diagnostic_erases (instruction : Value) :
    (diagnostic instruction).erase = Atom.error instruction.erase (.symbol "StackOverflow") := by
  simp [diagnostic,Value.erase,Atom.error]

@[simp] theorem no_limit (located : Option Nat) (pending : Bool) (instruction : Value) :
    atInstruction 0 located pending instruction = .enter := by simp [atInstruction]

@[simp] theorem finished_bypasses_limit (maximum : Nat) (located : Option Nat) (instruction : Value) :
    atInstruction maximum located false instruction = .enter := rfl

theorem arithmetic_guard_exact (maximum depth : Nat) (pending : Bool) (instruction : Value) :
    atInstruction maximum (some depth) pending instruction = .overflow ↔
      pending = true ∧ mettaHead instruction = true ∧ 0 < maximum ∧ maximum ≤ depth := by
  cases pending <;> by_cases metta : mettaHead instruction = true <;> by_cases empty : emptyHead instruction = true <;>
    by_cases enabled : maximum = 0 <;> by_cases atLimit : maximum ≤ depth <;>
    simp [atInstruction,metta,empty,enabled,atLimit,Nat.pos_iff_ne_zero]

theorem empty_head_abort_exact (maximum depth : Nat) (pending : Bool) (instruction : Value) :
    atInstruction maximum (some depth) pending instruction = .emptyHeadAbort ↔
      pending = true ∧ emptyHead instruction = true ∧ 0 < maximum ∧ maximum ≤ depth := by
  by_cases empty : emptyHead instruction = true
  · have notMetta := empty_head_not_metta empty
    cases pending <;> by_cases enabled : maximum = 0 <;> by_cases atLimit : maximum ≤ depth <;>
      simp [atInstruction,empty,notMetta,enabled,atLimit,Nat.pos_iff_ne_zero]
  · cases pending <;> by_cases metta : mettaHead instruction = true <;>
      by_cases enabled : maximum = 0 <;> by_cases atLimit : maximum ≤ depth <;>
      simp [atInstruction,empty,metta,enabled,atLimit,Nat.pos_iff_ne_zero]

theorem unlocated_guard_exact (maximum : Nat) (pending : Bool) (instruction : Value) :
    atInstruction maximum none pending instruction = .unlocated ↔
      pending = true ∧ (mettaHead instruction || emptyHead instruction) = true ∧ 0 < maximum := by
  cases pending <;> by_cases inspects : (mettaHead instruction || emptyHead instruction) = true <;>
    by_cases enabled : maximum = 0 <;> simp [atInstruction,inspects,enabled,Nat.pos_iff_ne_zero]

theorem nonentry_requires_head_inspection {maximum : Nat} {located : Option Nat} {pending : Bool} {instruction : Value}
    (blocked : atInstruction maximum located pending instruction ≠ .enter) :
    (mettaHead instruction || emptyHead instruction) = true := by
  by_cases inspects : (mettaHead instruction || emptyHead instruction) = true
  · exact inspects
  · simp [atInstruction,inspects] at blocked

theorem overflow_requires_metta {maximum : Nat} {located : Option Nat} {pending : Bool} {instruction : Value}
    (overflow : atInstruction maximum located pending instruction = .overflow) :
    mettaHead instruction = true := by
  cases located with
  | none =>
    unfold atInstruction at overflow
    split at overflow <;> cases overflow
  | some depth => exact ((arithmetic_guard_exact maximum depth pending instruction).mp overflow).2.1

theorem metta_head_exact (instruction : Value) :
    mettaHead instruction = true ↔ ∃ status tail, instruction = .expression status (.symbol "metta" :: tail) := by
  constructor
  · intro reached
    cases instruction with
    | symbol | var | grounded => cases reached
    | expression status children =>
      cases children with
      | nil => cases reached
      | cons head tail =>
        cases head with
        | var | grounded | expression => cases reached
        | symbol name =>
          by_cases metta : name = "metta"
          · subst name
            exact ⟨status,tail,rfl⟩
          · simp [mettaHead,metta] at reached
  · rintro ⟨_,_,rfl⟩
    rfl

#print axioms arithmetic_guard_exact
#print axioms empty_head_abort_exact
#print axioms unlocated_guard_exact
#print axioms overflow_requires_metta
#print axioms diagnostic_erases
#print axioms metta_head_exact

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawStackDepth
