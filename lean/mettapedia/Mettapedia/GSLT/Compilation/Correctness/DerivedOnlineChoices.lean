module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlinePreference

/-!
# Selecting a receiving proof by its exact word

A permitted preference can be fulfilled without exposing either a
proof of admissibility or a comparison on such proofs at run time.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- Recording a checked word determines its block at the fixed
boundary. There is no need to compare proof terms. -/
theorem recover_block {e : Firing A} {b c : Output f e}
    (h : word b.val = word c.val) : b = c :=
  Subtype.ext (Live.injective _ _ h)

variable (f : State A → State B)

/-- Existence alone. A finite table has the effective resolver below. -/
noncomputable def abstractChoice (W : RelationAt A B) : Pick f := by
  classical
  exact fun xs ys e hint =>
    if h : ∃ b : Output f e, candidate W xs ys e b ∧ hint = some (word b.val) then
      some h.choose
    else if a : ∃ b : Output f e, candidate W xs ys e b then some a.choose else none

theorem general (W : RelationAt A B) : Resolver W (abstractChoice f W) where
  valid xs ys e hint b step := by
    unfold abstractChoice at step
    split at step
    · rename_i h; cases step; exact h.choose_spec.1
    · split at step
      · rename_i h; cases step; exact h.choose_spec
      · contradiction
  available xs ys e hint any := by
    unfold abstractChoice
    split
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  requested xs ys e b good := by
    unfold abstractChoice
    split
    · rename_i h
      exact congrArg some (recover_block (Option.some.inj h.choose_spec.2.symm))
    · rename_i h
      exact False.elim (h ⟨b,good,rfl⟩)

local instance : DecidableEq Event := eventEq

def resolve (w : Table A B) : Pick f :=
  fun xs ys e hint =>
    let options := responses w f xs ys e
    match options.find? (fun b => decide (hint = some (word b.val))) with
    | some b => some b
    | none => options.head?

theorem concrete (w : Table A B) : Resolver (allows w) (resolve f w) where
  valid xs ys e hint b step := by
    apply (responses_iff w f xs ys e b).mp
    unfold resolve at step
    dsimp only at step
    split at step
    · rename_i found
      cases step
      exact List.mem_of_find?_eq_some found
    · exact List.mem_of_mem_head? step
  available xs ys e hint any := by
    obtain ⟨b,ok⟩ := any
    have hit := (responses_iff w f xs ys e b).mpr ok
    unfold resolve
    dsimp only
    cases opts : responses w f xs ys e with
    | nil => rw [opts] at hit; cases hit
    | cons h t => split <;> exact ⟨_,rfl⟩
  requested xs ys e b good := by
    have hit := (responses_iff w f xs ys e b).mpr good
    unfold resolve
    dsimp only
    split
    · rename_i found
      have test := List.find?_some found
      have eq := of_decide_eq_true test
      exact congrArg some (recover_block (Option.some.inj eq.symm))
    · rename_i missing
      have false := List.find?_eq_none.mp missing b hit
      simp at false

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
