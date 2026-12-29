module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadActionConversion

/-!
# Changing the natural recursor inside an expression

Supplying the missing zero level respects dependent substitution,
the arity witnesses used by projection, and the local definitions
bound by lets. Expressions from a component disjoint from the
natural signature are unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open InversionTransfer
open NatWeakHead (natRecName)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace NaturalExtension

local notation "φ" => natSmallTranslate

variable {x : Expr} {n : Name}

theorem name (away : n ≠ natRecName) (ls : List VLevel) :
    φ (.const n ls) = .const n ls := by
  simp [natSmallTranslate,away]

theorem syntax_action : HeadAction.Action φ where
  variableAt _ := rfl
  sort _ := rfl
  literal _ := rfl
  app _ _ := rfl
  lam _ _ := rfl
  pi _ _ := rfl
  letE _ _ _ := rfl
  project _ _ _ := rfl
  bound c ls := by simp only [natSmallTranslate]; split <;> trivial
  scope c ls U wf := by
    simp only [natSmallTranslate]
    split
    · exact List.forall_mem_singleton.mpr trivial
    exact wf
  level c ls us := by
    cases ls with
    | nil =>
      simp only [natSmallTranslate,List.map_nil]
      split <;> rfl
    | cons => simp [Expr.instL,natSmallTranslate]

theorem unchanged (absent : x.mentions [natRecName] = false) : φ x = x :=
  syntax_action.unchanged (fun ⦃_⦄ other => name other) absent

end NaturalExtension
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
