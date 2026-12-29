module

public import Mettapedia.OSLF.Syntax.JudgmentPredicates
public import Mettapedia.OSLF.Syntax.RuleInhabitation

/-!
# Deciding uniform stability of closed negative queries

A finite catalogue decides whether every sort has a closed term.
Equivalently, at any fixed closed subject and template it decides
whether present absence suffices for native negation for every
substitution-stable judgment on the ports.

The decision is uniform over relations. Failure leaves room to prove
stability for a particular relation by a more specific argument.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.JudgmentPredicates

open _root_.CategoryTheory
open FieldScopes.Inhabitation ContextualRootEvents.Inhabitation

variable {S : Signature} [DecidableEq S.Srt] (C : Catalogue S)

def allGround : Bool :=
  C.sorts.all fun s => (term C [] s).isSome

theorem allGround_iff :
    allGround C ↔ ∀ s : S.Srt, Nonempty (Term S [] s) := by
  rw [allGround, List.all_eq_true]
  constructor
  · intro test s
    exact (term_exact C [] s).mp (test s (C.covers s))
  · intro available s _
    exact (term_exact C [] s).mpr (available s)

theorem allGround_exclusion_iff {s : S.Srt} {ports : List (MetaArity S)}
    (q : Template (BindingCloneAlgebra.terms S) s ports) (x : Term S [] s) :
    allGround C ↔
      ∀ rel : Relation (BindingCloneAlgebra.terms S) ports,
        x ∉ (holds q rel).obj (stage (BindingCloneAlgebra.terms S) []) →
        x ∈ (holds q rel ⇨ ⊥).obj (stage (BindingCloneAlgebra.terms S) []) := by
  refine (allGround_iff C).trans (Iff.trans ?_ (closed_exclusion_iff q x).symm)
  change (∀ t : S.Srt, Nonempty (Term S [] t)) ↔ ∀ t : S.Srt, ¬ ¬ Nonempty (Term S [] t)
  constructor
  · exact fun available t missing => missing (available t)
  · intro available t
    cases checked : term C [] t with
    | none =>
      exact False.elim (available t fun ready => by
        have present := (term_exact C [] t).mpr ready
        simp only [checked, Option.isSome_none, Bool.false_eq_true] at present)
    | some value => exact ⟨value⟩

/-- A failing uniform test returns a particular missing sort. -/
def missingSort : Option S.Srt := C.sorts.find? fun s => (term C [] s).isNone

theorem missingSort_sound {s : S.Srt} (picked : missingSort C = some s) :
    ¬ Nonempty (Term S [] s) := by
  have absent := List.find?_some picked
  intro ready
  obtain ⟨_, witness⟩ := Option.isSome_iff_exists.mp ((term_exact C [] s).mpr ready)
  simp [witness] at absent

theorem missingSort_complete : missingSort C = none ↔ allGround C := by
  rw [missingSort, List.find?_eq_none, allGround, List.all_eq_true]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  cases term C [] s <;> simp

end Mettapedia.OSLF.Binding.JudgmentPredicates
