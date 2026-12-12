module

public import Mettapedia.Languages.Lean.TypedConversion
public import Mettapedia.Logic.Relation.FibredConversion

/-!
# Lean's definitional equality is a fibred conversion

Lean's judgment has no frames. Every congruence is a law: `appDF` is the dependent position (its
conclusion lies at `B.inst a`, with `f' a'` placed there), and `defeqDF` is transport, reading
the relation at the universe. Every law relates two judgments in one context at one type, so the
guarded conversion keeps the sort, a context and a type (`keeps_sort`).

A frameless guarded declaration that keeps sorts is the erasure of the fibred declaration it
induces on its formed carrier (`Fibred.inducedErasure`). At a context and a type, the formed
judgments are Lean's well-typed terms (`formedAt_iff`), and definitional equality there is the
induced conversion at that sort (`isDefEq_iff_fibred`). That conversion is reflexive on every
formed term and never leaves its sort.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Languages.Lean.FibredTypedConversion

open Lean4Lean
open Mettapedia.Languages.Lean.TypedConversion (Typed noFrames declaration isDefEq_iff hasType_iff)
open Mettapedia.Logic.Relation.Fibred (Conversion FormedAt induced induced_bridge)
open Mettapedia.Logic.Relation.Guarded (GuardedConversion Formed)

/-- The sort of a judgment: its context and its type. -/
def sortOf (x : Typed) : List VExpr × VExpr := (x.1, x.2.2)

theorem noFrames_isEmpty : IsEmpty noFrames.Frame := ⟨fun f => f.elim⟩

variable (env : VEnv) (U : Nat)

/-- **Lean's conversion keeps the sort**: it relates two judgments only in one context, at one
type. -/
theorem keeps_sort {a b : Typed} (related : GuardedConversion (declaration env U) a b) :
    sortOf a = sortOf b := by
  refine Mettapedia.Logic.Relation.Guarded.least (D := declaration env U)
    (R := fun a b => sortOf a = sortOf b) ?_ ?_ ?_ ?_ related
  · intro a b same
    exact same.symm
  · intro a b c first second
    exact first.trans second
  · intro a b holds
    cases holds <;> rfl
  · intro f
    exact f.elim

/-- At a context and a type, the formed judgments are the well-typed terms. -/
theorem formedAt_iff {Γ : List VExpr} {e A : VExpr} :
    Formed (declaration env U) (Γ, e, A) ↔ env.HasType U Γ e A :=
  (hasType_iff env U).symm

/-- **Lean's definitional equality is a fibred conversion**: at a context and a type, it is the
conversion of the fibred declaration its laws induce on its formed terms. -/
theorem isDefEq_iff_fibred {Γ : List VExpr} {e e' A : VExpr}
    (typed : Formed (declaration env U) (Γ, e, A)) (typed' : Formed (declaration env U) (Γ, e', A)) :
    env.IsDefEq U Γ e e' A ↔
      Conversion (induced (declaration env U) sortOf) (Γ, A)
        (⟨(Γ, e, A), rfl, typed⟩ : FormedAt (declaration env U) sortOf (Γ, A))
        ⟨(Γ, e', A), rfl, typed'⟩ :=
  (isDefEq_iff env U).trans
    (induced_bridge (declaration env U) sortOf noFrames_isEmpty (keeps_sort env U)
      (i := (Γ, A)) (x := ⟨(Γ, e, A), rfl, typed⟩) (y := ⟨(Γ, e', A), rfl, typed'⟩))

/-- **No partiality**: every well-typed term is converted to itself at its sort, in the fibred
conversion. -/
theorem fibred_refl {Γ : List VExpr} {e A : VExpr} (typed : Formed (declaration env U) (Γ, e, A)) :
    Conversion (induced (declaration env U) sortOf) (Γ, A)
      (⟨(Γ, e, A), rfl, typed⟩ : FormedAt (declaration env U) sortOf (Γ, A))
      ⟨(Γ, e, A), rfl, typed⟩ :=
  Mettapedia.Logic.Relation.Fibred.refl _

/-! ## Axiom audit -/

#print axioms keeps_sort
#print axioms isDefEq_iff_fibred
#print axioms fibred_refl

end Mettapedia.Languages.Lean.FibredTypedConversion
