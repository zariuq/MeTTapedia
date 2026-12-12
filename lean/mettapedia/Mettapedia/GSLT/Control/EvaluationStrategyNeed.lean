module

public import Mettapedia.GSLT.Control.EvaluationDeclarations
public import Mettapedia.Logic.Relation.StrategyNeed

/-!
# An evaluation declaration is a strategy of the unrestricted step

A presentation's rewrites contract redexes at the root. Its unrestricted step contracts at the
root or inside any argument of any constructor (`Declaration.Compatible`). This is the reference:
it is nondeterministic, and its choice points are which position contracts and which rule
occurrence fires there.

An evaluation declaration (`(evaluation (values …) (strict C I …) …)`) elaborates the same
contraction to rules guarded by readiness and by the licensed positions (`Declaration.Lowered`).
Every elaborated step is a step of the unrestricted relation (`Declaration.lowered_isStrategy`):
the declaration decides where the step contracts, and it keeps every rule that applies there. So a
declaration is a strategy in the sense of `Logic.Relation.StrategyNeed`, and whether it is needed
is a question about an observer.

`compatible_iff` and `isNormal_compatible` compute the unrestricted step on the term structure.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.Control

namespace Declaration

open Mettapedia.Logic.Relation (IsNormal)
open Mettapedia.Logic.Relation.StrategyNeed (IsStrategy)

variable {V : TermView}

/-- **The unrestricted step of a root contraction**: contract at the root, or inside any argument
of any constructor. -/
inductive Compatible (contract : V.Term → V.Term → Prop) : V.Term → V.Term → Prop
  | root {r r' : V.Term} : contract r r' → Compatible contract r r'
  | argument {c : V.Con} {args : List V.Term} {q : Nat} {x y : V.Term} :
      args[q]? = some x → Compatible contract x y →
        Compatible contract (V.build c args) (V.build c (args.set q y))

/-- One unrestricted step is a root contraction, or a step inside one argument. -/
theorem compatible_iff {contract : V.Term → V.Term → Prop} {t t' : V.Term} :
    Compatible contract t t' ↔
      contract t t' ∨ ∃ (c : V.Con) (args : List V.Term) (q : Nat) (x y : V.Term),
        V.view t = some (c, args) ∧ args[q]? = some x ∧ Compatible contract x y ∧
          t' = V.build c (args.set q y) := by
  constructor
  · intro moves
    cases moves with
    | root contracts => exact .inl contracts
    | argument at' inner => exact .inr ⟨_, _, _, _, _, V.view_build _ _, at', inner, rfl⟩
  · rintro (contracts | ⟨c, args, q, x, y, viewed, at', inner, rfl⟩)
    · exact .root contracts
    · rw [← V.build_view viewed]
      exact .argument at' inner

/-- A term no root contraction rewrites, whose arguments are normal, is normal. -/
theorem isNormal_compatible {contract : V.Term → V.Term → Prop} {t : V.Term}
    (noRoot : ∀ t', ¬ contract t t')
    (normalArgs : ∀ c args, V.view t = some (c, args) → ∀ x ∈ args, IsNormal (Compatible contract) x) :
    IsNormal (Compatible contract) t := by
  intro t' moves
  rcases compatible_iff.mp moves with contracts | ⟨c, args, q, x, y, viewed, at', inner, -⟩
  · exact noRoot t' contracts
  · exact normalArgs c args viewed x (List.mem_of_getElem? at') y inner

variable [DecidableEq V.Con]

/-- **An evaluation declaration is a strategy of the unrestricted step.** Each elaborated step
contracts a ready redex at a licensed position, which the unrestricted step also does. -/
theorem lowered_isStrategy (d : Declaration V) (contract : V.Term → V.Term → Prop) :
    IsStrategy (Lowered d contract) (Compatible contract) := by
  intro t t' moves
  induction moves with
  | rule _ contracts => exact .root contracts
  | congruence _ _ at' _ ih => exact .argument at' ih

/-! ## Axiom audit -/

#print axioms compatible_iff
#print axioms isNormal_compatible
#print axioms lowered_isStrategy

end Declaration

end Mettapedia.GSLT.Control
