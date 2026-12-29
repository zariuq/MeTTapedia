module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionConversion
public import Mettapedia.Languages.Lean.Spec.BlockClaims

/-!
# Typed comparisons through open terms

The comparison at a product can introduce a variable even when neither
endpoint is a lambda. The two typing premises for the functions are
essential. For example, a constant result type can discard its argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Derives

open Lean4Lean
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A B f g x y : Expr} {u : VLevel}

local notation "J" => Derives t U s

/-- Close the new binder by abstraction. Each eta step uses the original
function at the original domain, and the codomain stays under the binder. -/
theorem pointwise (domain : J Γ A A (.sort u))
    (left : J Γ f f (.forallE A B)) (right : J Γ g g (.forallE A B))
    (body : J (.cdecl A :: Γ) (.app f.lift (.bvar 0)) (.app g.lift (.bvar 0)) B) :
    J Γ f g (.forallE A B) :=
  .trans (.symm (.eta left)) (.trans (.lamDF domain body) (.eta right))

/-- When both structures expand, it suffices to compare the two constructor
applications at the common domain of the surrounding dependent application.
The result is instantiated with the original left argument. -/
theorem through_expansions {a b : Expr} (functions : J Γ f g (.forallE A B))
    (left : J Γ x a A) (fields : J Γ a b A) (right : J Γ y b A) :
    J Γ (.app f x) (.app g y) (B.inst x) :=
  .appDF functions (.trans left (.trans fields (.symm right)))

end Mettapedia.Languages.Lean.Spec.Revision.Derives

namespace Mettapedia.Languages.Lean.Spec.Revision.Layout.Request

open Recursors

/-- Linear traversal of the minor premises. Inactive constructors still
occupy their original positions in the eliminator's telescope. -/
def emitFrom (d : InductDecl) (q : Policy) (risk : Bool) (index : Permissions) :
    Nat → List (Nat × Constructor) → List Equation
  | _, [] => []
  | m, (j,c) :: tail =>
    let rest := emitFrom d q risk index (m+1) tail
    if (index (majorName d j)).any Features.large then
      {q.equation d m j c with isUnsafe := risk} :: rest
    else rest

theorem emitFrom_spec (d : InductDecl) (q : Policy) (risk : Bool) (index : Permissions)
    (m : Nat) (cs : List (Nat × Constructor)) :
    emitFrom d q risk index m cs =
      (((cs.zipIdx m).map fun ((j,c),i) =>
        (majorName d j, {q.equation d i j c with isUnsafe := risk})).filter
        (usable index)).map Prod.snd := by
  induction cs generalizing m with
  | nil => simp [emitFrom]
  | cons pair tail ih =>
    obtain ⟨j,c⟩ := pair
    cases enabled : (index (majorName d j)).any Features.large <;>
      simp [emitFrom, List.zipIdx_cons, usable, enabled, ih]

/-- Selection during generation gives exactly the ordered list obtained
by first tagging all rules and then filtering at their major families. -/
theorem published_eq_emit {r : Request} {a : Features} {more : List Features}
    (given : r.explicit = some (a::more)) (index : Permissions) :
    r.published index = if a.large then
      emitFrom r.d (declared a) r.isUnsafe index 0 r.d.ctors else [] := by
  rw [published, active, tagged, given]
  simp only [Policy.tagged, emitFrom_spec]
  cases large : a.large <;> simp [declared, large]

end Mettapedia.Languages.Lean.Spec.Revision.Layout.Request
