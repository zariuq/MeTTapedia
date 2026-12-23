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

namespace Mettapedia.Languages.Lean.Spec.Block

open Lean4Lean

/-- A nonrecursive field can have a type which still mentions the family.
An alternative representative must be both free of the family and typed
at the very same sort. None of the binder types in the recursor change. -/
def fieldWitness (d : InductDecl) (Γ : List Expr) (dom type : Expr)
    (level : VLevel) (a : Expr) : Option (List Claim) :=
  if a.mentions d.typeNames then none
  else some [(d.uvars, Γ, type, dom, .sort level), (d.uvars, Γ, type, a, .sort level)]

theorem fieldWitness_iff {d : InductDecl} {Γ : List Expr} {J : Judgment}
    {dom type : Expr} {level : VLevel} (wf : level.WF d.uvars)
    (bound : d.resultLevel ≈ .zero ∨ level ≤ d.resultLevel) :
    (∃ a cs, fieldWitness d Γ dom type level a = some cs ∧ J.AllAt cs) ↔
      FieldWF J d Γ ⟨dom,type,level,.nonrecursive⟩ := by
  constructor
  · rintro ⟨a,cs,h,holds⟩
    cases absent : a.mentions d.typeNames with
    | true => simp [fieldWitness, absent] at h
    | false =>
      simp only [fieldWitness, absent, Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst cs
      exact ⟨wf, holds _ (List.mem_cons_self ..), bound, a,
        holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), absent⟩
  · rintro ⟨_,declared,_,a,ha,absent⟩
    refine ⟨a, [(d.uvars, Γ, type, dom, .sort level), (d.uvars, Γ, type, a, .sort level)],
      ?_, ?_⟩
    · simp [fieldWitness, absent]
    · rw [Judgment.AllAt.cons, Judgment.AllAt.cons]
      exact ⟨declared,ha,by simp [Judgment.AllAt]⟩

end Mettapedia.Languages.Lean.Spec.Block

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
