module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourcePreservation
public import Mettapedia.GSLT.Compilation.EvaluationStrictQueries

/-! # Subject reduction under the authored demand positions

The selected input sort and each sort reachable as a strict ordinary
operand are checked on the guest grammar. A step at any depth in the
evaluation context therefore preserves the full open-object judgment.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.WellSorted
open Control.AuthoredEvaluation (Spec SourceStep)

/-- Every designated strict operand is a simple parameter at a sort whose
root contractions preserve typing. Binder operands can still appear among
its siblings. -/
def strictSortsCheck (l : LanguageDef.Source) (spec : Spec) : Bool :=
  l.terms.all fun g => (spec.order g.label).all fun i =>
    match g.params[i]? with
    | some (.simple _ ty) => subjectReductionCheck l ty
    | _ => false

private theorem slot_sorts {l : LanguageDef.Source} {spec : Spec} (ok : strictSortsCheck l spec = true)
    {g : GrammarRule} (member : g ∈ l.terms) {i : Nat} (strict : i ∈ spec.order g.label) :
    ∃ name ty, g.params[i]? = some (.simple name ty) ∧ subjectReductionCheck l ty = true := by
  have pick := List.all_eq_true.mp (List.all_eq_true.mp ok g member) i strict
  split at pick
  · exact ⟨_,_,‹g.params[i]? = _›,pick⟩
  · contradiction

private theorem simple_focus {l : LanguageDef.Source} {free : FreeTypeContext} {Γ : List TypeExpr}
    (i : Nat) {xs : List Pattern} {ps : List TermParam} (args : ArgumentsHaveTypes l free Γ xs ps)
    (can : Pattern.hasCanonicalBinderMetadataList xs = true) (obj : isObjectPatternList xs = true)
    {name : String} {ty : TypeExpr} (param : ps[i]? = some (.simple name ty)) {x : Pattern}
    (pick : xs[i]? = some x) :
    OpenPatternWellSorted l free Γ ty x ∧ ∀ y, OpenPatternWellSorted l free Γ ty y →
      ArgumentsHaveTypes l free Γ (xs.set i y) ps ∧ Pattern.hasCanonicalBinderMetadataList (xs.set i y) = true ∧
        isObjectPatternList (xs.set i y) = true := by
  induction i generalizing xs ps with
  | zero =>
    cases args with
    | nil => cases pick
    | cons rep formed child rest =>
      obtain rfl := Option.some.inj pick
      obtain rfl := Option.some.inj param
      obtain rfl := Option.some.inj formed
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp can
      obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp obj
      refine ⟨⟨child,a,c,child.isWellScopedAt⟩,?_⟩
      intro y fresh
      exact ⟨.cons trivial rfl fresh.1 rest,Bool.and_eq_true_iff.mpr ⟨fresh.2.1,b⟩,
        Bool.and_eq_true_iff.mpr ⟨fresh.2.2.1,d⟩⟩
  | succ i ih =>
    cases args with
    | nil => cases pick
    | cons rep formed child rest =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp can
      obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp obj
      obtain ⟨input,replace⟩ := ih rest b d param pick
      refine ⟨input,?_⟩
      intro y fresh
      obtain ⟨ts,canonical,objects⟩ := replace y fresh
      exact ⟨.cons rep formed child ts,Bool.and_eq_true_iff.mpr ⟨a,canonical⟩,Bool.and_eq_true_iff.mpr ⟨c,objects⟩⟩

/-- Root contractions and congruence at the selected source position preserve
typing, including nested positions with distinct argument and result sorts. -/
theorem evaluation_preserves {l : LanguageDef.Source} {spec : Spec} (eqs : l.isEquationFree = true)
    (strict : strictSortsCheck l spec = true) (env : Engine.RelationEnv)
    {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (step : SourceStep env l spec s t) {ty : TypeExpr} (root : subjectReductionCheck l ty = true)
    (input : OpenPatternWellSorted l free Γ ty s) : OpenPatternWellSorted l free Γ ty t := by
  revert ty
  refine Control.Declaration.Lowered.rec (V := Control.TermView.ofPattern) (d := spec.declaration)
    (contract := Control.AuthoredEvaluation.Root env l spec)
    (motive := fun s t _ => ∀ {ty}, subjectReductionCheck l ty = true →
      OpenPatternWellSorted l free Γ ty s → OpenPatternWellSorted l free Γ ty t) ?_ ?_ step
  · intro s t ready contraction ty root input
    exact fixed_reference_preserves root env input ((LanguageClasses.stepModulo_iff_step eqs).mp contraction.2)
  · intro head xs i q x y order _ pick inner ih ty root input
    obtain ⟨g,member,label,wrapped,rfl,typedArgs⟩ := hasType_apply_inversion input.1
    change (spec.order head)[i]? = some q at order
    obtain ⟨name,childType,slot,subject⟩ := slot_sorts strict member (label ▸ List.mem_of_getElem? order)
    obtain ⟨child,replace⟩ := simple_focus q typedArgs input.2.1 input.2.2.1 slot pick
    obtain ⟨newArgs,can,obj⟩ := replace y (ih subject child)
    rw [label]
    have result := HasType.constructor member wrapped newArgs
    exact ⟨result,can,obj,result.isWellScopedAt⟩

/-- Every intermediate endpoint of a finite authored evaluation remains a
well-sorted object at its starting place. -/
theorem evaluation_path_preserves {l : LanguageDef.Source} {spec : Spec} (eqs : l.isEquationFree = true)
    (strict : strictSortsCheck l spec = true) {ty : TypeExpr} (root : subjectReductionCheck l ty = true)
    (env : Engine.RelationEnv) {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (input : OpenPatternWellSorted l free Γ ty s) (path : Relation.ReflTransGen (SourceStep env l spec) s t) :
    OpenPatternWellSorted l free Γ ty t := by
  induction path with
  | refl => exact input
  | tail _ step ih => exact evaluation_preserves eqs strict env step root ih

/-- The fair value query reports only well-sorted objects at the initial
place, at every finite reporting round and for every relation environment. -/
theorem answer_preserves (m : Control.AuthoredEvaluation.Machine) (strict : strictSortsCheck m.language m.spec = true)
    {ty : TypeExpr} (root : subjectReductionCheck m.language ty = true) (env : Engine.RelationEnv)
    {free : FreeTypeContext} {Γ : List TypeExpr} {s t : Pattern}
    (input : OpenPatternWellSorted m.language free Γ ty s) {rounds : Nat}
    (answer : t ∈ (m.askAnswers env .all Control.AuthoredEvaluation.Report.value? rounds s).answers) :
    OpenPatternWellSorted m.language free Γ ty t := by
  obtain ⟨path,_⟩ := (StrictExecution.fair_value_iff m env s t).mp ⟨rounds,answer⟩
  exact evaluation_path_preserves m.admitted.equationFree strict root env input path

#print axioms answer_preserves
#print axioms evaluation_preserves
#print axioms evaluation_path_preserves
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
