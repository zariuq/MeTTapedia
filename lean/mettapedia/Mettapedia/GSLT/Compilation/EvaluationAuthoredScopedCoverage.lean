module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedMachine
public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Exact module coverage and ordered rule inventory for scoped evaluation

Membership is tested entirely on the source signature, the two original
typed rule sides and their contextual occurrences. All eligible source
sorts and all ordinals must pass. An unsupported row rejects the build.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration
open EvaluationScopedSchemaTerms (toFamily)
open EvaluationScopedExtraction (sites focus? Focus)
open Uniform.WellFormedCheck (ruleSorts)
open private mapM_total_iff from Mettapedia.GSLT.Compilation.EvaluationMachineLowering

def Shape {l : LanguageDef.Source} {j : Fin l.rewrites.length} {t : TypeExpr}
    (a : AuthoredSchema l j .left t) (b : AuthoredOutputSchema l j .right t) : Prop :=
  let left := toFamily a.compiled.term
  let right := toFamily (outputTerm a b)
  ∃ x p q u v, sites [] left = [(x,p)] ∧ sites [] right = [(x,q)] ∧ focus? x left p = some u ∧
    focus? x right q = some v ∧ EvaluationScopedRootRule.proper u.context = true ∧ (recognizeVariableArguments u.args).isSome = true

private theorem fromSides_total {l : LanguageDef.Source} {j : Fin l.rewrites.length} {t : TypeExpr}
    (a : AuthoredSchema l j .left t) (b : AuthoredOutputSchema l j .right t) :
    (∃ c,fromSides a b = .ok c) ↔ Shape a b := by
  let left := toFamily a.compiled.term
  let right := toFamily (outputTerm a b)
  have spec : (∃ g, EvaluationScopedExtraction.extract? left right = some g) ↔ Shape a b := by
    simp only [EvaluationScopedExtraction.extract_iff,Shape,Option.isSome_iff_exists]
    constructor
    · rintro ⟨_,x,p,q,u,v,h1,h2,h3,h4,h5,h6,_⟩; exact ⟨x,p,q,u,v,h1,h2,h3,h4,h5,h6⟩
    · rintro ⟨x,p,q,u,v,h1,h2,h3,h4,h5,h6⟩; exact ⟨_,x,p,q,u,v,h1,h2,h3,h4,h5,h6,rfl⟩
  rw [←spec]; unfold fromSides
  split <;> rename_i h
  · rw [show EvaluationScopedExtraction.extract? left right = none from h]; simp
  · exact ⟨fun _ => ⟨_,h⟩,fun _ => ⟨_,rfl⟩⟩

def CoveredAt (l : LanguageDef.Source) (j : Fin l.rewrites.length) (t : TypeExpr) : Prop :=
  (l.rewrites.get j).premises = [] ∧ ∃ a b, elaborateAuthoredSchema? l j .left t = some a ∧
    elaborateAuthoredOutput? l j .right t = some b ∧ Shape a b

theorem prepared_iff (l : LanguageDef.Source) (j : Fin l.rewrites.length) (t : TypeExpr) :
    (∃ c, prepare l j t = .ok c) ↔ CoveredAt l j t := by
  unfold prepare CoveredAt
  split
  · rename_i quiet
    rw [and_iff_right quiet]
    cases hl : elaborateAuthoredSchema? l j .left t with
    | none => simp
    | some a =>
      cases hr : elaborateAuthoredOutput? l j .right t with
      | none => simp
      | some b =>
        rw [fromSides_total]; simp
  · rename_i no
    constructor
    · rintro ⟨_,h⟩; cases h
    · intro h; exact (no h.1).elim

def Covered (l : LanguageDef.Source) : Prop :=
  ∀ j : Fin l.rewrites.length, ruleSorts l (l.rewrites.get j) ≠ [] ∧
    ∀ t ∈ ruleSorts l (l.rewrites.get j), CoveredAt l j t

private theorem built_at (l : LanguageDef.Source) (j : Fin l.rewrites.length) :
    (∃ rows, atSorts l j = .ok rows) ↔ ruleSorts l (l.rewrites.get j) ≠ [] ∧
      ∀ t ∈ ruleSorts l (l.rewrites.get j), CoveredAt l j t := by
  dsimp only [atSorts,scanSorts]
  split
  · rename_i eq
    constructor
    · rintro ⟨_,h⟩; cases h
    · intro h; exact (h.1 eq).elim
  · rename_i ne
    rw [and_iff_right ne,mapM_total_iff]
    apply forall_congr' ; intro t
    apply forall_congr' ; intro _
    rw [←prepared_iff]
    cases h : prepare l j t <;> simp [buildRow,h,Except.mapError,Except.map]

theorem buildRows_iff (l : LanguageDef.Source) : (∃ rows,buildRows l = .ok rows) ↔ Covered l := by
  have all := mapM_total_iff (atSorts l) (List.finRange l.rewrites.length)
  simp only [List.mem_finRange,forall_true_left,built_at] at all
  unfold Covered
  rw [←all]
  cases h : (List.finRange l.rewrites.length).mapM (atSorts l) <;> simp [buildRows,scanRows,h,Except.map]

end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
