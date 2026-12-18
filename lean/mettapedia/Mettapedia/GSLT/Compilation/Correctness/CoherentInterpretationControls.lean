module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentDiagrams
public import Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationControls

/-!
# Coherence under a binder

The nested interpretation inserts two operations. The subsequent
replacement swaps the two arguments. Bound indices in the example
refer to different scopes, so swapping them is observable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Term Args DerivedSigMor bind bind_id)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationControls
open Mettapedia.GSLT.Control.OperatorTemplates (Action build lookup position)
open CompilationMorphisms (RealizesAction RealizesPattern)

theorem src : Declares nestedSrcRules nestedSrcArities := by
  intro x hx n
  simp [nestedSrcRules] at hx
  rcases hx with rfl | rfl <;>
    simp [nestedSrcArities, nestedMidArities, replacementSourceArities, declaredArities,
      nestedMidRules, nestedARule, nestedBoxRule, nestedPairRule, nestedBindRule, nestedSwapRule]

theorem mid : Declares nestedMidRules nestedMidArities := by
  intro x hx n
  simp [nestedMidRules] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp [nestedMidArities, replacementSourceArities, declaredArities, nestedMidRules,
      nestedBoxRule, nestedPairRule, nestedBindRule, nestedSwapRule]

theorem tgt : Declares nestedTgtRules nestedTgtArities := by
  apply Declares.of_labels
  intro x hx y hy
  simp [nestedTgtRules, replaceRules, nestedMidRules, nestedPairRule, nestedBoxRule,
    nestedBindRule, nestedSwapRule, renameUnitInAlgebra] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp

theorem derived : OnGenerators src mid nestedF.typed nestedF.erased := by
  apply (OnGenerators.iff_templates _ _ _ _).mpr
  intro s op
  cases op with
  | ctor i slots ok =>
    cases i using Fin.cases with
    | zero => cases ok; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => cases ok; rfl
      | succ i => exact Fin.elim0 i
  | coll k n rest t => exact mid.strict (.coll k n rest t)
  | lam name d c => exact mid.strict (.lam name d c)
  | mlam n ns d c => exact mid.strict (.mlam n ns d c)
  | subst d c => exact mid.strict (.subst d c)

theorem swapped : OnGenerators mid tgt nestedG.typed nestedG.erased := by
  apply (OnGenerators.iff_templates _ _ _ _).mpr
  intro s op
  cases op with
  | ctor i slots ok =>
    cases i using Fin.cases with
    | zero => cases ok; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => cases ok; rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => cases ok; rfl
        | succ i => exact Fin.elim0 i
  | coll k n rest t => exact tgt.strict (.coll k n rest t)
  | lam name d c => exact tgt.strict (.lam name d c)
  | mlam n ns d c => exact tgt.strict (.mlam n ns d c)
  | subst d c => exact tgt.strict (.subst d c)

theorem composite :
    OnGenerators src tgt (nestedF.comp nestedG).typed (nestedF.comp nestedG).erased :=
  derived.comp swapped

abbrev T := TypeExpr.base "T"
abbrev obj := ValueSort.expr T
abbrev env := fun _ : String => obj

def under (left right : Term (Scoped nestedSrcRules env) [obj, obj] obj) :
    Term (Scoped nestedSrcRules env) [obj] obj :=
  let body : Term (Scoped nestedSrcRules env) [obj, obj] obj :=
    .op (.inl (.ctor ⟨0,by decide⟩ [obj,obj] rfl)) (.cons left (.cons right .nil))
  let arg : Term (Scoped nestedSrcRules env) [obj] (.abs T T) :=
    .op (.inl (.lam (some "u") T T)) (.cons body .nil)
  .op (.inl (.ctor ⟨1,by decide⟩ [.abs T T] rfl))
    (.cons arg .nil)

def input := under (.var .zero) (.var (.succ .zero))

def repeated := under (.op (.inr (.mk "z")) .nil) (.op (.inr (.mk "z")) .nil)

def joined : Term (Scoped nestedMidRules env) [obj] obj :=
  let body : Term (Scoped nestedMidRules env) [obj, obj] obj :=
    .op (.inl (.ctor ⟨1,by decide⟩ [obj,obj] rfl))
      (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))
  let arg : Term (Scoped nestedMidRules env) [obj] (.abs T T) :=
    .op (.inl (.lam (some "u") T T)) (.cons body .nil)
  .op (.inl (.ctor ⟨2,by decide⟩ [.abs T T] rfl))
    (.cons arg .nil)

def expand : Action := [⟨"A", 2, .apply "Box" [.apply "Pair" [.bvar 0, .bvar 1]], by decide⟩]

theorem realizes : RealizesAction nestedF.erased expand where
  toPreservesCoreForms := control5_nestedF_preservesCoreForms
  on_apply := by
    intro Δ op n ok xs
    by_cases h : op = "A"
    · subst op
      have two := ok 2 (by simp [nestedSrcArities])
      subst n
      match xs with
      | .cons x (.cons y .nil) =>
        change Pattern.apply "Box" [.apply "Pair" [readbackTerm (bind (fun _ i => .var i) x),
          readbackTerm (bind (fun _ i => .var i) y)]] =
            Pattern.apply "Box" [.apply "Pair" [readbackTerm x, readbackTerm y]]
        rw [bind_id,bind_id]
    · have unused (ys : List Pattern) : build expand op ys = .apply op ys := by
        simp [build, lookup, expand, Ne.symm h]
      rw [unused]
      simp only [nestedF, SourceInterpretation.ofDerived, nestedFErasedMor, mkErasedOpMor,
        h, ↓reduceDIte]
      exact readback_fill_strict_op (.apply op n _) xs

theorem nested_readback :
    pattern (v := env) (act nestedF.typed input) =
      .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Pair" [.bvar 0, .bvar 1]])] ∧
      nestedF.applyPattern (pattern input) = .ok (pattern (v := env) (act nestedF.typed input)) :=
  ⟨derived.readback realizes.toRealizesPattern input, derived.applyErased_eq realizes.toRealizesPattern input⟩

theorem nested_swap :
    pattern (v := env) (act (nestedF.comp nestedG).typed input) =
      .apply "Bind" [.lambda (some "u") (.apply "Box" [.apply "Swap" [.bvar 1, .bvar 0]])] := by
  rfl

theorem slots : OnSlots nestedF expand where
  declared := by
    intro row hr
    simp [expand] at hr
    subst row
    exact List.mem_cons_self
  route := by
    intro op n ok i lt
    by_cases h : op = "A"
    · subst op
      have two := ok 2 (by simp [nestedSrcArities])
      subst n
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl <;> rfl
    · simp [nestedF, SourceInterpretation.ofDerived, h, position, lookup, expand, Ne.symm h]

theorem slot_composition {Γ : List ValueSort} {s : ValueSort}
    (x : Term (Scoped nestedSrcRules env) Γ s) (path : List Nat) :
    (nestedF.comp nestedG).movePath (pattern x) path =
      (nestedF.movePath (pattern x) path).bind
        (nestedG.movePath (pattern (v := env) (act nestedF.typed x))) :=
  slots.compose realizes (by decide) derived nestedG x path

/-- Two occurrences of the same name move to distinct places, in reverse order. -/
theorem equal_arguments :
    (nestedF.comp nestedG).movePath (pattern repeated) [0,0,0] = some [0,0,0,1] ∧
    (nestedF.comp nestedG).movePath (pattern repeated) [0,0,1] = some [0,0,0,0] := by
  erw [slot_composition repeated [0,0,0], slot_composition repeated [0,0,1]]
  exact ⟨rfl,rfl⟩

/-- Merely keeping the old address misses the argument inside the new box. -/
theorem wrong_route :
    ¬ OnSlots { nestedF with childPath := fun _ i => some [i] } expand := by
  intro wrong
  have hit := wrong.route "A" 2
    (fun k hk => ((src nestedARule List.mem_cons_self k).mp hk).symm) 0 (by decide)
  change some [0] = some [0,0] at hit
  contradiction

theorem sorts : OnSorts nestedF :=
  ⟨fun _ => rfl, funext fun s => by cases s <;> rfl⟩

theorem wrong_export :
    ¬ OnSorts { nestedF with sortNameMap := fun _ => "Other" } := by
  intro wrong
  have named := wrong.base "T"
  change TypeExpr.base "T" = TypeExpr.base "Other" at named
  contradiction

/-- Change just the typed component to select only the second argument.
The source and target grammars and both arity tables are still exact. -/
def mismatch :=
  { SourceInterpretation.ident nestedMidRules with typed := nestedDropTypedMor }

theorem disagreement :
    RealizesPattern mismatch.erased id ∧
      mismatch.applyPattern (pattern joined) = .ok (pattern joined) ∧
      pattern (v := env) (act mismatch.typed joined) ≠ pattern joined := by
  have real := RealizesPattern.ident (declaredArities nestedMidRules)
  have table : Declares nestedMidRules (declaredArities nestedMidRules) := by
    apply Declares.of_labels
    intro x hx y hy
    simp [nestedMidRules] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [nestedBindRule, nestedBoxRule, nestedPairRule]
  refine ⟨real, real.applyErased_of_wf (formed table joined), ?_⟩
  change Pattern.apply "Bind" [.lambda (some "u") (.apply "Box" [.bvar 1])] ≠
    .apply "Bind" [.lambda (some "u") (.apply "Pair" [.bvar 0, .bvar 1])]
  decide

theorem refused (p : Declares nestedMidRules (declaredArities nestedMidRules)) :
    ¬ OnGenerators p p mismatch.typed mismatch.erased :=
  fun test => disagreement.2.2 (test.readback disagreement.1 joined)

#print axioms composite
#print axioms nested_readback
#print axioms nested_swap
#print axioms slot_composition
#print axioms equal_arguments
#print axioms wrong_route
#print axioms wrong_export
#print axioms disagreement
#print axioms refused

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Controls
