module

public import Mettapedia.GSLT.Compilation.EvaluationScopedContraction
public import Mettapedia.GSLT.Compilation.EquationFreeModuleReach

/-! # Closed objects for evaluation over unary binding signatures

Ordinary constructor arguments are closed objects of the selected sort;
a unary abstraction parameter is represented by an unnamed lambda. A
well-sorted reference reduct remains a closed object through ordinary
rule-typing and subject reduction. Its body may mention its binder.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace BindingExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)

abbrev Object (l : LanguageDef.Source) (sort : String) (p : Pattern) := OpenPatternWellSorted l FreeTypeContext.empty [] (.base sort) p

def simpleParams (sort : String) (ps : List TermParam) :=
  ps.all (fun | .simple _ (.base name) => name == sort | _ => false)

def unaryBinder : List TermParam → Bool
  | [.abstractionNamed _ _ _] => true
  | _ => false

theorem unary_spec {ps : List TermParam} (h : unaryBinder ps = true) :
    ∃ b name ty, ps = [.abstractionNamed b name ty] := by
  unfold unaryBinder at h
  split at h
  · exact ⟨_,_,_,rfl⟩
  · contradiction

private theorem simple_cons_iff (sort : String) (p : TermParam) (ps : List TermParam) :
    simpleParams sort (p :: ps) = true ↔ (∃ x, p = .simple x (.base sort)) ∧ simpleParams sort ps = true := by
  cases p with
  | simple x t => cases t <;> simp [simpleParams]
  | abstractionNamed | multiAbstractionNamed => simp [simpleParams]

private theorem ordinary_args {l : LanguageDef.Source} {sort : String} {xs : List Pattern} {ps : List TermParam}
    (checked : simpleParams sort ps = true) :
    ArgumentsHaveTypes l FreeTypeContext.empty [] xs ps ↔ xs.length = ps.length ∧
      ∀ p ∈ xs, HasType l FreeTypeContext.empty [] p (.base sort) := by
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => ⟨rfl,by simp⟩,fun _ => .nil⟩
    | cons x xs => constructor <;> intro bad
                   · cases bad
                   · simp at bad
  | cons p ps ih =>
    obtain ⟨⟨x,rfl⟩,rest⟩ := (simple_cons_iff sort p ps).mp checked
    cases xs with
    | nil => constructor <;> intro bad
             · cases bad
             · simp at bad
    | cons t ts =>
      constructor
      · intro all
        obtain ⟨head,tail⟩ := all.simple_cons_inv
        obtain ⟨len,others⟩ := (ih rest).mp tail
        exact ⟨by simp [len],fun v member => (List.mem_cons.mp member).elim (fun eq => eq ▸ head) (others v)⟩
      · rintro ⟨len,children⟩
        exact .cons trivial rfl (children t List.mem_cons_self) ((ih rest).mpr
          ⟨by simpa using len,fun v inside => children v (List.mem_cons_of_mem _ inside)⟩)

def objectForm (p : Pattern) := p.hasCanonicalBinderMetadata = true ∧ isObjectPattern p = true ∧ ScopeSafeAt 0 p

theorem forms {xs : List Pattern} :
    Pattern.hasCanonicalBinderMetadataList xs = true ∧ isObjectPatternList xs = true ∧
      Pattern.isWellScopedListAt 0 xs = true ↔ ∀ x ∈ xs, objectForm x := by
  induction xs with
  | nil => simp [Pattern.hasCanonicalBinderMetadataList,isObjectPatternList,Pattern.isWellScopedListAt]
  | cons x xs ih =>
    simp only [Pattern.hasCanonicalBinderMetadataList,isObjectPatternList,Pattern.isWellScopedListAt,Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hc,tc⟩,⟨ho,to_⟩,hs,ts⟩ v member
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨hc,ho,hs⟩
      · exact ih.mp ⟨tc,to_,ts⟩ _ inside
    · intro all
      obtain ⟨hc,ho,hs⟩ := all _ List.mem_cons_self
      obtain ⟨tc,to_,ts⟩ := ih.mpr (fun k h => all k (List.mem_cons_of_mem _ h))
      exact ⟨⟨hc,tc⟩,⟨ho,to_⟩,hs,ts⟩

theorem simple_object_iff {l : LanguageDef.Source} (valid : l.validate = []) {g : GrammarRule} (inLang : g ∈ l.terms)
    {sort : String} (cat : g.category = sort) (simple : simpleParams sort g.params = true)
    (visible : ¬UsesBareCollection g) (xs : List Pattern) :
    Object l sort (.apply g.label xs) ↔ xs.length = g.params.length ∧ ∀ x ∈ xs, Object l sort x := by
  constructor
  · rintro ⟨typed,canonical,obj,scopeOK⟩
    have children := forms.mp ⟨canonical,obj,scopeOK⟩
    generalize label : g.label = head at typed
    cases typed with
    | @constructor _ choice _ found _ args =>
      obtain rfl := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid) inLang found label
      obtain ⟨len,ts⟩ := (ordinary_args simple).mp args
      exact ⟨len,fun x mem => ⟨ts x mem,children x mem⟩⟩
  · rintro ⟨len,all⟩
    have properties := forms.mpr (fun x mem => (all x mem).2)
    rw [←cat]
    exact ⟨.constructor inLang visible ((ordinary_args simple).mpr ⟨len,fun x mem => (all x mem).1⟩),
      properties.1,properties.2.1,properties.2.2⟩

/-- At the empty term-variable contexts, object formation in a base sort
forces a constructor head unless the presentation represents that sort by a
bare collection. -/
theorem object_head {l : LanguageDef.Source} {sort : String} {p : Pattern}
    (noBare : ∀ g ∈ l.terms, g.category = sort → ¬UsesBareCollection g) (obj : Object l sort p) :
    ∃ g ∈ l.terms, g.category = sort ∧ ∃ xs, p = .apply g.label xs ∧ xs.length = g.params.length := by
  obtain ⟨typed,_,object,_⟩ := obj
  cases typed with
  | bvar found => simp at found
  | fvar found => simp [FreeTypeContext.empty] at found
  | constructor member _ args => exact ⟨_,member,rfl,_,rfl,args.length_eq⟩
  | subst => simp [isObjectPattern] at object
  | collectionConstructor member repr _ => exact ((noBare _ member rfl) ⟨_,_,_,repr⟩).elim

/-- The check is on an independently read guest program. No evaluation
frame or physical continuation appears in its preservation theorem. -/
theorem preserves_of_guest {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module}
    {sort : String} {supply : List String} {policy : LanguageDef.ModuleSource.ApplicationPolicy}
    {out : ModuleProgram.Output (.base sort)} (compiled : ModuleProgram.compileAt lib source (.base sort) supply policy = .ok out)
    (m : Machine) (same : out.entry.language.eraseBinderMetadata = m.language) (env : RelationEnv)
    (rows : out.entry.SortedRows env) {s t : Pattern} (well : Object m.language sort s)
    (step : Step env m.language s t) : Object m.language sort t := by
  rw [←same] at well step ⊢
  exact LanguageDef.SortedRewriting.sortedStep_preserves ((ModuleProgram.referenceStep_iff_sorted compiled env rows []
    LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty well).mp step)

end BindingExecution
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
