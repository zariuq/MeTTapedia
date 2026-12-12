module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralReflection
public import Mettapedia.GSLT.Compilation.EvaluationStructuralQueries

/-! # Source answers and the Transform observer of the emitted recursive-data evaluator

The qualification reads the guest independently at every used result sort,
checks its actual target control rows, and types the two query endpoints.
It permits branching and diverging guest computations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering (load value)
open Control.StructuralValues (Evaluates)
open LanguageDef.ModuleSource (ApplicationPolicy Document Module)
open LanguageDef.WellSorted (FreeTypeContext checkOpenPatternWellSorted checkOpenPatternWellSorted_sound)
open LanguageDef.SortedRewriting (nil_mem_collectionFreeContexts_empty)

def guestCheck (p : Program) (lib : ModuleProgram.Library) (src : Module) (supply : List String)
    (policy : ApplicationPolicy) : Bool :=
  (ModuleProgram.read lib src policy).toOption.any fun entry =>
    entry.language.eraseBinderMetadata == p.language &&
      (p.language.terms.map GrammarRule.category).eraseDups.all fun sort =>
        (entry.compileAt (.base sort) supply).toOption.isSome

private theorem empty_rows (e : ModuleProgram.Entry) : e.SortedRows Engine.RelationEnv.empty := by
  intro rel asked answer tys sig member
  cases member

theorem guest_preserves {p : Program} {lib : ModuleProgram.Library} {src : Module} {names : List String} {policy}
    (ok : guestCheck p lib src names policy = true) : Preserves p Engine.RelationEnv.empty := by
  apply preserves_from_guest (lib := lib) (src := src) (names := names) (policy := policy)
  intro g member
  cases h : ModuleProgram.read lib src policy with
  | error why => simp [guestCheck,h,Except.toOption] at ok
  | ok e =>
    obtain ⟨eq,all⟩ := (by simpa only [guestCheck,h,Except.toOption,Option.any_some,Bool.and_eq_true,beq_iff_eq] using ok :
      e.language.eraseBinderMetadata = p.language ∧ _)
    have within : g.category ∈ (p.language.terms.map GrammarRule.category).eraseDups := by
      simpa using List.mem_map_of_mem (f := GrammarRule.category) member
    have admits := List.all_eq_true.mp all g.category within
    cases compiled : e.compileAt (.base g.category) names with
    | error err => simp [compiled] at admits
    | ok target =>
      have built : ModuleProgram.compileAt lib src (.base g.category) names policy = .ok target := by
        simp [ModuleProgram.compileAt,h,compiled]
      have entry := ((ModuleProgram.compileAt_iff lib src (.base g.category) names target policy).mp built).1
      obtain rfl := Except.ok.inj (h.symm.trans entry)
      exact ⟨target,built,eq,empty_rows _⟩

def closedQuery (p : Program) (code : EvaluationMachineLowering.Code) (out : ModuleProgram.Output (.base code.sort))
    (lib : ModuleProgram.Library) (d : Document) (overrideName : Option String) (supply : List String)
    (policy : ApplicationPolicy) (sort : String) (t v : Pattern) : Bool :=
  let l := out.entry.language.eraseBinderMetadata
  let typed := checkOpenPatternWellSorted l FreeTypeContext.empty [] (.base code.sort)
  (d.atTheory overrideName).any (fun src => guestCheck p lib src supply policy) &&
    runCheck p code.layout l sort && l.isEquationFree &&
    checkOpenPatternWellSorted p.language FreeTypeContext.empty [] (.base sort) t &&
    typed (load code.layout sort t) && typed (value code.layout sort v)

theorem public_convergence {lib : ModuleProgram.Library} {d : Document} {key : String} {supply : List String}
    {theory : Option String} {policy : ApplicationPolicy} {p : Program} {code : EvaluationMachineLowering.Code}
    {out : ModuleProgram.Output (.base code.sort)} {sort : String} {t v : Pattern}
    (selected : compileLocal lib d key theory policy = .ok p)
    (compiled : lowerLocal lib d key supply theory policy = .ok ⟨code,out⟩)
    (cert : closedQuery p code out lib d theory supply policy sort t v = true) :
    let source := ∃ w, Evaluates (p.code.strategy p.language Engine.RelationEnv.empty) (.eval t) w v
    ((∃ depth fuel, out.reach Engine.RelationEnv.empty [] (load code.layout sort t) (value code.layout sort v) fuel depth = .yes) ↔ source) ∧
    (∀ fuel depth, out.reach Engine.RelationEnv.empty [] (load code.layout sort t) (value code.layout sort v) fuel depth = .no → ¬ source) ∧
    emit p = .ok code := by
  obtain ⟨⟨other,loaded,em⟩,target⟩ := lowerLocal_iff.mp compiled
  have identical : other = p := Except.ok.inj (loaded.symm.trans selected)
  subst other
  simp only [closedQuery,Bool.and_eq_true] at cert
  obtain ⟨⟨⟨⟨⟨src,checked⟩,free⟩,typed⟩,initial⟩,final_⟩ := cert
  have preserved : Preserves p Engine.RelationEnv.empty := by
    cases entry : d.atTheory theory with
    | none => simp [entry] at src
    | some m => exact guest_preserves (by simpa [entry] using src : guestCheck p lib m supply policy = true)
  have semantics := publication_iff (target := Engine.RelationEnv.empty) (v := v) checked preserved
    (checkOpenPatternWellSorted_sound typed)
  have rows : out.entry.SortedRows Engine.RelationEnv.empty := empty_rows _
  have reach := ModuleProgram.equationFree_reach_exact target free Engine.RelationEnv.empty rows
    (Uniform.EquationRules.Controls.empty_dataRows _) [] nil_mem_collectionFreeContexts_empty
    ⟨_,checkOpenPatternWellSorted_sound initial⟩ ⟨_,checkOpenPatternWellSorted_sound final_⟩
  exact ⟨reach.1.trans semantics,fun fuel depth no yes => reach.2 fuel depth no (semantics.mpr yes),em⟩

/-- The fair source enumerator eventually reports the value exactly when
some bounded public Transform reach query answers yes. The source word keeps
the proof occurrences that this endpoint query forgets. -/
theorem fair_support {lib : ModuleProgram.Library} {d : Document} {key : String} {supply : List String}
    {theory : Option String} {policy : ApplicationPolicy} {p : Program} {code : EvaluationMachineLowering.Code}
    {out : ModuleProgram.Output (.base code.sort)} {sort : String} {t v : Pattern}
    (selected : compileLocal lib d key theory policy = .ok p)
    (compiled : lowerLocal lib d key supply theory policy = .ok ⟨code,out⟩)
    (cert : closedQuery p code out lib d theory supply policy sort t v = true) :
    (∃ depth fuel, out.reach Engine.RelationEnv.empty [] (load code.layout sort t) (value code.layout sort v) fuel depth = .yes) ↔
      ∃ (rounds : Nat) (w : List Witness), (w,v) ∈ (p.ask Engine.RelationEnv.empty t rounds .all).answers := by
  rw [(public_convergence selected compiled cert).1]
  constructor
  · rintro ⟨w,run⟩
    obtain ⟨n,seen⟩ := (p.fair Engine.RelationEnv.empty t v w).mpr run
    exact ⟨n,w,seen⟩
  · rintro ⟨n,w,seen⟩
    exact ⟨w,(p.fair Engine.RelationEnv.empty t v w).mp ⟨n,seen⟩⟩

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
