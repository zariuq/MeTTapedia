module

public import Mettapedia.GSLT.Compilation.EvaluationPublicCoverage
import all Mettapedia.GSLT.Compilation.EvaluationControlRowTyping
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering
import all Mettapedia.GSLT.Compilation.EvaluationPreparationCoverage

/-! # Calling the public mixed-sort evaluator with source objects

A closed, well-sorted start and goal at a declared guest sort pass the public
endpoint checker. The evaluator's copy of the guest grammar types the payload,
and its actual control signature types the empty continuation and final tag.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec Machine deriveModule)
open LanguageDef.ModuleSource (ApplicationPolicy)
open LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution (quiet_emit)
open private fixed_binary from Mettapedia.GSLT.Compilation.EvaluationControlRowTyping

private theorem code_provenance {lib : ModuleProgram.Library} {src : LanguageDef.ModuleSource.Module} {text : String}
    {supply : List String} {policy : ApplicationPolicy} {m : Machine} {c : Code} {out : DerivedEvaluator.Output}
    (derived : deriveModule lib src text policy = .ok m) (em : emit m = .ok c)
    (executed : DerivedEvaluator.compile lib src text supply {} policy = .ok out) : out.code = c := by
  obtain ⟨origin,fields,parse,vals,orders⟩ := (Control.AuthoredEvaluation.deriveModule_iff ..).mp derived
  have boundary : DerivedEvaluator.prepared lib src text {} policy = .ok (.term,src,text) := by
    simp [DerivedEvaluator.prepared,parse,bind,Except.bind,Except.mapError,pure,Except.pure]
  let search : Control.AuthoredEvaluation.RecursiveSearch.Search :=
    ⟨m.language,m.spec,m.admitted.valid,m.admitted.strategy,m.admitted.equationFree⟩
  have sr : Control.AuthoredEvaluation.RecursiveSearch.readModule lib src text policy = .ok search :=
    (Control.AuthoredEvaluation.RecursiveSearch.read_iff ..).mpr ⟨origin,fields,parse,vals,orders⟩
  have lowered := quiet_emit m em
  change RecursiveGuestLowering.emit search = .ok c at lowered
  unfold DerivedEvaluator.compile at executed
  simp only [boundary,sr,lowered,bind,Except.bind,Except.mapError] at executed
  split at executed
  · contradiction
  · rename_i entry seen
    cases installed : DerivedEvaluator.install entry (.base c.sort) supply with
    | error err => simp [installed] at executed
    | ok instance_ =>
      simp only [installed,pure,Except.pure,Except.ok.injEq] at executed
      exact (congrArg DerivedEvaluator.Output.code executed).symm

/-- The selected code inside a positive public preparation is produced by
emitting its actual ordinary guest. -/
theorem prepared_emission {lib src text sort supply policy}
    (p : SortedExecution.Prepared lib src text sort supply policy) (ordinary : OrdinarySource p.machine.language)
    (decl : sort ∈ p.machine.language.typeNames) : emit p.machine = .ok p.out.code := by
  obtain ⟨c,em,_⟩ := emits_checked ordinary sort decl
  rw [code_provenance p.derived em p.emitted]
  exact em

private theorem port_types {l : LanguageDef.Source} {s : Spec} {sort : String} (decl : sort ∈ l.typeNames)
    {start goal : Pattern} (first : OpenPatternWellSorted l FreeTypeContext.empty [] (.base sort) start)
    (last : OpenPatternWellSorted l FreeTypeContext.empty [] (.base sort) goal) :
    let n := layout l
    let sig := rowPresentation l s
    OpenPatternWellSorted sig FreeTypeContext.empty [] (.base n.state) (load n sort start) ∧
      OpenPatternWellSorted sig FreeTypeContext.empty [] (.base n.state) (value n sort goal) := by
  let n := layout l
  let sig := rowPresentation l s
  have inc : l.terms ⊆ sig.terms := fun _ h => original_member h
  have k : constructorRow (n.halt sort) (n.kont sort) [] ∈ sig.terms := fixed_member decl (by simp [n,sortCtors])
  have d : constructorRow (n.done_ sort) n.state [baseParam "term" sort] ∈ sig.terms := fixed_member decl (by simp [n,sortCtors])
  have halt : HasType sig FreeTypeContext.empty [] (.apply (n.halt sort) []) (.base (n.kont sort)) :=
    .constructor k (by simp [UsesBareCollection,GrammarRule.bareParams,constructorRow]) .nil
  have atStart := fixed_binary (s := s) decl _ (.inl rfl) (first.1.of_terms_subset inc) halt
  have atGoal : HasType sig FreeTypeContext.empty [] (value n sort goal) (.base n.state) :=
    .constructor d (by simp [UsesBareCollection,GrammarRule.bareParams,constructorRow,baseParam]) (.cons trivial rfl (last.1.of_terms_subset inc) .nil)
  refine ⟨⟨atStart,?_,?_,atStart.isWellScopedAt⟩,⟨atGoal,?_,?_,atGoal.isWellScopedAt⟩⟩
  · simpa only [load,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList,Bool.and_true] using first.2.1
  · simpa only [load,isObjectPattern,isObjectPatternList,Bool.and_true] using first.2.2.1
  · simpa only [value,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList,Bool.and_true] using last.2.1
  · simpa only [value,isObjectPattern,isObjectPatternList,Bool.and_true] using last.2.2.1

/-- The caller needs only source-object judgments. The public verifier for
the guest, the loaded starting state and the installed final state all pass. -/
theorem accepts_of_source_objects {lib src text sort supply policy}
    (p : SortedExecution.Prepared lib src text sort supply policy) (ordinary : OrdinarySource p.machine.language)
    (decl : sort ∈ p.machine.language.typeNames) {start goal : Pattern}
    (first : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) start)
    (last : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) goal) :
    p.accepts start goal = true := by
  have em := prepared_emission p ordinary decl
  have eqs := (read_signature ordinary em p.out.read).1
  have data := Administration.emitted_rows_for (show emitFor p.machine.language p.machine.spec false = .ok p.out.code from em)
  have terms : (rowPresentation p.machine.language p.machine.spec).terms = p.out.entry.language.eraseBinderMetadata.terms := eqs.symm
  obtain ⟨begin_,end_⟩ := port_types (s := p.machine.spec) decl first last
  have send {x : Pattern} (well : OpenPatternWellSorted (rowPresentation p.machine.language p.machine.spec) FreeTypeContext.empty []
      (.base (layout p.machine.language).state) x) :
      checkOpenPatternWellSorted p.out.entry.language.eraseBinderMetadata FreeTypeContext.empty [] (.base (layout p.machine.language).state) x = true :=
    checkOpenPatternWellSorted_complete ⟨well.1.of_terms_subset (fun _ m => terms ▸ m),well.2⟩
  simp only [SortedExecution.Prepared.accepts,SortedExecution.Prepared.acceptsEndpoint,data.1,data.2.1,
    checkOpenPatternWellSorted_complete first,send begin_,send end_,Bool.and_self]

/-- Source-sorted inputs suffice for the actual emitted finite value query.
A completed negative excludes every source evaluation reaching this value. -/
theorem source_value_iff {lib src text sort supply policy}
    (p : SortedExecution.Prepared lib src text sort supply policy) (ordinary : OrdinarySource p.machine.language)
    (decl : sort ∈ p.machine.language.typeNames) {start goal : Pattern}
    (first : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) start)
    (last : OpenPatternWellSorted p.machine.language FreeTypeContext.empty [] (.base sort) goal) :
    let sourceValue := Relation.ReflTransGen (Control.AuthoredEvaluation.SourceStep Engine.RelationEnv.empty p.machine.language p.machine.spec) start goal ∧
      p.machine.spec.declaration.isValue goal = true
    let ask := p.out.target.reach Engine.RelationEnv.empty [] (load p.out.code.layout sort start) (value p.out.code.layout sort goal)
    ((∃ depth fuel, ask fuel depth = .yes) ↔ sourceValue) ∧ (∀ fuel depth, ask fuel depth = .no → ¬ sourceValue) :=
  p.closed_value_iff start goal (accepts_of_source_objects p ordinary decl first last)

/-- The typing derivation for an explicit identity substitution is valid.
Its pending substitution prevents the start from being a public object. -/
theorem pending_substitution_excluded {lib src text sort supply policy}
    (p : SortedExecution.Prepared lib src text sort supply policy) {v : Pattern}
    (typed : HasType p.machine.language FreeTypeContext.empty [] v (.base sort)) (goal : Pattern) :
    HasType p.machine.language FreeTypeContext.empty [] (.subst (.bvar 0) v) (.base sort) ∧
      p.accepts (.subst (.bvar 0) v) goal = false := by
  refine ⟨.subst (.bvar rfl) typed,?_⟩
  simp [SortedExecution.Prepared.accepts,SortedExecution.Prepared.acceptsEndpoint,checkOpenPatternWellSorted,isObjectPattern]

#print axioms pending_substitution_excluded
#print axioms accepts_of_source_objects
#print axioms source_value_iff
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
