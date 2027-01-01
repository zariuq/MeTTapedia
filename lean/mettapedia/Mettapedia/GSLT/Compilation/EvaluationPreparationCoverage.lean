module

public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries

/-! # Constructing public evaluator admission from staged readings

The ordinary compiler's totality result constructs the installed Transform
clauses from its finite checks. The proof does not reduce a whole generated
clause program in order to establish that an output exists.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open Control.AuthoredEvaluation (Machine deriveModule deriveModule_iff)

private theorem installed_of_checks {code : Code} {entry : ModuleProgram.Entry} {supply : List String}
    (read : ModuleProgram.read [] code.module_ = .ok entry)
    (checks : Uniform.CompiledGSLT.checks entry.signatures entry.language.eraseBinderMetadata (.base code.sort) supply = true) :
    ∃ inst, DerivedEvaluator.install entry (.base code.sort) supply = .ok inst := by
  obtain ⟨out,compiled⟩ := (ModuleProgram.accepted_iff [] code.module_ _ supply).mpr ⟨entry,read,checks⟩
  have standard : entry.compileAt (.base code.sort) supply = .ok out := by
    simpa only [ModuleProgram.compileAt,read] using compiled
  unfold DerivedEvaluator.install
  split
  · exact ⟨_,rfl⟩
  · rename_i err failure
    cases failure.symm.trans standard

protected theorem quiet_emit (m : Machine) {code : Code} (emitted : emit m = .ok code) :
    let search : Control.AuthoredEvaluation.RecursiveSearch.Search :=
      ⟨m.language,m.spec,m.admitted.valid,m.admitted.strategy,m.admitted.equationFree⟩
    RecursiveGuestLowering.emit search = .ok code := by
  have quiet := (RecursiveGuestLowering.asksGuest_iff m.language).mpr m.admitted.noRecursivePremise
  change (match (if RecursiveGuestLowering.asksGuest m.language then
      m.language.rewrites.find? (fun r => !RecursiveGuestLowering.hasGuestHead m.language r) else none) with
    | some bad => Except.error (RecursiveGuestLowering.Error.unguardedGuestRule bad.name)
    | none => (emitFor m.language m.spec (RecursiveGuestLowering.asksGuest m.language)).mapError RecursiveGuestLowering.Error.emission) = _
  rw [quiet]
  change (emit m).mapError _ = .ok code
  rw [emitted]; rfl
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution (quiet_emit)

/-- Sufficient stage certificates for the ordinary program returned by
`DerivedEvaluator.compile`. In particular, no enumeration of the Transform
clause list appears among the premises. -/
theorem prepares_of_readings {lib : ModuleProgram.Library} {source : Module} {text sort : String}
    {supply : List String} {policy : ApplicationPolicy} {m : Machine} {guest entry : ModuleProgram.Entry} {code : Code}
    (derived : deriveModule lib source text policy = .ok m) (readGuest : ModuleProgram.read lib source policy = .ok guest)
    (emitted : emit m = .ok code) (read : ModuleProgram.read [] code.module_ = .ok entry)
    (guestChecksOk : guestChecks m guest supply = true) (same : guest.language.eraseBinderMetadata = m.language)
    (rows : check m code.layout entry.language.eraseBinderMetadata sort = true)
    (free : entry.language.eraseBinderMetadata.isEquationFree = true)
    (compiledChecks : Uniform.CompiledGSLT.checks entry.signatures entry.language.eraseBinderMetadata (.base code.sort) supply = true) :
    Nonempty (Prepared lib source text sort supply policy) := by
  obtain ⟨original,written⟩ := (deriveModule_iff ..).mp derived
  obtain ⟨fields,parse,values,orders⟩ := written
  have boundary : DerivedEvaluator.prepared lib source text {} policy = .ok (.term,source,text) := by
    simp [DerivedEvaluator.prepared,parse,bind,Except.bind,Except.mapError,pure,Except.pure]
  let search : Control.AuthoredEvaluation.RecursiveSearch.Search :=
    ⟨m.language,m.spec,m.admitted.valid,m.admitted.strategy,m.admitted.equationFree⟩
  have recRead : Control.AuthoredEvaluation.RecursiveSearch.readModule lib source text policy = .ok search :=
    (Control.AuthoredEvaluation.RecursiveSearch.read_iff ..).mpr ⟨original,⟨fields,parse,values,orders⟩⟩
  have codeRead : RecursiveGuestLowering.emit search = .ok code := quiet_emit m emitted
  obtain ⟨inst,install⟩ := installed_of_checks read compiledChecks
  have output : DerivedEvaluator.compile lib source text supply {} policy =
      .ok ⟨.term,code,supply,entry,read,inst⟩ := by
    unfold DerivedEvaluator.compile
    simp only [boundary,recRead,codeRead,bind,Except.bind,Except.mapError]
    split
    · rename_i err h
      cases h.symm.trans read
    · rename_i here actual
      cases Except.ok.inj (actual.symm.trans read)
      rw [install]; rfl
  exact ⟨⟨m,guest,_,derived,readGuest,guestChecksOk,output,same,rows,free⟩⟩

/-- The executable port returns each certified output with its precise
provenance. There is only one possible output for a fixed source request. -/
theorem Prepared.prepare?_self {lib : ModuleProgram.Library} {src : Module} {text sort : String}
    {supply : List String} {policy : ApplicationPolicy} (p : Prepared lib src text sort supply policy) :
    prepare? lib src text sort supply policy = some p := by
  obtain ⟨m,guest,out,hm,hg,sorted,ho,same,rows,free⟩ := p
  unfold prepare?
  split
  · rename_i m' g' o' hd hr hc
    cases Except.ok.inj (hd.symm.trans hm)
    cases Except.ok.inj (hr.symm.trans hg)
    cases Except.ok.inj (hc.symm.trans ho)
    simp [sorted,same,rows,free]
  · grind

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
