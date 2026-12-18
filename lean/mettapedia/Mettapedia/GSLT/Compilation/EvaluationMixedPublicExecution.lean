module

public import Mettapedia.GSLT.Compilation.EvaluationMixedForwardExecution
public import Mettapedia.GSLT.Compilation.EvaluationMixedPorts
public import Mettapedia.GSLT.Compilation.EvaluationPreparationCoverage

/-! # Authored evaluation declarations and the public directional output

An ordinary evaluation strategy carries the caller's term and its guest
sort into the emitted evaluator. The reference observation here is a path
from that loaded term to a final value in the generated state space under
`ReferenceStep.Fixed.Step` (matching `DeclaredRewriteRules.reach_exact`); when
`mixedRunCheck` also holds, `TermOutput.value_query_schematic` in
`EvaluationMixedPublicRuns` upgrades this to schematic `ReferenceStep.Step`.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open ReferenceStep.Fixed (Step)
open Control.AuthoredEvaluation (Machine deriveModule deriveModule_iff)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open LanguageDef.WellSorted (FreeTypeContext OpenPatternWellSorted)
open Uniform.DeclaredRewriteRules (compileAt? reach_exact)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution (quiet_emit)

/-- Only the original module and evaluation declaration are read by this
admission check. No candidate evaluator is emitted or compiled. -/
def authoredForwardCheck (lib : ModuleProgram.Library) (src : Module) (text : String)
    (policy : ApplicationPolicy := .nominal) :=
  (deriveModule lib src text policy).toOption.any fun m => mixedForwardCheck m.language m.spec

theorem authoredForwardCheck_iff (lib : ModuleProgram.Library) (src : Module) (text : String) (policy : ApplicationPolicy) :
    authoredForwardCheck lib src text policy = true ↔
      ∃ m, deriveModule lib src text policy = .ok m ∧ mixedForwardCheck m.language m.spec = true := by
  unfold authoredForwardCheck
  cases h : deriveModule lib src text policy with
  | error why => simp [Except.toOption]
  | ok m => simp [Except.toOption]

/-- Observable fields of an ordinary term compilation. The output itself
already certifies its public module read and the selected instruction table. -/
structure TermOutput (m : Machine) (supply : List String) (out : DerivedEvaluator.Output) : Prop where
  term : out.boundary = .term
  names : out.names = supply
  emitted : emit m = .ok out.code
  forward : out.installed.backend = .forwardDeclarations

/-- Use the term boundary of an actual output without making a second
untyped entry point for dispatch. -/
def termInput {out : DerivedEvaluator.Output} (term : out.boundary = .term) (sort : String) (p : Pattern) :
    out.boundary.Input :=
  cast (congrArg DerivedEvaluator.Boundary.Input term.symm) (sort,p)

theorem load_termInput {out : DerivedEvaluator.Output} (term : out.boundary = .term) (sort : String) (p : Pattern) :
    out.load (termInput term sort p) = load out.code.layout sort p := by
  cases out with
  | mk boundary code _ _ _ _ => cases term; rfl

/-- Reassemble the public call from its actual emitter, reader and selected
installation. This also applies when two source spellings have been shown
to produce the same canonical target. -/
theorem publish_term {lib : ModuleProgram.Library} {src : Module} {text : String}
    {policy : ApplicationPolicy} {m : Machine} (derived : deriveModule lib src text policy = .ok m)
    {c : Code} (em : emit m = .ok c) {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e)
    {supply : List String} {selected : DerivedEvaluator.Installed e (.base c.sort) supply}
    (ok : DerivedEvaluator.install e (.base c.sort) supply = .ok selected) (interface : AuthoredDispatchMachine.Interface) :
    DerivedEvaluator.compile lib src text supply interface policy = .ok ⟨.term,c,supply,e,read,selected⟩ := by
  obtain ⟨language,written⟩ := (deriveModule_iff ..).mp derived
  obtain ⟨fields,parse,values,orders⟩ := written
  have entry : DerivedEvaluator.prepared lib src text interface policy = .ok (.term,src,text) := by
    simp [DerivedEvaluator.prepared,parse,bind,Except.bind,Except.mapError,pure,Except.pure]
  let search : Control.AuthoredEvaluation.RecursiveSearch.Search :=
    ⟨m.language,m.spec,m.admitted.valid,m.admitted.strategy,m.admitted.equationFree⟩
  have discovered : Control.AuthoredEvaluation.RecursiveSearch.readModule lib src text policy = .ok search :=
    (Control.AuthoredEvaluation.RecursiveSearch.read_iff ..).mpr ⟨language,fields,parse,values,orders⟩
  have lowered : RecursiveGuestLowering.emit search = .ok c := quiet_emit m em
  unfold DerivedEvaluator.compile
  simp only [entry,discovered,lowered,bind,Except.bind,Except.mapError]
  split
  · rename_i err actual; cases actual.symm.trans read
  · rename_i here actual
    cases Except.ok.inj (actual.symm.trans read)
    rw [ok]; rfl

/-- Execute the actual preparation, recursive-search reader, ordinary emitter
and backend selector. The dispatch interface is an arbitrary parameter of the
public API, ignored by the authored term declaration. -/
theorem authored_forward_output {lib : ModuleProgram.Library} {src : Module} {text : String}
    {policy : ApplicationPolicy} {m : Machine} (derived : deriveModule lib src text policy = .ok m)
    (check : mixedForwardCheck m.language m.spec = true) (supply : List String) (interface : AuthoredDispatchMachine.Interface) :
    ∃ out, DerivedEvaluator.compile lib src text supply interface policy = .ok out ∧ TermOutput m supply out := by
  obtain ⟨c,e,inst,em,read,install,forward,_,_⟩ := mixed_forward_reach check supply
  have exactSort := (Administration.emitted_rows_for (show emitFor m.language m.spec false = .ok c from em)).2.1
  obtain ⟨selected,ok,back⟩ : ∃ h, DerivedEvaluator.install e (.base c.sort) supply = .ok h ∧ h.backend = .forwardDeclarations := by
    rw [exactSort]
    exact ⟨inst,install,forward⟩
  exact ⟨_,publish_term derived em read ok interface,rfl,rfl,em,back⟩

/-- The selected backend's ordered target clauses and the actual reader
entry agree, including the input sort used by the output query. -/
theorem TermOutput.compiled {m : Machine} {supply : List String} {out : DerivedEvaluator.Output}
    (h : TermOutput m supply out) :
    compileAt? out.entry (.base out.code.sort) = some out.target ∧ out.target.entry = out.entry := by
  have exactOutput : compileAt? out.entry (.base out.code.sort) = some out.target := by
    simpa only [DerivedEvaluator.Certifies,h.forward] using out.installed.evidence
  exact ⟨exactOutput,(Uniform.DeclaredRewriteRules.compileAt_spec exactOutput).1⟩

/-- The caller supplies well-sorted source objects in its own free and bound
contexts. The returned program's load and final-value tags are typed at its
actual read entry, and its resume/stop budgets have the usual path meaning. -/
theorem TermOutput.value_query {m : Machine} {supply : List String} {out : DerivedEvaluator.Output}
    (result : TermOutput m supply out) (covered : MixedSource m.language m.spec)
    (env : Engine.RelationEnv) {free : FreeTypeContext} {Γ : List TypeExpr} {sort : String}
    (decl : sort ∈ m.language.typeNames) {s t : Pattern}
    (start : OpenPatternWellSorted m.language free Γ (.base sort) s)
    (goal : OpenPatternWellSorted m.language free Γ (.base sort) t) :
    let a := out.load (termInput result.term sort s)
    let b := value out.code.layout sort t
    let l := out.entry.language.eraseBinderMetadata
    OpenPatternWellSorted l free Γ (.base out.code.sort) a ∧ OpenPatternWellSorted l free Γ (.base out.code.sort) b ∧
      (((∃ depth fuel, out.target.reach env Γ a b fuel depth = .yes) ↔ Relation.ReflTransGen (Step env l) a b) ∧
        ∀ fuel depth, out.target.reach env Γ a b fuel depth = .no → ¬Relation.ReflTransGen (Step env l) a b) := by
  dsimp only
  rw [load_termInput]
  obtain ⟨one,two⟩ := mixed_port_types covered result.emitted out.read decl start goal
  have layout := Administration.emitted_rows_for (show emitFor m.language m.spec false = .ok out.code from result.emitted)
  have incoming : OpenPatternWellSorted out.entry.language.eraseBinderMetadata free Γ (.base out.code.sort)
      (load out.code.layout sort s) := by simpa only [layout.1,layout.2.1] using one
  exact ⟨incoming,by simpa only [layout.1,layout.2.1] using two,reach_exact result.compiled.1 env Γ incoming⟩

/-- The finite check on the authored inputs supplies an actual compiler
output, its provenance and the source class for its value-query law. -/
theorem authored_forward_checked {lib : ModuleProgram.Library} {src : Module} {text : String} {policy : ApplicationPolicy}
    (accepted : authoredForwardCheck lib src text policy = true)
    (supply : List String) (interface : AuthoredDispatchMachine.Interface) :
    ∃ m out, deriveModule lib src text policy = .ok m ∧ mixedForwardCheck m.language m.spec = true ∧
      DerivedEvaluator.compile lib src text supply interface policy = .ok out ∧ TermOutput m supply out := by
  obtain ⟨m,read,check⟩ := (authoredForwardCheck_iff ..).mp accepted
  obtain ⟨out,compiled,provenance⟩ := authored_forward_output read check supply interface
  exact ⟨m,out,read,check,compiled,provenance⟩

#print axioms authored_forward_checked
#print axioms TermOutput.value_query
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
