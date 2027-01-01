module

public import Mettapedia.GSLT.Compilation.EvaluationNamedExchangeTables
-- decide evaluates runner proof-head names with String.startsWith (string slicing and patterns)
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
-- decide_cbv reduces String.Slice.Pos.prevn and Array.extract.loop
import all Init.Data.String.FindPos
import all Init.Data.Array.Basic
-- decide_cbv reduces ByteArray/UInt8 equality on String
import all Init.Data.ByteArray.Basic
import all Init.Data.UInt.Basic

/-! # The named public exchange and its canonical evaluator

The authored display names and the canonical declarations yield the same
ordered Transform program. Equality includes every possible fuel and
depth observation of the public value query.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec Machine deriveModule deriveModule_iff issues issues_iff read_iff)
open LanguageDef.ModuleSource
open Uniform.DeclaredRewriteRules (compileAt_spec)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (guest named strategy raw_read named_read guest_read source_gate)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (staticOK conditions named_ok guest_ok)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (text)

protected abbrev authored := DeclaredRewriteRuleControls.PermutingRule.module
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (authored)
protected def asMachine (l : LanguageDef.Source) (ok : staticOK l = true) (order : issues l strategy = []) : Machine :=
  ⟨l,strategy,by
    obtain ⟨valid,_,_,_,quiet,_,_⟩ := conditions ok
    have free := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok).1).1).1).2
    exact ⟨valid,(issues_iff ..).mp order,free,fun r h p k => by rw [quiet r h] at k; cases k⟩⟩
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (asMachine)
protected def surface := asMachine named named_ok (by decide_cbv)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (surface)
protected def core := asMachine guest guest_ok (by decide_cbv)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (core)

private theorem derived_from {src : Module} {m : Machine} (s : m.spec = strategy)
    (source : (elaborate [] src).toOption = some m.language) : deriveModule [] src text = .ok m := by
  apply (deriveModule_iff ..).mpr
  constructor
  · cases h : elaborate [] src with
    | error err => rw [h] at source; contradiction
    | ok l => rw [h] at source; exact congrArg Except.ok (Option.some.inj source)
  · rw [s,←read_iff]; cbv

protected theorem names_derived : deriveModule [] authored text = .ok surface :=
  derived_from rfl (CheckedViews.of_rows raw_read named_read).1
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (names_derived)

protected theorem core_derived : deriveModule [] coreModule text = .ok core :=
  derived_from rfl (core_read.trans guest_read)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (core_derived)

private theorem layouts : layout named = layout guest := by decide_cbv

/-- All public fields on which a reach query depends, plus its relation
signatures and the name supply. The two entries can retain different
source display metadata. -/
structure ExchangeOutputs (a b : DerivedEvaluator.Output) : Prop where
  namedTerm : a.boundary = .term
  coreTerm : b.boundary = .term
  names : a.names = b.names
  layout : a.code.layout = b.code.layout
  sort : a.code.sort = b.code.sort
  language : a.entry.language.eraseBinderMetadata = b.entry.language.eraseBinderMetadata
  signatures : a.entry.signatures = b.entry.signatures
  clauses : a.target.clauses = b.target.clauses
  namedForward : a.installed.backend = .forwardDeclarations
  coreForward : b.installed.backend = .forwardDeclarations

/-- Existence and full agreement of the *returned* outputs of the two public
compiler calls, for arbitrary supply and dispatch interface. -/
theorem named_public_outputs (supply : List String) (interface : AuthoredDispatchMachine.Interface) :
    ∃ a b, DerivedEvaluator.compile [] authored text supply interface = .ok a ∧
      DerivedEvaluator.compile [] coreModule text supply interface = .ok b ∧ ExchangeOutputs a b := by
  obtain ⟨b,compiled,cert⟩ := authored_forward_output core_derived source_gate supply interface
  obtain ⟨_,_,_,_,_,base,located⟩ := conditions named_ok
  obtain ⟨c,em⟩ := (emitFor_coverage named strategy false).mpr ⟨base,located⟩
  have emCore : emitFor guest strategy false = .ok b.code := cert.emitted
  have same := named_read_equals_core em emCore
  rw [b.read] at same
  obtain ⟨e,read,lang,sigs⟩ : ∃ e, ModuleProgram.read [] c.module_ = .ok e ∧
      e.language.eraseBinderMetadata = b.entry.language.eraseBinderMetadata ∧ e.signatures = b.entry.signatures := by
    cases h : ModuleProgram.read [] c.module_ with
    | error err => rw [h] at same; contradiction
    | ok e =>
      rw [h] at same
      exact ⟨e,rfl,Prod.mk.inj (Option.some.inj same)⟩
  have aLayout := Administration.emitted_rows_for em
  have bLayout := Administration.emitted_rows_for emCore
  have portLayout := aLayout.1.trans (layouts.trans bLayout.1.symm)
  have sort : c.sort = b.code.sort := aLayout.2.1.trans ((congrArg Layout.state layouts).trans bLayout.2.1.symm)
  obtain ⟨⟨covered,directions⟩,genuine⟩ := Bool.and_eq_true_iff.mp source_gate |>.imp_left Bool.and_eq_true_iff.mp
  have mixed : MixedSource core.language core.spec := (mixedSourceCheck_iff ..).mp covered
  obtain ⟨valid,empty,present⟩ := mixed_static_gates (m := core) covered cert.emitted b.read
  obtain ⟨rows,witness⟩ := mixed_forward_table (m := core) mixed
    (fun r mem => (directionalRowCheck_iff r).mp (List.all_eq_true.mp directions r mem))
    (by change ∃ r ∈ guest.rewrites, r.bindings.isSome = true ∧ ReferenceStep.readsByCapture r = false
        simpa only [List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true'] using genuine) cert.emitted b.read
  obtain ⟨installed,selected,back,target⟩ := selects_directional e c.sort supply (lang ▸ valid) (lang ▸ empty)
    (by rwa [lang,sort]) (lang ▸ rows) (lang ▸ witness)
  let a : DerivedEvaluator.Output := ⟨.term,c,supply,e,read,installed⟩
  have published := publish_term names_derived (show emit surface = .ok c from em) read selected interface
  have program := (compileAt_spec target).2
  rw [lang] at program
  have sameClauses := Option.some.inj (program.symm.trans (compileAt_spec cert.compiled.1).2)
  exact ⟨a,b,published,compiled,rfl,cert.term,cert.names.symm,portLayout,sort,lang,sigs,sameClauses,back,cert.forward⟩

/-- Both public queries have the same verdict at every finite budget,
including incomplete exploration. -/
theorem ExchangeOutputs.verdict {a b : DerivedEvaluator.Output} (agreement : ExchangeOutputs a b)
    (env : Engine.RelationEnv) (Γ : List TypeExpr) (sort : String) (s t : Pattern) (fuel depth : Nat) :
    a.target.reach env Γ (a.load (termInput agreement.namedTerm sort s)) (value a.code.layout sort t) fuel depth =
      b.target.reach env Γ (b.load (termInput agreement.coreTerm sort s)) (value b.code.layout sort t) fuel depth := by
  have forward (o : DerivedEvaluator.Output) (back : o.installed.backend = .forwardDeclarations) :
      o.target.entry = o.entry := by
    apply (Uniform.DeclaredRewriteRules.compileAt_spec (entry := o.entry) (out := o.target) ?_).1
    simpa only [DerivedEvaluator.Certifies,back] using o.installed.evidence
  simp only [load_termInput,ModuleProgram.Output.reach,forward a agreement.namedForward,forward b agreement.coreForward,
    agreement.layout,agreement.sort,agreement.language,agreement.clauses]

#print axioms named_public_outputs
#print axioms ExchangeOutputs.verdict
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls
