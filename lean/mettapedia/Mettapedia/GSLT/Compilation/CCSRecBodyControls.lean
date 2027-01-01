module

public import Mettapedia.GSLT.Compilation.AuthoredProcessCorrespondence
public import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public import Mettapedia.Languages.ProcessCalculi.CCS.RecursiveSteps
public meta import Mettapedia.GSLT.Compilation.AuthoredProcessCorrespondence
public meta import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public meta import Mettapedia.Languages.ProcessCalculi.CCS.RecursiveSteps
-- the kernel decision that reads the CCSRec module (`emitted`) renders row indices with
-- Nat.repr, which is not exposed upstream
import all Init.Data.Repr

/-! # A recursive CCS call through the authored compiler entry

The sole guarded definition is A₀() = τ.A₁(). Looking up A₀ returns
that body, while looking up A₁ or consulting an empty definition list
returns no body. The query below observes the single CallTau move.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.CCSRecBodyControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef
open WellSorted (FreeTypeContext OpenPatternWellSorted checkOpenPatternWellSorted_sound)
open EquationSemantics (BinderScope)
open SortedRewriting
open Mettapedia.Languages.ProcessCalculi.CCS
open Mettapedia.GSLT.Corpus (ccsRec ccsRecCanonical ccsRecSignatures)
open Mettapedia.GSLT.Compilation.Uniform
open Uniform.TypedCorrespondenceModules (procSort)

def start := Recursive.call 0 []
def continuation := Recursive.call 1 []
protected def definition : Recursive.Definition := ⟨0,[tau continuation]⟩
open Mettapedia.GSLT.Compilation.CCSRecBodyControls (definition)
def definitions := [definition]
def provider := Recursive.definitionsEnv definitions

def key := Recursive.constant 0
def arguments := Recursive.arguments []
def bodyRow := [key,arguments,sum [tau continuation]]

theorem guarded_definition : Recursive.admits definitions = true := by decide +kernel

/-- Only the head and arguments of this particular definition can produce a row. -/
private theorem looked_up {k a : Pattern} {gs : List Pattern} (found : Recursive.body definitions k a = some gs) :
    k = key ∧ a = arguments ∧ gs = [tau continuation] := by
  obtain ⟨d,names,hd,ha,hg⟩ := Recursive.body_some found
  obtain rfl : d = definition := by simpa [definitions] using Recursive.lookup_mem hd
  have same : k = key := by
    by_contra diff
    have other : Recursive.constant 0 ≠ k := fun eq => diff eq.symm
    simp [Recursive.lookup,definitions,List.range_succ,other] at hd
  change (if a = arguments then some [] else none) = some names at ha
  split at ha
  · rename_i eq
    obtain rfl := Option.some.inj ha
    exact ⟨same,eq,hg.trans (by decide +kernel)⟩
  · contradiction

private theorem offered {rel : String} {asked row : List Pattern} (h : row ∈ provider.tuples rel asked) :
    rel = "Body" ∧ asked.length = 3 ∧ row = bodyRow := by
  change row ∈ (match rel, asked with
    | "Body",[k,a,_] => match Recursive.body definitions k a with
      | some gs => [[k,a,sum gs]]
      | none => []
    | _,_ => []) at h
  split at h
  · rename_i k a display
    cases hb : Recursive.body definitions k a with
    | none => simp [hb] at h
    | some gs =>
      obtain ⟨rfl,rfl,rfl⟩ := looked_up hb
      exact ⟨rfl,rfl,by simpa only [hb,List.mem_singleton,bodyRow] using h⟩
  · contradiction

/-- The provider returns a closed and correctly sorted row even when the
call asks with an open guard bag in the third position. -/
theorem body_present (display : Pattern) : provider.tuples "Body" [key,arguments,display] = [bodyRow] := by
  rw [provider,Recursive.definitionsEnv_body]
  have h : Recursive.body definitions key arguments = some [tau continuation] := by decide +kernel
  rw [h]
  rfl

theorem sorted_rows {rel : String} {asked row : List Pattern} {types : List TypeExpr}
    (declared : relationArgTypes? ccsRecSignatures rel asked.length = some types)
    (member : row ∈ provider.tuples rel asked) : RowSorted ccsRec FreeTypeContext.empty types row := by
  obtain ⟨rfl,size,rfl⟩ := offered member
  rw [size] at declared
  have signature : relationArgTypes? ccsRecSignatures "Body" 3 =
      some [.base "Const",.base "Args",procSort] := by decide +kernel
  rw [signature] at declared
  obtain rfl := Option.some.inj declared
  exact .cons (checkOpenPatternWellSorted_sound (by decide +kernel))
    (.cons (checkOpenPatternWellSorted_sound (by decide +kernel))
      (.cons (checkOpenPatternWellSorted_sound (by decide +kernel)) .nil))

theorem data_rows : QueryPremises.DataRows provider ccsRec := by
  intro rel asked row member data
  rcases List.mem_append.mp member with builtin | external
  · exact EquationRules.Controls.empty_dataRows ccsRec rel asked row
      (by simpa [QueryPremises.queryRows,RelationEnv.empty] using builtin) data
  · obtain ⟨_,_,rfl⟩ := offered external
    decide +kernel

theorem authored_correct : CompiledGSLT.RunsAsSortedGSLT provider ccsRec ccsRecCanonical procSort [] :=
  AuthoredProcessCorrespondence.ccsRec_authored provider sorted_rows data_rows

def callRule := ccsRecCanonical.rewrites[4]'(by decide)
def seed (k : Pattern) : Bindings := [("A",arguments),("K",k)]
def result : Bindings := [("p",continuation),("m",.collection .hashBag [] none)] ++ seed key
def query : Premise := .relationQuery "Body" [.fvar "K",.fvar "A",
  .apply "CSum" [.collection .hashBag [tau (.fvar "p")] (some "m")]]

theorem call_tau_row : callRule.name = "CallTau" ∧ callRule.premises = [query] := by decide +kernel

theorem matched_body : engineBasePremises provider ccsRecCanonical (seed key) query = [result] := by decide +kernel

/-- The same query on the undefined continuation has no external row, at any output pattern. -/
theorem missing_constant (display : Pattern) :
    provider.tuples "Body" [Recursive.constant 1,arguments,display] = [] := by
  rw [provider,Recursive.definitionsEnv_body]
  have absent : Recursive.body definitions (Recursive.constant 1) arguments = none := by decide +kernel
  rw [absent]

theorem absent_premises :
    engineBasePremises provider ccsRecCanonical (seed (Recursive.constant 1)) query = [] ∧
    engineBasePremises RelationEnv.empty ccsRecCanonical (seed key) query = [] := by decide +kernel

theorem call_tau_step : SortedStep (engineBasePremises provider) ccsRecCanonical FreeTypeContext.empty
    [] procSort start continuation := by
  refine ⟨1,.rule (rule := callRule) (scope := BinderScope.empty) (initialBindings := seed key)
    (finalBindings := result) (List.getElem_mem ..) (by decide +kernel) ?_
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  rw [call_tau_row.2]
  have answer : result ∈ engineBasePremises provider ccsRecCanonical (seed key) query := by rw [matched_body]; simp
  exact .cons (.relationQuery answer) (.nil _)

abbrev publicCompile := ModuleProgram.compileAt Corpus.CCSRec.library Corpus.CCSRec.module procSort []

private theorem source_of_read {entry : ModuleProgram.Entry}
    (read : ModuleProgram.read Corpus.CCSRec.library Corpus.CCSRec.module = .ok entry) :
    entry.language = ccsRec ∧ entry.signatures = ccsRecSignatures := by
  have origin := ((ModuleProgram.read_iff ..).mp read).1
  have lang := Corpus.ccsRec_loaded
  have sigs := Corpus.ccsRec_signatures
  change ((ModuleSource.elaborateWithLogic Corpus.CCSRec.library Corpus.CCSRec.module).map Sigma.fst).toOption = _ at lang
  change ((ModuleSource.elaborateWithLogic Corpus.CCSRec.library Corpus.CCSRec.module).map
    (fun t => t.2.1.relationDeclarations)).toOption = _ at sigs
  rw [origin] at lang sigs
  exact ⟨Option.some.inj lang,Option.some.inj sigs⟩

private theorem emitted : ∃ out, publicCompile = .ok out := by
  obtain ⟨program,lowered,_,_⟩ := authored_correct
  have found : (ModuleProgram.read Corpus.CCSRec.library Corpus.CCSRec.module).isOk = true := by decide +kernel
  cases h : ModuleProgram.read Corpus.CCSRec.library Corpus.CCSRec.module with
  | error err => rw [h] at found; contradiction
  | ok entry =>
    obtain ⟨lang,sigs⟩ := source_of_read h
    let out : ModuleProgram.Output procSort := ⟨entry,program⟩
    refine ⟨out,(ModuleProgram.compileAt_iff Corpus.CCSRec.library Corpus.CCSRec.module procSort [] out).mpr
      ⟨h,?_,?_⟩⟩
    · change CompiledGSLT.checks entry.signatures entry.language.eraseBinderMetadata procSort [] = true
      rw [sigs,lang,Corpus.ccsRec_canonical]
      decide_cbv
    · change EquationRules.clausesOf entry.language.eraseBinderMetadata [] = .ok program
      rw [lang,Corpus.ccsRec_canonical]
      exact lowered

private theorem entry_views {out : ModuleProgram.Output procSort} (made : publicCompile = .ok out) :
    out.entry.language = ccsRec ∧ out.entry.signatures = ccsRecSignatures :=
  source_of_read ((ModuleProgram.compileAt_iff Corpus.CCSRec.library Corpus.CCSRec.module procSort [] out).mp made).1

/-- Both external row laws at the exact entry stored by the public compiler. -/
theorem row_laws {out : ModuleProgram.Output procSort} (made : publicCompile = .ok out) :
    out.entry.SortedRows provider ∧ QueryPremises.DataRows provider out.entry.language := by
  obtain ⟨lang,sigs⟩ := entry_views made
  constructor
  · intro rel asked row types selected member
    rw [sigs] at selected
    rw [lang]
    exact sorted_rows selected member
  · rw [lang]
    exact data_rows

/-- The public demand query for the continuation returns yes at some finite fuel. -/
theorem call_tau_query : ∃ (out : ModuleProgram.Output procSort) (fuel : Nat),
    publicCompile = .ok out ∧ out.askMove provider [] start continuation fuel = .yes := by
  obtain ⟨out,h⟩ := emitted
  have canonical := (congrArg LanguageDef.Source.eraseBinderMetadata (entry_views h).1).trans Corpus.ccsRec_canonical
  obtain ⟨sorted,data⟩ := row_laws h
  let s : ObjectTerm out.entry.language.eraseBinderMetadata [] procSort :=
    ⟨start,by rw [canonical]; exact checkOpenPatternWellSorted_sound (by decide +kernel)⟩
  let t : ObjectTerm out.entry.language.eraseBinderMetadata [] procSort :=
    ⟨continuation,by rw [canonical]; exact checkOpenPatternWellSorted_sound (by decide +kernel)⟩
  have m : TypedEquations.ObjectMove provider out.entry.language.eraseBinderMetadata [] procSort s t := by
    left
    change SortedStep _ _ _ [] procSort start continuation
    rw [canonical]
    exact call_tau_step
  obtain ⟨fuel,found⟩ := (ModuleProgram.askMove_exact h provider sorted data [] nil_mem_collectionFreeContexts_empty s t).1.mpr m
  exact ⟨out,fuel,h,found⟩

/-- Run the public single-move query with the supplied fuel. -/
def replay (fuel : Nat) := publicCompile.toOption.map fun out =>
  out.askMove provider [] start continuation fuel

#guard replay 100 == some .yes
#guard (publicCompile.toOption.map fun out => (out.askMove RelationEnv.empty [] start continuation 100,
  out.askMove provider [] continuation start 100)) == some (.no,.no)

end Mettapedia.GSLT.Compilation.CCSRecBodyControls

