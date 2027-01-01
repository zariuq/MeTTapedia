module

public import Mettapedia.GSLT.Compilation.DemandPremises
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CarrierTyping
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Machines.Table.Native

/-! # Sorted observations of compiled first-order root rewrites

A request fixes both endpoint sorts. Check the input, run the installed
schemata, and decode and check each returned row. The two sorts may differ.
The caller supplies a source reading and receives any error from that reading
or the root compiler.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.SortedRootObservation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open Step.Bridges.Machines.Table (successors Schema)
open RootRewritesOnTheStep (encode)

structure Program where
  language : LanguageDef.Source
  schemas : List Schema
  compiled : RootRewritesOnTheStep.compile language = .ok schemas

inductive Refusal (ε : Type) where
  | source (reason : ε)
  | compiler (reason : RootRewritesOnTheStep.Refusal)
  deriving Repr

/-- Preserve the chosen module reader's diagnostics and use the public root compiler. -/
def prepare {ε : Type} : Except ε LanguageDef.Source → Except (Refusal ε) Program
  | .error reason => .error (.source reason)
  | .ok l => match checked : RootRewritesOnTheStep.compile l with
    | .error reason => .error (.compiler reason)
    | .ok schemas => .ok ⟨l,schemas,checked⟩

namespace Program

def rows (p : Program) (sourceType : TypeExpr) (s : Pattern) : List Expr :=
  if checkCarrierTyped p.language sourceType s then successors p.schemas (encode s) else []

def read (p : Program) (outputType : TypeExpr) (row : Expr) : Option Pattern := do
  let value ← DemandPremises.decodePattern row
  if checkCarrierTyped p.language outputType value then some value else none

def answers (p : Program) (sourceType outputType : TypeExpr) (s : Pattern) : List Pattern :=
  (p.rows sourceType s).filterMap (p.read outputType)

theorem rows_iff (p : Program) (env : RelationEnv) (sourceType : TypeExpr) (s : Pattern) (row : Expr) :
    row ∈ p.rows sourceType s ↔ CarrierTyped p.language sourceType s ∧
      ∃ t, Step (engineBasePremises env) p.language s t ∧ row = encode t := by
  unfold rows
  by_cases typed : checkCarrierTyped p.language sourceType s = true
  · rw [ite_eq_left typed, Step.Bridges.Machines.Table.mem_successors_iff _ (RootRewritesOnTheStep.compile_closed p.compiled)]
    constructor
    · exact fun step => ⟨checkCarrierTyped_eq_true_iff.mp typed,RootRewritesOnTheStep.rootStep_image p.compiled step⟩
    · rintro ⟨_,t,h,rfl⟩
      exact RootRewritesOnTheStep.rootStep_of_step p.compiled h
  · have noType : ¬CarrierTyped p.language sourceType s := fun h => typed (checkCarrierTyped_eq_true_iff.mpr h)
    simp [typed,noType]

theorem answers_iff (p : Program) (env : RelationEnv) (sourceType outputType : TypeExpr) (s t : Pattern) :
    t ∈ p.answers sourceType outputType s ↔
      CarrierTyped p.language sourceType s ∧ CarrierTyped p.language outputType t ∧
        Step (engineBasePremises env) p.language s t := by
  unfold answers
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨row,member,result⟩
    obtain ⟨src,v,hv,rfl⟩ := (p.rows_iff env sourceType s row).mp member
    change (DemandPremises.decodePattern (encode v)).bind _ = _ at result
    rw [DemandPremises.decodePattern_encoded] at result
    change (if checkCarrierTyped p.language outputType v then some v else none) = some t at result
    split at result
    · rename_i typed
      cases result
      exact ⟨src,checkCarrierTyped_eq_true_iff.mp typed,hv⟩
    · contradiction
  · rintro ⟨src,out,h⟩
    refine ⟨encode t,(p.rows_iff env sourceType s _).mpr ⟨src,t,h,rfl⟩,?_⟩
    simp [read,DemandPremises.decodePattern_encoded,checkCarrierTyped_eq_true_iff.mpr out]

/-- Every checked output is witnessed by an admitted firing from a state
displaying the input row. Every such firing displaying that output is returned. -/
theorem answers_iff_firing (p : Program) {sourceType outputType : TypeExpr} {s t : Pattern}
    {st : SState Nat} (reading : ReadsBag st {encode s}) :
    t ∈ p.answers sourceType outputType s ↔
      CarrierTyped p.language sourceType s ∧ CarrierTyped p.language outputType t ∧
      ∃ g : RuleSyntax.Firing Nat E (RuleSyntax.Program.ofList (rootRules p.schemas)) st.frame,
        ∃ adm : (schematicStep Nat (rootRules p.schemas)).Admits g,
          ReadsBag ((schematicStep Nat (rootRules p.schemas)).result g adm) {encode t} := by
  rw [p.answers_iff RelationEnv.empty,
    ← Step.Bridges.Machines.Table.successor_iff_firing _ (RootRewritesOnTheStep.compile_closed p.compiled) reading,
    Step.Bridges.Machines.Table.mem_successors_iff _ (RootRewritesOnTheStep.compile_closed p.compiled),
    RootRewritesOnTheStep.rootStep_encode_iff (relEnv := RelationEnv.empty) p.compiled]

end Program

/-- Run a query against any specified source reading, retaining its failure if present. -/
def run {ε : Type} (source : Except ε LanguageDef.Source) (sourceType outputType : TypeExpr) (s : Pattern) :
    Except (Refusal ε) (List Pattern) :=
  (prepare source).map fun p => p.answers sourceType outputType s

@[simp] theorem run_source_error {ε : Type} (reason : ε) (sourceType outputType : TypeExpr) (s : Pattern) :
    run (.error reason) sourceType outputType s = .error (.source reason) := rfl

theorem run_compiler_error {ε : Type} (lang : LanguageDef.Source) (reason : RootRewritesOnTheStep.Refusal)
    (refused : RootRewritesOnTheStep.compile lang = .error reason) (sourceType outputType : TypeExpr) (s : Pattern) :
    run (ε := ε) (.ok lang) sourceType outputType s = .error (.compiler reason) := by
  simp only [run,prepare]
  split
  · rename_i h
    rw [refused] at h
    cases h
    rfl
  · rename_i h
    rw [refused] at h
    contradiction

theorem run_ok {ε : Type} (p : Program) (sourceType outputType : TypeExpr) (s : Pattern) :
    run (ε := ε) (.ok p.language) sourceType outputType s = .ok (p.answers sourceType outputType s) := by
  rcases p with ⟨l,rs,checked⟩
  simp only [run,prepare]
  split
  · rename_i h
    rw [checked] at h
    contradiction
  · rename_i h
    rw [checked] at h
    cases h
    rfl

end Mettapedia.GSLT.Compilation.SortedRootObservation

