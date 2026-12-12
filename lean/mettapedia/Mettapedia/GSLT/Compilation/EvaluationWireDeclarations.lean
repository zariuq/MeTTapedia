module

public import Mettapedia.GSLT.Compilation.EvaluationWireHosting
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationSites
import all Mettapedia.GSLT.Compilation.EvaluationWirePaths
import all Mettapedia.GSLT.Compilation.EvaluationWireReader

/-! # Issuing an evaluator contraction from a stored equation in wire syntax

An ordinary stored rule has a native metavariable in each schema slot.
An object that contains a free variable instead carries an explicit fv
tag. The declaration directory is separate from the data occurrences.
Every issued receipt is derived from both live reads. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Engine (RelationEnv)
open GeneralFirstOrderProjection (FirstOrder)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Store)
open EvaluationMetagraphValues (tag name tree)
open EvaluationStoredEquation (Snapshot Receipt Use stored issue)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (text)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (sym)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (cell)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (form)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (readText)

def variableLeaf (x : String) : Tree := .leaf (true :: true :: tag x)

mutual
  def schema : Pattern → Tree
    | .fvar x => variableLeaf x
    | .apply op args => form "ap" [text op,schemaSpine args]
    | p => wire p
  def schemaSpine : List Pattern → Tree
    | [] => sym "nil"
    | x::xs => cell (schema x) (schemaSpine xs)
end
mutual
  def readSchema : Tree → Option Pattern
    | .leaf (true :: true :: bits) => (name bits).map .fvar
    | .node h [key,children] =>
      if name h = some "ap" then do return .apply (←readText key) (←readSchemaSpine children) else none
    | _ => none
  def readSchemaSpine : Tree → Option (List Pattern)
    | .leaf (true :: false :: bits) => if name bits = some "nil" then some [] else none
    | .node h [a,b] => if name h = some "cell" then do return (← readSchema a) :: (← readSchemaSpine b) else none
    | _ => none
end

private theorem schema_list (xs : List Pattern) (good : ∀ x ∈ xs, readSchema (schema x) = some x) :
    readSchemaSpine (schemaSpine xs) = some xs := by
  induction xs with
  | nil => simp [schemaSpine,sym,readSchemaSpine]
  | cons x xs ih =>
    simp [schemaSpine,cell,form,readSchemaSpine,good x List.mem_cons_self,ih (fun y mem => good y (List.mem_cons_of_mem _ mem))]

theorem schema_exact {s : Pattern} (ordinary : FirstOrder s) : readSchema (schema s) = some s := by
  induction ordinary with
  | metavariable x => simp [schema,variableLeaf,readSchema]
  | constructor op args _ ih => simp [schema,form,text,readSchema,readText,schema_list args ih]

def equation (lhs rhs : Pattern) := form "=" [schema lhs,schema rhs]

def equation? : Tree → Option (Pattern × Pattern)
  | .node h [left,right] => if name h = some "=" then do return (←readSchema left,←readSchema right) else none
  | _ => none

theorem equation_exact {l r : Pattern} (ls : FirstOrder l) (rs : FirstOrder r) :
    equation? (equation l r) = some (l,r) := by simp [equation,equation?,form,schema_exact ls,schema_exact rs]

variable {O : Type} [DecidableEq O] {m : Machine}

/-- Decode data and rule occurrences according to their designated roles.
A malformed live value decodes to an opaque leaf. It cannot provide a
constructor application or a stored equation to the issuer. -/
def sourceStore (snap : Snapshot O m.language) (w : World O) : Store O where
  live := w.roots.live
  label o := (do
    let raw ← w.sees o
    if (List.finRange m.language.rewrites.length).any (fun i => snap.occurrence i == o) then
      let (l,r) ← equation? raw
      return stored l r
    else return tree (← readWire raw)).getD (.leaf [])

def Holds (snap : Snapshot O m.language) (w : World O) : Prop :=
  ∀ i, w.sees (snap.occurrence i) = some (equation m.language.rewrites[i].left m.language.rewrites[i].right)

private theorem alive {w : World O} {o : O} {v : Tree} (read : w.sees o = some v) : o ∈ w.roots.live := by
  by_contra absent
  simp [World.sees,Roots.read,absent] at read

theorem holds_projection (snap : Snapshot O m.language) (w : World O) (holds : Holds snap w)
    (fo : FirstOrderRows m.language) : snap.Held (sourceStore snap w) := by
  intro i
  have found := holds i
  obtain ⟨_,ls,rs⟩ := fo _ (List.getElem_mem i.isLt)
  exact ⟨alive found,by simp [sourceStore,found,equation_exact ls rs]⟩

private theorem data_projection (snap : Snapshot O m.language) (w : World O) {o : O} {s : Pattern}
    (read : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o) :
    (sourceStore snap w).label o = tree s := by
  simp [sourceStore,read,apart]

def issueAt (m : Machine) (snap : Snapshot O m.language) (w : World O) (o : O) : List (Receipt O) :=
  match (w.sees o).bind readWire with
  | none => []
  | some s => issue m snap (sourceStore snap w) o s

/-- All source uses are issued, and every issued receipt cites the
source occurrence whose current stored syntax actually yielded it. -/
theorem issue_iff (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) (snap : Snapshot O m.language) (w : World O) (o : O) (whole : Pattern) (r : Receipt O)
    (holds : Holds snap w) (data : w.sees o = some (wire whole)) (separate : ∀ i, snap.occurrence i ≠ o) :
    r ∈ issueAt m snap w o ↔ ∃ i, Use m env snap o whole i r := by
  simpa only [issueAt,data,Option.bind_some,wire_roundtrip] using EvaluationStoredEquation.issued_all_iff m ordinary fo env
    snap (sourceStore snap w) o whole r (holds_projection snap w holds fo) (alive data) (data_projection snap w data separate) separate

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
