module

public import Mettapedia.GSLT.Compilation.EvaluationRegisteredQueries
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationReflection

import all Mettapedia.GSLT.Compilation.EvaluationRegisteredQueries
import all Mettapedia.GSLT.Compilation.EvaluationStoredEquationReflection
import all Batteries.Data.List.Basic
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
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
import all Mettapedia.GSLT.Compilation.EvaluationWireDeclarations
@[expose] public section

/-! # The named declaration read and the encoded addressed firing

A checked publication supplies two concrete live addresses: the declaration
at its own root and the data redex inside its encoded argument list.
The literal addressed residual is specific to the issued receipt.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Engine (RelationEnv)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open RulePositions (probe anywhere anywhere_exact)
open ClosedValues (ground)
open EvaluationStoredEquation (Snapshot Receipt Use)
open EvaluationMetagraphValues (tree tree_injective)
open private alive from Mettapedia.GSLT.Compilation.EvaluationWireDeclarations

private theorem read_of_probe (m : RulePositions.Policy) (t : Tree) (p : Path) (v : Tree)
    (found : probe m t p = some v) : part? t p = some v := by
  induction p generalizing t with
  | nil => exact found
  | cons i ps ih =>
    cases t with
    | leaf bits => contradiction
    | node tag xs =>
      simp only [probe] at found
      split at found <;> try contradiction
      obtain ⟨x,hit,rest⟩ := Option.bind_eq_some_iff.mp found
      simpa only [part?,hit,Option.bind_some] using ih _ rest

variable {O : Type} [DecidableEq O] {m : Machine}

def physicalStore (w : World O) : Store O := ⟨w.roots.live,fun o => (w.sees o).getD (.leaf [])⟩

def rawEvent (r : Receipt O) := ScopedTransferFiring.receipt (r.declaration,[]) (r.subject,route r.path)
  (equation r.lhs r.rhs) (wire r.redex) (wire r.answer)

omit [DecidableEq O] in
theorem event_addresses (r : Receipt O) :
    (rawEvent r).selection.read = [.site (r.declaration,[])] ∧
    (rawEvent r).selection.taken = [.site (r.subject,route r.path)] ∧
    (rawEvent r).selection.made = [.output (r.subject,route r.path)] := ⟨rfl,rfl,rfl⟩

theorem issued_edit {env : RelationEnv} {snap : Snapshot O m.language} {w : World O}
    {o s i r} (used : Use m env snap o s i r) (data : w.sees o = some (wire s)) :
    Edit ((physicalStore w).label r.subject) (route r.path) (wire r.answer) (wire r.result) := by
  have result := (replace_exact ..).mpr used.geometry.2.2.2.2.2.2
  rw [EvaluationObjectPorts.tree_put] at result
  obtain ⟨u,put,same⟩ := Option.map_eq_some_iff.mp result
  rw [←replace_exact,← tree_injective same]
  simpa only [physicalStore,used.geometry.2.1,data,Option.getD_some] using put_route _ put

/-- Each issued write has an admitted event with precisely the named read
and take, an actual RuleDomains firing on the physical encodings, and a
persistent heap result giving that very addressed store. The terminal
knowledge is carried out of the firing. -/
theorem physical_publication (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) (snap : Snapshot O m.language) (w : World O) (o : O) (s : Pattern) (r : Receipt O)
    (can : Write O → Bool) {out : Tree} (held : Holds snap w) (data : w.sees o = some (wire s))
    (apart : ∀ i, snap.occurrence i ≠ o) (ready : publishAt? m snap w o r can = some out)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k) :
    let read := equation r.lhs r.rhs
    let before := worldState w k
    let afterK := k ++ [(wire r.redex,wire r.redex),(read,read)]
    (rawEvent r).Admits ground (expose anywhere before) ∧ (rawEvent r).information ground (expose anywhere before) = afterK ∧
    ∃ after, Changes w o (route r.path) (wire r.answer) after ∧ after.sees o = some out ∧ Holds snap after ∧
      Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere (ScopedTransferFiring.code read (wire r.redex) (wire r.answer)))
        ground before (worldState after afterK) can := by
  obtain ⟨⟨i,used⟩,allowed,output⟩ := (publish_iff m ordinary fo env snap w o s r can out held data apart).mp ready
  obtain ⟨declaration,subject,_,lhs,rhs,redex,_⟩ := used.geometry
  let st := physicalStore w
  have ruleRead : w.sees r.declaration = some (equation r.lhs r.rhs) := by rw [declaration,lhs,rhs]; exact held i
  have atSrc : probe anywhere (st.label r.declaration) [] = some (equation r.lhs r.rhs) := by
    simp [st,physicalStore,probe,ruleRead]
  have atData : st.label r.subject = wire s := by simp [st,physicalStore,subject,data]
  have decode := read_of_probe _ _ _ _ redex
  rw [EvaluationObjectPorts.tree_read] at decode
  obtain ⟨v,read,eq⟩ := Option.map_eq_some_iff.mp decode
  have row : probe anywhere (st.label r.subject) (route r.path) = some (wire r.redex) := by
    rw [atData,anywhere_exact,← tree_injective eq]
    exact read_route read
  have place : Edit (st.label r.subject) (route r.path) (wire r.answer) out :=
    output ▸ issued_edit used data
  have src : r.declaration ∈ st.live := alive ruleRead
  have tgt : r.subject ∈ st.live := subject ▸ alive data
  have distinct : (r.declaration,([] : Path)) ≠ (r.subject,route r.path) :=
    fun h => apart i (declaration ▸ subject ▸ congrArg Prod.fst h)
  have receipt := ScopedTransferFiring.receipt_admitted st _ _ _ _ (wire r.answer) anywhere k consistent src tgt distinct atSrc row
  have actual := ScopedTransferFiring.publish st _ _ _ _ _ out anywhere k can consistent src tgt distinct atSrc row place allowed
  obtain ⟨after,change,view,other,kept⟩ := publish_world m ordinary fo env snap w o s r can held data apart ready
  refine ⟨receipt.1,receipt.2,after,change,view,kept,?_⟩
  obtain ⟨_,_,_,_,sameLive,_⟩ := reflect_edit change
  have labels : (fun q => (after.sees q).getD (.leaf [])) = Function.update st.label r.subject out := by
    funext q
    by_cases same : q = o
    · subst q; simp [view,subject]
    · simp [other q same,st,physicalStore,subject,same]
  simp only [worldState,sameLive,labels]
  exact actual

/-- Fix the write address of a live issued rule while leaving its output
value and final knowledge open. The possible physical output stores form
exactly the singleton given by source contraction. The labelled event in
`physical_publication` additionally identifies the declaration read. -/
theorem physical_outputs (m : Machine) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : RelationEnv) (snap : Snapshot O m.language) (w : World O) (o : O) (s : Pattern) (r : Receipt O)
    (held : Holds snap w) (data : w.sees o = some (wire s)) (apart : ∀ i, snap.occurrence i ≠ o)
    (issued : r ∈ issueAt m snap w o) (k : EquationStore Tree)
    (consistent : ground.Models (a := ()) (b := ()) () k) (out : Store O) :
    let st := physicalStore w
    let dest := (r.subject,route r.path)
    let prog := ScopedTransferFiring.code (equation r.lhs r.rhs) (wire r.redex) (wire r.answer)
    (∃ k', Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere prog)
      ground (worldState w k) (Interchange.state () k' out) (EvaluationStoredEquation.writeAt dest)) ↔
      out = {st with label := Function.update st.label r.subject (wire r.result)} := by
  obtain ⟨i,used⟩ := (issue_iff m ordinary fo env snap w o s r held data apart).mp issued
  have edit := issued_edit used data
  constructor
  · rintro ⟨k',fired⟩
    exact EvaluationStoredEquation.literal_output _ _ _ _ _ (physicalStore w) k k' fired edit
  · intro output
    have ready := (publish_iff m ordinary fo env snap w o s r (EvaluationStoredEquation.writeAt (r.subject,route r.path))
      (wire r.result) held data apart).mpr ⟨⟨i,used⟩,decide_eq_true rfl,rfl⟩
    obtain ⟨_,_,after,_,_,_,fired⟩ := physical_publication m ordinary fo env snap w o s r _ held data apart ready k consistent
    have exactStore := EvaluationStoredEquation.literal_output _ _ _ _ _ (physicalStore w) k _ (out := physicalStore after) fired edit
    rw [← exactStore] at output
    subst out
    exact ⟨_,fired⟩

end Mettapedia.GSLT.Compilation.EvaluationWirePaths

end
