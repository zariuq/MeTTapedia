module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryReadback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedClasses

/-!
# Checked boundary moves as actions of a live schedule

The authored move supplies a residual literal clause and its selected
occurrences. A dynamic strategy and writer are queried at the reached
prefix. None of the logical member selection, output placement, or
actual store mutation is recreated by the schedule checker.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveCollectionBoundaries

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Machines.ReadOnlyQuery hiding Program
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication RuleDomains.Interchange RuleDomains.ClosedValues
open CollectionRoutes (Selector)
open OuterCollectionMovement CollectionBoundaryPlans
open LiveAddressed StrategyReads
open LiteralTakePlan (Plan)
variable {C I : Type} {ds : Rules Unit}

private theorem selected_reads {m : Policy} {k : EquationStore Tree} {s : Store Nat}
    (p : Plan Nat) (listed : p.clause ∈ ds.clauses) (edits : List (Write Nat))
    (ports : placed p.selection.taken p.clause.outputs p.selection.made = true)
    (plan : writes? p.selection p.values = some edits)
    (ok : Ready ground m k s (p.prepare listed edits ports plan))
    (input : Address Nat × Tree) (hit : input ∈ p.takes) :
    input.1.1 ∈ s.live ∧ probe m (s.label input.1.1) input.1.2 = some input.2 := by
  let f := p.receipt listed
  let view := entered m () k s
  have candidate : f.Admits ground view := ok.2
  have slot : Slot.site input.1 ∈ f.selection.taken := List.mem_map_of_mem hit
  have alive : Slot.site input.1 ∈ view.present := candidate.2.1.taken_subset (List.mem_toFinset.mpr slot)
  obtain ⟨there,found⟩ := (site_iff m (state () k s) input.1.1 input.1.2).mp alive
  have zip : (input.2,Slot.site input.1) ∈ (f.opened ground).take.zip f.selection.taken := by
    simpa [f,Plan.receipt,Plan.clause,LiteralTakePlan.clause,Plan.selection,Firing.opened,RuleInstance.map,ground,List.zip_map']
      using (List.mem_map_of_mem (f:=fun a : Address Nat × Tree => (a.2,Slot.site a.1)) hit)
  obtain ⟨b,sub,model⟩ := candidate.2.2.1
  have equal := f.take_solved (X:=ground) model zip
  change input.2 = (probe m (s.label input.1.1) input.1.2).getD (.leaf []) at equal
  change (probe m (s.label input.1.1) input.1.2).isSome at found
  refine ⟨there,?_⟩
  cases h : probe m (s.label input.1.1) input.1.2 with
  | none => simp [h] at found
  | some value => simp only [h,Option.getD_some] at equal; exact congrArg some equal.symm

def receiveItem (src : Nat) (dst : Address Nat) (apart : src ≠ dst.1)
    (key : Pattern) (carry : Pattern → Option Pattern) (cross : Grant)
    (where_ : CollectionMovement.Placement) {value before : Pattern} {arr : Arrival}
    (chosen : receive key carry cross value before where_ = some arr)
    (included : (receivingRules key carry cross where_).clauses ⊆ ds.clauses)
    (policy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → Q Nat Bool) :
    Checked.Item ds C :=
  let p := inward src dst (wire value) (wire before) (wire arr.destination)
  let edits := [.erase src,.put dst (wire arr.destination)]
  { plan := p.prepare (included ⟨value,before,arr,chosen,rfl⟩) edits
      (by simp [p,inward,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed])
      (inward_writes _ _ _ _ _ apart)
    site := dst
    policy := policy
    writer := writer }

def departItem (src : Address Nat) (dst : Nat) (apart : src.1 ≠ dst)
    (carry : Pattern → Option Pattern) (cross : Grant) (choose : Selector)
    {before : Pattern} {out : Departure} (chosen : out ∈ depart carry cross before choose)
    (included : (departingRules carry cross choose).clauses ⊆ ds.clauses)
    (policy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → Q Nat Bool) :
    Checked.Item ds C :=
  let p := outward src dst (wire before) (wire out.selected.remaining) (wire out.delivered)
  let edits := [.put src (wire out.selected.remaining),.insert dst (wire out.delivered)]
  { plan := p.prepare (included ⟨before,out,chosen,rfl⟩) edits
      (by simp [p,outward,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed])
      (outward_writes _ _ _ _ _ apart)
    site := src
    policy := policy
    writer := writer }

/-- Successful checked execution pins both input reads at this
prefix. In particular it cannot replace a dead root by a live equal
one or derive the root's origin from the output value. -/
theorem received_at_prefix (src : Nat) (dst : Address Nat) (apart : src ≠ dst.1)
    (key : Pattern) (carry : Pattern → Option Pattern) (cross : Grant)
    (where_ : CollectionMovement.Placement) {value before : Pattern} {arr : Arrival}
    (chosen : receive key carry cross value before where_ = some arr)
    (included : (receivingRules key carry cross where_).clauses ⊆ ds.clauses)
    (policy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → Q Nat Bool)
    (i : I) (s t : Checked.World I)
    (go : Checked.fire (receiveItem src dst apart key carry cross where_ chosen included policy writer) i s = some t) :
    let event := receiveItem src dst apart key carry cross where_ chosen included policy writer
    s.storage.read (src,[]) = some (wire value) ∧
    probe (policyAt s.storage event) (s.storage.label dst.1) dst.2 = some (wire before) ∧
    t.storage.read (src,[]) = none ∧ t.storage.read dst = some (wire arr.destination) := by
  intro event
  have ran := (Checked.fire_exact ..).mp go
  let p := inward src dst (wire value) (wire before) (wire arr.destination)
  have listed : p.clause ∈ ds.clauses := included ⟨value,before,arr,chosen,rfl⟩
  have ports : placed p.selection.taken p.clause.outputs p.selection.made = true := by
    simp [p,inward,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed]
  have plan := inward_writes src dst (wire value) (wire before) (wire arr.destination) apart
  have old := selected_reads p listed _ ports plan ran.commit.ready ((src,[]),wire value) (by simp [p,inward])
  have box := selected_reads p listed _ ports plan ran.commit.ready (dst,wire before) (by simp [p,inward])
  have effects := CollectionBoundaryReadback.inward_readback ran.commit.writes
  exact ⟨by simpa only [Store.read,ite_eq_left old.1,part?,probe] using old.2,
    box.2,effects.1,effects.2.1⟩

theorem departed_at_prefix (src : Address Nat) (dst : Nat) (apart : src.1 ≠ dst)
    (carry : Pattern → Option Pattern) (cross : Grant) (choose : Selector)
    {before : Pattern} {out : Departure} (chosen : out ∈ depart carry cross before choose)
    (included : (departingRules carry cross choose).clauses ⊆ ds.clauses)
    (policy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → Q Nat Bool)
    (i : I) (s t : Checked.World I)
    (go : Checked.fire (departItem src dst apart carry cross choose chosen included policy writer) i s = some t) :
    let event := departItem src dst apart carry cross choose chosen included policy writer
    probe (policyAt s.storage event) (s.storage.label src.1) src.2 = some (wire before) ∧
    dst ∉ s.storage.live ∧
    t.storage.read (dst,[]) = some (wire out.delivered) ∧
    t.storage.read src = some (wire out.selected.remaining) := by
  intro event
  have ran := (Checked.fire_exact ..).mp go
  let p := outward src dst (wire before) (wire out.selected.remaining) (wire out.delivered)
  have listed : p.clause ∈ ds.clauses := included ⟨before,out,chosen,rfl⟩
  have ports : placed p.selection.taken p.clause.outputs p.selection.made = true := by
    simp [p,outward,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed]
  have plan := outward_writes src dst (wire before) (wire out.selected.remaining) (wire out.delivered) apart
  have box := selected_reads p listed _ ports plan ran.commit.ready (src,wire before) (by simp [p,outward])
  have layout := CollectionBoundaryReadback.out_layout ran.commit.writes
  have effects := CollectionBoundaryReadback.outward_readback ran.commit.writes
  exact ⟨box.2,layout.2.1,effects.1,effects.2.1⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveCollectionBoundaries
