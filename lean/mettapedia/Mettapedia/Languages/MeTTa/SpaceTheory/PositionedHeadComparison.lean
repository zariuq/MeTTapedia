module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenedBranchComparison
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveFiringPolicy
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckInterchange

/-! # The location of an observed activation
Use the existing addressed-step location and live replacement map. A call
ticket, an expected result and a redex address are three different fields.
The policy and original redex must be supplied by the language at the
observed cut. This comparison does not choose where evaluation may descend. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PositionedHeadComparison
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RulePositions Publication
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
variable {O C G Eta : Type} [DecidableEq O] [DecidableEq C]
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

open LiveFiringPolicy (readyValue? ready_value_iff)

/-- A missing, held or no-longer-ready original is unchecked. Equal terms
at different observable locations do not license a site substitution. -/
def compareAt (policy : LiveFiringPolicy.Strategy O) (store : Store O) (redex : Tree)
    (state : ClauseHeadFrameAlignment.State) (rec_ : PeTTaHeadOccurrenceEvidence.Records G Eta)
    (atoms : List Atom) (l r : ClauseHeadFrameAlignment.Invocation)
    (e : ClauseHeadEvidence.Event (ClauseHeadFrameAlignment.Cut (Address O × C)))
    (p : ClauseHeadComparison.Claim (ClauseHeadFrameAlignment.Cut (Address O × C))) :
    ClauseHeadFrameAlignment.Result :=
  if e.site ≠ .beforeBody ∨ readyValue? policy store e.cut.rigid.1 ≠ some redex then .unchecked
  else if e.cut.rigid.1 ≠ p.cut.rigid.1 then .mismatch
  else PeTTaOpenedBranchComparison.compare state rec_ atoms l r e p

theorem at_iff (policy : LiveFiringPolicy.Strategy O) (store : Store O) (redex : Tree)
    (state : ClauseHeadFrameAlignment.State) (rec_ : PeTTaHeadOccurrenceEvidence.Records G Eta)
    (atoms : List Atom) (l r : ClauseHeadFrameAlignment.Invocation)
    (e : ClauseHeadEvidence.Event (ClauseHeadFrameAlignment.Cut (Address O × C)))
    (p : ClauseHeadComparison.Claim (ClauseHeadFrameAlignment.Cut (Address O × C))) :
    PeTTaOpenedBranchComparison.accepted (compareAt policy store redex state rec_ atoms l r e p) = true ↔
      e.site = .beforeBody ∧ e.cut.rigid.1 = p.cut.rigid.1 ∧
      LiveFiringPolicy.authorized policy store e.cut.rigid.1 = true ∧ store.read e.cut.rigid.1 = some redex ∧
      PeTTaOpenedBranchComparison.accepted (PeTTaOpenedBranchComparison.compare state rec_ atoms l r e p) = true := by
  constructor
  · intro yes
    unfold compareAt at yes
    split at yes
    · cases yes
    · rename_i eligible
      obtain ⟨body,ready⟩ := not_or.mp eligible
      split at yes
      · cases yes
      · rename_i loc
        obtain ⟨allowed,found⟩ := (ready_value_iff ..).mp (not_not.mp ready)
        exact ⟨not_not.mp body,not_not.mp loc,allowed,found,yes⟩
  · rintro ⟨body,loc,ready,found,ok⟩
    have access := (ready_value_iff ..).mpr ⟨ready,found⟩
    unfold compareAt
    rw [ite_eq_right (not_or.mpr ⟨not_not.mpr body,not_not.mpr access⟩),ite_eq_right (not_not.mpr loc)]
    exact ok

def operand : Tree := .leaf []
def selector : LiveFiringPolicy.Strategy Nat :=
  ⟨[(1,[])],fun ds => replacementMap (fun _ i =>
    if ds = [some (.leaf [true])] then i == 0 else i == 1),fun _ t => decide (t = operand)⟩
def sample (enabled : Bool) : Store Nat :=
  ⟨{0,1},fun i => if i=1 then .leaf [enabled] else .node [] [operand,operand]⟩

/-- The selected address changes, although the two atoms and both physical
parts remain identical. Inspection and demand are distinct at the root too. -/
theorem equal_siblings :
    (sample true).read (0,[0]) = (sample true).read (0,[1]) ∧
    readyValue? selector (sample true) (0,[0]) = some operand ∧ readyValue? selector (sample true) (0,[1]) = none ∧
    readyValue? selector (sample false) (0,[0]) = none ∧ readyValue? selector (sample false) (0,[1]) = some operand ∧
    ((sample true).read (0,[])).isSome ∧ readyValue? selector (sample true) (0,[]) = none := by decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.PositionedHeadComparison

