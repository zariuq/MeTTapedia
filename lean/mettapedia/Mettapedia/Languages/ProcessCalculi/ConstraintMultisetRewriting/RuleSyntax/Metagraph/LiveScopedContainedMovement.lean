module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedContainedMovement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralTakePlan
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedAddressedCommit

@[expose] public section

/-!
# A selected scoped move at the live commit boundary

The prepared clause describes a particular literal input and output.
It is not a cache of the enclosing binder context, demand decision, or
authority to write. A subsequent choice of the same part uses a
licensed port of the reached atom.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveScopedContainedMovement

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.Framework.RedexPosition (plug)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication RuleDomains.Interchange LiveAddressed StrategyReads
open RuleDomains.ClosedValues (ground)
open CollectionRoutes (Selector)
open ScopedCollectionMovement (Port transferAt)
open ScopedContainedMovement (Nested arrivals departures)
open ContextualMemberTransfer (Transport)
open ContainedCollectionMovement (Entry Departure)
open LiteralTakePlan (Plan)

variable {lang : LanguageDef.Source} {free : FreeTypeContext} {perm : OperationalPermissions}
  {origin : Store Nat} {C I : Type} {rule : Pattern → List Pattern}

/-- This is a selection, not an already authorized write. A single
literal replacement still uses the general placement and commit laws. -/
structure Proposal (old : Port lang free perm origin) (rule : Pattern → List Pattern) where
  next : Pattern
  picked : next ∈ rule old.point.focus
  sorted : TypedMemberPublication.allowed lang free old.point next = true

def arrival (old : Port lang free perm origin) (site : Nested lang free perm old.point) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement) {e : Entry} (selected : e ∈ arrivals site tr grant choose placement) :
    Proposal old (ContainedCollectionMovement.localRule (transferAt tr old.point site.point)
      grant choose placement site.key site.point.address) :=
  let valid := ScopedContainedMovement.arrival_checked site tr grant choose placement selected
  { next := e.next, picked := List.mem_map_of_mem valid.1, sorted := valid.2.2.2.2.2 }

def departure (old : Port lang free perm origin) (site : Nested lang free perm old.point) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement) {e : Departure}
    (selected : e ∈ departures site tr grant choose placement) :
    Proposal old (ContainedCollectionMovement.exitRule (transferAt tr site.point old.point)
      grant choose placement site.key site.point.address) :=
  let valid := ScopedContainedMovement.departure_checked site tr grant choose placement selected
  { next := e.next, picked := List.mem_map_of_mem valid.1, sorted := valid.2.2.2.2 }

variable {old : Port lang free perm origin}

def Proposal.plan (p : Proposal old rule) : Plan Nat :=
  ⟨[(old.address,wire old.point.focus)],[(.atTake 0,.output old.address,wire p.next)]⟩

def Proposal.item (p : Proposal old rule) (policy : TracedFiringPolicy.Strategy Nat C)
    (writer : Write Nat → Q Nat Bool) : Checked.Item (CollectionPublication.program rule) C :=
  { plan := p.plan.prepare ⟨_,_,p.picked,rfl⟩ [.put old.address (wire p.next)]
      (by simp [Proposal.plan,Plan.selection,Plan.clause,LiteralTakePlan.clause,placed])
      (by simp [Proposal.plan,Plan.selection,Plan.values,writes?,takeWrite,makeWrite,Write.address])
    site := old.address
    policy := policy
    writer := writer }

/-- A same-address hit need not preserve its typed binding context.
Conversely, no equality of enclosing atoms is required: the reached
port can have a different zipper, with an untouched local input and
context. Representation is checked in that reached zipper. -/
def Proposal.fits {s : Store Nat} (p : Proposal old rule) (point : Port lang free perm s) : Bool :=
  decide (point.address = old.address ∧ point.point.focus = old.point.focus ∧
    point.point.focusBound = old.point.focusBound ∧ point.point.focusType = old.point.focusType) &&
      TypedMemberPublication.allowed lang free point.point p.next

theorem Proposal.fits_origin (p : Proposal old rule) : p.fits old = true := by
  simp [Proposal.fits,p.sorted]

/-- A refusal to reuse a selected proposal says nothing about a fresh
selection. This check is separate from strategy and writer evaluation. -/
def Proposal.fireAt (p : Proposal old rule) (policy : TracedFiringPolicy.Strategy Nat C)
    (writer : Write Nat → Q Nat Bool) (i : I) (s : Checked.World I)
    (point : Port lang free perm s.storage) : Option (Checked.World I) :=
  if p.fits point then Checked.fire (p.item policy writer) i s else none

/-- If the retained proposal publishes, the reached enclosing term
typechecks and is precisely the one edited. The strategy and authority
in the firing witness are the reached ones, not the preparer's. -/
theorem Proposal.published_at_prefix (p : Proposal old rule) (policy : TracedFiringPolicy.Strategy Nat C)
    (writer : Write Nat → Q Nat Bool) (i : I) (s t : Checked.World I)
    (point : Port lang free perm s.storage) (done : p.fireAt policy writer i s point = some t) :
    let f := p.item policy writer
    (TracedFiringPolicy.decision policy s.storage point.address).answer.2 = some (wire point.point.focus) ∧
    grant s.storage f (.put point.address (wire p.next)) = true ∧
    HasType lang free point.host.bound (point.point.context.fill p.next) point.host.sort ∧
    t.storage = {s.storage with
      label := Function.update s.storage.label point.root (wire (point.point.context.fill p.next))} ∧
    t.log = (i,reads s.storage f)::s.log ∧
    Fires (E := CollectionPublication.E) (.parts (policyAt s.storage f) (CollectionPublication.program rule)) ground
      (state () s.knowledge s.storage) (state () t.knowledge t.storage) (grant s.storage f) := by
  intro f
  unfold Proposal.fireAt at done
  split at done
  · rename_i fits
    simp only [Proposal.fits,Bool.and_eq_true,decide_eq_true_eq] at fits
    obtain ⟨⟨address,_,_,_⟩,typed⟩ := fits
    have run := (Checked.fire_exact ..).mp done
    have authorized := (batch_permissions ..).mp run.commit.writes
    have write : grant s.storage f (.put point.address (wire p.next)) = true := by
      simpa only [f,Proposal.item,Plan.prepare,List.all_cons,List.all_nil,Bool.and_true,address] using authorized.1
    have rebuild : plug point.host.term point.point.address p.next =
        some (point.point.context.fill p.next) := by
      rw [point.licensed.address_eq,← point.licensed.source_eq]
      exact TypedMemberPublication.zipper_writes ..
    have install : Edit (s.storage.label point.root) point.path (wire p.next)
        (wire (point.point.context.fill p.next)) :=
      point.reached ▸ CollectionWire.put_exact point.point.address p.next point.layout rebuild
    let final := {s.storage with
      label := Function.update s.storage.label point.root (wire (point.point.context.fill p.next))}
    have batch : Batch (grant s.storage f) s.storage f.plan.edits final := by
      change Batch (grant s.storage f) s.storage [.put old.address (wire p.next)] final
      rw [← address]
      exact .cons write (.put point.live install) .nil
    have exactStore := Option.some.inj (((batch_exact ..).mpr run.commit.writes).symm.trans
      ((batch_exact ..).mpr batch))
    have demand := run.commit.demanded
    change (TracedFiringPolicy.decision policy s.storage old.address).answer.2.isSome = true at demand
    rw [← address] at demand
    obtain ⟨value,admitted⟩ := Option.isSome_iff_exists.mp demand
    have gate := TracedFiringPolicy.decision_exact policy s.storage point.address
    have filtered := congrArg Prod.snd gate
    have reached : (probe (TracedFiringPolicy.placement policy s.storage)
        (s.storage.label point.root) point.path).filter
          (fun v => (Mettapedia.Machines.ReadOnlyQuery.run (store s.storage)
            (policy.contracts (TracedFiringPolicy.configuration policy s.storage) point.address v)).answer) =
        some value := by
      simpa only [Port.address,point.live,ite_true,TracedFiringPolicy.placement] using filtered.symm.trans admitted
    have raw := probe_value _ _ _ (Option.filter_eq_some_iff.mp reached).1
    have found : part? (s.storage.label point.root) point.path = some (wire point.point.focus) := by
      have read := point.site.read
      change probe anywhere (s.storage.label point.root) point.path = some (wire point.point.focus) at read
      exact (anywhere_exact ..).symm.trans read
    have same := Option.some.inj (raw.symm.trans found)
    rw [same] at admitted
    exact ⟨admitted,write,point.filled_type p.next typed,exactStore,run.observations,run.fires⟩
  · contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveScopedContainedMovement

end
