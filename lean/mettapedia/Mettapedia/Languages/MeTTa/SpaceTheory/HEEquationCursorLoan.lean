module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationRetryCursor
public import Mettapedia.Machines.RetainedGeneration

/-! # Retaining the source of a pending HE alternative
A registry entry owns a historical reader, not merely its coordinates.
Closing leaves a retired cell. Opening again (even at the same store
timestamp) changes generation. An exact clone owns its own reference
to the same original lookup. This is a bounded reference implementation
of the lifetime contract, not a prescribed allocation scheme. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationCursorLoan
open Mettapedia.Machines
open GenerationInvalidation (Cell State WellFormed)
open Mettapedia.Machines.Cursor
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open HEAddressedEquationBranch (Call)
open HEPinnedEquationCommit (Lookup)
open HEEquationRetryCursor (Invocation Original Backing)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph

abbrev Payload := Option (Lookup × StampedSnapshots.Reader)
structure Handle where
  owner : Nat
  slot : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure Host where
  owner : Nat
  store : StampedSnapshots.Store Atom
  registry : State Nat Payload

def lookup (h : Host) (ref : Handle) : Payload := do
  if ref.owner ≠ h.owner ∨ ref.generation = 0 then none else
    let cell ← h.registry.slots ref.slot
    if cell.generation = ref.generation then cell.payload else none

def issue (limit : Nat) (h : Host) (slot : Nat) (p : Lookup × StampedSnapshots.Reader) :
    Option (Host × Handle) := do
  let next ← RetainedGeneration.replace limit h.registry slot (some p)
  return ({h with registry:=next},⟨h.owner,slot,next.generation⟩)

def openCall (limit : Nat) (h : Host) (slot : Nat) (c : Call) (keep : List String) (seed fuel : Nat) :
    Option (Host × Handle × Invocation) := do
  let ticket : Lookup := ⟨h.owner,h.registry.generation+1⟩
  let (next,ref) ← issue limit h slot (ticket,StampedSnapshots.start h.store)
  let invocation ← HEEquationRetryCursor.enter h.store ticket c keep seed fuel
  return (next,ref,invocation)

/-- Refusing to overwrite the source during a clone preserves its
independent lifetime. Clone does not freshen the equation word. -/
def clone (limit : Nat) (h : Host) (src : Handle) (target : Nat) :=
  if target = src.slot then none else (lookup h src).bind (issue limit h target)

def close (h : Host) (ref : Handle) :=
  if (lookup h ref).isSome then {h with registry:=RetainedGeneration.writePayload h.registry ref.slot none} else h

def backing (h : Host) (ref : Handle) : Backing :=
  match lookup h ref with
  | none => .lost
  | some (ticket,reader) => .pinned ticket reader h.store

/-- Only the historical storage component changes under these store events.
The registry, not the timestamp, determines which retained pin may use it. -/
def advance (h : Host) (events : List (StampedSnapshots.Event Atom)) : Host :=
  {h with store := (StampedSnapshots.run (StampedSnapshots.initial h.store) events).1.store}

private theorem issued {limit h slot p h' ref} (yes : issue limit h slot p = some (h',ref)) :
    lookup h' ref = some p ∧ ref.slot=slot ∧ ref.generation=h.registry.generation+1 ∧ h'.store=h.store ∧
    ∀ other, other.slot ≠ slot → lookup h' other = lookup h other := by
  by_cases room : h.registry.generation < limit
  · simp [issue,RetainedGeneration.replace,room] at yes
    obtain ⟨rfl,rfl⟩ := yes
    refine ⟨by simp [lookup],rfl,rfl,rfl,?_⟩
    intro other ne
    simp [lookup,Function.update_of_ne ne]
  · simp [issue,RetainedGeneration.replace,room] at yes

theorem opened {limit h slot c keep seed fuel h' ref inv}
    (yes : openCall limit h slot c keep seed fuel = some (h',ref,inv)) :
    Original h.store ⟨h.owner,h.registry.generation+1⟩ c inv ∧
    lookup h' ref = some (inv.ticket,inv.entry) ∧ h'.store=h.store := by
  unfold openCall at yes
  cases start : HEEquationRetryCursor.enter h.store ⟨h.owner,h.registry.generation+1⟩ c keep seed fuel with
  | none => simp [start] at yes
  | some call =>
    cases grant : issue limit h slot (⟨h.owner,h.registry.generation+1⟩,StampedSnapshots.start h.store) with
    | none => simp [start,grant] at yes
    | some v =>
      obtain ⟨next,handle⟩ := v
      simp [start,grant] at yes
      obtain ⟨rfl,rfl,rfl⟩ := yes
      have proof := HEEquationRetryCursor.enter_sound start
      exact ⟨proof,by rw [proof.owner,proof.time]; exact (issued grant).1,(issued grant).2.2.2.1⟩

theorem closed (h : Host) (ref : Handle) : lookup (close h ref) ref = none := by
  cases old : lookup h ref with
  | none => simp [close,old]
  | some x =>
    simp only [close,old,Option.isSome_some,ite_true]
    unfold lookup
    split
    · rfl
    · cases slot : h.registry.slots ref.slot <;> simp [RetainedGeneration.writePayload,slot]

theorem stale_close {h : Host} {ref : Handle} (stale : lookup h ref=none) : close h ref=h := by simp [close,stale]

theorem close_other (h : Host) (ref other : Handle) (ne : other.slot ≠ ref.slot) :
    lookup (close h ref) other = lookup h other := by
  unfold close
  split
  · cases hslot : h.registry.slots ref.slot <;> simp [lookup,RetainedGeneration.writePayload,hslot,Function.update_of_ne ne]
  · rfl

theorem independent_clone {limit h ref target h' clone_} (ok : clone limit h ref target = some (h',clone_)) :
    ∃ p, lookup h ref=some p ∧ lookup h' ref=some p ∧ lookup (close h' ref) clone_=some p := by
  unfold clone at ok
  split at ok
  · cases ok
  · rename_i diff
    obtain ⟨p,orig,grant⟩ := Option.bind_eq_some_iff.mp ok
    have issued_ := issued grant
    refine ⟨p,orig,(issued_.2.2.2.2 ref (Ne.symm diff)).trans orig,?_⟩
    exact (close_other h' ref clone_ (issued_.2.1 ▸ diff)).trans issued_.1

theorem backing_after_edits {h : Host} {ref : Handle} {inv : Invocation}
    (valid : lookup h ref=some (inv.ticket,inv.entry)) (events : List (StampedSnapshots.Event Atom)) :
    backing (advance h events) ref = .pinned inv.ticket inv.entry (advance h events).store := by
  have stable : lookup (advance h events) ref = lookup h ref := rfl
  simp [backing,stable,valid]

/-- At generation exhaustion neither opening nor cloning may wrap. -/
theorem full {limit h} (exhausted : limit ≤ h.registry.generation) (slot : Nat) (c : Call)
    (keep : List String) (seed fuel : Nat) (ref : Handle) :
    openCall limit h slot c keep seed fuel = none ∧ clone limit h ref slot = none := by
  have noRoom := Nat.not_lt_of_ge exhausted
  constructor
  · cases yes : HEEquationRetryCursor.enter h.store ⟨h.owner,h.registry.generation+1⟩ c keep seed fuel <;>
      simp [openCall,yes,issue,RetainedGeneration.replace,noRoom]
  · cases yes : lookup h ref <;> simp [clone,yes,issue,RetainedGeneration.replace,noRoom]

private theorem current_of_read {h : Host} {ref : Handle} {p} (hit : lookup h ref = some p) :
    RetainedGeneration.Current h.registry ref.slot ref.generation := by
  unfold lookup at hit
  split at hit
  · cases hit
  · rename_i eligible
    cases at_ : h.registry.slots ref.slot with
    | none => simp [at_] at hit
    | some cell =>
      simp [at_] at hit
      exact ⟨by omega,cell,at_,hit.1⟩

/-- After replacement at a retired handle's slot, later registry operations
cannot resurrect the old generation, even when they restore the old payload. -/
theorem never_resurrect {limit : Nat} {h : Host} {ref : Handle} {value : Payload}
    (valid : WellFormed limit h.registry) (was : RetainedGeneration.Current h.registry ref.slot ref.generation)
    {reg} (reissued : RetainedGeneration.replace limit h.registry ref.slot value = some reg)
    (events : List (RetainedGeneration.Event Nat Payload)) :
    lookup {h with registry:=events.foldl (RetainedGeneration.step limit) reg} ref = none := by
  have older := RetainedGeneration.replacement_invalidates limit _ _ valid _ _ _ was reissued
  have excluded := RetainedGeneration.trace_never_resurrects limit reg
    (RetainedGeneration.replace_wellFormed limit _ _ valid _ _ reissued) _ _ older events
  cases observe : lookup {h with registry:=events.foldl (RetainedGeneration.step limit) reg} ref with
  | none => rfl
  | some p => exact False.elim (excluded (current_of_read observe))

/-- The selected original comparison is identical for a live issued pin
after guest edits and the independently owned word. Resolution uses the
actual current registry and the original source timestamp. -/
theorem checked_loan {limit h slot c keep seed fuel h' ref inv}
    (yes : openCall limit h slot c keep seed fuel = some (h',ref,inv))
    (events : List (StampedSnapshots.Event Atom)) (i : Nat)
    (p : Spec.Eval.Completed.Policy) (out : Spec.Eval.Completed.Frame) (guest : Publication.Store Nat)
    (dst : Publication.Address Nat) {C : Type} (q : TracedFiringPolicy.Strategy Nat C)
    (writer : Publication.Write Nat → StrategyReads.Q Nat Bool) (k claim) :
    HEEquationRetryCursor.check inv i (backing (advance h' events) ref) p out guest dst q writer k claim =
      HEEquationRetryCursor.check inv i .ownedWord p out guest dst q writer k claim := by
  obtain ⟨original,live,storage⟩ := opened yes
  rw [backing_after_edits live events]
  simp only [advance,storage,original.owner,original.time]
  exact HEEquationRetryCursor.historical_checks (m:=StampedSnapshots.initial h.store) events original
    i p out guest dst q writer k claim

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationCursorLoan
