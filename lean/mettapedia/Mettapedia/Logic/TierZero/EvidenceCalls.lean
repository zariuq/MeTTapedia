module

public import Mettapedia.Logic.TierZero.CheckedProofSlice

/-!
# Calling a checked proof block

A block is replayed with formal premises as its initial cache. An invocation
binds those ports to exact occurrences in an already checked receiving cache.
The logical block can be shared. Its invocation retains the ordered ports,
including repeated uses, and the authority under which the caller captured
them. The final step checks the captured reads against the current receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.EvidenceCalls

open Mettapedia.Logic DerivationGraph

universe u v w
variable {J : Type u} {O : Type w} {rules : List J → J → Prop}
variable (I : RuleWitness.{u,v} rules)

structure Block where
  premises : Array J
  body : List (Node J I.W O)
  root : Nat

def Block.result (block : Block (O := O) I) : Option J := do
  let out ← replayFrom I block.premises block.body
  out[block.root]?

structure Checked where
  block : Block (O := O) I
  result : J
  replayed : block.result = some result

def prepare (block : Block (O := O) I) : Option (Checked (O := O) I) :=
  match h : block.result with
  | none => none
  | some result => some ⟨block, result, h⟩

/-- In the receiving store, a stamp names the particular admitted occurrence.
    A new admission may carry the same judgment with a different stamp. -/
structure Entry (J : Type u) where
  judgment : J
  stamp : Nat

structure Authority where
  world : Nat
  programRevision : Nat
  publicationGrant : Nat
  deriving DecidableEq

structure Receiver (J : Type u) where
  authority : Authority
  entries : Array (Entry J)

def Receiver.judgments (receiver : Receiver J) : Array J :=
  receiver.entries.map Entry.judgment

structure Port where
  slot : Nat
  stamp : Nat
  deriving DecidableEq, Repr

structure Call where
  authority : Authority
  ports : Array Port

def capture (receiver : Receiver J) (ports : Array Nat) : Option Call := do
  let captured ← ports.mapM fun i =>
    receiver.entries[i]?.map fun (entry : Entry J) => (⟨i, entry.stamp⟩ : Port)
  return ⟨receiver.authority, captured⟩

def Call.portReady [DecidableEq J] (call : Call) (receiver : Receiver J)
    (premises : Array J) (i : Nat) : Bool :=
  match call.ports[i]?, premises[i]? with
  | some port, some j =>
    match receiver.entries[port.slot]? with
    | some e => decide (e.stamp = port.stamp ∧ e.judgment = j)
    | none => false
  | _, _ => false

def Call.ready [DecidableEq J] (call : Call) (receiver : Receiver J)
    (premises : Array J) : Bool :=
  decide (call.authority = receiver.authority) &&
    decide (call.ports.size = premises.size) &&
    (List.range premises.size).all (call.portReady receiver premises)

/-- Agreement on the authority and the captured reads determines readiness
    even if the rest of the receiving store has changed. -/
theorem Call.ready_frame [DecidableEq J] (call : Call) (a b : Receiver J) (premises : Array J)
    (authority : a.authority = b.authority)
    (reads : ∀ p ∈ call.ports, a.entries[p.slot]? = b.entries[p.slot]?) :
    call.ready a premises = call.ready b premises := by
  have localEq : call.portReady a premises = call.portReady b premises := by
    funext i
    cases hp : call.ports[i]? with
    | none => simp [Call.portReady, hp]
    | some port =>
      cases hj : premises[i]? with
      | none => simp [Call.portReady, hp, hj]
      | some j => simp [Call.portReady, hp, hj, reads port (Array.mem_of_getElem? hp)]
  simp [Call.ready, authority, localEq]

def Call.addresses (call : Call) : Array Nat := call.ports.map Port.slot

def Call.relocations (call : Call) : CheckedProofSlice.Map :=
  call.addresses.map some

theorem Call.live_ports [DecidableEq J] {premises : Array J} {call : Call}
    {receiver : Receiver J} (ready : call.ready receiver premises = true)
    {i : Nat} (hi : i < premises.size) :
    ∃ (p : Port) (e : Entry J) (j : J),
      call.ports[i]? = some p ∧ receiver.entries[p.slot]? = some e ∧
      premises[i]? = some j ∧ e.stamp = p.stamp ∧ e.judgment = j := by
  have every := (Bool.and_eq_true_iff.mp ready).2
  have test := (List.all_eq_true.mp every) i (List.mem_range.mpr hi)
  unfold Call.portReady at test
  split at test <;> try contradiction
  rename_i p j hp hj
  split at test <;> try contradiction
  rename_i e he
  have bounds := of_decide_eq_true test
  exact ⟨p, e, j, hp, he, hj, bounds⟩

theorem Call.agrees [DecidableEq J] {premises : Array J} {call : Call}
    {receiver : Receiver J} (ready : call.ready receiver premises = true) :
    CheckedProofSlice.Agrees premises receiver.judgments call.relocations := by
  have size := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ready).1).2
  constructor
  · simpa [Call.relocations, Call.addresses] using size.symm
  · intro i k linked
    have hi := (Array.getElem?_eq_some_iff.mp linked).choose
    have hi' : i < premises.size := by
      simpa [Call.relocations, Call.addresses, size] using hi
    obtain ⟨p, e, j, hp, he, hj, _, eq⟩ := Call.live_ports ready hi'
    have place : p.slot = k := by
      simpa [Call.relocations, Call.addresses, hp] using linked
    exact ⟨j, hj, by simpa [Receiver.judgments, ← place, he] using congrArg some eq⟩

private theorem relocate_exists {cache : Array J} {map : CheckedProofSlice.Map}
    {ports : List Nat} {ps : List J}
    (bound : ∀ i, i < cache.size → ∃ k, map[i]? = some (some k))
    (looked : lookupPremises cache ports = some ps) :
    ∃ rs, CheckedProofSlice.relocate map ports = some rs := by
  induction ports generalizing ps with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    cases h : cache[i]? with
    | none => simp [lookupPremises, h] at looked
    | some j =>
      cases ht : lookupPremises cache rest with
      | none => simp [lookupPremises, h, ht] at looked
      | some ps =>
        obtain ⟨k, hk⟩ := bound i (Array.getElem?_eq_some_iff.mp h).choose
        obtain ⟨rs, hrs⟩ := ih ht
        exact ⟨k :: rs, by simp [CheckedProofSlice.relocate, hk, hrs]⟩

private theorem expand_exists (a : Array J) (map : CheckedProofSlice.Map) (next : Nat)
    (width : map.size = a.size)
    (bound : ∀ i, i < a.size → ∃ k, map[i]? = some (some k))
    {body : List (Node J I.W O)} {after}
    (checked : replayFrom I a body = some after) :
    ∃ expanded finalMap,
      CheckedProofSlice.emit (fun _ => true) map next body = some (expanded, finalMap) ∧
      ∀ i, i < after.size → ∃ k, finalMap[i]? = some (some k) := by
  induction body generalizing a map next with
  | nil =>
    cases checked
    exact ⟨[], map, rfl, bound⟩
  | cons row rest ih =>
    obtain ⟨mid, step, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨ps, looked, _, rfl⟩ := (Node.replay_eq_some_iff ..).mp step
    obtain ⟨rs, relocated⟩ := relocate_exists bound looked
    have wide : (map.push (some next)).size = (a.push row.conclusion).size := by simp [width]
    have all : ∀ i, i < (a.push row.conclusion).size →
        ∃ k, (map.push (some next))[i]? = some (some k) := by
      intro i hi
      by_cases last : i = a.size
      · exact ⟨next, by rw [last, ← width]; exact Array.getElem?_push_size⟩
      · have lt : i < a.size := by simp at hi; omega
        obtain ⟨k, hk⟩ := bound i lt
        exact ⟨k, by simpa [Array.getElem?_push, width, last] using hk⟩
    obtain ⟨expanded, newMap, built, total⟩ := ih _ _ (next + 1) wide all tail
    exact ⟨{ row with parents := rs } :: expanded, newMap,
      by simp [CheckedProofSlice.emit, relocated, built], total⟩

/-- The proof obtained by replacing formal ports with actual addresses is
    accepted by ordinary replay in the receiving cache. Only addresses move. -/
theorem replays [DecidableEq J] (checked : Checked (O := O) I) (call : Call)
    (receiver : Receiver J) (ready : call.ready receiver checked.block.premises = true) :
    ∃ expanded map after k,
      CheckedProofSlice.emit (fun _ => true) call.relocations receiver.entries.size
          checked.block.body = some (expanded, map) ∧
      replayFrom I receiver.judgments expanded = some after ∧
      map[checked.block.root]? = some (some k) ∧ after[k]? = some checked.result := by
  obtain ⟨formal, verified, root⟩ := Option.bind_eq_some_iff.mp checked.replayed
  have agree := Call.agrees ready
  have total : ∀ i, i < checked.block.premises.size →
      ∃ k, call.relocations[i]? = some (some k) := by
    intro i hi
    obtain ⟨p, _, _, hp, _, _, _, _⟩ := Call.live_ports ready hi
    exact ⟨p.slot, by simp [Call.relocations, Call.addresses, hp]⟩
  obtain ⟨expanded, map, emitted, mapped⟩ := expand_exists I _ _ receiver.entries.size
    agree.width.symm total verified
  obtain ⟨k, atRoot⟩ := mapped _ (Array.getElem?_eq_some_iff.mp root).choose
  obtain ⟨after, accept, relates⟩ := CheckedProofSlice.emitted I (fun _ => true)
    _ _ _ _ _ agree expanded map (by simpa [Receiver.judgments] using emitted) verified
  obtain ⟨j, x, y⟩ := relates.finds _ _ atRoot
  have eq := Option.some.inj (x.symm.trans root)
  exact ⟨expanded, map, after, k, emitted, accept, atRoot, eq ▸ y⟩

/-- The caller owns a single waiting port for this invocation. Publication
    returns the result and consumes that waiting port in the same step. -/
structure Pending where
  proof : Checked (O := O) I
  captured : Call

structure Returned where
  proof : Checked (O := O) I
  captured : Call

def Returned.judgment (returned : Returned (O := O) I) : J := returned.proof.result

def Returned.ports (returned : Returned (O := O) I) : Array Port := returned.captured.ports

/-- Expand a receipt against a pinned receiving view. The waiting call need
    no longer be present. Expansion is a read operation. -/
def Returned.expand [DecidableEq J] (returned : Returned (O := O) I) (view : Receiver J) :
    Option (List (Node J I.W O) × Nat) :=
  if returned.captured.ready view returned.proof.block.premises then do
    let (body, map) ← CheckedProofSlice.emit (fun _ => true) returned.captured.relocations
      view.entries.size returned.proof.block.body
    match map[returned.proof.block.root]?.join with
    | some root => some (body, root)
    | none => none
  else none

def complete [DecidableEq J] (receiver : Receiver J)
    (waiting : Option (Pending (O := O) I)) :
    Option (Returned (O := O) I × Option (Pending (O := O) I)) := do
  let ticket ← waiting
  if ticket.captured.ready receiver ticket.proof.block.premises then
    return (⟨ticket.proof, ticket.captured⟩, none)
  else none

theorem complete_exact [DecidableEq J] {receiver : Receiver J} {pending : Pending (O := O) I}
    {returned : Returned (O := O) I} {rest : Option (Pending (O := O) I)}
    (done : complete I receiver (some pending) = some (returned, rest)) :
    rest = none ∧ returned = ⟨pending.proof, pending.captured⟩ ∧
    pending.captured.ready receiver pending.proof.block.premises = true := by
  cases h : pending.captured.ready receiver pending.proof.block.premises with
  | false => simp [complete, h] at done
  | true =>
    simp [complete, h] at done
    rcases done with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

theorem expand_replays [DecidableEq J] (returned : Returned (O := O) I)
    (view : Receiver J) (ready : returned.captured.ready view returned.proof.block.premises = true) :
    ∃ expanded k after, returned.expand I view = some (expanded, k) ∧
      replayFrom I view.judgments expanded = some after ∧ after[k]? = some (returned.judgment I) := by
  obtain ⟨expanded, _, after, k, built, valid, root, value⟩ :=
    replays I returned.proof returned.captured view ready
  exact ⟨expanded, k, after, by simp [Returned.expand, ready, built, root, Option.join], valid, value⟩

theorem readback [DecidableEq J] {receiver : Receiver J} {pending : Pending (O := O) I}
    {returned : Returned (O := O) I} {rest : Option (Pending (O := O) I)}
    (done : complete I receiver (some pending) = some (returned, rest)) :
    ∃ expanded k after, returned.expand I receiver = some (expanded, k) ∧
      replayFrom I receiver.judgments expanded = some after ∧ after[k]? = some (returned.judgment I) := by
  obtain ⟨_, rfl, ready⟩ := complete_exact I done
  exact expand_replays I _ receiver ready

theorem complete_sound [DecidableEq J] {receiver : Receiver J} {pending : Pending (O := O) I}
    {returned : Returned (O := O) I} {rest : Option (Pending (O := O) I)}
    (admitted : ∀ j ∈ receiver.judgments, Derives rules j)
    (done : complete I receiver (some pending) = some (returned, rest)) :
    Derives rules (returned.judgment I) := by
  obtain ⟨_, _, _, _, replayed, found⟩ := readback I done
  exact replayFrom_sound I admitted replayed _ (Array.mem_of_getElem? found)

theorem spent_refuses [DecidableEq J] (receiver : Receiver J) :
    complete (O := O) I receiver none = none := rfl

#print axioms replays
#print axioms Call.ready_frame
#print axioms complete_exact
#print axioms readback
#print axioms complete_sound

end Mettapedia.Logic.TierZero.EvidenceCalls
