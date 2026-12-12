module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeDeclarations
public import Mettapedia.Logic.TierZero.LiveGuestViews

/-! Scheduling addressed Dedukti typing and explicit conversion evidence.
Term, context and rule addresses in the instruction select its operands.
The proof ports alone are supplied by citations, registers or a return frame. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative.Views

open LiveGuestViews

structure Instruction where
  operation : Op
  origin : String := ""
  deriving Repr, DecidableEq

def proofArity : Op → Nat
  | .product | .apply | .eq .trans | .eq (.congr _) => 2
  | .conv | .abs => 3
  | .eq .symm => 1
  | _ => 0

def ports (ids : List Nat) : List Slot := ids.map fun i => ⟨.proof,i⟩

def machine : Machine Session Instruction where
  signature cmd := List.replicate (proofArity cmd.operation) .proof
  issue s cmd slots :=
    match s.issue ⟨cmd.operation,slots.map Slot.id,cmd.origin⟩ with
    | none => .error .refused
    | some result => .ok result

/-- This covers successes and refusals, including repeated addresses and
ill-typed references. The public store and the new occurrence are observed. -/
theorem scheduled (s : Session) (v : View) (cmd : Instruction) (ids : List Nat)
    (arity : ids.length = proofArity cmd.operation) :
    invoke machine s v cmd (ports ids) =
      match s.issue ⟨cmd.operation,ids,cmd.origin⟩ with
      | none => .error .refused
      | some result => .ok result := by
  rw [triangle]
  have kinds : (ports ids).map Slot.kind = List.replicate (proofArity cmd.operation) .proof := by
    rw [← arity]
    clear arity
    induction ids with
    | nil => rfl
    | cons i rest ih => exact congrArg (List.cons PortSort.proof) ih
  have addresses : (ports ids).map Slot.id = ids := by simp [ports, List.map_map, Function.comp_def]
  simp only [direct, machine, kinds, ↓reduceIte, addresses]


theorem successful_row {s next : Session} {id : Nat} (v : View) (cmd : Instruction) (ids : List Nat)
    (arity : ids.length = proofArity cmd.operation)
    (ok : invoke machine s v cmd (ports ids) = .ok (next,id)) :
    ∃ j, next.proofs[id]? = some ⟨⟨cmd.operation,ids,cmd.origin⟩,j⟩ ∧
      j.Holds (next.world.source next.arena) next.arena ∧ ∀ k ∈ ids, k < id := by
  rw [scheduled s v cmd ids arity] at ok
  split at ok
  · contradiction
  · rename_i result found
    cases Except.ok.inj ok
    obtain ⟨_,_,j,rd,valid,chron⟩ := issued _ found
    exact ⟨j,rd,valid.holds,chron⟩

theorem mixed_history (s : Session) (history : List (LiveGuestViews.Call Instruction)) :
    observe machine s history = observe machine s (history.map fun c => {c with view := .dag}) :=
  interleaving ..

/-- Two uses of one equality remain distinct premise occurrences after a
refused request in another view. The refused request leaves the next address
available for the successful transitivity step. -/
def citationControl : Option (List (Sum Failure Nat) × List Nat × String) := do
  let (s,k) ← start.syntax (.sort .type)
  let calls : List (LiveGuestViews.Call Instruction) :=
    [⟨.flat,⟨.eq (.refl k),"start"⟩,[]⟩,
     ⟨.dag,⟨.eq .symm,"missing"⟩,ports [1]⟩,
     ⟨.frames,⟨.eq .trans,"finish"⟩,ports [0,0]⟩]
  let (answers,finalStore) := observe machine s calls
  let root ← finalStore.proofs[1]?
  return (answers.map (fun r => match r with | .error e => Sum.inl e | .ok i => .inr i),
    root.call.parents,root.call.origin)

theorem cited_after_refusal :
    citationControl = some ([.inr 0,.inl .refused,.inr 1],[0,0],"finish") := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative.Views
