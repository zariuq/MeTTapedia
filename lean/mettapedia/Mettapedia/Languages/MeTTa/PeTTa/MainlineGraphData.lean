module

public import Mettapedia.Logic.LP.RuntimeListAppend
public import Mettapedia.Logic.LP.RuntimeTermAcyclic

/-!
# The returned-data clause of PeTTa's reached reducer

The source first unifies the destination with one cons over the reached
head and supplied tail. Only then does it test the result for cycles. The
destination may occur in the inputs, so a pre-test of the input graph is
not a valid substitute for this rule.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphData

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeTerm (Addr Memory MemoryError)
open Mettapedia.Logic.LP.RuntimeQuery (CollectionEncoding)
open Mettapedia.Logic.LP.RuntimeUnification (Machine Terminal start)
open RuntimeTermAcyclic (check Clear BackEdge)

variable {σ : LPSignature}

structure Application (σ : LPSignature) where
  memory : Memory σ.scoped
  head : Addr
  arguments : Addr
  destination : Addr

structure Publication (σ : LPSignature) where
  memory : Memory σ.scoped
  root : Addr

def begin (encoding : CollectionEncoding σ) (entered : Application σ) : Except MemoryError (Machine σ.scoped) :=
  match RuntimeListAppend.join encoding entered.memory [entered.head] entered.arguments with
  | .error reason => .error reason
  | .ok data => .ok (start data.memory entered.destination data.root)

theorem begins_with_the_original_head_and_supplied_tail {encoding : CollectionEncoding σ} {entered : Application σ}
    {machine : Machine σ.scoped} (started : begin encoding entered = .ok machine) :
    ∃ data : RuntimeListAppend.Joined σ,
      RuntimeListCompletion.Segment encoding data.memory.heap [entered.head] data.root entered.arguments ∧
      start data.memory entered.destination data.root = machine := by
  unfold begin at started
  cases pair : RuntimeListAppend.join encoding entered.memory [entered.head] entered.arguments with
  | error reason => simp [pair] at started
  | ok data =>
    simp only [pair, Except.ok.injEq] at started
    exact ⟨data, RuntimeListAppend.join_preserves_the_supplied_root pair, started⟩

inductive Refusal where
  | unification
  | cycle (root : Addr)

inductive Outcome (σ : LPSignature) where
  | publish (result : Publication σ)
  | refuse (reason : Refusal)
  | memoryError (reason : MemoryError)
  | invalidAddress (address : Addr)
  | depthLimit

def finish (output : Addr) : Terminal σ.scoped → Outcome σ
  | .failure _ => .refuse .unification
  | .runtimeError reason _ => .memoryError reason
  | .success reached =>
    match check reached.heap output with
    | .clear => .publish ⟨reached, output⟩
    | .cycle root => .refuse (.cycle root)
    | .badAddress address => .invalidAddress address
    | .depthLimit => .depthLimit

theorem publishes_iff (output : Addr) (memory : Memory σ.scoped) (value : Publication σ) :
    finish output (.success memory) = .publish value ↔
      Clear memory.heap [] output ∧ value = ⟨memory, output⟩ := by
  rw [← RuntimeTermAcyclic.check_clear_iff]
  cases verdict : check memory.heap output <;> simp [finish, verdict, eq_comm]

theorem cycle_refusal_has_a_witness (output root : Addr) (memory : Memory σ.scoped)
    (returned : finish output (.success memory) = .refuse (.cycle root)) : BackEdge memory.heap [] output root := by
  apply RuntimeTermAcyclic.scan_cycle_sound (budget := memory.heap.size + 1)
  change check memory.heap output = .cycle root
  cases verdict : check memory.heap output <;> simp [finish, verdict] at returned ⊢
  exact returned

theorem a_publication_has_no_back_edge (output : Addr) (terminal : Terminal σ.scoped)
    (result : Publication σ) (published : finish output terminal = .publish result) :
    ∀ loop, ¬ BackEdge result.memory.heap [] result.root loop := by
  cases terminal with
  | failure _ | runtimeError _ _ => cases published
  | success reached =>
    obtain ⟨clear, rfl⟩ := (publishes_iff output reached result).mp published
    exact fun _ edge => clear.excludes_back_edge edge

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphData
