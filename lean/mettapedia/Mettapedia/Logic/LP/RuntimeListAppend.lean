module

public import Mettapedia.Logic.LP.RuntimeListCompletion

/-!
# Relational append with a fresh result and a reached right argument

Only the first argument is traversed. Its closed prefix is reproduced over
the existing right root, even when that root is not a proper list. An open
first argument offers an increasing family of extensions; the equality
introduced at its free end is visible to every original alias. Neither the
recognized failure on an improper first argument nor a cyclic recursive
prefix is the list type exception of `length`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeListAppend

open RuntimeTerm
open RuntimeQuery (CollectionEncoding QueryError allocateAddressSegment)
open RuntimeListSpine (inspect)
open RuntimeListCompletion (FreeSpine Segment complete)

variable {σ : LPSignature}

structure Joined (σ : LPSignature) where
  memory : Memory σ.scoped
  root : Addr

def join (encoding : CollectionEncoding σ) (memory : Memory σ.scoped) (left : List Addr) (right : Addr) :
    Except MemoryError (Joined σ) :=
  match allocateAddressSegment encoding memory left right with
  | .error reason => .error reason
  | .ok (root, after) => .ok ⟨after, root⟩

theorem join_iff {encoding : CollectionEncoding σ} {memory : Memory σ.scoped} {left : List Addr}
    {right : Addr} {result : Joined σ} :
    join encoding memory left right = .ok result ↔
      allocateAddressSegment encoding memory left right = .ok (result.root, result.memory) := by
  cases staged : allocateAddressSegment encoding memory left right with
  | error reason => simp [join, staged]
  | ok image =>
    obtain ⟨root, after⟩ := image
    cases result with
    | mk resultMemory resultRoot =>
      simp only [join, staged, Except.ok.injEq, Joined.mk.injEq, Prod.mk.injEq]
      exact and_comm

theorem join_preserves_the_supplied_root {encoding : CollectionEncoding σ} {memory : Memory σ.scoped}
    {left : List Addr} {right : Addr} {result : Joined σ} (built : join encoding memory left right = .ok result) :
    Segment encoding result.memory.heap left result.root right := RuntimeListCompletion.segment_exact (join_iff.mp built)

theorem join_empty (encoding : CollectionEncoding σ) (memory : Memory σ.scoped) (right : Addr) :
    join encoding memory [] right = .ok ⟨memory, right⟩ := rfl

inductive Plan (σ : LPSignature) where
  | fixed (items : List Addr)
  | openLeft (left : FreeSpine σ)
  | refused
  | cyclicLeft (root : Addr)
  | spineError (reason : QueryError)

def prepare [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (memory : Memory σ.scoped) (left : Addr) : Plan σ :=
  match inspected : inspect encoding memory.heap left with
  | .error reason => .spineError reason
  | .ok ⟨items, .nil⟩ => .fixed items
  | .ok ⟨items, .free root identity⟩ => .openLeft (FreeSpine.ofInspection encoding memory left items root identity inspected)
  | .ok ⟨_, .improper _⟩ => .refused
  | .ok ⟨_, .cycle root⟩ => .cyclicLeft root

theorem prepare_does_not_exhaust_a_cycle [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (memory : Memory σ.scoped) (left root : Addr) (items : List Addr)
    (read : inspect encoding memory.heap left = .ok ⟨items, .cycle root⟩) :
    prepare encoding memory left = .cyclicLeft root := by
  unfold prepare
  split <;> simp_all

/-- Construct one `append` result, not a copy of the left argument's
environment. In particular the right argument can itself be an alias of the
completed tail, and the newly built output still shares it. -/
def extendLeft (encoding : CollectionEncoding σ) (left : FreeSpine σ)
    (newFields : List (ScopedVar σ.vars)) (right : Addr) : Except MemoryError (Joined σ) :=
  match complete encoding left newFields with
  | .error reason => .error reason
  | .ok reached => join encoding reached.memory reached.operands right

theorem extendLeft_exact {encoding : CollectionEncoding σ} {left : FreeSpine σ}
    {newFields : List (ScopedVar σ.vars)} {right : Addr} {result : Joined σ}
    (returned : extendLeft encoding left newFields right = .ok result) :
    ∃ reached, complete encoding left newFields = .ok reached ∧
      Segment encoding result.memory.heap reached.operands result.root right ∧
      reached.operands.take left.known.length = left.known ∧
      reached.operands.length = left.known.length + newFields.length ∧
      result.memory.heap[left.tail]? = some (.var left.identity (some reached.tailValue)) := by
  unfold extendLeft at returned
  cases finished : complete encoding left newFields with
  | error _ => simp [finished] at returned
  | ok reached =>
    simp only [finished] at returned
    have joined := join_iff.mp returned
    have bound := RuntimeListCompletion.complete_binds_the_original_tail finished
    have tailLive := (Array.getElem?_eq_some_iff.mp bound).1
    obtain ⟨known, length, _, _⟩ := RuntimeListCompletion.complete_size finished
    refine ⟨reached, rfl, join_preserves_the_supplied_root returned, known, length, ?_⟩
    exact (RuntimeListCompletion.segment_keeps_old_cells joined left.tail tailLive).trans bound

/-- The result spine is allocated after binding the captured free tail.
Undo still restores the input heap, not just the closed intermediate
prefix. In particular the original base and supplied roots are restored. -/
theorem backtrack_after_extension {encoding : CollectionEncoding σ} {left : FreeSpine σ}
    {newFields : List (ScopedVar σ.vars)} {right : Addr} {result : Joined σ}
    (returned : extendLeft encoding left newFields right = .ok result)
    (formed : left.memory.heap.checkWellFormed = true) (shaped : left.memory.heap.checkWellShaped = true) :
    result.memory.restore left.memory.checkpoint = .ok left.memory := by
  unfold extendLeft at returned
  cases completed : complete encoding left newFields with
  | error _ => simp [completed] at returned
  | ok reached =>
      simp only [completed] at returned
      exact RuntimeListCompletion.segment_preserves_restore (join_iff.mp returned)
        (RuntimeListCompletion.backtrack_after_completion completed formed shaped)

theorem each_extension_exists (encoding : CollectionEncoding σ) (left : FreeSpine σ)
    (newFields : List (ScopedVar σ.vars)) (right : Addr) (rightLive : right < left.memory.heap.size)
    (leftLive : ∀ root ∈ left.known, root < left.memory.heap.size) :
    ∃ result, extendLeft encoding left newFields right = .ok result := by
  obtain ⟨reached, done⟩ := RuntimeListCompletion.completion_exists encoding left newFields
  have rightStillLive : right < reached.memory.heap.size := by
    rw [(RuntimeListCompletion.complete_size done).2.2.1]
    exact lt_of_lt_of_le rightLive (Nat.le_add_right _ _)
  obtain ⟨root, after, allocated, _⟩ := RuntimeListCompletion.allocateAddressSegment_exists encoding reached.memory
    reached.operands right rightStillLive (RuntimeListCompletion.complete_operands_live done leftLive)
  exact ⟨⟨after, root⟩, by simp [extendLeft, done, join, allocated]⟩

end Mettapedia.Logic.LP.RuntimeListAppend
