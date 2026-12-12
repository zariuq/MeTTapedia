module

public import Mettapedia.Logic.LP.ListSpine
public import Mettapedia.Logic.LP.RuntimeQuery

/-!
# Inspecting list spines in the LP term graph

Counting a list traverses its spine, not the graphs rooted at its elements.
The result retains those roots and identifies the actual free representative
at an open end. A back edge on the spine, a non-list terminal and a read
error are different outcomes.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeListSpine

open RuntimeTerm
open RuntimeQuery (CollectionEncoding QueryError dereferencedRootCell)

variable {σ : LPSignature}

inductive Ending (σ : LPSignature) where
  | nil
  | free (root : Addr) (identity : ScopedVar σ.vars)
  | improper (root : Addr)
  | cycle (root : Addr)

structure View (σ : LPSignature) where
  heads : List Addr
  ending : Ending σ

def View.prepend (head : Addr) (tail : View σ) : View σ :=
  ⟨head :: tail.heads, tail.ending⟩

/-- Forget the graph path, retaining the finite open-spine syntax whenever
there is no back edge. An improper terminal is still represented. -/
def View.finite (read : View σ) : Option (ListSpine.Spine Addr Addr) :=
  match read.ending with
  | .nil => some (ListSpine.prepend read.heads .nil)
  | .free root _ => some (ListSpine.prepend read.heads (.slot root))
  | .improper root => some (ListSpine.prepend read.heads (.atom root))
  | .cycle _ => none

theorem View.free_ends_in_variable (heads : List Addr) (root : Addr) (identity : ScopedVar σ.vars) :
    ∃ spine, (View.finite (σ := σ) ⟨heads, .free root identity⟩ = some spine) ∧ ListSpine.EndsInVariable spine root := by
  refine ⟨_, rfl, (ListSpine.tailVariable_exact _ _).mp ?_⟩
  exact ListSpine.tailVariable_prefix heads (.slot root)

inductive Node (σ : LPSignature) where
  | ending (why : Ending σ)
  | more (root head tail : Addr)

def atCell [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (root : Addr) : Cell σ.scoped → Except QueryError (Node σ)
  | .var identity none => .ok (.ending (.free root identity))
  | .var _ (some _) => .error (.memory .illFormedHeap)
  | .const value => .ok (.ending (if value = encoding.nil then .nil else .improper root))
  | .app symbol children =>
    if shape : symbol = encoding.cons ∧ children.size = 2 then
      .ok (.more root (children[0]'(by rw [shape.2]; decide)) (children[1]'(by rw [shape.2]; decide)))
    else .ok (.ending (.improper root))

/-- Read a single dereferenced spine cell. Even a rational operand in the
head field does not affect this test. -/
def node [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (heap : Heap σ.scoped) (address : Addr) (seen : List Addr) :
    Except QueryError (Node σ) :=
  match dereferencedRootCell heap address with
  | .error reason => .error reason
  | .ok (root, cell) =>
    if root ∈ seen then .ok (.ending (.cycle root)) else atCell encoding root cell

def inspectAux [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (heap : Heap σ.scoped) : Nat → Addr → List Addr → Except QueryError (View σ)
  | 0, _, _ => .error .termListBudgetExhausted
  | fuel + 1, address, seen =>
    match node encoding heap address seen with
    | .error reason => .error reason
    | .ok (.ending why) => .ok ⟨[], why⟩
    | .ok (.more root head tail) =>
      match inspectAux encoding heap fuel tail (root :: seen) with
      | .error reason => .error reason
      | .ok rest => .ok (rest.prepend head)

def inspect [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (heap : Heap σ.scoped) (address : Addr) : Except QueryError (View σ) :=
  inspectAux encoding heap (heap.size + 1) address []

section Rules

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Finite paths in the spine graph, independent of an inspection budget.
At a cons cell the only recursive edge is the tail edge. -/
inductive Reads (encoding : CollectionEncoding σ) (heap : Heap σ.scoped) : Addr → List Addr → View σ → Prop where
  | last {address seen why} (observed : node encoding heap address seen = .ok (.ending why)) :
    Reads encoding heap address seen ⟨[], why⟩
  | more {address seen root head tail rest}
      (observed : node encoding heap address seen = .ok (.more root head tail))
      (next : Reads encoding heap tail (root :: seen) rest) :
    Reads encoding heap address seen (rest.prepend head)

theorem inspectAux_sound (encoding : CollectionEncoding σ) (heap : Heap σ.scoped)
    (fuel : Nat) (address : Addr) (seen : List Addr) (result : View σ)
    (found : inspectAux encoding heap fuel address seen = .ok result) : Reads encoding heap address seen result := by
  induction fuel generalizing address seen result with
  | zero => cases found
  | succ fuel ih =>
    cases edge : node encoding heap address seen with
    | error failed => simp [inspectAux, edge] at found
    | ok edgeValue =>
      cases edgeValue with
      | ending why =>
        simp only [inspectAux, edge, Except.ok.injEq] at found
        exact found ▸ Reads.last edge
      | more root head tail =>
        cases remainder : inspectAux encoding heap fuel tail (root :: seen) with
        | error failed => simp [inspectAux, edge, remainder] at found
        | ok rest =>
          simp only [inspectAux, edge, remainder, Except.ok.injEq] at found
          exact found ▸ Reads.more edge (ih tail (root :: seen) rest remainder)

theorem Reads.complete {encoding : CollectionEncoding σ} {heap : Heap σ.scoped} {address : Addr}
    {seen : List Addr} {view : View σ} (path : Reads encoding heap address seen view) :
    ∀ fuel, view.heads.length < fuel → inspectAux encoding heap fuel address seen = .ok view := by
  induction path with
  | last observed =>
    intro fuel enough
    cases fuel with
    | zero => simp at enough
    | succ n => simp [inspectAux, observed]
  | more observed _ ih =>
    intro fuel enough
    cases fuel with
    | zero => simp at enough
    | succ n =>
      simp [View.prepend] at enough
      simp [inspectAux, observed, ih n enough]

theorem inspectAux_iff (encoding : CollectionEncoding σ) (heap : Heap σ.scoped)
    (fuel : Nat) (address : Addr) (seen : List Addr) (view : View σ)
    (enough : view.heads.length < fuel) :
    inspectAux encoding heap fuel address seen = .ok view ↔ Reads encoding heap address seen view :=
  ⟨inspectAux_sound encoding heap fuel address seen view, fun path => path.complete fuel enough⟩

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem rootCell_lookup {heap : Heap σ.scoped} {address root : Addr}
    {cell : Cell σ.scoped} (found : dereferencedRootCell heap address = .ok (root, cell)) : heap[root]? = some cell := by
  unfold dereferencedRootCell at found
  cases deref : heap.deref address with
  | error reason => rw [deref] at found; cases found
  | ok result =>
    cases result with
    | variableCycle cycle => rw [deref] at found; cases found
    | root actual =>
      rw [deref] at found
      change (match heap[actual]? with
        | none => Except.error (QueryError.memory (.invalidAddress actual))
        | some (.var _ (some _)) => Except.error (QueryError.memory .illFormedHeap)
        | some actualCell => Except.ok (actual, actualCell)) = Except.ok (root, cell) at found
      cases atRoot : heap[actual]? with
      | none => rw [atRoot] at found; cases found
      | some actualCell =>
        rw [atRoot] at found
        cases actualCell with
        | var name link =>
          cases link with
          | none => cases found; exact atRoot
          | some target => cases found
        | const | app => cases found; exact atRoot

theorem node_more_allocated {encoding : CollectionEncoding σ} {heap : Heap σ.scoped}
    {address root head tail : Addr} {seen : List Addr}
    (found : node encoding heap address seen = .ok (.more root head tail)) :
    root < heap.size ∧ root ∉ seen := by
  unfold node at found
  cases rootCell : dereferencedRootCell heap address with
  | error reason => simp [rootCell] at found
  | ok result =>
    obtain ⟨actual, cell⟩ := result
    have allocated := (Array.getElem?_eq_some_iff.mp (rootCell_lookup rootCell)).1
    by_cases seenBefore : actual ∈ seen
    · simp [rootCell, seenBefore] at found
    · simp only [rootCell, seenBefore, ite_false] at found
      cases cell with
      | var name link => cases link <;> simp [atCell] at found
      | const value => simp [atCell] at found
      | app name children =>
        by_cases shape : name = encoding.cons ∧ children.size = 2
        · simp [atCell, shape] at found
          exact found.1 ▸ ⟨allocated, seenBefore⟩
        · simp [atCell, shape] at found

theorem node_free_cell {encoding : CollectionEncoding σ} {heap : Heap σ.scoped}
    {address root : Addr} {identity : ScopedVar σ.vars} {seen : List Addr}
    (found : node encoding heap address seen = .ok (.ending (.free root identity))) :
    heap[root]? = some (.var identity none) := by
  unfold node at found
  cases rootCell : dereferencedRootCell heap address with
  | error reason => simp [rootCell] at found
  | ok result =>
    obtain ⟨actual, cell⟩ := result
    have existing := rootCell_lookup rootCell
    by_cases seenBefore : actual ∈ seen
    · simp [rootCell, seenBefore] at found
    · simp only [rootCell, seenBefore, ite_false] at found
      cases cell with
      | var name link =>
        cases link with
        | none =>
          simp [atCell] at found
          rcases found with ⟨rfl, rfl⟩
          exact existing
        | some target => simp [atCell] at found
      | const value =>
        by_cases empty : value = encoding.nil <;> simp [atCell, empty] at found
      | app name children =>
        by_cases shape : name = encoding.cons ∧ children.size = 2 <;> simp [atCell, shape] at found

theorem Reads.free_cell {encoding : CollectionEncoding σ} {heap : Heap σ.scoped} {address root : Addr}
    {seen : List Addr} {view : View σ} {identity : ScopedVar σ.vars} (path : Reads encoding heap address seen view)
    (free : view.ending = .free root identity) : heap[root]? = some (.var identity none) := by
  induction path with
  | @last address seen why observed =>
    change why = .free root identity at free
    subst why
    exact node_free_cell observed
  | more _ _ ih => exact ih free

theorem Reads.length_bound {encoding : CollectionEncoding σ} {heap : Heap σ.scoped} {address : Addr}
    {seen : List Addr} {view : View σ} (path : Reads encoding heap address seen view)
    (distinct : seen.Nodup) (allocated : ∀ root ∈ seen, root < heap.size) : view.heads.length + seen.length ≤ heap.size := by
  induction path with
  | @last address marked why observed =>
    simpa only [List.length_nil, Nat.zero_add, List.toFinset_card_of_nodup distinct, Finset.card_range] using
      (Finset.card_le_card (show marked.toFinset ⊆ Finset.range heap.size by
        intro root present
        exact Finset.mem_range.mpr (allocated root (List.mem_toFinset.mp present))))
  | more observed _ ih =>
    have ⟨rootLive, unseen⟩ := node_more_allocated observed
    have remaining := ih (List.nodup_cons.mpr ⟨unseen, distinct⟩) (fun _ present =>
      (List.mem_cons.mp present).elim (fun equal => equal ▸ rootLive) (allocated _))
    simp only [View.prepend, List.length_cons] at remaining ⊢
    omega

theorem inspect_iff (encoding : CollectionEncoding σ) (heap : Heap σ.scoped) (address : Addr) (view : View σ) :
    inspect encoding heap address = .ok view ↔ Reads encoding heap address [] view := by
  constructor
  · exact inspectAux_sound encoding heap _ address [] view
  · intro found
    have size := found.length_bound List.nodup_nil (by simp)
    exact found.complete _ (by simpa using Nat.lt_succ_of_le size)

end Rules

end Mettapedia.Logic.LP.RuntimeListSpine
