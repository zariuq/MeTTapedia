module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchStep
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchStep
import all Init.Data.List.Sort.Impl
/-! # Budgeted exploration of a graph of structural keys

One unit expands one discovered state. All outgoing edges (including revisits)
are recorded; only previously undiscovered states enter the FIFO queue. A
revisit need not be a cycle, and an empty unvisited list is not quiescence.
Enumeration order is normalized before spending the next unit of fuel.
This graph observer does not count distinct proofs of the same edge.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.StructuralBreadthFirst
variable {K : Type*} [LinearOrder K]

structure Frontier (K : Type*) where
  queue : List K
  seen : Finset K
  edges : List (K × List K)
  terminals : List K
  deriving DecidableEq

def start (root : K) : Frontier K := ⟨[root], {root}, [], []⟩

def expand (raw : K → List K) (f : Frontier K) : Frontier K :=
  match f.queue with
  | [] => f
  | k :: rest =>
    let targets := (raw k).toFinset
    let sorted := targets.sort (· ≤ ·)
    ⟨rest ++ sorted.filter (· ∉ f.seen), f.seen ∪ targets, f.edges ++ [(k, sorted)],
      if sorted.isEmpty then f.terminals ++ [k] else f.terminals⟩

def explore (raw : K → List K) (budget : Nat) (f : Frontier K) := (expand raw)^[budget] f

theorem same_frontier {raw other : K → List K} (cover : ∀ k j, j ∈ raw k ↔ j ∈ other k)
    (budget : Nat) (f : Frontier K) : explore raw budget f = explore other budget f := by
  have one : expand raw = expand other := by
    funext a
    unfold expand
    cases a.queue with
    | nil => rfl
    | cons k rest =>
      have same : (raw k).toFinset = (other k).toFinset := by ext j; simpa using cover k j
      dsimp only
      rw [same]
  simp [explore, one]

/-- At every budget, two stores may enumerate different physical successors
and repetitions. Both must implement the declared successor *relation* on
keys; no equality of ordered lists or search outcomes is assumed. -/
theorem stores_agree {S T : Type*} (step : K → K → Prop)
    (left : K → List S) (right : K → List T) (lk : S → K) (rk : T → K)
    (lc : ∀ k j, (∃ x ∈ left k, lk x = j) ↔ step k j)
    (rc : ∀ k j, (∃ x ∈ right k, rk x = j) ↔ step k j)
    (root : K) (budget : Nat) :
    explore (fun k => (left k).map lk) budget (start root) =
      explore (fun k => (right k).map rk) budget (start root) := by
  apply same_frontier
  intro k j
  simpa only [List.mem_map] using (lc k j).trans (rc k j).symm

variable {Obj : Type*} {Tm : Obj → Type*} {Hom : Obj → Obj → Type*} {X : Interface.Frames Tm Hom}
  {O : Type*} [DecidableEq O] {S : Type*} {F : S → Type*} (P : Interface.Step X O S F)

omit [LinearOrder K] in
/-- An enumeration of actual admitted firings supplies the coverage guarantee. -/
theorem enumeration_edges (e : Enumeration P) (s : S) (key : S → K) (j : K) :
    j ∈ (e.next s).map (fun h => key (P.result h.1 h.2)) ↔
      ∃ (f : F s) (adm : P.Admits f), key (P.result f adm) = j := by
  constructor
  · intro inside
    obtain ⟨h,_,eq⟩ := List.mem_map.mp inside
    exact ⟨h.1,h.2,eq⟩
  · rintro ⟨f,adm,eq⟩
    exact List.mem_map.mpr ⟨⟨f,adm⟩,e.complete s f adm,eq⟩

def left : Nat → List Nat | 0 => [2,1,1] | 2 => [0] | _ => []
def right : Nat → List Nat | 0 => [1,2] | 2 => [0] | _ => []

theorem cut_and_cycle_controls :
    explore left 2 (start 0) = explore right 2 (start 0) ∧
    (explore left 2 (start 0)).queue = [2] ∧ (explore left 2 (start 0)).terminals = [1] ∧
    (explore left 3 (start 0)).queue = [] ∧
    (explore left 3 (start 0)).edges = [(0,[1,2]),(1,[]),(2,[0])] ∧
    (left 0).head? ≠ (right 0).head? := by
  simp only [explore, Function.iterate_succ_apply, Function.iterate_zero_apply]
  simp [expand, start, left, right, Finset.sort, Multiset.sort, List.toFinset, Multiset.toFinset]
  decide +kernel

#print axioms stores_agree

/-- Some observers charge multiple ticks per expansion. An expansion is
published as a whole; the tick counter also records an unfinished expansion.
This does not model a runner that publishes partial successor batches. -/
structure Meter (K : Type*) where
  frontier : Frontier K
  paid : Nat
  deriving DecidableEq

def tick (raw : K → List K) (extra : K → Nat) (m : Meter K) : Meter K :=
  match m.frontier.queue with
  | [] => m
  | k :: _ => if m.paid < extra k then {m with paid := m.paid + 1}
              else ⟨expand raw m.frontier,0⟩

theorem metered_agree {raw other : K → List K} (cover : ∀ k j, j ∈ raw k ↔ j ∈ other k)
    {price price' : K → Nat} (tariff : ∀ k, price k = price' k) (m : Meter K) (fuel : Nat) :
    (tick raw price)^[fuel] m = (tick other price')^[fuel] m := by
  have one : expand raw = expand other := funext fun f => same_frontier cover 1 f
  have same := funext tariff
  have steps : tick raw price = tick other price' := by
    funext a
    simp only [tick,same,one]
  rw [steps]

theorem unequal_work_separates :
    (tick left (fun _ => 0) ⟨start 0,0⟩).frontier.queue = [1,2] ∧
      (tick left (fun _ => 1) ⟨start 0,0⟩).frontier.queue = [0] := by
  simp [tick, expand, start, left, Finset.sort, Multiset.sort, List.toFinset, Multiset.toFinset]

#print axioms metered_agree
#print axioms enumeration_edges
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.StructuralBreadthFirst
