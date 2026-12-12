module

public import Mettapedia.Logic.LP.RuntimeTerm
public import Mathlib.Data.Finset.Card

/-!
# Graph-wide acyclicity at one term root

A path-stack revisit is a cycle. Revisiting a node through a different
branch is ordinary sharing. Scan all outgoing references without reifying
the graph as a finite tree, and distinguish an invalid address or an
insufficient depth window from a detected cycle.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeTermAcyclic

open RuntimeTerm

variable {σ : LPSignature}

inductive Verdict where
  | clear
  | cycle (witness : Addr)
  | badAddress (address : Addr)
  | depthLimit
  deriving DecidableEq

def scanChildren (visit : Addr → Verdict) : List Addr → Verdict
  | [] => .clear
  | child :: rest =>
    match visit child with
    | .clear => scanChildren visit rest
    | other => other

def scan (heap : Heap σ) : Nat → List Addr → Addr → Verdict
  | 0, _, _ => .depthLimit
  | depth + 1, active, root =>
    if root ∈ active then .cycle root else
      match heap[root]? with
      | none => .badAddress root
      | some cell => scanChildren (scan heap depth (root :: active)) cell.references

def check (heap : Heap σ) (root : Addr) : Verdict := scan heap (heap.size + 1) [] root

/-- An independently stated finite acyclicity witness: every path reads
allocated cells and none revisits an ancestor. The graph may share cells. -/
inductive Clear (heap : Heap σ) : List Addr → Addr → Prop where
  | cell {active : List Addr} {root : Addr} {cell : Cell σ}
      (fresh : root ∉ active) (present : heap[root]? = some cell)
      (children : ∀ child ∈ cell.references, Clear heap (root :: active) child) :
      Clear heap active root

inductive BackEdge (heap : Heap σ) : List Addr → Addr → Addr → Prop where
  | found {active : List Addr} {root : Addr} (present : root ∈ active) : BackEdge heap active root root
  | descends {active : List Addr} {root child loop : Addr} {cell : Cell σ}
      (present : heap[root]? = some cell) (edge : child ∈ cell.references)
      (revisit : BackEdge heap (root :: active) child loop) : BackEdge heap active root loop

theorem scanChildren_clear_iff (visit : Addr → Verdict) (children : List Addr) :
    scanChildren visit children = .clear ↔ ∀ child ∈ children, visit child = .clear := by
  induction children with
  | nil => simp [scanChildren]
  | cons child rest ih =>
    cases reached : visit child <;> simp [scanChildren, reached, ih]

private theorem scanChildren_cycle {visit : Addr → Verdict} {children : List Addr} {loop : Addr}
    (found : scanChildren visit children = .cycle loop) : ∃ child ∈ children, visit child = .cycle loop := by
  induction children with
  | nil => cases found
  | cons child rest ih =>
    cases reached : visit child with
    | clear =>
      have later : scanChildren visit rest = .cycle loop := by simpa only [scanChildren, reached] using found
      obtain ⟨there, seen, answer⟩ := ih later
      exact ⟨there, List.mem_cons_of_mem _ seen, answer⟩
    | cycle point => exact ⟨child, List.mem_cons_self, reached.trans (by simpa only [scanChildren, reached] using found)⟩
    | badAddress address => simp [scanChildren, reached] at found
    | depthLimit => simp [scanChildren, reached] at found

theorem scan_clear_sound {heap : Heap σ} {budget : Nat} {active : List Addr} {root : Addr}
    (found : scan heap budget active root = .clear) : Clear heap active root := by
  induction budget generalizing active root with
  | zero => cases found
  | succ depth ih =>
    by_cases revisits : root ∈ active
    · simp [scan, revisits] at found
    · cases looked : heap[root]? with
      | none => simp [scan, revisits, looked] at found
      | some cell =>
        simp only [scan, revisits, ite_false, looked] at found
        exact .cell revisits looked fun child seen => ih ((scanChildren_clear_iff _ _).mp found child seen)

theorem scan_cycle_sound {heap : Heap σ} {budget : Nat} {active : List Addr} {root loop : Addr}
    (found : scan heap budget active root = .cycle loop) : BackEdge heap active root loop := by
  induction budget generalizing active root with
  | zero => cases found
  | succ depth ih =>
    by_cases revisits : root ∈ active
    · simp only [scan, revisits, ite_true, Verdict.cycle.injEq] at found
      subst loop
      exact .found revisits
    · cases looked : heap[root]? with
      | none => simp [scan, revisits, looked] at found
      | some cell =>
        simp only [scan, revisits, ite_false, looked] at found
        obtain ⟨child, edge, next⟩ := scanChildren_cycle found
        exact .descends looked edge (ih next)

private theorem seenBound (active : List Addr) (size : Nat) (distinct : active.Nodup)
    (live : ∀ address ∈ active, address < size) : active.length ≤ size := by
  have subset : active.toFinset ⊆ Finset.range size := fun address present =>
    Finset.mem_range.mpr (live address (List.mem_toFinset.mp present))
  simpa only [List.toFinset_card_of_nodup distinct, Finset.card_range] using Finset.card_le_card subset

theorem Clear.complete {heap : Heap σ} {active : List Addr} {root : Addr} (tree : Clear heap active root)
    (distinct : active.Nodup) (live : ∀ address ∈ active, address < heap.size)
    (budget : Nat) (enough : heap.size < budget + active.length) : scan heap budget active root = .clear := by
  induction tree generalizing budget with
  | @cell active root cell fresh present children ih =>
    cases budget with
    | zero => have bound := seenBound active heap.size distinct live; omega
    | succ depth =>
      simp only [scan, fresh, ite_false, present]
      apply (scanChildren_clear_iff _ _).mpr
      intro child occurrence
      apply ih child occurrence (List.nodup_cons.mpr ⟨fresh, distinct⟩)
      · intro address used
        rcases List.mem_cons.mp used with equal | later
        · exact equal ▸ (Array.getElem?_eq_some_iff.mp present).1
        · exact live address later
      · simp only [List.length_cons]
        omega

theorem check_clear_iff (heap : Heap σ) (root : Addr) : check heap root = .clear ↔ Clear heap [] root :=
  ⟨scan_clear_sound, fun tree => tree.complete List.nodup_nil (by simp) _ (by simp)⟩

def Classified : Verdict → Prop
  | .clear | .cycle _ => True
  | .badAddress _ | .depthLimit => False

private theorem scanChildren_classified (visit : Addr → Verdict) (children : List Addr)
    (safe : ∀ child ∈ children, Classified (visit child)) : Classified (scanChildren visit children) := by
  induction children with
  | nil => trivial
  | cons child rest ih =>
    have current := safe child List.mem_cons_self
    cases reached : visit child <;> simp only [scanChildren, reached, Classified] at current ⊢
    exact ih fun address seen => safe address (List.mem_cons_of_mem _ seen)

theorem scan_classified {heap : Heap σ} (wellFormed : heap.WellFormed) {active : List Addr} {root : Addr}
    (rootLive : root < heap.size) (distinct : active.Nodup) (live : ∀ address ∈ active, address < heap.size)
    (budget : Nat) (enough : heap.size < budget + active.length) : Classified (scan heap budget active root) := by
  induction budget generalizing active root with
  | zero => have bound := seenBound active heap.size distinct live; omega
  | succ depth ih =>
    by_cases revisit : root ∈ active
    · simp [scan, revisit, Classified]
    · let cell := heap[root]'rootLive
      have present : heap[root]? = some cell := Array.getElem?_eq_getElem rootLive
      simp only [scan, revisit, ite_false, present]
      apply scanChildren_classified
      intro child occurrence
      apply ih (wellFormed root cell present child occurrence) (List.nodup_cons.mpr ⟨revisit, distinct⟩)
      · intro address used
        rcases List.mem_cons.mp used with equal | later
        · exact equal ▸ rootLive
        · exact live address later
      · simp only [List.length_cons]
        omega

theorem check_classifies_live_roots (heap : Heap σ) (root : Addr) (wellFormed : heap.WellFormed)
    (rootLive : root < heap.size) : Classified (check heap root) :=
  scan_classified wellFormed rootLive List.nodup_nil (by simp) _ (by simp)

theorem Clear.excludes_back_edge {heap : Heap σ} {active : List Addr} {root loop : Addr}
    (tree : Clear heap active root) (witness : BackEdge heap active root loop) : False := by
  induction tree generalizing loop with
  | cell fresh present _ ih =>
    cases witness with
    | found repeats => exact fresh repeats
    | descends sameRoot membership reached =>
      have equal := Option.some.inj (present.symm.trans sameRoot)
      cases equal
      exact ih _ membership reached

theorem check_cycle_iff (heap : Heap σ) (root : Addr) (wellFormed : heap.WellFormed) (rootLive : root < heap.size) :
    (∃ loop, check heap root = .cycle loop) ↔ ∃ loop, BackEdge heap [] root loop := by
  constructor
  · rintro ⟨loop, found⟩
    exact ⟨loop, scan_cycle_sound found⟩
  · rintro ⟨loop, reached⟩
    have classified := check_classifies_live_roots heap root wellFormed rootLive
    cases observed : check heap root with
    | clear => exact False.elim (((check_clear_iff heap root).mp observed).excludes_back_edge reached)
    | cycle atRoot => exact ⟨atRoot, rfl⟩
    | badAddress address => simp only [observed, Classified] at classified
    | depthLimit => simp only [observed, Classified] at classified

end Mettapedia.Logic.LP.RuntimeTermAcyclic
