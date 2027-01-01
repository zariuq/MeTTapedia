module

public import Mettapedia.Machines.HostCallbackOwners
public import Mettapedia.Machines.CMemory.RetainedLoans
public import Mettapedia.GSLT.Parsing.FiniteHornSaturation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

/-!
# Minimum roots for an active callback

The host graph and its ordinary roots are stable over the interval in which
the chosen captures are used. Only objects from the supplied finite set may
be promoted. A root can be omitted exactly when it remains reachable from
the others or from the ordinary host. Removing such roots in any order
gives a minimum-cardinality basis, including in cyclic graphs. Representatives
need not be unique. For a changing graph the paths used to omit roots must
be protected or the choices revalidated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Supercompilation.Captures

open HostCallbackOwners Mettapedia.GSLT.Dynamics.StoreReachability
open Relation

variable {H N : Type} (b : Bridge H N)

/-- Admission of a call makes the supplied objects strong host roots. -/
def Live (roots : Finset H) (x : H) : Prop :=
  Reach (scopedStore b (· ∈ roots)) (.host x)

def Supports (needed kept : Finset H) : Prop := ∀ x ∈ needed, Live b kept x

theorem member {s : Finset H} {x : H} (hx : x ∈ s) : Live b s x :=
  active_strong_root_protects_call b (· ∈ s) x hx

theorem ordinary {s : Finset H} {x : H} (hx : Reach b.host x) : Live b s x := by
  apply (active_scope_reach_refines _ _ _).mpr
  exact Reach.map (source := b.host) (target := Reference.withRoots b.host (· ∈ s))
    id (fun _ r => Or.inl r) (fun _ _ e => e) hx

theorem downstream {s : Finset H} {x y : H} (hx : Live b s x)
    (path : ReflTransGen b.host.pointsTo x y) : Live b s y := by
  induction path with
  | refl => exact hx
  | tail _ edge ih => exact Reach.step ih edge

theorem origin {s : Finset H} {x : H} (hx : Live b s x) :
    Reach b.host x ∨ ∃ y ∈ s, ReflTransGen b.host.pointsTo y x := by
  have reached := (active_scope_reach_refines b (· ∈ s) x).mp hx
  clear hx
  induction reached with
  | root r =>
    rcases r with r | r
    · exact .inl (.root r)
    · exact .inr ⟨_,r,.refl⟩
  | step _ e ih =>
    rcases ih with r | ⟨y,mem,path⟩
    · exact .inl (.step r e)
    · exact .inr ⟨y,mem,.tail path e⟩

/-- It suffices to check just the captured objects. All possible future
reads along the host's strong edges are preserved at once. -/
theorem supports_iff (s t : Finset H) :
    Supports b s t ↔ ∀ x, Live b s x → Live b t x := by
  constructor
  · intro held x live
    rcases origin b live with base | ⟨y,mem,path⟩
    · exact ordinary b base
    · exact downstream b (held y mem) path
  · exact fun imp x mem => imp x (member b mem)

theorem mono {s t : Finset H} {x : H} (sub : s ⊆ t) (hx : Live b s x) : Live b t x :=
  (supports_iff b s t).mp (fun _ mem => member b (sub mem)) _ hx

section Minimization
variable [DecidableEq H]

def Essential (s : Finset H) := ∀ x ∈ s, ¬ Live b (s.erase x) x

theorem erase_iff (s : Finset H) (x : H) (mem : x ∈ s) :
    Supports b s (s.erase x) ↔ Live b (s.erase x) x := by
  refine ⟨fun h => h x mem, ?_⟩
  intro live y present
  by_cases same : y = x
  · exact same.symm ▸ live
  · exact member b (Finset.mem_erase.mpr ⟨same,present⟩)

/-- The decision procedure can be any exact strong-reachability query.
Each turn tests the remaining roots, including previous removals. -/
def prune (test : Finset H → H → Bool) : List H → Finset H → Finset H
  | [], s => s
  | x :: todo, s =>
    prune test todo (if x ∈ s ∧ test (s.erase x) x then s.erase x else s)

theorem prune_invariant (test : Finset H → H → Bool)
    (correct : ∀ s x, test s x = true ↔ Live b s x) (todo : List H) (s : Finset H) :
    let t := prune test todo s
    t ⊆ s ∧ Supports b s t ∧ ∀ x ∈ todo, x ∈ t → ¬ Live b (t.erase x) x := by
  induction todo generalizing s with
  | nil => exact ⟨Finset.Subset.refl _,fun _ mem => member b mem,by simp⟩
  | cons x todo ih =>
    simp only [prune]
    split
    next yes =>
      obtain ⟨sub,ok,essential⟩ := ih (s.erase x)
      refine ⟨sub.trans (Finset.erase_subset _ _),?_,?_⟩
      · intro y hy
        exact (supports_iff b _ _).mp ok _
          ((erase_iff b s x yes.1).mpr ((correct _ _).mp yes.2) y hy)
      · intro y seen mem
        rcases List.mem_cons.mp seen with rfl | earlier
        · exact ((Finset.notMem_erase _ _) (sub mem)).elim
        · exact essential _ earlier mem
    next no =>
      obtain ⟨sub,ok,essential⟩ := ih s
      refine ⟨sub,ok,?_⟩
      intro y seen mem live
      rcases List.mem_cons.mp seen with rfl | earlier
      · exact no ⟨sub mem,(correct _ _).mpr (mono b (Finset.erase_subset_erase _ sub) live)⟩
      · exact essential _ earlier mem live

/-- If one chosen root reaches another it would make that other one redundant. -/
theorem distinct {s : Finset H} (minimal : Essential b s) {x y : H}
    (hx : x ∈ s) (hy : y ∈ s) (path : ReflTransGen b.host.pointsTo y x) : y = x := by
  by_contra ne
  exact minimal x hx (downstream b (member b (Finset.mem_erase.mpr ⟨ne,hy⟩)) path)

/-- Any competing basis must supply a different root for each essential
root. A common supplier would in turn be reached from one of the chosen
roots, making at least one of the two targets redundant. -/
theorem least {s t r : Finset H} (sub : t ⊆ s) (enough : Supports b s t)
    (minimal : Essential b t) (allowed : r ⊆ s) (other : Supports b s r) :
    t.card ≤ r.card := by
  have supply : ∀ x : ↥t, ∃ y : ↥r, ReflTransGen b.host.pointsTo y.val x.val := by
    intro x
    rcases origin b (other x.val (sub x.property)) with base | ⟨y,mem,path⟩
    · exact (minimal _ x.property (ordinary b base)).elim
    · exact ⟨⟨y,mem⟩,path⟩
  choose provider path using supply
  have inj : Function.Injective provider := by
    intro x y eq
    have right := path y
    rw [← eq] at right
    rcases origin b (enough _ (allowed (provider x).property)) with base | ⟨z,mem,reach⟩
    · exact (minimal _ x.property (downstream b (ordinary b base) (path x))).elim
    · apply Subtype.ext
      exact (distinct b minimal x.property mem (reach.trans (path x))).symm.trans
        (distinct b minimal y.property mem (reach.trans right))
  simpa using Fintype.card_le_of_injective provider inj

theorem minimum (test : Finset H → H → Bool)
    (correct : ∀ s x, test s x = true ↔ Live b s x) (order : List H) :
    let s := order.toFinset
    let t := prune test order s
    t ⊆ s ∧ Supports b s t ∧ Essential b t ∧
      ∀ r ⊆ s, Supports b s r → t.card ≤ r.card := by
  obtain ⟨sub,ok,essential⟩ := prune_invariant b test correct order order.toFinset
  have min : Essential b (prune test order order.toFinset) :=
    fun x mem => essential _ (List.mem_toFinset.mp (sub mem)) mem
  exact ⟨sub,ok,min,fun _ allowed other => least b sub ok min allowed other⟩

end Minimization

/-! ## Computing a basis from finite data

Each strong edge is a one-premise Horn rule. This uses the same finite
saturation as a parser chart. Object identities can be drawn from an
infinite type, and weak edges have no rule. -/

structure Snapshot (H : Type) where
  roots : Finset H
  strong : Finset (H × H)

namespace Snapshot

open Mettapedia.GSLT.Parsing.FiniteHornSaturation Mettapedia.Logic.LP

variable [DecidableEq H] (g : Snapshot H)

def store : Store H where
  root x := x ∈ g.roots
  pointsTo x y := (x,y) ∈ g.strong

def rules : PropProgram H :=
  g.strong.image fun e => ⟨{e.1},e.2⟩

def marked (kept : Finset H) (x : H) : Bool :=
  decide (x ∈ saturateFast g.rules (g.roots ∪ kept))

theorem marked_iff (same : b.host = g.store) (kept : Finset H) (x : H) :
    g.marked kept x = true ↔ Live b kept x := by
  rw [marked, decide_eq_true_eq, saturateFast_iff_derivable, Live, active_scope_reach_refines, same]
  constructor
  · intro deriv
    induction deriv with
    | fact mem => exact .root (Finset.mem_union.mp mem)
    | rule present _ ih =>
      obtain ⟨⟨u,v⟩,edge,rfl⟩ := Finset.mem_image.mp present
      exact .step (ih u (Finset.mem_singleton_self u)) edge
  · intro reached
    induction reached with
    | root r => exact .fact (Finset.mem_union.mpr r)
    | @step u v _ edge ih =>
      refine Derivable.rule (r := ⟨{u},v⟩) (Finset.mem_image.mpr ⟨(u,v),edge,rfl⟩) ?_
      intro y mem
      obtain rfl := Finset.mem_singleton.mp mem
      exact ih

def basis (order : List H) := prune g.marked order order.toFinset

theorem basis_minimum (same : b.host = g.store) (order : List H) :
    let s := order.toFinset
    let t := g.basis order
    t ⊆ s ∧ Supports b s t ∧ Essential b t ∧
      ∀ r ⊆ s, Supports b s r → t.card ≤ r.card :=
  minimum b g.marked (marked_iff b g same) order

/-- Ordinary roots already keep 1 alive. Either 2 or 3 suffices for
the cycle. Neither supplies the isolated fourth object. -/
theorem prune_cycle :
    let graph : Snapshot Nat := ⟨{0},{(0,1),(2,3),(3,2)}⟩
    graph.basis [1,2,3,4,2] = {3,4} ∧ graph.basis [4,3,2,1] = {2,4} ∧
      graph.marked {2} 4 = false := by
  decide +kernel

end Snapshot

/-- A sole, otherwise unprotected object requires an active root.
In particular there is no way to infer liveness from its address. -/
theorem singleton_iff (x : H) (roots : Finset H) (allowed : roots ⊆ {x}) :
    Supports b {x} roots ↔ Reach b.host x ∨ x ∈ roots := by
  constructor
  · intro ok
    rcases origin b (ok x (by simp)) with base | ⟨y,mem,_⟩
    · exact .inl base
    · have eq := Finset.mem_singleton.mp (allowed mem)
      exact .inr (eq ▸ mem)
  · intro ok y present
    obtain rfl := Finset.mem_singleton.mp present
    exact ok.elim (ordinary b) (member b)

section Footprints
open CMemory

/-- For a storage view, a strong edge must protect the target's actual
footprint, including its allocation revision. A valid choice of retained
roots then protects the original capture set and everything below it. -/
theorem current_footprints {A : Type} {s t : Finset H}
    (slots : H → List (Retained.Origin A)) (world : Retained.World A)
    (edge : ∀ x y, b.host.pointsTo x y → Retained.Covers (slots x) (slots y))
    (ordinaryRoots : ∀ x, b.host.root x → Retained.Current world (slots x))
    (active : ∀ x ∈ t, Retained.Current world (slots x))
    (enough : Supports b s t) {x : H} (needed : Live b s x) :
    Retained.Current world (slots x) := by
  have live := (supports_iff b s t).mp enough x needed
  have reach := (active_scope_reach_refines b (· ∈ t) x).mp live
  clear needed live
  induction reach with
  | root r => exact r.elim (ordinaryRoots _) (active _)
  | step _ e ih => exact (edge _ _ e).current ih

end Footprints

section Cycle
open HostCallbackOwners.Controls

/-- Two different roots each suffice for this cycle. Omitting both
because each was individually removable loses the entire cycle. -/
theorem alternatives :
    let needed : Finset HostObject := {.engine, .invocation}
    Supports bridge needed {.engine} ∧ Supports bridge needed {.invocation} ∧
      ¬ Supports bridge needed ∅ := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro x mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact member bridge (by simp)
    · exact downstream bridge (x := .engine) (member bridge (by simp)) (.single trivial)
  · intro x mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact downstream bridge (x := .invocation) (member bridge (by simp)) (.single trivial)
    · exact member bridge (by simp)
  · intro lost
    rcases origin bridge (lost .engine (by simp)) with base | ⟨_,mem,_⟩
    · exact rootless_host_graph_is_garbage callbackGraph (by simp [callbackGraph]) _ base
    · simp at mem

end Cycle
end Mettapedia.Machines.Supercompilation.Captures
