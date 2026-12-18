module

public import Mettapedia.GSLT.Core.Ultrainfinite
public import Mettapedia.GSLT.Core.LooseRelationEquipment
public import Mettapedia.GSLT.Dynamics.SupportProfiles

/-!
# Proof-carrying interpretations with removable premises

The vertex of an itinerary is an actual value in a local view. The edge
is a chosen correspondence and a witness relating the two values. In
particular, two edges with the same endpoints can require different
permissions. A finite chain of these steps need not come from functions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.LiveRoutes

open Mettapedia.GSLT.Ultrainfinite
open Mettapedia.GSLT.LooseRelationEquipment
open Mettapedia.Logic.TheoryModel.LiveSupports
open SupportProfiles

universe u

variable {I P : Type u} [DecidableEq P] {View : I → Type u}

/-- The carrier of named correspondences is independent of evidence
accepted for a particular pair of local values. -/
structure Network (View : I → Type u) (P : Type u) where
  Link : I → I → Type u
  accepts : ∀ {i j}, Link i j → Loose (View i) (View j)
  needs : ∀ {i j} (r : Link i j) {v w}, accepts r v w → Finset P

namespace Network

variable (N : Network View P) {a b c : Sigma View}

def Step (a b : Sigma View) := Σ r : N.Link a.1 b.1, N.accepts r a.2 b.2

abbrev Path := Route N.Step

def uses : {a b : Sigma View} → N.Path a b → Finset P
  | _, _, .refl _ => ∅
  | _, _, .cons e rest => N.needs e.1 e.2 ∪ uses rest

/-- Acceptance computed by checking each local transfer, in order. -/
inductive Traversable (w : Set P) : ∀ {a b}, N.Path a b → Prop
  | stay (a : Sigma View) : Traversable w (.refl a)
  | cross {a b c : Sigma View} {e : N.Step a b} {p : N.Path b c} :
      (N.needs e.1 e.2 : Set P) ⊆ w → Traversable w p → Traversable w (.cons e p)

theorem traversal (w : Set P) (p : N.Path a b) :
    N.Traversable w p ↔ (N.uses p : Set P) ⊆ w := by
  induction p with
  | refl => exact ⟨fun _ => by simp [uses], fun _ => .stay _⟩
  | cons e rest ih =>
    rw [uses, Finset.coe_union, Set.union_subset_iff, ← ih]
    constructor
    · intro h
      cases h with | cross ok later => exact ⟨ok,later⟩
    · exact fun h => .cross h.1 h.2

theorem uses_append (p : N.Path a b) (q : N.Path b c) :
    N.uses (p.append q) = N.uses p ∪ N.uses q := by
  induction p with
  | refl => simp [uses]
  | cons e rest ih => rw [Route.append, uses, uses, ih, Finset.union_assoc]

theorem compose (w : Set P) (p : N.Path a b) (q : N.Path b c) :
    N.Traversable w (p.append q) ↔ N.Traversable w p ∧ N.Traversable w q := by
  simp only [traversal, uses_append, Finset.coe_union, Set.union_subset_iff]

theorem recheck (w : Set P) (r : Finset P) (p : N.Path a b) :
    N.Traversable (w \ ↑r) p ↔ N.Traversable w p ∧ Disjoint (N.uses p) r := by
  simp only [traversal, Set.subset_def, Set.mem_sdiff, Finset.mem_coe, Finset.disjoint_left]
  exact ⟨fun h => ⟨fun _ hp => (h _ hp).1, fun _ hp => (h _ hp).2⟩,
    fun h _ hp => ⟨h.1 _ hp,h.2 hp⟩⟩

/-- The optimizer may cache an antichain when it only promises existence. -/
theorem reachable (menu : List (N.Path a b)) (w : Set P) :
    (∃ p ∈ menu, N.Traversable w p) ↔
      ∃ s ∈ basis N.uses menu, (s : Set P) ⊆ w := by
  simp only [traversal]
  exact possible_iff _ _ _

/-- After a withdrawal there is neither an invented nor a lost route.
Intermediate reports and witnesses of surviving routes stay unchanged. -/
theorem withdrawal (menu : List (N.Path a b)) (w : Set P) (r : Finset P)
    (p : N.Path a b) :
    p ∈ retain N.uses r menu ∧ N.Traversable w p ↔
      p ∈ menu ∧ N.Traversable (w \ ↑r) p := by
  rw [mem_retain, recheck, and_assoc]
  exact and_congr_right' and_comm

theorem permanent {K : Set (Set P)} (joint : JointWithdrawal K)
    (menu : List (N.Path a b)) :
    (∀ w ∈ K, ∃ p ∈ menu, N.Traversable w p) ↔ ∃ p ∈ menu, ∀ w ∈ K, N.Traversable w p := by
  simp only [traversal]
  exact (stable N.uses joint menu).symm.trans
    (exists_congr fun p => and_congr_right' (permanent_iff K
      (fun p : N.Path a b => (N.uses p : Set P)) p))

/-- Infinite route sets may admit the same short test: require a finite
list of routes which weakly improves every alternative's footprint. -/
theorem permanent_of_basis {K : Set (Set P)} (joint : JointWithdrawal K)
    (menu : List (N.Path a b)) (dominates : ∀ p : N.Path a b, ∃ q ∈ menu, N.uses q ⊆ N.uses p)
    (all : ∀ w ∈ K, ∃ p : N.Path a b, N.Traversable w p) :
    ∃ p : N.Path a b, ∀ w ∈ K, N.Traversable w p := by
  have h : ∀ w ∈ K, ∃ q ∈ menu, N.Traversable w q := by
    intro w hw
    obtain ⟨p,hp⟩ := all w hw
    obtain ⟨q,hq,le⟩ := dominates p
    exact ⟨q,hq,(N.traversal w q).mpr (Set.Subset.trans le ((N.traversal w p).mp hp))⟩
  obtain ⟨p,_,hp⟩ := (N.permanent joint menu).mp h
  exact ⟨p,hp⟩

/-- Finitely many different costs in tokens suffice even in a cyclic
network. There may be infinitely many paths of the same cost. -/
theorem finite_menu (fin : (Set.range (N.uses (a := a) (b := b))).Finite) :
    ∃ menu : List (N.Path a b), ∀ p : N.Path a b, ∃ q ∈ menu, N.uses q = N.uses p := by
  let U := Set.range (N.uses (a := a) (b := b))
  have small : Finite U := fin.to_subtype
  let _ : Fintype U := Fintype.ofFinite U
  have reached : ∀ s : U, ∃ p : N.Path a b, N.uses p = s.val := fun s => s.property
  choose get law using reached
  refine ⟨Finset.univ.toList.map get, fun p => ?_⟩
  let s : U := ⟨N.uses p, p, rfl⟩
  exact ⟨get s, List.mem_map.mpr ⟨s, by simp, rfl⟩, law s⟩

end Network

namespace Controls

/-- Two interpreters agree about the translation; only their reviews differ. -/
inductive Link : Bool → Bool → Type
  | via (version : ℕ) : Link false true

def point (side : Bool) : Σ _ : Bool, Bool := ⟨side, true⟩

def version {i j : Bool} : Link i j → ℕ
  | .via v => v

def net : Network (fun _ : Bool => Bool) ℕ where
  Link := Link
  accepts _ := fun x y => PLift (x = y)
  needs {_ _} r {_ _} _ := {version r}

def receipt (v : ℕ) : net.Path (point false) (point true) :=
  .cons (middle := point true) ⟨.via v, ⟨rfl⟩⟩ (.refl _)

theorem dependencies (v : ℕ) : net.uses (receipt v) = {v} := by
  simp [Network.uses, receipt, net, version]

theorem same_endpoints :
    net.Traversable {1} (receipt 1) ∧ ¬ net.Traversable {1} (receipt 2) ∧
    ¬ net.Traversable {2} (receipt 1) ∧ net.Traversable {2} (receipt 2) := by
  simp [Network.traversal, dependencies]

/-- Every world has an approved route. There is no single receipt for
both. It is the restriction on withdrawals which permits the crossing. -/
theorem cannot_prechoose :
    (∀ w ∈ ({({1} : Set ℕ),{2}} : Set (Set ℕ)),
      ∃ p ∈ [receipt 1,receipt 2], net.Traversable w p) ∧
    ¬ ∃ p ∈ [receipt 1,receipt 2], ∀ w ∈ ({({1} : Set ℕ),{2}} : Set (Set ℕ)),
      net.Traversable w p := by
  simp [Network.traversal, dependencies]

/-- The approved version can be discovered from the current stage.
No permanently approved receipt exists. -/
theorem moving_network :
    (∀ n, net.Traversable (Translators.live n) (receipt n)) ∧
    ¬ ∃ p : net.Path (point false) (point true),
      ∀ n, net.Traversable (Translators.live n) p := by
  constructor
  · intro n
    rw [Network.traversal, dependencies, Finset.coe_singleton, Set.singleton_subset_iff]
    exact Translators.finite_stage n
  · rintro ⟨p,h⟩
    have nonempty : (net.uses p).Nonempty := by
      cases p with
      | cons e rest =>
        rw [Network.uses]
        exact ⟨version e.1, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
    obtain ⟨v,hv⟩ := nonempty
    exact Nat.not_succ_le_self v ((net.traversal _ _).mp (h (v+1)) hv)

end Controls
end Mettapedia.GSLT.Dynamics.LiveRoutes
