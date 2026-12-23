module

public import Mathlib.Data.Nat.Basic

/-!
# Out-closed sets and ranks of a store

A store binds some identities to images, and a support function lists the identities each image
mentions.  Binding `z` to `u` makes `z` depend on every identity in the support of `u`; an image
may mention identities that are bound in turn, as in a triangular substitution (Kumar and
Norrish, ITP 2010; Baader and Snyder, *Handbook of Automated Reasoning*, 2001).  The type of an
image may depend on its identity.

* A set is **out-closed** when following a binding from one of its members stays inside it
  (`OutClosed`).
* A rank orders the store **weakly** when every image mentions only identities ranked at or below
  the bound one (`WeaklyRanked`), and **strictly** when they are ranked below it (`Ranked`).  A
  strict order is weak (`Ranked.weaklyRanked`), and under a weak order the identities ranked below
  a given one are out-closed (`WeaklyRanked.belowClosed`).
* Removing bindings keeps a set out-closed and a rank weak or strict (`OutClosed.of_sub`,
  `WeaklyRanked.of_sub`, `Ranked.of_sub`).
* Lowering ranks keeps a weak order exactly when it holds at the identities whose rank changed
  (`WeaklyRanked.lower_iff`), and raising ranks exactly when it holds where a mentioned identity
  was raised (`WeaklyRanked.raise_iff`).
* Natural-number ranks form **levels `1` through `d`** when the bound identities are ranked from
  `1` to `d` and ranks descend strictly from each bound identity to every bound identity its image
  mentions (`Levels`).  Unbound identities are leaves, so their ranks are free.  For a fixed
  rank, levels are weaker than a strict rank with the bound identities in `1` through `d`
  (`Ranked.levels`).  Ranking the unbound identities `0` turns levels into such a strict rank
  (`Levels.ranked`), so some rank gives levels exactly when some strict rank does
  (`exists_levels_iff_exists_ranked`).

## Instances

* MeTTa's binding store, atoms bound to store variables with their variables as support:
  `FreshFrameOccursCheck.OutClosed` and `RankedOccursCheck.WeaklyRanked`, `Ranked`.  The laws
  of reachability, the occurs check and walk-free binding are proved there, with controls.
* A partial contextual assignment, an image in its declared parameter context for each assigned
  metavariable identity with its contextual support: `ContextualFamily.PartialAssignment` with
  its `OutClosed`, `WeaklyRanked`, `Ranked` and `Levels`.  Closure under instantiation,
  exclusion, bounded stabilization and the solved form are proved there, with controls.

The identities differ: store variables in the first, metavariable identities in the second.
Object variables bound by a binding signature are neither, and form no dependencies.  The
dependency relation, reachability and scoped summaries are defined for the binding store only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.StoreDependencies

variable {X : Type*} {Image : X → Type*}

/-- Following a binding from a member of `L` stays in `L`. -/
def OutClosed (support : ∀ {x : X}, Image x → List X) (σ : (x : X) → Option (Image x))
    (L : X → Prop) : Prop :=
  ∀ z u, σ z = some u → L z → ∀ y ∈ support u, L y

/-- Removing bindings keeps a set out-closed. -/
theorem OutClosed.of_sub {support : ∀ {x : X}, Image x → List X}
    {σ τ : (x : X) → Option (Image x)} {L : X → Prop} (closed : OutClosed support τ L)
    (sub : ∀ z u, σ z = some u → τ z = some u) : OutClosed support σ L :=
  fun z u bound => closed z u (sub z u bound)

/-- Expand a list of roots one dependency at a time. Repeated occurrences need
no equality test or visited set. The allowance bounds repeated work on a shared
subgraph. Exhaustion leaves the dependencies undecided. -/
def expand (support : ∀ {x : X}, Image x → List X) (σ : (x : X) → Option (Image x)) :
    ℕ → List X → Option (List X)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, x :: rest =>
    let children := (σ x).elim [] (fun u => support u)
    (expand support σ fuel (children ++ rest)).map (x :: ·)

/-- A completed expansion enumerates the least out-closed set containing its
roots. This holds even when the store has cycles outside their reach. -/
theorem expand_spec {support : ∀ {x : X}, Image x → List X}
    {σ : (x : X) → Option (Image x)} {fuel : ℕ} {roots seen : List X}
    (done : expand support σ fuel roots = some seen) :
    seen.length ≤ fuel ∧ roots ⊆ seen ∧ OutClosed support σ (· ∈ seen) ∧
      ∀ L, OutClosed support σ L → (∀ v ∈ roots, L v) → ∀ v ∈ seen, L v := by
  induction fuel generalizing roots seen with
  | zero =>
    cases roots with
    | nil =>
      simp [expand] at done
      subst seen
      simp [OutClosed]
    | cons => simp [expand] at done
  | succ fuel ih =>
    cases roots with
    | nil =>
      simp [expand] at done
      subst seen
      simp [OutClosed]
    | cons x rest =>
      let children := (σ x).elim [] (fun u => support u)
      change (expand support σ fuel (children ++ rest)).map (x :: ·) = some seen at done
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp done
      obtain ⟨len, contains, closed, least⟩ := ih ht
      refine ⟨Nat.succ_le_succ len, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | inRest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (contains (List.mem_append_right _ inRest))
      · intro z u bound hz y hy
        apply List.mem_cons_of_mem
        rcases List.mem_cons.mp hz with rfl | old
        · apply contains
          exact List.mem_append_left _ (by simpa [children, bound] using hy)
        · exact closed _ _ bound old y hy
      · intro L stable init v hv
        have hx := init x List.mem_cons_self
        rcases List.mem_cons.mp hv with rfl | old
        · exact hx
        · apply least L stable _ v old
          intro y hy
          rcases List.mem_append.mp hy with child | inRest
          · cases bound : σ x with
            | none => simp [children, bound] at child
            | some u => exact stable x u bound hx y (by simpa [children, bound] using child)
          · exact init y (List.mem_cons_of_mem _ inRest)

section Ranks

variable {α : Type*} [Preorder α]

/-- **The weak rank invariant**: every image mentions only identities ranked at or below the bound
identity. -/
def WeaklyRanked (support : ∀ {x : X}, Image x → List X) (rank : X → α)
    (σ : (x : X) → Option (Image x)) : Prop :=
  ∀ z u, σ z = some u → ∀ y ∈ support u, rank y ≤ rank z

/-- **The strict rank invariant**: every image mentions only identities ranked strictly below the
bound identity. -/
def Ranked (support : ∀ {x : X}, Image x → List X) (rank : X → α)
    (σ : (x : X) → Option (Image x)) : Prop :=
  ∀ z u, σ z = some u → ∀ y ∈ support u, rank y < rank z

variable {support : ∀ {x : X}, Image x → List X} {rank : X → α}
  {σ : (x : X) → Option (Image x)}

theorem Ranked.weaklyRanked (ranked : Ranked support rank σ) : WeaklyRanked support rank σ :=
  fun z u bound y member => le_of_lt (ranked z u bound y member)

/-- Under the weak invariant the identities ranked below `x` are out-closed. -/
theorem WeaklyRanked.belowClosed (weak : WeaklyRanked support rank σ) (x : X) :
    OutClosed support σ fun y => rank y < rank x :=
  fun z u bound below y member => lt_of_le_of_lt (weak z u bound y member) below

/-- Removing bindings keeps the strict invariant. -/
theorem Ranked.of_sub {τ : (x : X) → Option (Image x)} (ranked : Ranked support rank τ)
    (sub : ∀ z u, σ z = some u → τ z = some u) : Ranked support rank σ :=
  fun z u bound => ranked z u (sub z u bound)

/-- Removing bindings keeps the weak invariant. -/
theorem WeaklyRanked.of_sub {τ : (x : X) → Option (Image x)} (weak : WeaklyRanked support rank τ)
    (sub : ∀ z u, σ z = some u → τ z = some u) : WeaklyRanked support rank σ :=
  fun z u bound => weak z u (sub z u bound)

/-- **Lowering ranks keeps the weak invariant exactly when it holds at the identities whose rank
changed.**  Any other bound identity keeps its rank, while the ranks its image mentions can only
have gone down. -/
theorem WeaklyRanked.lower_iff {rank' : X → α} (weak : WeaklyRanked support rank σ)
    (lower : ∀ x, rank' x ≤ rank x) :
    WeaklyRanked support rank' σ ↔
      ∀ z u, σ z = some u → rank' z ≠ rank z → ∀ y ∈ support u, rank' y ≤ rank' z := by
  refine ⟨fun after z u bound _ => after z u bound, fun changed z u bound y member => ?_⟩
  by_cases same : rank' z = rank z
  · rw [same]
    exact le_trans (lower y) (weak z u bound y member)
  · exact changed z u bound same y member

/-- **Raising ranks keeps the weak invariant exactly when it holds where a mentioned identity was
raised.** -/
theorem WeaklyRanked.raise_iff {rank' : X → α} (weak : WeaklyRanked support rank σ)
    (raise : ∀ x, rank x ≤ rank' x) :
    WeaklyRanked support rank' σ ↔
      ∀ z u, σ z = some u → ∀ y ∈ support u, rank' y ≠ rank y → rank' y ≤ rank' z := by
  refine ⟨fun after z u bound y member _ => after z u bound y member,
    fun changed z u bound y member => ?_⟩
  by_cases same : rank' y = rank y
  · rw [same]
    exact le_trans (weak z u bound y member) (raise z)
  · exact changed z u bound y member same

end Ranks

/-- **Levels `1` through `d`.**  Each bound identity has a rank from `1` to `d`, and every bound
identity in the support of its image is ranked strictly below it.  Unbound identities are
leaves: nothing constrains their ranks.  Bound identities of one rank do not depend on each other;
a bound identity may depend on an unbound one of its own rank. -/
structure Levels (support : ∀ {x : X}, Image x → List X) (rank : X → Nat) (d : Nat)
    (σ : (x : X) → Option (Image x)) : Prop where
  /-- Strict descent from a bound identity to each bound identity its image mentions. -/
  descends : ∀ z u, σ z = some u → ∀ y ∈ support u, σ y ≠ none → rank y < rank z
  /-- The bound identities are ranked from `1` to `d`. -/
  ranges : ∀ z u, σ z = some u → 1 ≤ rank z ∧ rank z ≤ d

/-- A strict rank of the store, with the bound identities ranked from `1` to `d`, gives levels.
For a fixed rank levels are weaker: they leave the ranks of unbound identities free. -/
theorem Ranked.levels {support : ∀ {x : X}, Image x → List X} {rank : X → Nat} {d : Nat}
    {σ : (x : X) → Option (Image x)} (ranked : Ranked support rank σ)
    (ranges : ∀ z u, σ z = some u → 1 ≤ rank z ∧ rank z ≤ d) : Levels support rank d σ :=
  ⟨fun z u bound y member _ => ranked z u bound y member, ranges⟩

/-- **Levels with the unbound identities ranked `0` are a strict rank.**  An image mentions bound
identities ranked below the bound one, and unbound identities, now at `0`, below its rank of at
least `1`. -/
theorem Levels.ranked {support : ∀ {x : X}, Image x → List X} {rank : X → Nat} {d : Nat}
    {σ : (x : X) → Option (Image x)} (levels : Levels support rank d σ) :
    Ranked support (fun y => (σ y).elim 0 fun _ => rank y) σ := by
  intro z u bound y member
  show (σ y).elim 0 (fun _ => rank y) < (σ z).elim 0 (fun _ => rank z)
  rw [bound]
  cases assigned : σ y with
  | none => exact Nat.lt_of_lt_of_le Nat.zero_lt_one (levels.ranges z u bound).1
  | some _ =>
      exact levels.descends z u bound y member (by rw [assigned]; exact Option.some_ne_none _)

/-- **Levels are a strict rank up to re-ranking.**  Some rank gives levels `1` through `d` exactly
when some strict rank does with the bound identities ranked from `1` to `d`. -/
theorem exists_levels_iff_exists_ranked {support : ∀ {x : X}, Image x → List X} {d : Nat}
    {σ : (x : X) → Option (Image x)} :
    (∃ rank, Levels support rank d σ) ↔
      ∃ rank, Ranked support rank σ ∧ ∀ z u, σ z = some u → 1 ≤ rank z ∧ rank z ≤ d := by
  constructor
  · rintro ⟨rank, levels⟩
    refine ⟨_, levels.ranked, fun z u bound => ?_⟩
    show 1 ≤ (σ z).elim 0 (fun _ => rank z) ∧ (σ z).elim 0 (fun _ => rank z) ≤ d
    rw [bound]
    exact levels.ranges z u bound
  · rintro ⟨rank, ranked, ranges⟩
    exact ⟨rank, ranked.levels ranges⟩

end Mettapedia.Logic.Relation.StoreDependencies
