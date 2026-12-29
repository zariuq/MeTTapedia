module

public import Mettapedia.CognitiveArchitecture.IntentionProgress
public meta import Mettapedia.CognitiveArchitecture.IntentionProgress

/-!
# Revising an intention while preserving progress

At a state the controller chooses an action. The world chooses its result.
A boundary can mean completion, a handoff, or either. One round is a
transition in the model. Include pending I/O and possible stalls in the
model when they matter. No fairness or deadline is implicit.

On a finite state space `revision_iff` characterizes guaranteed return
under arbitrary changes of controller by a common decreasing rank.
`actions` offers the moves that decrease the first entry rank of the
controllable attractor. Other menus can also work with different ranks.

For the owner's actual Plan datatype, a separate argument works even
with infinitely many residual plans. Each settled request reduces the
same allowance, including when a new plan replaces the preceding one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.IntentionRevision

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Order.FiniteSetFixedPoints
open Mettapedia.OSLF.NativeTypes.Decision
open IntentionProgress (mustReturn)

variable {S A : Type*}

/-- One enabled action must work for every possible result. -/
def attract (g : LTS S A) (B : Set S) : Set S →o Set S where
  toFun X := {s | s ∈ B ∨ ∃ a, g.hasTransition s a ∧ g.successors s a ⊆ X}
  monotone' := by
    intro X Y sub s h
    exact h.imp_right fun ⟨a, en, good⟩ => ⟨a, en, good.trans sub⟩

/-- After the controller is fixed, all remaining branches belong to the world. -/
theorem mustReturn_iff (g : LTS S Unit) (B : Set S) (s : S) :
    satisfies g (fun _ => B) mustReturn s ↔ s ∈ (attract g B).lfp := by
  unfold mustReturn
  constructor
  · intro h
    apply h
    intro x hx
    apply (attract g B).map_le_lfp le_rfl
    simp only [satisfies] at hx
    exact hx.imp_right fun ⟨⟨t, ht, _⟩, all⟩ => ⟨(), ⟨t, ht⟩, fun _ ht => all _ ht⟩
  · intro h X closed
    refine (attract g B).lfp_le (a := X) ?_ h
    intro x hx
    apply closed
    simp only [satisfies]
    exact Or.imp_right (fun ⟨_, ⟨t, ht⟩, all⟩ => ⟨⟨t, ht, trivial⟩, fun _ ht => all ht⟩) hx

section Rank

variable [Finite S] (F : Set S →o Set S)

/-- The value outside the attractor is never used. -/
noncomputable def rank (s : S) : ℕ := by
  classical
  exact if h : s ∈ F.lfp then lfpEntryRank F s h else 0

private theorem firstRound {s : S} (h : s ∈ F.lfp) :
    ∃ n < Nat.card S, s ∉ lowerApproximation F n ∧ s ∈ F (lowerApproximation F n) := by
  have pos := lfpEntryRank_pos F s h
  have bound := lfpEntryRank_le_card F s h
  have mem := lfpEntryRank_mem F s h
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [eq, lowerApproximation_succ] at mem
  rw [eq] at bound
  exact ⟨n, bound, fun prev => (Nat.not_succ_le_self n)
    (eq ▸ lfpEntryRank_min F s h prev), mem⟩

private theorem earlier {s t : S} {n : ℕ} (h : s ∈ F.lfp)
    (late : s ∉ lowerApproximation F n) (early : t ∈ lowerApproximation F n) :
    t ∈ F.lfp ∧ rank F t < rank F s := by
  have ht := lowerApproximation_le_lfp F n early
  refine ⟨ht, ?_⟩
  simp only [rank, dite_eq_left h, dite_eq_left ht]
  exact lt_of_le_of_lt (lfpEntryRank_min F t ht early) (lt_of_not_ge fun le =>
    late (lowerApproximation_mono F le (lfpEntryRank_mem F s h)))

end Rank

/-- A common rank only needs to cover the region used before returning. -/
def Progress (g : LTS S Unit) (B region : Set S) (r : S → ℕ) : Prop :=
  ∀ s ∈ region, s ∉ B → g.hasTransition s () ∧
    ∀ t, g.trans s () t → t ∈ region ∧ r t < r s

theorem Progress.sound {g : LTS S Unit} {B region : Set S} {r : S → ℕ}
    (progress : Progress g B region r) {s : S} (start : s ∈ region) :
    satisfies g (fun _ => B) mustReturn s := by
  rw [mustReturn_iff]
  induction eq : r s using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    apply (attract g B).map_le_lfp le_rfl
    by_cases done : s ∈ B
    · exact Or.inl done
    obtain ⟨enabled, falls⟩ := progress s start done
    refine Or.inr ⟨(), enabled, ?_⟩
    intro t step
    obtain ⟨inside, lt⟩ := falls t step
    exact ih (r t) (lt.trans_eq eq) inside rfl

theorem canonical_progress [Finite S] (g : LTS S Unit) (B : Set S) :
    Progress g B (attract g B).lfp (rank (attract g B)) := by
  intro x hx outside
  obtain ⟨n, _, late, next⟩ := firstRound (attract g B) hx
  obtain ⟨_, enabled, all⟩ := Or.resolve_left next outside
  exact ⟨enabled, fun _ step => earlier _ hx late (all step)⟩

theorem mustReturn_iff_progress [Finite S] (g : LTS S Unit) (B : Set S) (s : S) :
    satisfies g (fun _ => B) mustReturn s ↔
      ∃ region r, s ∈ region ∧ Progress g B region r := by
  constructor
  · exact fun h => ⟨_, _, (mustReturn_iff g B s).mp h, canonical_progress g B⟩
  · rintro ⟨_, _, start, progress⟩
    exact progress.sound start

/-- Every prefix up to and including the first return has fewer steps
than there are states. Only the first n transitions of the path are used. -/
theorem prefix_lt_card [Finite S] (g : LTS S Unit) (B : Set S) (path : ℕ → S)
    (start : satisfies g (fun _ => B) mustReturn (path 0)) {n : ℕ}
    (steps : ∀ i < n, path i ∉ B ∧ g.trans (path i) () (path (i + 1))) :
    n < Nat.card S := by
  let F := attract g B
  have first : path 0 ∈ F.lfp := (mustReturn_iff g B _).mp start
  have bound : path n ∈ F.lfp ∧ rank F (path n) + n ≤ rank F (path 0) := by
    induction n with
    | zero => exact ⟨first, le_rfl⟩
    | succ i ih =>
      obtain ⟨here, spent⟩ := ih (fun j hj => steps j (Nat.lt_succ_of_lt hj))
      obtain ⟨outside, move⟩ := steps i (Nat.lt_succ_self i)
      obtain ⟨there, less⟩ := (canonical_progress g B _ here outside).2 _ move
      refine ⟨there, ?_⟩
      change rank F (path (i + 1)) < rank F (path i) at less
      omega
  have le := bound.2
  simp only [rank, dite_eq_left first, dite_eq_left bound.1] at le
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_left (lfpEntryRank_pos F _ bound.1))
    (le.trans (lfpEntryRank_le_card F _ first))

/-- Any offered action may be chosen at each step. An offered but disabled
action can stall, even if a different offer would have worked. An empty
menu has no successors. Both cases fail mustReturn away from the boundary. -/
def revise (g : LTS S A) (menu : S → Set A) : LTS S Unit where
  trans s _ t := ∃ a ∈ menu s, g.trans s a t ∨ (¬g.hasTransition s a ∧ t = s)

/-- One rank must work across all revisions and all responses to them. -/
theorem revision_iff [Finite S] (g : LTS S A) (B : Set S) (menu : S → Set A) (s : S) :
    satisfies (revise g menu) (fun _ => B) mustReturn s ↔
      ∃ (region : Set S) (r : S → ℕ), s ∈ region ∧
        ∀ x ∈ region, x ∉ B → (menu x).Nonempty ∧
          ∀ a ∈ menu x, g.hasTransition x a ∧
            ∀ y, g.trans x a y → y ∈ region ∧ r y < r x := by
  rw [mustReturn_iff_progress]
  constructor
  · rintro ⟨region, r, start, progress⟩
    refine ⟨region, r, start, ?_⟩
    intro x hx outside
    obtain ⟨⟨_, a, ha, _⟩, falls⟩ := progress x hx outside
    refine ⟨⟨a, ha⟩, fun b hb => ⟨?_, fun y move => falls y ⟨b, hb, Or.inl move⟩⟩⟩
    by_contra disabled
    exact (Nat.lt_irrefl _) (falls x ⟨b, hb, Or.inr ⟨disabled, rfl⟩⟩).2
  · rintro ⟨region, r, start, shared⟩
    refine ⟨region, r, start, ?_⟩
    intro x hx outside
    obtain ⟨⟨a, ha⟩, all⟩ := shared x hx outside
    obtain ⟨t, ht⟩ := (all a ha).1
    refine ⟨⟨t, a, ha, Or.inl ht⟩, ?_⟩
    rintro y ⟨b, hb, h⟩
    exact (all b hb).2 y (h.resolve_right fun bad => bad.1 (all b hb).1)

/-- Even a controller that offers several alternatives cannot force
return from outside the controllable attractor. -/
theorem necessary (g : LTS S A) (B : Set S) (menu : S → Set A) {s : S}
    (h : satisfies (revise g menu) (fun _ => B) mustReturn s) :
    s ∈ (attract g B).lfp := by
  rw [mustReturn_iff] at h
  refine (attract (revise g menu) B).lfp_le ?_ h
  rintro x (done | ⟨_, ⟨y, a, ha, step⟩, all⟩)
  · exact (attract g B).map_le_lfp le_rfl (Or.inl done)
  rcases step with move | ⟨disabled, rfl⟩
  · apply (attract g B).map_le_lfp le_rfl
    exact Or.inr ⟨a, ⟨y, move⟩, fun _ ht => all ⟨a, ha, Or.inl ht⟩⟩
  · exact all ⟨a, ha, Or.inr ⟨disabled, rfl⟩⟩

section Synthesis

variable [Fintype S] [DecidableEq S] [Fintype A] {g : LTS S A}
    (model : FiniteMuCalculus.Model g) (B : Finset S)

/-- Compute the attractor one round at a time from the supplied adjacency. -/
def layers : FiniteFixedPoints.Strategy (attract g (↑B)) where
  step X := Finset.univ.filter fun s =>
    s ∈ B ∨ ∃ a : A, (model.successors s a).Nonempty ∧ ∀ t ∈ model.successors s a, t ∈ X
  step_correct := by
    intro X
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [attract, LTS.hasTransition, LTS.successors, Finset.Nonempty,
      Set.subset_def, model.successors_exact]

/-- Offer every action whose results were all discovered strictly before
the current state. No tie-breaking rule is needed. -/
def actions (s : S) : Finset A :=
  Finset.univ.filter fun a => (model.successors s a).Nonempty ∧
    ∃ n ∈ Finset.range (Fintype.card S), s ∉ (layers model B).lower n ∧
      ∀ t ∈ model.successors s a, t ∈ (layers model B).lower n

theorem mem_actions (s : S) (a : A) :
    a ∈ actions model B s ↔ g.hasTransition s a ∧
      ∃ n < Nat.card S, s ∉ lowerApproximation (attract g ↑B) n ∧
        g.successors s a ⊆ lowerApproximation (attract g ↑B) n := by
  have mem (x : S) (n : ℕ) :
      x ∈ (layers model B).lower n ↔ x ∈ lowerApproximation (attract g ↑B) n := by
    rw [← FiniteFixedPoints.Strategy.lower_correct (layers model B)]
    rfl
  simp only [actions, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [LTS.hasTransition, LTS.successors, Finset.Nonempty, Set.subset_def,
    model.successors_exact, Nat.card_eq_fintype_card, mem]

/-- Any nonempty selection from the offered actions works. It may change
after each response. A singleton selection is a deterministic controller. -/
theorem selection_iff (menu : S → Set A)
    (uses : ∀ x, menu x ⊆ ↑(actions model B x))
    (selects : ∀ x, (actions model B x).Nonempty → (menu x).Nonempty) (s : S) :
    satisfies (revise g menu) (fun _ => ↑B) mustReturn s ↔ s ∈ (attract g ↑B).lfp := by
  refine ⟨necessary g ↑B menu, fun h => ?_⟩
  let F := attract g ↑B
  refine (revision_iff g ↑B menu s).mpr ⟨F.lfp, rank F, h, ?_⟩
  intro x hx outside
  constructor
  · obtain ⟨n, bound, late, next⟩ := firstRound F hx
    obtain ⟨a, en, all⟩ := Or.resolve_left next outside
    exact selects x ⟨a, (mem_actions model B x a).mpr ⟨en, n, bound, late, all⟩⟩
  · intro a ha
    obtain ⟨en, n, _, late, all⟩ := (mem_actions model B x a).mp (uses x ha)
    exact ⟨en, fun _ step => earlier F hx late (all step)⟩

/-- The extracted controller works everywhere that any menu can force return. -/
theorem synthesis (s : S) :
    satisfies (revise g (fun x => ↑(actions model B x))) (fun _ => ↑B) mustReturn s ↔
      ∃ menu, satisfies (revise g menu) (fun _ => ↑B) mustReturn s := by
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨menu, h⟩
  exact (selection_iff model B _ (fun _ => Set.Subset.rfl) (fun _ h => h) s).mpr
    (necessary g ↑B menu h)

/-- Adjacency of the closed loop, suitable for the finite μ-calculus checker. -/
def closed (menu : S → Finset A) :
    FiniteMuCalculus.Model (revise g (fun x => ↑(menu x))) where
  successors s _ := Finset.univ.filter fun t => ∃ a ∈ menu s,
    t ∈ model.successors s a ∨ (¬(model.successors s a).Nonempty ∧ t = s)
  successors_exact := by
    intro s _ t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [revise, Finset.Nonempty, LTS.hasTransition, model.successors_exact]

theorem checked_iff (s : S) :
    s ∈ FiniteMuCalculus.evaluate (closed model (actions model B)) mustReturn (fun _ => B) ↔
      s ∈ (attract g ↑B).lfp := by
  rw [FiniteMuCalculus.evaluate_correct _ _ (by rfl)]
  exact selection_iff model B _ (fun _ => Set.Subset.rfl) (fun _ h => h) s

end Synthesis

namespace Funded

open Mettapedia.Machines.Intention
open IntentionProgress (view boundary)

variable {α : Type}

abbrev Account (α : Type) := ℕ × Plan α

def returned (s : Account α) : Prop := view s.1 s.2 ∈ boundary 0

theorem active (s : Account α) :
    ¬returned s ↔ 0 < s.1 ∧ s.2.request ≠ none := by
  obtain ⟨n, p⟩ := s
  cases p with
  | stop r => cases r <;> simp [returned, view, boundary, Plan.request]
  | _ => cases n with
    | zero => simp [returned, view, boundary]
    | succ k => cases k <;> simp [returned, view, boundary, Plan.request]

/-- At each live step the owner may substitute a different active plan. -/
def grant (α : Type) : LTS (Account α) (Plan α) where
  trans s p t := ¬returned s ∧ p.request ≠ none ∧
    ∃ e : Evidence, t = (s.1 - 1, p.after e)

/-- The owner may restrict revisions at each step. The allowance follows
the task across substitutions. Each transition covers a granted request
that settles, and exhaustion returns control even if the goal is unmet. -/
theorem funded_revisions (menu : Account α → Set (Plan α))
    (allowed : ∀ s, ¬returned s → (menu s).Nonempty ∧ ∀ p ∈ menu s, p.request ≠ none)
    (start : Account α) :
    satisfies (revise (grant α) menu) (fun _ => {s | returned s})
      mustReturn start := by
  have rank : Progress (revise (grant α) menu) {s | returned s} Set.univ Prod.fst := by
    intro s _ running
    obtain ⟨⟨p, hp⟩, enabled⟩ := allowed s running
    have can (q : Plan α) (hq : q ∈ menu s) : (grant α).hasTransition s q :=
      ⟨_, running, enabled q hq, .holds, rfl⟩
    obtain ⟨t, ht⟩ := can p hp
    refine ⟨⟨t, p, hp, Or.inl ht⟩, ?_⟩
    rintro u ⟨q, hq, move⟩
    obtain ⟨_, _, e, rfl⟩ := move.resolve_right fun bad => bad.1 (can q hq)
    exact ⟨Set.mem_univ _, Nat.sub_lt ((active s).mp running).1 (by decide)⟩
  exact rank.sound (Set.mem_univ _)

theorem any_active_plan (s : Account α) :
    satisfies (revise (grant α) (fun _ => {p | p.request ≠ none}))
      (fun _ => {t | returned t}) mustReturn s :=
  funded_revisions _ (fun t live => ⟨⟨t.2, ((active t).mp live).2⟩, fun _ h => h⟩) s

end Funded

namespace Tests

open FiniteMuCalculus (evaluate)
open IntentionProgress (mayReturn)

inductive State
  | x | y | goal | handoff | pending | blocked
  deriving DecidableEq

open State

instance : Fintype State where
  elems := {x, y, goal, handoff, pending, blocked}
  complete s := by cases s <;> decide

/-- A (false) goes via y, B (true) via x. An operation can stay pending
forever or hand back. At blocked only B is enabled. -/
def outcomes : State → Bool → Finset State
  | x, false => {y}
  | x, true => {goal}
  | y, false => {goal}
  | y, true => {x}
  | pending, false => {pending, goal}
  | pending, true => {handoff}
  | blocked, true => {goal}
  | _, _ => ∅

def world : LTS State Bool where
  trans s a t := t ∈ outcomes s a

def board : FiniteMuCalculus.Model world where
  successors := outcomes
  successors_exact _ _ _ := Iff.rfl

def check (menu : State → Finset Bool) (query : Formula Unit 1) : Finset State :=
  evaluate (closed board menu) query (fun _ => {goal})

/-- A and B each finish from both states. Alternating A at x and B at y
can loop. Requiring A at y repairs the loop while retaining a choice at x. -/
theorem switching :
    {x, y} ⊆ check (fun _ => {false}) mustReturn ∧
    {x, y} ⊆ check (fun _ => {true}) mustReturn ∧
    x ∈ check (fun _ => {false, true}) mayReturn ∧
    x ∉ check (fun _ => {false, true}) mustReturn ∧
    {x, y} ⊆ check (fun s => if s = y then {false} else {false, true}) mustReturn ∧
    x ∉ check (fun _ => ∅) mayReturn ∧ x ∉ check (fun _ => ∅) mustReturn := by
  decide +kernel

/-- Adding a disabled option, or allowing an outstanding operation to
stay pending, destroys the universal guarantee despite a path to the goal. -/
theorem stalls :
    blocked ∈ check (fun _ => {true}) mustReturn ∧
    blocked ∉ check (fun _ => {false, true}) mustReturn ∧
    pending ∈ check (fun _ => {false}) mayReturn ∧
    pending ∉ check (fun _ => {false}) mustReturn := by
  decide +kernel

/-- The compiled decisions depend on what the caller considers a return. -/
theorem compiled :
    actions board {goal} x = {true} ∧ actions board {goal} y = {false} ∧
    actions board {goal} blocked = {true} ∧ actions board {goal} pending = ∅ ∧
    actions board {goal, handoff} pending = {true} := by
  decide +kernel

end Tests

#print axioms revision_iff
#print axioms prefix_lt_card
#print axioms synthesis
#print axioms checked_iff
#print axioms Funded.any_active_plan

end Mettapedia.CognitiveArchitecture.IntentionRevision
