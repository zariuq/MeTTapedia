module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Pairwise

/-!
# Ordered choice is Kleisli composition in the early-exit monad

A **stage** reads a carried state and either *exits* with an outcome (`.error e`) or *passes* a state on (`.ok w`).
Ordered choice runs stages left to right; the first stage that exits decides (`firstExit`). An exit is any outcome
that must not fall through: a commitment, a pending question, a found answer, a refutation.

`firstExit` is a monoid homomorphism from lists under concatenation into Kleisli endomorphisms of `Except E`:
the empty list is `pure` (`firstExit_nil`), a singleton is its stage (`firstExit_singleton`), and concatenation is
Kleisli composition (`firstExit_append`); it is `List.foldlM` (`firstExit_eq_foldlM`). Every law of first-match
dispatch is a consequence:

* an exit absorbs whatever follows (`firstExit_append_of_exit`), and a passing prefix resumes the rest at its state
  (`firstExit_append_of_pass`);
* every exit was produced by a member stage on some state (`exit_authorized`);
* stages that commute may be reordered (`firstExit_perm`); **pure** stages, which pass the state they read, commute when
  they never both exit at one state (`commute_of_exclusive`), so an exclusive list of pure stages needs no order
  (`firstExit_perm_of_exclusive`);
* where no stage exits, the state is threaded through all (`firstExit_pass_iff`).

Controls: two overlapping pure stages do not commute, and a stage that changes the state does not commute with one
that reads it, so neither condition can be dropped.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.OrderedChoice

variable {E W : Type*}

/-- **Ordered choice**: the first stage that exits decides; a stage that passes hands its state to the next. -/
def firstExit : List (W → Except E W) → W → Except E W
  | [], w => .ok w
  | f :: fs, w =>
      match f w with
      | .error e => .error e
      | .ok w' => firstExit fs w'

@[simp] theorem firstExit_nil (w : W) : firstExit ([] : List (W → Except E W)) w = .ok w := rfl

theorem firstExit_cons (f : W → Except E W) (fs : List (W → Except E W)) (w : W) :
    firstExit (f :: fs) w = f w >>= firstExit fs := by
  simp only [firstExit]
  cases f w <;> rfl

@[simp] theorem firstExit_singleton (f : W → Except E W) (w : W) : firstExit [f] w = f w := by
  rw [firstExit_cons]
  cases f w <;> rfl

/-- Ordered choice is the monadic left fold in the early-exit monad. -/
theorem firstExit_eq_foldlM (fs : List (W → Except E W)) (w : W) :
    firstExit fs w = fs.foldlM (fun w f => f w) w := by
  induction fs generalizing w with
  | nil => rfl
  | cons f fs ih =>
      rw [firstExit_cons, List.foldlM_cons]
      cases f w with
      | error e => rfl
      | ok w' => exact ih w'

/-- **The append law**: concatenation is Kleisli composition. -/
theorem firstExit_append (fs gs : List (W → Except E W)) (w : W) :
    firstExit (fs ++ gs) w = firstExit fs w >>= firstExit gs := by
  induction fs generalizing w with
  | nil => rfl
  | cons f fs ih =>
      rw [List.cons_append, firstExit_cons, firstExit_cons]
      cases f w with
      | error e => rfl
      | ok w' => exact ih w'

/-- **An exit absorbs what follows**: later stages are never consulted. -/
theorem firstExit_append_of_exit {fs : List (W → Except E W)} {w : W} {e : E} (exited : firstExit fs w = .error e)
    (gs : List (W → Except E W)) : firstExit (fs ++ gs) w = .error e := by
  rw [firstExit_append, exited]
  rfl

/-- A passing prefix resumes the rest at the state it passes. -/
theorem firstExit_append_of_pass {fs : List (W → Except E W)} {w w' : W} (passed : firstExit fs w = .ok w')
    (gs : List (W → Except E W)) : firstExit (fs ++ gs) w = firstExit gs w' := by
  rw [firstExit_append, passed]
  rfl

/-- **Every exit is authorized**: it is the exit of a member stage on some state. -/
theorem exit_authorized {fs : List (W → Except E W)} {w : W} {e : E} (exited : firstExit fs w = .error e) :
    ∃ f ∈ fs, ∃ v, f v = .error e := by
  induction fs generalizing w with
  | nil => cases exited
  | cons f fs ih =>
      simp only [firstExit] at exited
      cases h : f w with
      | error e' =>
          rw [h] at exited
          cases exited
          exact ⟨f, List.mem_cons_self .., w, h⟩
      | ok w' =>
          rw [h] at exited
          obtain ⟨g, member, v, hv⟩ := ih exited
          exact ⟨g, List.mem_cons_of_mem _ member, v, hv⟩

/-- Two stages **commute** when running them in either order gives the same result from every state. -/
def Commute (f g : W → Except E W) : Prop := ∀ w, (f w >>= g) = (g w >>= f)

/-- **Stages that commute may be reordered.** -/
theorem firstExit_perm {fs gs : List (W → Except E W)} (perm : fs.Perm gs)
    (commute : ∀ f ∈ fs, ∀ g ∈ fs, Commute f g) (w : W) : firstExit fs w = firstExit gs w := by
  have fold (hs : List (W → Except E W)) (x : Except E W) :
      hs.foldl (fun acc f => acc >>= f) x = x >>= firstExit hs := by
    induction hs generalizing x with
    | nil => cases x <;> rfl
    | cons h hs ih =>
        rw [List.foldl_cons, ih]
        cases x with
        | error e => rfl
        | ok v =>
            show (h v >>= firstExit hs) = firstExit (h :: hs) v
            rw [firstExit_cons]
  have same := perm.foldl_eq' (f := fun (acc : Except E W) f => acc >>= f) (fun f hf g hg acc => by
    cases acc with
    | error e => rfl
    | ok v => exact commute f hf g hg v) (.ok w)
  rw [fold, fold] at same
  exact same

/-- A **pure** stage passes exactly the state it read. -/
def Pure (f : W → Except E W) : Prop := ∀ w w', f w = .ok w' → w' = w

/-- A stage exits at a state. -/
def Exits (f : W → Except E W) (w : W) : Prop := ∃ e, f w = .error e

theorem not_exits {f : W → Except E W} {w : W} (passes : ¬ Exits f w) : ∃ w', f w = .ok w' := by
  cases h : f w with
  | error e => exact (passes ⟨e, h⟩).elim
  | ok w' => exact ⟨w', rfl⟩

/-- **Exclusive pure stages commute**: if they never both exit at one state, either order gives the first exit. -/
theorem commute_of_exclusive {f g : W → Except E W} (pf : Pure f) (pg : Pure g)
    (exclusive : ∀ w, ¬ (Exits f w ∧ Exits g w)) : Commute f g := by
  intro w
  by_cases ef : Exits f w
  · obtain ⟨w', hg⟩ := not_exits fun eg => exclusive w ⟨ef, eg⟩
    obtain ⟨e, hf⟩ := ef
    rw [pg w w' hg] at hg
    rw [hf, hg]
    show Except.error e = (Except.ok w >>= f)
    exact hf.symm
  · obtain ⟨w', hf⟩ := not_exits ef
    rw [pf w w' hf] at hf
    rw [hf]
    show g w = (g w >>= f)
    cases hg : g w with
    | error e => rfl
    | ok w'' =>
        rw [pg w w'' hg]
        exact hf.symm

/-- **An exclusive list of pure stages needs no order.** -/
theorem firstExit_perm_of_exclusive {fs gs : List (W → Except E W)} (perm : fs.Perm gs)
    (pure : ∀ f ∈ fs, Pure f) (exclusive : ∀ f ∈ fs, ∀ g ∈ fs, f ≠ g → ∀ w, ¬ (Exits f w ∧ Exits g w)) (w : W) :
    firstExit fs w = firstExit gs w := by
  refine firstExit_perm perm (fun f hf g hg => ?_) w
  by_cases same : f = g
  · subst same
    intro v
    rfl
  · exact commute_of_exclusive (pure f hf) (pure g hg) (exclusive f hf g hg same)

/-- Where no stage exits, the state is threaded through all of them. -/
theorem firstExit_pass_iff {fs : List (W → Except E W)} {f : W → Except E W} {w w'' : W} :
    firstExit (f :: fs) w = .ok w'' ↔ ∃ w', f w = .ok w' ∧ firstExit fs w' = .ok w'' := by
  simp only [firstExit]
  cases f w with
  | error e => simp
  | ok w' => simp

/-! ## Controls -/

namespace Controls

/-- Exit with the state when it is at least the bound. -/
def atLeast (n : Nat) (w : Nat) : Except Nat Nat := if n ≤ w then .error w else .ok w

/-- Add one to the state. -/
def tick (w : Nat) : Except Nat Nat := .ok (w + 1)

/-- Order matters when pure stages overlap: both exit at `5`, and the first one listed reports its bound. -/
example : firstExit [fun w => if 3 ≤ w then .error 3 else .ok w, fun w => if 1 ≤ w then .error 1 else .ok w] 5 =
    .error 3 ∧
    firstExit [fun w => if 1 ≤ w then .error 1 else .ok w, fun w => if 3 ≤ w then .error 3 else .ok w] 5 =
    .error 1 := ⟨rfl, rfl⟩

/-- Order matters when a stage changes the state another reads, though neither overlaps the other's exits. -/
example : firstExit [tick, atLeast 1] 0 = .error 1 ∧ firstExit [atLeast 1, tick] 0 = .ok 1 := ⟨rfl, rfl⟩

/-- Exit when the state is below the bound. -/
def below (n : Nat) (w : Nat) : Except Nat Nat := if w < n then .error 0 else .ok w

theorem exits_below {n w : Nat} : Exits (below n) w ↔ w < n := by
  unfold Exits below
  split <;> simp_all

theorem exits_atLeast {n w : Nat} : Exits (atLeast n) w ↔ n ≤ w := by
  unfold Exits atLeast
  split <;> simp_all

theorem pure_below (n : Nat) : Pure (below n) := by
  intro w w' h
  unfold below at h
  split at h <;> simp_all

theorem pure_atLeast (n : Nat) : Pure (atLeast n) := by
  intro w w' h
  unfold atLeast at h
  split at h <;> simp_all

/-- Exclusive pure stages: below three and at least three never both exit, so order is irrelevant. -/
example (w : Nat) : firstExit [below 3, atLeast 3] w = firstExit [atLeast 3, below 3] w := by
  refine firstExit_perm_of_exclusive (List.Perm.swap _ _ _) ?_ ?_ w
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact pure_below 3
    · exact pure_atLeast 3
  · intro f hf g hg ne v ⟨ef, eg⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hg
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
    · exact ne rfl
    · exact absurd (exits_atLeast.mp eg) (Nat.not_le.mpr (exits_below.mp ef))
    · exact absurd (exits_atLeast.mp ef) (Nat.not_le.mpr (exits_below.mp eg))
    · exact ne rfl

end Controls

end Mettapedia.Logic.OrderedChoice
