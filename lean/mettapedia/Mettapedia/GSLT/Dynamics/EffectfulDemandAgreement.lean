module

public import Mathlib.Data.Multiset.Basic

/-!
# When evaluation strategies agree, with effects: thunkable computations

`DemandAgreement` compares call-by-value, call-by-need and call-by-name by the
answers of a bound computation.  Here producing a value also emits events, and
each use of a value is itself a computation.  A computation is a list of
alternatives, each a value with the events emitted producing it (`Comp`);
observations are compared as multisets of alternatives.

The client (`run`) emits some events, then uses a bound computation `n` times.
Call-by-name (`resample`) runs the bound computation at each use: run-time
choice.  Call-by-value (`eager`) runs it once before the client's own events,
and call-by-need (`lazy`) runs it once at the first use: both are call-time
choice.

* **The strategy is unobservable exactly for thunkable computations.**  The
  three strategies agree for every client exactly when the bound computation is
  `Comp.pure a`: one alternative, emitting nothing (`strategies_agree_iff`).
  This is Führmann's thunkability (MFPS 1999) for this monad.  A client that
  never uses the value already separates call-by-value from call-by-need for
  every other computation (`discard_eq_iff`).
* **Copying.**  Call-by-need and call-by-name agree on a computation used twice
  exactly when it has no alternative or is a returned value (`copy_eq_iff`):
  the copyable computations, called deterministic in copy-discard and Markov
  categories (Fritz, Adv. Math. 2020).  Without events, `DemandAgreement`
  allows any single answer; with events, a single alternative that emits
  something is re-run with its events twice.
* **Call-by-value and call-by-need differ only before the first use.**  With no
  event before the first use, they agree once the value is used
  (`eager_eq_lazy_of_used`).  An event before the first use separates them
  while their values agree (`Controls.before_first_use_separates`).

The choice of strategy is a computation too.  A client that chooses a strategy
once and keeps it for several calls shares the choice, and one that chooses for
each call re-runs it, so the same results apply to the choice itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement

/-- **A computation**: its alternatives, each a value with the events emitted
producing it. -/
abbrev Comp (E α : Type) := List (α × List E)

namespace Comp

variable {E α β : Type}

/-- Return a value: one alternative, emitting nothing. -/
def pure (a : α) : Comp E α := [(a, [])]

/-- Emit events. -/
def tell (events : List E) : Comp E Unit := [((), events)]

def map (f : α → β) (m : Comp E α) : Comp E β := List.map (fun x => (f x.1, x.2)) m

/-- Every alternative continues, and its events precede the continuation's. -/
def bind (m : Comp E α) (k : α → Comp E β) : Comp E β :=
  m.flatMap fun x => List.map (fun y => (y.1, x.2 ++ y.2)) (k x.1)

@[simp] theorem bind_pure (a : α) (k : α → Comp E β) : bind (pure a) k = k a := by
  simp [bind, pure]

@[simp] theorem bind_tell_nil (k : Unit → Comp E β) : bind (tell []) k = k () := by
  simp [bind, tell]

@[simp] theorem bind_nil (k : α → Comp E β) : bind [] k = [] := rfl

theorem length_bind {γ : Nat} (m : Comp E α) (k : α → Comp E β)
    (constant : ∀ a, (k a).length = γ) : (bind m k).length = m.length * γ := by
  induction m with
  | nil => simp [bind]
  | cons x rest ih =>
      simp only [bind, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
      rw [ih, constant, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem bind_const_pure (m : Comp E α) (b : β) :
    bind m (fun _ => pure b) = List.map (fun x => (b, x.2)) m := by
  induction m with
  | nil => rfl
  | cons x rest ih =>
      simp only [bind, pure, List.flatMap_cons, List.map_cons, List.map_nil, List.append_nil,
        List.singleton_append] at ih ⊢
      rw [ih]

end Comp

variable {E α β : Type}

/-- Use the value `a` `n` times; each use runs `use a`. -/
def usesOf (use : α → Comp E β) (a : α) : Nat → Comp E (List β)
  | 0 => Comp.pure []
  | n + 1 => Comp.bind (use a) fun c => Comp.map (c :: ·) (usesOf use a n)

/-- Run the bound computation afresh for each of `n` uses. -/
def usesFresh (use : α → Comp E β) (bound : Comp E α) : Nat → Comp E (List β)
  | 0 => Comp.pure []
  | n + 1 => Comp.bind bound fun a => Comp.bind (use a) fun c => Comp.map (c :: ·) (usesFresh use bound n)

/-- How a bound computation is run for its uses. -/
inductive Strategy where
  /-- Run it at each use. -/
  | resample
  /-- Run it once, before the client's own events. -/
  | eager
  /-- Run it once, at the first use. -/
  | lazy
  deriving DecidableEq, Repr

/-- **The client**: emit `before`, then use the bound computation `n` times. -/
def run (use : α → Comp E β) (before : List E) (bound : Comp E α) : Strategy → Nat → Comp E (List β)
  | .resample, n => Comp.bind (Comp.tell before) fun _ => usesFresh use bound n
  | .eager, n => Comp.bind bound fun a => Comp.bind (Comp.tell before) fun _ => usesOf use a n
  | .lazy, 0 => Comp.bind (Comp.tell before) fun _ => Comp.pure []
  | .lazy, n + 1 => Comp.bind (Comp.tell before) fun _ => Comp.bind bound fun a => usesOf use a (n + 1)

theorem usesFresh_pure (use : α → Comp E β) (a : α) (n : Nat) :
    usesFresh use (Comp.pure a) n = usesOf use a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [usesFresh, usesOf, ih]

/-- For a returned value every strategy runs the same computation. -/
theorem run_pure (use : α → Comp E β) (before : List E) (a : α) (s : Strategy) (n : Nat) :
    run use before (Comp.pure a) s n = Comp.bind (Comp.tell before) fun _ => usesOf use a n := by
  cases s with
  | resample => simp [run, usesFresh_pure]
  | eager => simp [run]
  | lazy => cases n <;> simp [run, usesOf]

/-- **A client that discards the value tells the strategies apart unless it is
a returned value**: eager sharing runs every alternative with its events, and
lazy sharing runs none. -/
theorem discard_eq_iff (use : α → Comp E β) (bound : Comp E α) :
    ((run use [] bound .eager 0 : Comp E (List β)) : Multiset (List β × List E)) =
      (run use [] bound .lazy 0 : Comp E (List β)) ↔ ∃ a, bound = Comp.pure a := by
  have eager : run use [] bound .eager 0 = List.map (fun x => (([] : List β), x.2)) bound := by
    simp only [run, Comp.bind_tell_nil, usesOf]
    exact Comp.bind_const_pure bound []
  have lazy : run use [] bound .lazy 0 = [(([] : List β), ([] : List E))] := rfl
  rw [eager, lazy, Multiset.coe_eq_coe, List.perm_singleton, List.map_eq_singleton_iff]
  constructor
  · rintro ⟨⟨a, events⟩, rfl, same⟩
    simp only [Prod.mk.injEq, true_and] at same
    subst same
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a, []), rfl, rfl⟩

/-- **Strategy choice is invisible exactly for returned values.** -/
theorem strategies_agree_iff {β : Type} (bound : Comp E α) :
    (∀ (use : α → Comp E β) (before : List E) (n : Nat) (s s' : Strategy),
      ((run use before bound s n : Comp E (List β)) : Multiset (List β × List E)) =
        (run use before bound s' n : Comp E (List β))) ↔
      ∃ a, bound = Comp.pure a := by
  constructor
  · intro agree
    exact (discard_eq_iff (fun _ => []) bound).mp (agree _ [] 0 .eager .lazy)
  · rintro ⟨a, rfl⟩ use before n s s'
    rw [run_pure, run_pure]

/-- With no event before the first use, eager and lazy sharing agree once the
value is used. -/
theorem eager_eq_lazy_of_used (use : α → Comp E β) (bound : Comp E α) (n : Nat) :
    run use [] bound .eager (n + 1) = run use [] bound .lazy (n + 1) := by
  simp [run]

theorem length_usesOf_pure (a : α) (n : Nat) : (usesOf (E := E) Comp.pure a n).length = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [usesOf, Comp.bind_pure, Comp.map, List.length_map, ih]

theorem length_usesFresh_pure (bound : Comp E α) (n : Nat) :
    (usesFresh Comp.pure bound n).length = bound.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [usesFresh, Comp.length_bind (γ := bound.length ^ n)]
      · rw [Nat.pow_succ, Nat.mul_comm]
      · intro a
        rw [Comp.bind_pure, Comp.map, List.length_map, ih]

theorem length_shared (bound : Comp E α) (n : Nat) :
    (run Comp.pure [] bound .lazy (n + 1)).length = bound.length := by
  simp only [run, Comp.bind_tell_nil]
  rw [Comp.length_bind (γ := 1), Nat.mul_one]
  intro a
  exact length_usesOf_pure a (n + 1)

theorem length_resampled (bound : Comp E α) (n : Nat) :
    (run Comp.pure [] bound .resample n).length = bound.length ^ n := by
  simp only [run, Comp.bind_tell_nil]
  exact length_usesFresh_pure bound n

/-- **Copying**: sharing and resampling agree on a computation used twice
exactly when it has no alternative or is a returned value. -/
theorem copy_eq_iff (bound : Comp E α) :
    ((run Comp.pure [] bound .lazy 2 : Comp E (List α)) : Multiset (List α × List E)) =
      (run Comp.pure [] bound .resample 2 : Comp E (List α)) ↔
      bound = [] ∨ ∃ a, bound = Comp.pure a := by
  constructor
  · intro same
    have lengths := congrArg Multiset.card same
    simp only [Multiset.coe_card] at lengths
    rw [length_shared bound 1, length_resampled bound 2] at lengths
    rcases bound with _ | ⟨⟨a, events⟩, _ | ⟨y, rest⟩⟩
    · exact .inl rfl
    · refine .inr ⟨a, ?_⟩
      have shared : run Comp.pure [] [(a, events)] .lazy 2 = [([a, a], events)] := by
        simp [run, usesOf, Comp.bind, Comp.map, Comp.pure, Comp.tell]
      have resampled : run Comp.pure [] [(a, events)] .resample 2 = [([a, a], events ++ events)] := by
        simp [run, usesFresh, Comp.bind, Comp.map, Comp.pure, Comp.tell]
      rw [shared, resampled, Multiset.coe_eq_coe, List.perm_singleton, List.cons.injEq] at same
      have doubled := congrArg List.length (Prod.mk.inj same.1).2
      simp only [List.length_append] at doubled
      have empty : events = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [empty]
      rfl
    · exfalso
      have two : 2 ≤ ((a, events) :: y :: rest).length := by simp
      generalize ((a, events) :: y :: rest).length = k at lengths two
      have grow : k * 2 ≤ k * k := Nat.mul_le_mul_left k two
      rw [Nat.pow_two] at lengths
      omega
  · rintro (rfl | ⟨a, rfl⟩)
    · rfl
    · rw [run_pure, run_pure]

namespace Controls

/-- **An event before the first use separates eager from lazy sharing**, while
their values agree. -/
theorem before_first_use_separates :
    run (E := Bool) (fun (_ : Unit) => Comp.pure ()) [false] [((), [true])] .eager 1 ≠
        run (fun (_ : Unit) => Comp.pure ()) [false] [((), [true])] .lazy 1 ∧
      List.map Prod.fst (run (E := Bool) (fun (_ : Unit) => Comp.pure ()) [false] [((), [true])] .eager 1) =
        List.map Prod.fst (run (fun (_ : Unit) => Comp.pure ()) [false] [((), [true])] .lazy 1) := by
  decide

/-- A single alternative that emits an event is not copyable. -/
theorem effectful_not_copyable :
    ((run (E := Unit) Comp.pure [] [(true, [()])] .lazy 2 : Comp Unit (List Bool)) :
        Multiset (List Bool × List Unit)) ≠ (run Comp.pure [] [(true, [()])] .resample 2) := by
  rw [Ne, copy_eq_iff]
  simp [Comp.pure]

end Controls

end Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
