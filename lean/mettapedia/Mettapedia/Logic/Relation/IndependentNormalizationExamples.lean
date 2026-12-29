module

public import Mettapedia.Logic.Relation.IndependentNormalization
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

/-!
# Completing independent work before answering a request

Jobs can finish in any order. The other rules may branch, loop, and
depend on which jobs have finished. The sufficient condition is that a
particular residual action, once available, remains available with the
same result as more jobs finish.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.IndependentNormalization.Jobs

open _root_.Relation
open StrategyNeed (results Terminates)

universe u v w
variable {Job : Type u} [DecidableEq Job] {State : Type v} {Event : Type w}

/-- One step chooses any job still pending. -/
def finish (x y : Finset Job × State) : Prop :=
  ∃ i ∈ x.1, y = (x.1.erase i, x.2)

/-- The observer can act on its own state and see which jobs remain. -/
def act (R : Finset Job → State → Event → State → Prop)
    (x : Finset Job × State) (e : Event) (y : Finset Job × State) : Prop :=
  y.1 = x.1 ∧ R x.1 x.2 e y.2

theorem normal_iff (x : Finset Job × State) : IsNormal finish x ↔ x.1 = ∅ := by
  constructor
  · intro done
    by_contra active
    obtain ⟨i, waiting⟩ := Finset.nonempty_iff_ne_empty.mpr active
    exact done _ ⟨i, waiting, rfl⟩
  · rintro empty y ⟨i, waiting, _⟩
    simp [empty] at waiting

theorem schedule (pending : Finset Job) (store : State) :
    Normalizes finish (pending, store) pending.card (∅, store) := by
  induction pending using Finset.induction_on with
  | empty => exact .stop ((normal_iff _).mpr rfl)
  | @insert i waiting unused ih =>
    rw [Finset.card_insert_of_notMem unused]
    refine .move (y := (waiting, store)) ⟨i, Finset.mem_insert_self .., ?_⟩ ih
    exact Prod.ext (Finset.erase_insert unused).symm rfl

variable {R : Finset Job → State → Event → State → Prop}
omit [DecidableEq Job] in
/-- Removing pending jobs may enable additional actions. -/
def Persistent (R : Finset Job → State → Event → State → Prop) : Prop :=
  ∀ ⦃p q x e y⦄, q ⊆ p → R p x e y → R q x e y

theorem independent (h : Persistent R) : Independent finish (act R) where
  diamond := by
    rintro x _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    by_cases same : i = j
    · exact .inl (by rw [same])
    · right
      refine ⟨(x.1.erase i |>.erase j, x.2), ⟨j, Finset.mem_erase.mpr ⟨Ne.symm same, hj⟩, rfl⟩,
        ⟨i, Finset.mem_erase.mpr ⟨same, hi⟩, ?_⟩⟩
      simp only [Finset.erase_right_comm]
  commute := by
    rintro x _ z e ⟨i, hi, rfl⟩ ⟨eq, enabled⟩
    refine ⟨(z.1.erase i, z.2), ⟨?_, h (Finset.erase_subset _ _) enabled⟩,
      ⟨i, by rw [eq]; exact hi, rfl⟩⟩
    exact congrArg (fun s => Finset.erase s i) eq
  stable := by
    rintro x y e normal ⟨eq, _⟩
    exact (normal_iff y).mpr (eq.trans ((normal_iff x).mp normal))

theorem observations (h : Persistent R) (pending : Finset Job) (store : State) :
    results (joint finish (act R)) (pending,store) = results (residual (act R)) (∅,store) ∧
    (Cyclic (joint finish (act R)) (pending,store) ↔ Cyclic (residual (act R)) (∅,store)) ∧
    (Terminates (joint finish (act R)) (pending,store) ↔ Terminates (residual (act R)) (∅,store)) :=
  (independent h).observations ⟨(schedule pending store).reduces, (schedule pending store).irreducible⟩

/-- A race to observe an unfinished job and record one of two answers.
Removing the last job disables both responses. -/
def race (jobs : Finset ℕ) (before : Option Bool) (answer : Bool) (after : Option Bool) : Prop :=
  jobs.Nonempty ∧ before = none ∧ after = some answer

theorem lost_result (answer : Bool) :
    (∅, some answer) ∈ results (joint finish (act race)) ({0},none) ∧
    (∅, some answer) ∉ results (residual (act race)) (∅,none) := by
  constructor
  · refine ⟨.head (b := ({0}, some answer)) (.inr ⟨answer, rfl, ⟨0, by simp⟩, rfl, rfl⟩)
        (.single (.inl ⟨0, by simp, Prod.ext (Finset.erase_singleton _).symm rfl⟩)), ?_⟩
    rintro y (⟨j, hj, _⟩ | ⟨_, _, _, impossible, _⟩)
    · simp at hj
    · cases impossible
  · rintro ⟨steps, _⟩
    have stuck : IsNormal (residual (act race)) (∅,none) := by
      rintro y ⟨_, _, ⟨i, hi⟩, _⟩
      simp at hi
    have eq := congrArg Prod.snd (stuck.reflTransGen_eq steps)
    cases eq

end Mettapedia.Logic.Relation.IndependentNormalization.Jobs
