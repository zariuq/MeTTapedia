module

public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietReadStability
public import Mettapedia.Languages.MeTTa.PeTTa.QuietQuantifiers

/-!
# Collection before a PeTTa fold

The tests apply to the callback *under its actual error policy*. A
recoverable internal error may therefore act as the empty update.
An escaping error, a write or a pause is observable before collection.
Even a pure, terminating callback must preserve the choice of update
and commute with its neighbors to permit arbitrary bag order. For live
reads, every write that can intervene must preserve the chosen update.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.QuietQuantifiers

open Mettapedia.GSLT.Compilation.AnswerSearch
open Mettapedia.Logic.ConstraintTypes (Trace)
open Quiet (Run Policy yields invoke collectInto)
open Quiet.Fold

variable {A B F E : Type}

private theorem first_silent {t : Run A F E} (empty : t.effects = []) :
    (Quiet.first t).effects = [] := by
  cases t with
  | answer | fault | done => rfl
  | effect => cases empty

private theorem agrees {t : Run A F E} (silent : Silent t) :
    Compatible t ↔ t.answers.head? = t.answers.getLast? := by
  constructor
  · rintro (nil|⟨_,_,eq⟩)
    · rw [nil]; rfl
    · exact eq
  · exact fun choice => .inr ⟨silent.1,(first_silent silent.2).trans silent.2.symm,choice⟩

variable (policy : Policy) (step : A → B → List (Run B F E))

def advance (x : A) (b : B) :=
  (invoke policy (step x b)).answers.getLast?.getD b

theorem collect_iff (witness : F) :
    (∀ order : List A → List A, (∀ xs, (order xs).Perm xs) →
      ∀ gen b, foldall .last policy step gen b =
        collectInto gen (fun xs => foldall .first policy step (Trace.ofAnswers (order xs)) b)) ↔
      (∀ a b, let u := invoke policy (step a b)
              u.terminalFault = none ∧ u.effects = [] ∧ u.answers.head? = u.answers.getLast?) ∧
      (∀ x y b, advance policy step y (advance policy step x b) =
        advance policy step x (advance policy step y b)) := by
  refine (mayCollect_iff (fun a b => invoke policy (step a b)) witness).trans ?_
  constructor
  · rintro ⟨ok,choose,swap⟩
    exact ⟨fun a b => ⟨(ok a b).1,(ok a b).2,(agrees (ok a b)).mp (choose a b)⟩,swap⟩
  · rintro ⟨ok,swap⟩
    have sound (a b) : Silent (invoke policy (step a b)) :=
      ⟨(ok a b).1,(ok a b).2.1⟩
    exact ⟨sound,fun a b => (agrees (sound a b)).mpr (ok a b).2.2,swap⟩

section Live

variable {S : Type} (put : S → E → S) (callback : S → A → B → List (Run B F E))

/-- The order, completion and choice tests from a captured view plus a
test on each move to a new view. An empty update retains the old value. -/
theorem live_collect_iff (w : F ⊕ E) :
    CanDefer put (fun s a b => invoke policy (callback s a b)) ↔
      (∀ s a b, let u := invoke policy (callback s a b)
                u.terminalFault = none ∧ u.effects = [] ∧ u.answers.head? = u.answers.getLast?) ∧
      (∀ s x y b, advance policy (callback s) y (advance policy (callback s) x b) =
        advance policy (callback s) x (advance policy (callback s) y b)) ∧
      (∀ s e x b, advance policy (callback s) x b =
        advance policy (callback (put s e)) x b) := by
  refine (canDefer_iff put (fun s a b => invoke policy (callback s a b)) w).trans ?_
  constructor
  · rintro ⟨ok,choose,swap,stable⟩
    exact ⟨fun s a b => ⟨(ok s a b).1,(ok s a b).2,(agrees (ok s a b)).mp (choose s a b)⟩,
      swap,stable⟩
  · rintro ⟨ok,swap,stable⟩
    have sound (s a b) : Silent (invoke policy (callback s a b)) :=
      ⟨(ok s a b).1,(ok s a b).2.1⟩
    exact ⟨sound,fun s a b => (agrees (sound s a b)).mpr (ok s a b).2.2,swap,stable⟩

/-- Add, for example, the number of matches of a pattern in a space.
The space can change freely outside the observed counts. -/
def addReading (read : S → A → Nat) (s : S) (x : A) (b : Nat) :
    List (Run Nat Empty E) := [yields (b + read s x)]

theorem addReading_iff (event : E) (read : S → A → Nat) :
    CanDefer put (fun s a b => invoke policy (addReading read s a b)) ↔
      ∀ s e x, read s x = read (put s e) x := by
  rw [live_collect_iff policy put (addReading read) (.inr event)]
  have update (s : S) (x : A) (b : Nat) :
      advance policy (addReading (E := E) read s) x b = b + read s x := by
    cases policy <;> rfl
  constructor
  · rintro ⟨_,_,stable⟩ s e x
    simpa only [update,Nat.zero_add] using stable s e x 0
  · intro keep
    refine ⟨?_,?_,?_⟩
    · intro s a b
      cases policy <;> exact ⟨rfl,rfl,rfl⟩
    · intro s x y b
      simp only [update]
      omega
    · intro s e x b
      rw [update,update,keep s e x]

end Live

namespace CollectionControls

abbrev Step := Nat → Nat → Run Nat Bool Nat

/-- Distinct middle updates are harmless when there is no intervening
observation and the first and last choices coincide. -/
def plus : Step := fun a b => .answer (a+b) (.answer 0 (yields (a+b)))

theorem reusable : MayCollect plus := by
  refine (mayCollect_iff plus false).mpr ⟨fun _ _ => ⟨rfl,rfl⟩,
    fun _ _ => .inr ⟨rfl,rfl,rfl⟩,?_⟩
  intro x y b
  exact Nat.add_left_comm y x b

def note : Step := fun a b => .effect a (yields (a+b))

theorem effects_even_with_one_answer :
    (∀ a b, Compatible (note a b)) ∧ Exchange note ∧ ¬ MayCollect note := by
  refine ⟨fun _ _ => .inr ⟨rfl,rfl,rfl⟩,fun x y b => Nat.add_left_comm y x b,?_⟩
  intro pass
  cases (MayCollect.silent note pass false 1 0).2

def pause : Step := fun _ _ => .fault .pending

theorem pause_loses_error :
    let source : Run Nat Bool Nat := .answer 1 (.fault (.raised true))
    drive .last pause source 0 = .fault .pending ∧
      delayed pause id source 0 = .fault (.raised true) := by
  exact ⟨rfl,rfl⟩

def alternative : Step := fun a b => .answer b (yields (a+b))

theorem choice_even_with_exchange :
    (∀ a b, Silent (alternative a b)) ∧ Exchange alternative ∧ ¬ MayCollect alternative := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩,fun x y b => Nat.add_left_comm y x b,?_⟩
  intro pass
  have wrong := MayCollect.choice alternative pass 1 0
  rcases wrong with nil | ⟨_,_,same⟩
  · cases nil
  · cases same

def latest : Step := fun a _ => yields a

theorem exchange_even_with_one_answer :
    (∀ a b, Silent (latest a b) ∧ Compatible (latest a b)) ∧ ¬ MayCollect latest := by
  refine ⟨fun _ _ => ⟨⟨rfl,rfl⟩,.inr ⟨rfl,rfl,rfl⟩⟩,?_⟩
  intro pass
  cases MayCollect.exchange latest pass false 1 2 0

/-- A write grows only the second bucket of a space. -/
def publish (rows : Nat × Nat) (count : Nat) := (rows.1, rows.2 + count)

theorem disjoint (p : Policy) :
    CanDefer publish (fun s (x : Nat) b => invoke p (addReading (fun t _ => t.1) s x b)) :=
  (addReading_iff p publish 1 _).mpr fun _ _ _ => rfl

def countCurrent (s : Nat × Nat) (x b : Nat) : Run Nat Empty Nat :=
  invoke .direct (addReading (fun t _ => t.2) s x b)

/-- A read-only update can commute with every other update at each
fixed view, yet moving a single write past it changes the result. -/
theorem late_write :
    (∀ s, MayCollect (countCurrent s)) ∧ ¬ CanDefer publish countCurrent ∧
    ∀ x n b k, let g : Run Nat Empty Nat := .answer x (.effect k .done)
               live publish countCurrent .last g (0,n) b = .effect k (yields (b+n)) ∧
               materialized publish countCurrent id g (0,n) b = .effect k (yields (b+(n+k))) := by
  refine ⟨?_,?_,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  · intro s
    exact mayCollect_of_local _ (fun _ _ => ⟨rfl,rfl⟩)
      (fun _ _ => .inr ⟨rfl,rfl,rfl⟩) (fun _ _ _ => rfl)
  · intro h
    have wrong := CanDefer.stable publish countCurrent h (.inr 1) (0,0) 1 1 0
    cases wrong

end CollectionControls
end Mettapedia.Languages.MeTTa.PeTTa.QuietQuantifiers
