module

public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietUniversal
public import Mettapedia.GSLT.Compilation.AnswerSearch.OrderIndependentFold

/-!
# Updating an accumulator with an answer stream

Each invocation reads its input accumulator once. Zero replies retain
the prior state. Two ways to choose a new state are compared here.
Stopping at the first result and committing the final one are equivalent
only under a precise condition on answers, later effects and completion.
For pure finite updates, changing the order of the input items imposes
the further, independent two-step exchange law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Quiet

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B C F E : Type}

namespace Fold

inductive Choice where
  | first
  | last
  deriving DecidableEq, Repr

def select (c : Choice) (t : Run A F E) : Run A F E :=
  match c with
  | .first => Quiet.first t
  | .last => t

def commit (c : Choice) (old : A) (t : Run A F E) : Run A F E :=
  collectInto (select c t) fun xs => yields (xs.getLast?.getD old)

def update (c : Choice) (old : A) (xs : List A) : A :=
  match c with
  | .first => xs.head?.getD old
  | .last => xs.getLast?.getD old

def emit : List E → Run A F E → Run A F E
  | [], t => t
  | e :: es, t => .effect e (emit es t)

theorem collected {t : Run A F E} (done : t.terminalFault = none) (k : List A → Run B F E) :
    collectInto t k = emit t.effects (k t.answers) := by
  induction t generalizing k with
  | done => rfl
  | fault => cases done
  | answer x _ ih => exact ih done (fun xs => k (x :: xs))
  | effect x _ ih => exact congrArg (Trace.effect x) (ih done k)

theorem commit_terminal (c : Choice) (old : A) (t : Run A F E) :
    (commit c old t).terminalFault = (select c t).terminalFault := by
  rw [commit, collect_terminal]
  cases (select c t).terminalFault <;> rfl

theorem commit_effects (c : Choice) (old : A) (t : Run A F E) :
    (commit c old t).effects = (select c t).effects := by
  rw [commit, collect_effects]
  cases (select c t).terminalFault <;> simp [yields, Trace.effects]

theorem selected_value (c : Choice) (old : A) (t : Run A F E) :
    (select c t).answers.getLast?.getD old = update c old t.answers := by
  cases c with
  | last => rfl
  | first =>
    rw [select, first_answers, update]
    cases t.answers <;> rfl

theorem commit_result {c : Choice} (old : A) {t : Run A F E}
    (done : (select c t).terminalFault = none) :
    commit c old t = emit (select c t).effects (yields (update c old t.answers)) := by
  rw [commit, collected done, selected_value]

theorem commit_answers {c : Choice} (old : A) {t : Run A F E}
    (done : (select c t).terminalFault = none) :
    (commit c old t).answers = [update c old t.answers] := by
  rw [commit, collect_answers, done]
  exact congrArg (fun x => [x]) (selected_value c old t)

theorem unchanged (old : A) (xs : List A) :
    update .first old xs = update .last old xs ↔ xs.head? = xs.getLast? := by
  cases xs with
  | nil => exact iff_of_true rfl rfl
  | cons x xs => simp only [update, List.head?_cons, List.getLast?_cons, Option.getD_some,
      Option.some.injEq]

theorem no_winner {t : Run A F E} (empty : t.answers = []) : Quiet.first t = t := by
  induction t with
  | done | fault => rfl
  | answer => cases empty
  | effect e _ ih => exact congrArg (Trace.effect e) (ih empty)

def Compatible (t : Run A F E) : Prop :=
  t.answers = [] ∨
    (t.terminalFault = none ∧ (Quiet.first t).effects = t.effects ∧ t.answers.head? = t.answers.getLast?)

/-- The criterion is independent of the old accumulator. On any nonempty
output list, later answers need not all be identical. Only the first and
last have to coincide, provided the suffix is effect-free and completes. -/
theorem commit_iff (old : A) (t : Run A F E) :
    commit .first old t = commit .last old t ↔ Compatible t := by
  by_cases empty : t.answers = []
  · exact iff_of_true (by simp [commit, select, no_winner empty]) (.inl empty)
  have short : (select .first t).terminalFault = none := by
    simp [select, first_terminal, empty]
  constructor
  · intro same
    have terminal := congrArg Trace.terminalFault same
    rw [commit_terminal, commit_terminal, short] at terminal
    have done : (select .last t).terminalFault = none := terminal.symm
    have effects := congrArg Trace.effects same
    rw [commit_effects, commit_effects] at effects
    have values := congrArg Trace.answers same
    rw [commit_answers old short, commit_answers old done] at values
    exact .inr ⟨done, effects, (unchanged old _).mp (List.cons.inj values).1⟩
  · rintro (impossible | ⟨done, effects, same⟩)
    · contradiction
    · have last : (select .last t).terminalFault = none := done
      rw [commit_result old short, commit_result old last, (unchanged old _).mpr same]
      rw [select, select, effects]

/-- The generator and the step interleave. A step has its own effect
trace and can itself suspend or exit before the next item. -/
def drive (c : Choice) (step : A → B → Run B F E) : Run A F E → B → Run B F E
  | .done, b => yields b
  | .fault f, _ => .fault f
  | .effect e rest, b => .effect e (drive c step rest b)
  | .answer a rest, b => (commit c b (step a b)).bind (drive c step rest)

theorem drive_one (c : Choice) (step : A → B → Run B F E) (x : A) (b : B) :
    drive c step (yields x) b = commit c b (step x b) := by
  change (commit c b (step x b)).bind (fun y => .answer y .done) = _
  exact Trace.bind_return _

theorem drive_iff (step : A → B → Run B F E) :
    (∀ input initial, drive .first step input initial = drive .last step input initial) ↔
      ∀ a b, Compatible (step a b) := by
  constructor
  · intro law a b
    have one := law (yields a) b
    rw [drive_one, drive_one] at one
    exact (commit_iff ..).mp one
  · intro good input
    induction input with
    | done | fault => exact fun _ => rfl
    | effect e _ ih => exact fun b => congrArg (Trace.effect e) (ih b)
    | answer a _ ih =>
      intro b
      rw [drive, drive, (commit_iff b _).mpr (good a b), funext ih]

/-! ## The independent choice of generator order -/

variable (step : A → B → List B)

def next (c : Choice) (a : A) (b : B) : B := update c b (step a b)
def iterate (c : Choice) (xs : List A) (b : B) : B :=
  xs.foldl (fun y x => next step c x y) b

def transition (c : Choice) (a : A) (b : B) : Multiset B := {next step c a b}

private theorem word_data (xs : List B) :
    (Trace.ofAnswers xs : Run B F E).answers = xs ∧
      (Trace.ofAnswers xs : Run B F E).effects = [] ∧
      (Trace.ofAnswers xs : Run B F E).terminalFault = none := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x _ ih => exact ⟨congrArg (List.cons x) ih.1, ih.2⟩

theorem pure_commit (c : Choice) (old : B) (xs : List B) :
    commit c old (Trace.ofAnswers xs : Run B F E) = yields (update c old xs) := by
  cases c with
  | first => cases xs <;> rfl
  | last =>
    obtain ⟨values, effects, done⟩ := word_data (F := F) (E := E) xs
    rw [commit, select, collected done, values, effects]
    rfl

theorem drive_word (c : Choice) (xs : List A) (b : B) :
    drive c (fun x y => Trace.ofAnswers (step x y)) (Trace.ofAnswers xs : Run A F E) b =
      yields (iterate step c xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [Trace.ofAnswers, drive, pure_commit, yields, Trace.bind_answer]
    exact ih _

theorem collect_word (k : List A → Run B F E) (xs : List A) :
    collectInto (Trace.ofAnswers xs) k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x _ ih => exact ih (fun ys => k (x :: ys))

theorem iterate_run (c : Choice) (xs : List A) (b : B) :
    BagFold.run (transition step c) {b} xs = {iterate step c xs b} := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [BagFold.run, Multiset.singleton_bind]
    exact ih _

theorem exchanges (c : Choice) :
    (∀ b xs ys, List.Perm xs ys → iterate step c xs b = iterate step c ys b) ↔
      ∀ x y b, next step c y (next step c x b) = next step c x (next step c y b) := by
  have observed : (∀ b xs ys, List.Perm xs ys → iterate step c xs b = iterate step c ys b) ↔
      ∀ b, BagFold.Stable (transition step c) {b} := by
    simp [BagFold.Stable, iterate_run]
  rw [observed, BagFold.all_initial_iff]
  simp [BagFold.Commutes, transition]

theorem same_listing :
    (∀ b xs, iterate step .first xs b = iterate step .last xs b) ↔
      ∀ x b, (step x b).head? = (step x b).getLast? := by
  constructor
  · intro agree x b
    exact (unchanged b _).mp (agree b [x])
  · intro same b xs
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih =>
      change iterate step .first xs (update .first b (step x b)) =
        iterate step .last xs (update .last b (step x b))
      rw [(unchanged b _).mpr (same x b), ih]

/-- Choosing one update per invocation and choosing an order for a bag
are separate decisions. Singletons test the former and adjacent swaps
test the latter. -/
theorem exchange_and_choice :
    (∀ b xs ys, List.Perm xs ys → iterate step .first xs b = iterate step .last ys b) ↔
      (∀ x b, (step x b).head? = (step x b).getLast?) ∧
      (∀ x y b, next step .last y (next step .last x b) =
        next step .last x (next step .last y b)) := by
  rw [← exchanges, ← same_listing]
  constructor
  · intro all
    have same := fun b xs => all b xs xs (.refl _)
    exact ⟨same, fun b xs ys perm => (same b xs).symm.trans (all b xs ys perm)⟩
  · rintro ⟨same, order⟩ b xs ys perm
    exact (same b xs).trans (order b xs ys perm)

end Fold

end Mettapedia.GSLT.Compilation.AnswerSearch.Quiet
