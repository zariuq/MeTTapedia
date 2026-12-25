module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ProgramPaths

/-!
# Rules that ask for the firing of other rules

The condition of a rule can ask that another rule fires, and the condition of that one can ask
again, to any depth. In a `RuleSystem` the condition of a rule is a program that sends the requests
of a store and asks for rules of the same system. With an answer of its condition the rule fires,
which is a step on the store, and whoever asked for the rule is told the answer.

A rule can be asked for many times, also by itself, and can make something each time. A made
occurrence is new, so these firings are different steps. That is why an answer does not fix the
step: it allows some steps, usually one for each choice of new identities, and what has happened
tells which one was done (`Controls.recursive_firings`, `Controls.one_step_fires_once`).

An execution is nested (`RuleSystem.Evaluates`): the condition of the rule that was asked for runs
on the spot, with everything that it asks for, then that rule fires, and only then the asker goes
on. What has happened is a flat list, the replies and the firings in their order. **The evidence of
a rule that was asked for is the path of its condition followed by its own firing**
(`RuleSystem.Unfolds`).

## Results

* **Nested and flat execution are the same** (`RuleSystem.evaluates_iff`), by one induction for
  every depth. The flat path determines the answer, and no path of the program goes on where another
  one has ended (`RuleSystem.Unfolds.determined`).
* **A rule with rules in its condition is one step of one rule**, the composite of its flat path
  (`RuleSystem.fires_iff`). For the asker it does not matter whether a rule that it asked for ran
  step by step, or was this one step (`executable_segment_iff`, `composite_append`).
* So replay and commit are those of any path (`RuleSystem.replay`,
  `RuleSystem.existsUnique_evaluates_iff`), no matter what was asked for on the way.

A firing that was asked for stays, also if the asker does not fire in the end. These theorems do not
take it back. They say when the asker, with everything that it has asked for, is one step. They
speak of one path with its answer. What an answer also rests on when it comes from a search through
alternatives is the subject of `SearchAnswers`, for programs that only read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w x y z

variable {O : Type u} [DecidableEq O] {L : Type v} {Q : Type w} {R : Q → Type x} {C : Type y}
  {B : C → Type x}

/-- A program that sends requests to a store and asks for rules. The reply to a request `q` has the
type `R q`, and the reply of a rule `c` has the type `B c`. -/
abbrev RuleSystem.Program (R : Q → Type x) (B : C → Type x) (A : Type z) :=
  Computation (Q ⊕ C) (Sum.elim R B) A

/-- Rules over a store of occurrences. The condition of a rule is a program that sends requests to
the store and asks for rules of the same system. A rule `c` with the answer `b` of its condition
does one of the steps that `firing c b` allows, and this answer is the reply to whoever asked for the
rule. -/
structure RuleSystem (O : Type u) (L : Type v) {Q : Type w} (R : Q → Type x) {C : Type y}
    (B : C → Type x) where
  store : StoreHandler O L R
  condition : ∀ c, RuleSystem.Program R B (B c)
  firing : ∀ c, B c → Commit O L → Prop

namespace RuleSystem

variable (S : RuleSystem O L R B)

/-- Send a request to the store, and go on with its reply. -/
abbrev send {A : Type z} (q : Q) (k : R q → Program R B A) : Program R B A :=
  perform (Response := Sum.elim R B) (.inl q) k

/-- Ask for a rule, and go on with the answer that it fired with. -/
abbrev call {A : Type z} (c : C) (k : B c → Program R B A) : Program R B A :=
  perform (Response := Sum.elim R B) (.inr c) k

/-- What can happen: a request gets its reply, or a rule fires with an answer of its condition and does
a step. -/
abbrev Event (O : Type u) (L : Type v) (R : Q → Type x) (B : C → Type x) :=
  (Σ q, R q) ⊕ (Σ c, B c × Commit O L)

/-- The step on the store that comes with an event. -/
def step : Event O L R B → Commit O L :=
  Sum.elim (fun e => S.store.step e.1 e.2) fun e => e.2.2

/-- The steps of a flat path, in their order. -/
def steps (xs : List (Event O L R B)) : List (Commit O L) := xs.map S.step

/-- What an answer on a flat path rests on: the composite of the steps. -/
def rule (xs : List (Event O L R B)) : Commit O L := composite S.store.label (S.steps xs)

omit [DecidableEq O] in
@[simp] theorem steps_nil : S.steps [] = [] := rfl

omit [DecidableEq O] in
@[simp] theorem steps_cons (e : Event O L R B) (xs : List (Event O L R B)) :
    S.steps (e :: xs) = S.step e :: S.steps xs := rfl

omit [DecidableEq O] in
@[simp] theorem steps_append (xs ys : List (Event O L R B)) :
    S.steps (xs ++ ys) = S.steps xs ++ S.steps ys := List.map_append

/-- **The flat paths of a program.** The path of a rule that is asked for is the path of its
condition followed by its own firing. No store is involved. -/
inductive Unfolds : ∀ {A : Type x}, Program R B A → List (Event O L R B) → A → Prop
  | done {A : Type x} (a : A) : Unfolds (pure a) [] a
  | reply {A : Type x} {q : Q} {k : R q → Program R B A} {xs : List (Event O L R B)} {a : A}
      (r : R q) : S.store.allow q r → Unfolds (k r) xs a →
        Unfolds (send q k) (.inl ⟨q, r⟩ :: xs) a
  | rule {A : Type x} {c : C} {k : B c → Program R B A} {ys xs : List (Event O L R B)} {a : A}
      (b : B c) {f : Commit O L} : S.firing c b f → Unfolds (S.condition c) ys b →
        Unfolds (k b) xs a → Unfolds (call c k) (ys ++ .inr ⟨c, b, f⟩ :: xs) a

/-- **Nested execution**, from one store to another. When a rule is asked for, its condition runs
to an answer, the rule fires where this has led, and the program goes on from there. The list says
what has happened. -/
inductive Evaluates : ∀ {A : Type x}, Finset O → Program R B A → List (Event O L R B) → A →
    Finset O → Prop
  | done {A : Type x} (store : Finset O) (a : A) : Evaluates store (pure a) [] a store
  | reply {A : Type x} {store after : Finset O} {q : Q} {k : R q → Program R B A}
      {xs : List (Event O L R B)} {a : A} (r : R q) :
      S.store.allow q r → Enabled S.store.label store (S.store.step q r) →
        Evaluates (fire store (S.store.step q r)) (k r) xs a after →
        Evaluates store (send q k) (.inl ⟨q, r⟩ :: xs) a after
  | rule {A : Type x} {store middle after : Finset O} {c : C} {k : B c → Program R B A}
      {ys xs : List (Event O L R B)} {a : A} (b : B c) {f : Commit O L} : S.firing c b f →
        Evaluates store (S.condition c) ys b middle → Enabled S.store.label middle f →
        Evaluates (fire middle f) (k b) xs a after →
        Evaluates store (call c k) (ys ++ .inr ⟨c, b, f⟩ :: xs) a after

variable {S} {A : Type x} {store after : Finset O} {p : Program R B A} {xs ys : List (Event O L R B)}
  {a b : A}

/-- **Nested and flat execution are the same**, whatever the depth. A program runs from one store to
another, with the rules that it asks for, exactly when the events of a flat path are enabled one
after the other and lead there. -/
theorem evaluates_iff : S.Evaluates store p xs a after ↔
    S.Unfolds p xs a ∧ Executable S.store.label store (S.steps xs) ∧
      fireList store (S.steps xs) = after := by
  constructor
  · intro run
    induction run with
    | done store a => exact ⟨.done a, .nil _, rfl⟩
    | reply r allowed enabled _ ih =>
      exact ⟨.reply r allowed ih.1, .cons enabled ih.2.1, ih.2.2⟩
    | rule b allowed _ enabled _ here later =>
      obtain ⟨found, executable, rfl⟩ := here
      obtain ⟨found', executable', rfl⟩ := later
      refine ⟨.rule b allowed found found', ?_, ?_⟩
      · rw [steps_append, executable_append_iff]
        exact ⟨executable, .cons enabled executable'⟩
      · rw [steps_append, fireList_append]
        rfl
  · rintro ⟨found, executable, rfl⟩
    induction found generalizing store with
    | done a => exact .done _ a
    | reply r allowed _ ih =>
      obtain ⟨enabled, rest⟩ := executable_cons_iff.mp executable
      exact .reply r allowed enabled (ih rest)
    | rule b allowed _ _ here later =>
      rw [steps_append] at executable ⊢
      obtain ⟨first, second⟩ := executable_append_iff.mp executable
      obtain ⟨enabled, rest⟩ := executable_cons_iff.mp second
      rw [fireList_append]
      exact .rule b allowed (here first) enabled (later rest)

omit [DecidableEq O] in
/-- **A flat path determines the answer.** Of two paths of one program neither goes on where the
other one has ended, so nobody has to mark where the path of a rule that was asked for ends. -/
theorem Unfolds.determined {us vs : List (Event O L R B)} (first : S.Unfolds p xs a)
    (second : S.Unfolds p ys b) (same : xs ++ us = ys ++ vs) : xs = ys ∧ a = b := by
  induction first generalizing ys us vs with
  | done a => cases second; exact ⟨rfl, rfl⟩
  | reply r _ _ ih =>
    cases second with
    | reply s _ rest =>
      simp only [List.cons_append, List.cons.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
        true_and] at same
      obtain ⟨rfl, same⟩ := same
      obtain ⟨rfl, rfl⟩ := ih rest same
      exact ⟨rfl, rfl⟩
  | rule b _ _ _ here later =>
    cases second with
    | rule d _ condition rest =>
      rw [List.append_assoc, List.append_assoc] at same
      obtain ⟨rfl, rfl⟩ := here condition same
      have tail := List.append_cancel_left same
      simp only [List.cons_append, List.cons.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
        Prod.mk.injEq, true_and] at tail
      obtain ⟨rfl, tail⟩ := tail
      obtain ⟨rfl, rfl⟩ := later rest tail
      exact ⟨rfl, rfl⟩

/-! ## One step of one rule -/

/-- A rule fires: its condition runs to an answer, with everything that it asks for, and then a step
of the rule for this answer follows. The list ends with this firing. -/
def Fires (S : RuleSystem O L R B) (store : Finset O) (c : C) (xs : List (Event O L R B)) (b : B c)
    (after : Finset O) : Prop :=
  ∃ ys middle f, xs = ys ++ [.inr ⟨c, b, f⟩] ∧ S.firing c b f ∧
    S.Evaluates store (S.condition c) ys b middle ∧ Enabled S.store.label middle f ∧
    fire middle f = after

/-- **A rule with rules in its condition is one step of one rule.** A nested execution that only
makes new identities is a step of the composite of its flat path, and each step of such a composite
is a nested execution. -/
theorem fires_iff {c : C} {b : B c} :
    S.Fires store c xs b after ∧ GloballyFresh store (S.steps xs) ↔
      (∃ ys f, xs = ys ++ [.inr ⟨c, b, f⟩] ∧ S.firing c b f ∧ S.Unfolds (S.condition c) ys b) ∧
        (NeverReused (S.steps xs) ∧ Disjoint (spentOf (S.steps xs)) store) ∧
        Enabled S.store.label store (S.rule xs) ∧ fire store (S.rule xs) = after := by
  have flat : S.Fires store c xs b after ↔
      (∃ ys f, xs = ys ++ [.inr ⟨c, b, f⟩] ∧ S.firing c b f ∧ S.Unfolds (S.condition c) ys b) ∧
        Executable S.store.label store (S.steps xs) ∧ fireList store (S.steps xs) = after := by
    constructor
    · rintro ⟨ys, middle, f, rfl, allowed, run, enabled, rfl⟩
      obtain ⟨found, executable, rfl⟩ := evaluates_iff.mp run
      rw [steps_append, executable_append_iff, fireList_append]
      exact ⟨⟨ys, f, rfl, allowed, found⟩, ⟨executable, .cons enabled (.nil _)⟩, rfl⟩
    · rintro ⟨⟨ys, f, rfl, allowed, found⟩, executable, rfl⟩
      rw [steps_append] at executable ⊢
      obtain ⟨first, second⟩ := executable_append_iff.mp executable
      rw [fireList_append]
      exact ⟨ys, _, f, rfl, allowed, evaluates_iff.mpr ⟨found, first, rfl⟩,
        (executable_cons_iff.mp second).1, rfl⟩
  rw [flat, and_assoc, and_right_comm, executable_fresh_iff]
  constructor
  · rintro ⟨found, ⟨h, spent, enabled⟩, rfl⟩
    exact ⟨found, ⟨h, spent⟩, enabled,
      fire_composite ((enabled_composite_iff h spent).mp enabled)⟩
  · rintro ⟨found, ⟨h, spent⟩, enabled, rfl⟩
    exact ⟨found, ⟨h, spent, enabled⟩,
      (fire_composite ((enabled_composite_iff h spent).mp enabled)).symm⟩

/-! ## Replay and commit -/

/-- **Replay.** A program ran with fresh identities, with all rules that it asked for. At another
store the same events happen again exactly when their composite is enabled there and none of their
spent identities is there, and the answer is the same. -/
theorem replay {other after' : Finset O} (ran : S.Evaluates store p xs a after)
    (fresh : GloballyFresh store (S.steps xs)) :
    S.Evaluates other p xs b after' ↔
      a = b ∧ Disjoint (spentOf (S.steps xs)) other ∧ Enabled S.store.label other (S.rule xs) ∧
        fire other (S.rule xs) = after' := by
  obtain ⟨found, executable, _⟩ := evaluates_iff.mp ran
  rw [evaluates_iff, rule, ← and_assoc (b := Enabled _ _ _),
    ← executable_iff (neverReused_of_executable executable fresh)]
  constructor
  · rintro ⟨again, executable, rfl⟩
    exact ⟨(found.determined (us := []) (vs := []) again rfl).2, executable,
      fire_composite executable⟩
  · rintro ⟨rfl, executable, rfl⟩
    exact ⟨found, executable, (fire_composite executable).symm⟩

/-- **An answer at the commit.** What happened on the way to the answer, in the program itself and
in the rules that it asked for, happened among the steps of others. There is exactly one store from
which all this leads to the present one without the others, if and only if what it borrowed is found
as it was and what it made is there. -/
theorem existsUnique_evaluates_iff {start : Finset O} {run : List (Commit O L)}
    (found : S.Unfolds p xs a) (ran : Executable S.store.label start run)
    (fresh : GloballyFresh start run) (part : (S.steps xs).Sublist run) :
    (∃! before, S.Evaluates before p xs a (fireList start run)) ↔
      Enabled S.store.label (fireList start run) ((S.rule xs).loans S.store.label) ∧
        (S.rule xs).made ⊆ fireList start run := by
  rw [rule, ← existsUnique_start_iff_loans ran fresh part]
  refine existsUnique_congr fun before => ?_
  rw [evaluates_iff, and_iff_right found]

end RuleSystem

/-! ## Controls -/

namespace Controls

open Commit

/-- Atoms `0` and `1`. The rule `true` takes an atom `n` that it was shown and makes `n + 10`. The
rule `false` asks for the rule `true`, and then keeps what that one has made and makes `n + 20`. -/
def twoRules : RuleSystem ℕ ℕ (fun _ : Unit => ℕ) (fun _ : Bool => ℕ) where
  store := ⟨id, fun _ n => n < 2, fun _ n => keepOne n⟩
  condition
    | true => RuleSystem.send () pure
    | false => RuleSystem.call true pure
  firing
    | true, n, f => f = ⟨{n}, ∅, {n + 10}, []⟩
    | false, n, f => f = ⟨∅, {n + 10}, {n + 20}, []⟩

/-- What happens when the rule `false` fires for the atom `n`. -/
def nestedPath (n : ℕ) :
    List (RuleSystem.Event ℕ ℕ (fun _ : Unit => ℕ) (fun _ : Bool => ℕ)) :=
  [.inl ⟨(), n⟩, .inr ⟨true, n, ⟨{n}, ∅, {n + 10}, []⟩⟩, .inr ⟨false, n, ⟨∅, {n + 10}, {n + 20}, []⟩⟩]

theorem nestedPath_unfolds (n : ℕ) (small : n < 2) :
    twoRules.Unfolds (RuleSystem.call false pure) (nestedPath n) n := by
  refine .rule (S := twoRules) (ys := [.inl ⟨(), n⟩, .inr ⟨true, n, _⟩]) (xs := []) n rfl ?_
    (.done n)
  refine .rule (S := twoRules) (ys := [.inl ⟨(), n⟩]) (xs := []) n rfl ?_ (.done n)
  exact .reply (S := twoRules) n small (.done n)

/-- The rule of the nested firing: it takes the atom `n` and makes two others. That it was shown the
atom before, and looked at what the inner rule had made, is no condition of its own. -/
theorem nestedPath_rule :
    (twoRules.rule (nestedPath 0)).taken = {0} ∧ (twoRules.rule (nestedPath 0)).kept = ∅ ∧
      (twoRules.rule (nestedPath 0)).made = {10, 20} := by
  decide

/-- **Two nested firings over two atoms, step by step in turn.** Both stay good: at the end each of
them finds what it borrowed, and what it made is there. -/
theorem two_nested_firings :
    let run := [keepOne 0, keepOne 1, ⟨{0}, ∅, {10}, []⟩, ⟨{1}, ∅, {11}, []⟩,
      ⟨∅, {10}, {20}, []⟩, (⟨∅, {11}, {21}, []⟩ : Commit ℕ ℕ)]
    Executable id {0, 1} run ∧ (∀ n < 2, (twoRules.steps (nestedPath n)).Sublist run) ∧
      ∀ n < 2, Enabled id (fireList {0, 1} run) ((twoRules.rule (nestedPath n)).loans id) ∧
        (twoRules.rule (nestedPath n)).made ⊆ fireList {0, 1} run := by
  refine ⟨by decide, fun n small => ?_, fun n small => ?_⟩
  · interval_cases n
    · exact .cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ .slnil)))))
    · exact .cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil)))))
  · interval_cases n <;> decide

/-- A rule that asks for itself. It takes an atom below `10` and asks for itself again, until it sees
that there is none. Then it fires, once for each time that it was asked for, and makes a mark, which
is a new occurrence from `10` on. The answer is always the same. -/
def recursiveRule : RuleSystem ℕ ℕ (fun _ : Unit => Option ℕ) (fun _ : Unit => Unit) where
  store := {
    label := id
    allow := fun _ r => ∀ n ∈ r, n < 10
    step := fun
      | _, some n => takeOne n
      | _, none => ⟨∅, ∅, ∅, [⟨fun n => decide (n < 10), ∅⟩]⟩ }
  condition _ := RuleSystem.send () fun
    | some _ => RuleSystem.call () pure
    | none => pure ()
  firing _ _ f := ∃ mark, 10 ≤ mark ∧ f = makeOne mark

/-- What happens in the store `{0, 1}` when the rule is asked for. -/
def recursivePath :
    List (RuleSystem.Event ℕ ℕ (fun _ : Unit => Option ℕ) (fun _ : Unit => Unit)) :=
  [.inl ⟨(), some 0⟩, .inl ⟨(), some 1⟩, .inl ⟨(), none⟩, .inr ⟨(), (), makeOne 10⟩,
    .inr ⟨(), (), makeOne 11⟩, .inr ⟨(), (), makeOne 12⟩]

/-- **A rule can fire again and again with the same answer**, and make something each time. All this is
one step of one rule: it takes both atoms, sees that there is no other, and makes three marks. -/
theorem recursive_firings :
    recursiveRule.Unfolds (RuleSystem.call () pure) recursivePath () ∧
      Executable id {0, 1} (recursiveRule.steps recursivePath) ∧
      GloballyFresh {0, 1} (recursiveRule.steps recursivePath) ∧
      (recursiveRule.rule recursivePath).taken = {0, 1} ∧
      (recursiveRule.rule recursivePath).made = {10, 11, 12} := by
  refine ⟨?_, by decide, by unfold GloballyFresh; decide, by decide, by decide⟩
  refine .rule (S := recursiveRule) (ys := [.inl ⟨(), some 0⟩, .inl ⟨(), some 1⟩, .inl ⟨(), none⟩,
    .inr ⟨(), (), makeOne 10⟩, .inr ⟨(), (), makeOne 11⟩]) (xs := []) () ⟨12, by decide, rfl⟩
    (.reply (S := recursiveRule) (some 0) (by simp [recursiveRule]) ?_) (.done ())
  refine .rule (S := recursiveRule) (ys := [.inl ⟨(), some 1⟩, .inl ⟨(), none⟩,
    .inr ⟨(), (), makeOne 10⟩]) (xs := []) () ⟨11, by decide, rfl⟩
    (.reply (S := recursiveRule) (some 1) (by simp [recursiveRule]) ?_) (.done ())
  exact .rule (S := recursiveRule) (ys := [.inl ⟨(), none⟩]) (xs := []) () ⟨10, by decide, rfl⟩
    (.reply (S := recursiveRule) none (by simp [recursiveRule]) (.done ())) (.done ())

omit [DecidableEq O] in
/-- **One step can fire only once**, if it makes something: a run that repeats it makes an identity
for the second time. So a rule with one step for each answer could not do what `recursiveRule`
does. -/
theorem one_step_fires_once {store : Finset O} {f : Commit O L}
    {before between after : List (Commit O L)} (makes : f.made ≠ ∅) :
    ¬ GloballyFresh store (before ++ f :: (between ++ f :: after)) := by
  intro fresh
  have twice := (List.pairwise_cons.mp (List.pairwise_append.mp fresh.2).2.1).1 f (by simp)
  exact makes (Finset.disjoint_self_iff_empty _ |>.mp twice)

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
