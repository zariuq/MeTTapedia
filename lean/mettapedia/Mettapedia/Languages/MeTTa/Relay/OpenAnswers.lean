module

public import Mettapedia.Languages.MeTTa.Relay.AllResults
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

/-!
# Answers with open conditions

By need under laws (`ByNeed`), a new question gets any reply that still leaves a lawful world. No solver can test
that in general. What it has is a look at the replies known so far that says "impossible" or "perhaps". This file says what
such a solver has to keep to, and what its answers are worth.

**Its one duty is to be careful** (`Careful`): what is possible it never excludes. It may let through what is
impossible. So an answer that it lets through (`OpenAnswer`) comes with a condition: that a lawful world goes on from the
replies that were looked at.

* **`openAnswer_iff`**: the answers of any careful solver whose condition can be met are the answers by need, with
  the same reasons. How much a solver finds out, and in which order, changes nothing about them; it only changes how many
  other answers come along whose condition can't be met.
* **`no_answer`**: if it leaves no answer, no lawful world has one.
* `Careful.both`: two solvers, each with laws of its own, are careful together for all of these laws. Together they need
  not find out what follows only from both; that stays in the condition.
* `settled`: a solver that decides once the questions of a set have their replies gives only right answers to a program that
  has asked them. There the condition is closed.

So an answer has to carry its open condition. Without it, it can be wrong: `Controls.wrong_without_condition`. Three guests
take three chairs, no two the same, and two of them want one of the first two. A solver that looks at each pair by itself
lets the third guest have the first chair. That this is impossible follows from all laws together.

## What is assumed

Programs end, as in `AllResults`. Nothing is said about how a solver finds out what it knows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.AllResults

open Handler

variable {Q A : Type} {R : Q → Type} [DecidableEq Q]
variable {law law' : Set (∀ q, R q)} {maybe maybe' : Known R → Prop} {p : Program Q R A} {known after : Known R} {a : A}

omit [DecidableEq Q] in
/-- **What a solver has to keep to**: it never excludes what is possible. -/
def Careful (law : Set (∀ q, R q)) (maybe : Known R → Prop) : Prop := ∀ known, Possible law known → maybe known

/-- An answer that a solver lets through, with the replies known before and after. A question that was asked before gets the
same reply again, a new one any reply with which the solver says "perhaps". -/
def OpenAnswer (maybe : Known R → Prop) : Program Q R A → Known R → A → Known R → Prop
  | .ret a, known, b, after => b = a ∧ after = known
  | .fail, _, _, _ => False
  | .choose p q, known, b, after => OpenAnswer maybe p known b after ∨ OpenAnswer maybe q known b after
  | .ask q k, known, b, after => ∃ r, (∀ s, known q = some s → s = r) ∧
      maybe (learn known q r) ∧ OpenAnswer maybe (k r) (learn known q r) b after

theorem OpenAnswer.grows (run : OpenAnswer maybe p known a after) {w : ∀ q, R q} (goes : Extends after w) :
    Extends known w := by
  induction p generalizing known with
  | ret b => exact run.2 ▸ goes
  | fail => exact run.elim
  | choose p q ip iq => exact run.elim (ip ·) (iq ·)
  | ask q k ih =>
    obtain ⟨r,same,_,rest⟩ := run
    exact ((extends_learn same).mp (ih r rest)).2

/-- **Every careful solver is right, up to its open conditions.** Its answers whose condition can be met are the answers by
need, with the same reasons. -/
theorem openAnswer_iff (careful : Careful law maybe) :
    OpenAnswer maybe p known a after ∧ Possible law after ↔ ByNeed law p known a after ∧ Possible law known := by
  constructor
  · rintro ⟨run,still⟩
    refine ⟨?_,still.imp fun w h => ⟨h.1,run.grows h.2⟩⟩
    induction p generalizing known with
    | ret | fail => exact run
    | choose p q ip iq => exact run.imp ip iq
    | ask q k ih =>
      obtain ⟨r,same,_,rest⟩ := run
      exact ⟨r,same,still.imp fun w h => ⟨h.1,rest.grows h.2⟩,ih r rest⟩
  · rintro ⟨run,start⟩
    refine ⟨?_,run.possible start⟩
    clear start
    induction p generalizing known with
    | ret | fail => exact run
    | choose p q ip iq => exact run.imp ip iq
    | ask q k ih =>
      obtain ⟨r,same,left,rest⟩ := run
      exact ⟨r,same,careful _ left,ih r rest⟩

/-- **A "no" is right**: if a careful solver leaves no answer, no lawful world has one. -/
theorem no_answer (careful : Careful law maybe) (nothing : ∀ b after, ¬ OpenAnswer maybe p known b after) :
    ∀ w ∈ law, Extends known w → ∀ b, Verdict.ok b ∉ observe (fixed w) p := by
  intro w lawful goes b hit
  obtain ⟨after,run,_⟩ := byNeed_of_world lawful goes hit
  exact nothing b after ((openAnswer_iff careful).mpr ⟨run,w,lawful,goes⟩).1

omit [DecidableEq Q] in
/-- **Two solvers side by side** are careful for the laws of both. -/
theorem Careful.both (one : Careful law maybe) (two : Careful law' maybe') :
    Careful (law ∩ law') fun known => maybe known ∧ maybe' known := fun known ⟨w,lawful,goes⟩ =>
  ⟨one known ⟨w,lawful.1,goes⟩,two known ⟨w,lawful.2,goes⟩⟩

/-- **Where the condition is closed.** The solver decides once the questions of `S` have their replies, and the program has
asked them. Then what it lets through is an answer in a lawful world. -/
theorem settled (careful : Careful law maybe) {S : Set Q}
    (decides : ∀ known, (∀ q ∈ S, known q ≠ none) → maybe known → Possible law known)
    (run : OpenAnswer maybe p known a after) (asked : ∀ q ∈ S, after q ≠ none) (checked : maybe after) :
    ∃ w ∈ law, Extends known w ∧ Verdict.ok a ∈ observe (fixed w) p := by
  obtain ⟨exact_,start⟩ := (openAnswer_iff careful).mp ⟨run,decides after asked checked⟩
  exact (byNeed_iff start).mp ⟨after,exact_⟩

namespace Controls

/-- Three guests, `0`, `1` and `2`, take three chairs, no two the same; `0` and `1` want one of the first two. -/
def seats : Set (∀ _ : Fin 3, Fin 3) := {w | (∀ i j, i < j → w i ≠ w j) ∧ w 0 < 2 ∧ w 1 < 2}

/-- A solver that looks at each law by itself. -/
def oneByOne (known : Known fun _ : Fin 3 => Fin 3) : Prop :=
  (∀ i j, i < j → ∀ r s, known i = some r → known j = some s → r ≠ s) ∧
    (∀ r, known 0 = some r → r < 2) ∧ ∀ r, known 1 = some r → r < 2

theorem oneByOne_careful : Careful seats oneByOne := by
  rintro known ⟨w,⟨apart,first,second⟩,goes⟩
  refine ⟨fun i j less r s hi hj => ?_,fun r h => goes 0 r h ▸ first,fun r h => goes 1 r h ▸ second⟩
  rw [← goes i r hi,← goes j s hj]
  exact apart i j less

/-- Where does the third guest sit? -/
def third : Program (Fin 3) (fun _ => Fin 3) (Fin 3) := .ask 2 .ret

/-- In every lawful world on the last chair, though no law speaks of this guest alone. -/
theorem third_decided : ∀ w ∈ seats, w 2 = 2 := by
  have all : ∀ w : Fin 3 → Fin 3, (∀ i j, i < j → w i ≠ w j) ∧ w 0 < 2 ∧ w 1 < 2 → w 2 = 2 := by decide
  exact fun w lawful => all w lawful

/-- The solver finds the right answer, and its condition can be met. -/
theorem right_answer : OpenAnswer oneByOne third (fun _ => none) 2 (learn (fun _ => none) 2 2) ∧
    Possible seats (learn (fun _ => none) 2 2) := by
  have lawful : Possible seats (learn (fun _ => none) 2 2) :=
    ⟨![0,1,2],by change (∀ i j, _) ∧ _; decide,by
      intro q r h
      by_cases eq : q = 2
      · subst eq
        simp only [learn,Function.update_self] at h
        exact Option.some.inj h
      · simp [learn,Function.update_of_ne eq] at h⟩
  exact ⟨⟨2,by simp,oneByOne_careful _ lawful,rfl,rfl⟩,lawful⟩

/-- **And it lets a wrong one through.** The third guest gets the first chair, and only the condition tells that this can't
be. So whoever passes on an answer has to pass on its condition. -/
theorem wrong_without_condition : ∃ after, OpenAnswer oneByOne third (fun _ => none) 0 after ∧ ¬ Possible seats after := by
  refine ⟨learn (fun _ => none) 2 0,⟨0,by simp,⟨?_,?_,?_⟩,rfl,rfl⟩,?_⟩
  · intro i j less r s hi hj
    have here : i = 2 := by
      by_contra other
      simp [learn,Function.update_of_ne other] at hi
    subst here
    exact absurd less (by fin_cases j <;> decide)
  · intro r h
    simp [learn] at h
  · intro r h
    simp [learn] at h
  · rintro ⟨w,lawful,goes⟩
    have there : w 2 = 0 := goes 2 0 (by simp [learn])
    exact absurd (there.symm.trans (third_decided w lawful)) (by decide)

end Controls

end Mettapedia.Languages.MeTTa.Relay.AllResults
