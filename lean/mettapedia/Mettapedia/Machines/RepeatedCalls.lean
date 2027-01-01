module

public import Mettapedia.GSLT.Scope.CoarsestTypedMemory
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# When an earlier answer may stand for a call

A computation is asked for its answers one after another.  A question gives an answer and what is left
of the computation, or finds it finished; it may read the world and change it.  Its caller is arbitrary:
between two questions it can look at the world and change it, and it chooses each step by what it has
seen (`Caller`).

* **An answer may stand for a call exactly when** the call gives it at once, changes nothing, and has
  nothing left whatever happens then (`stands`, `stands_iff`).
* **Several answers stand for a call exactly when** it gives them, and then nothing, whatever its caller
  does to the world between the questions (`given_iff`).  What is left of an unfinished computation can
  be replaced by the answers it would give only if nothing that happens meanwhile can change them; one
  that still has something to read cannot (`Control.no_answers_stand_while_it_reads`).
* **An answer of an earlier call stands for a later one** when the call reads the program alone and the
  program is still the same (`stands_later`).
* **The last answer does not tell how many there were** (`last_return`, `no_count_from_the_end`); an
  answer that is the first and leaves no alternatives is the only one (`only_answer_iff`).
* **What has to be kept depends on who asks**: a caller that goes on asking needs all answers to come in
  their order, one that asks once the next answer, one that asks whether there is an answer that alone
  (`mergeable_all_iff`, `mergeable_next_iff`, `mergeable_some_iff`).
* **A call with other names for its unknowns** has the renamed answers, with new names for the unknowns
  that the answer brought, when evaluation does not depend on names (`renamed_call`, `new_names`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RepeatedCalls

/-! ## Computations and their callers -/

section Callers

variable {W A R S S' : Type}

/-- A caller: it ends with a result, looks at the world and changes it, or asks for the next answer. -/
inductive Caller (W A R : Type) where
  | result (value : R)
  | act (change : W → W) (next : W → Caller W A R)
  | ask (next : Option A → Caller W A R)

/-- The result of a caller, and the world it leaves, when it asks a computation given by what a question
does at each of its stages.  `none` is a finished computation. -/
def run (question : S → W → Option (A × S) × W) : Caller W A R → Option S → W → R × W
  | .result value, _, w => (value, w)
  | .act change next, stage, w => run question (next w) stage (change w)
  | .ask next, none, w => run question (next none) none w
  | .ask next, some stage, w =>
    match question stage w with
    | (none, w') => run question (next none) none w'
    | (some (answer, rest), w') => run question (next (some answer)) (some rest) w'

/-- One answer that is known already, and no other. -/
def known : Option A → W → Option (A × Option A) × W
  | some answer, w => (some (answer, none), w)
  | none, w => (none, w)

theorem run_finished (question : S → W → Option (A × S) × W) (question' : S' → W → Option (A × S') × W)
    (caller : Caller W A R) (w : W) : run question caller none w = run question' caller none w := by
  induction caller generalizing w with
  | result => rfl
  | act change next ih => exact ih w (change w)
  | ask next ih => exact ih none w

/-- What gives no answer and changes nothing is finished. -/
theorem run_over {question : S → W → Option (A × S) × W} {rest : S}
    (nothing : ∀ w, question rest w = (none, w)) (question' : S' → W → Option (A × S') × W)
    (caller : Caller W A R) (w : W) :
    run question caller (some rest) w = run question' caller none w := by
  induction caller generalizing w with
  | result => rfl
  | act change next ih => exact ih w (change w)
  | ask next _ =>
    simp only [run, nothing]
    exact run_finished question question' (next none) w

/-- **An answer stands for the call that gives it at once, changes nothing, and has nothing left.** -/
theorem stands {question : S → W → Option (A × S) × W} {stage rest : S} {answer : A} {w : W}
    (first : question stage w = (some (answer, rest), w)) (nothing : ∀ w', question rest w' = (none, w'))
    (next : Option A → Caller W A R) :
    run question (.ask next) (some stage) w = run known (.ask next) (some (some answer)) w := by
  simp only [run, first, known]
  rw [run_over nothing known, run_over (question := known) (rest := none) (fun _ => rfl) known]

/-- **For all callers it does so in no other case.** -/
theorem stands_iff {question : S → W → Option (A × S) × W} {stage : S} {answer : A} {w : W} :
    (∀ next : Option A → Caller W A (Option A),
      run question (.ask next) (some stage) w = run known (.ask next) (some (some answer)) w) ↔
    ∃ rest, question stage w = (some (answer, rest), w) ∧ ∀ w', question rest w' = (none, w') := by
  refine ⟨fun same => ?_, fun ⟨_, first, nothing⟩ next => stands first nothing next⟩
  have once := same .result
  rcases asked : question stage w with ⟨_ | ⟨found, rest⟩, after⟩
  · simp [run, asked, known] at once
  · simp only [run, asked, known, Prod.mk.injEq, Option.some.injEq] at once
    obtain ⟨rfl, rfl⟩ := once
    refine ⟨rest, rfl, fun w' => ?_⟩
    have twice := same fun _ => .act (fun _ => w') fun _ => .ask .result
    rcases again : question rest w' with ⟨_ | ⟨other, _⟩, last⟩
    · simp only [run, asked, again, known, Prod.mk.injEq, true_and] at twice
      rw [twice]
    · simp [run, asked, again, known] at twice

/-- **An earlier answer stands for a later call** of a computation that changes nothing and reads the
program alone, if it was the only answer and the program is still the same. -/
theorem stands_later {P : Type} (program : W → P) {question : S → W → Option (A × S) × W}
    {stage rest : S} {answer : A} {earlier later : W}
    (quiet : ∀ w, (question stage w).2 = w)
    (reads : ∀ w w', program w = program w' → (question stage w).1 = (question stage w').1)
    (seen : (question stage earlier).1 = some (answer, rest)) (nothing : ∀ w, question rest w = (none, w))
    (same : program earlier = program later) (next : Option A → Caller W A R) :
    run question (.ask next) (some stage) later = run known (.ask next) (some (some answer)) later :=
  stands (Prod.ext ((reads later earlier same.symm).trans seen) (quiet later)) nothing next

/-- Answers that are known already, in their order. -/
def given : List A → W → Option (A × List A) × W
  | [], w => (none, w)
  | answer :: rest, w => (some (answer, rest), w)

/-- A stage gives these answers and then nothing, and changes nothing, in whatever world it is asked. -/
def Gives (question : S → W → Option (A × S) × W) : List A → S → Prop
  | [], stage => ∀ w, question stage w = (none, w)
  | answer :: rest, stage => ∀ w, ∃ after, question stage w = (some (answer, after), w) ∧
      Gives question rest after

/-- **Several answers stand for a computation that gives them whatever happens between the questions.** -/
theorem given_stands {question : S → W → Option (A × S) × W} (caller : Caller W A R) :
    ∀ {answers : List A} {stage : S}, Gives question answers stage → ∀ w,
      run question caller (some stage) w = run given caller (some answers) w := by
  induction caller with
  | result => exact fun _ _ => rfl
  | act change next ih => exact fun gives w => ih w gives (change w)
  | ask next ih =>
    intro answers stage gives w
    cases answers with
    | nil =>
      simp only [run, gives w, given]
      exact run_finished question given (next none) w
    | cons answer rest =>
      obtain ⟨after, first, later⟩ := gives w
      simp only [run, first, given]
      exact ih (some answer) later w

/-- **In no other case do they stand for it with every caller**, even one that has done something to the
world before it asks. -/
theorem given_iff {question : S → W → Option (A × S) × W} {answers : List A} {stage : S} :
    (∀ (caller : Caller W A (Option A)) (w : W),
      run question caller (some stage) w = run given caller (some answers) w) ↔
    Gives question answers stage := by
  refine ⟨fun same => ?_, fun gives caller w => given_stands caller gives w⟩
  induction answers generalizing stage with
  | nil =>
    intro w
    have once := same (.ask .result) w
    rcases asked : question stage w with ⟨_ | ⟨found, rest⟩, after⟩
    · simp only [run, asked, given, Prod.mk.injEq, true_and] at once
      rw [once]
    · simp [run, asked, given] at once
  | cons answer rest ih =>
    intro w
    have once := same (.ask .result) w
    rcases asked : question stage w with ⟨_ | ⟨found, after⟩, later⟩
    · simp [run, asked, given] at once
    · simp only [run, asked, given, Prod.mk.injEq, Option.some.injEq] at once
      obtain ⟨rfl, rfl⟩ := once
      refine ⟨after, rfl, ih fun caller w' => ?_⟩
      have then' := same (.ask fun _ => .act (fun _ => w') fun _ => caller) later
      simpa only [run, asked, given] using then'

end Callers

/-! ## Each condition is needed -/

namespace Control

/-- Two answers, one after the other. -/
def sides : ℕ → Unit → Option (Bool × ℕ) × Unit
  | 0, w => (some (false, 1), w)
  | 1, w => (some (true, 2), w)
  | _, w => (none, w)

/-- One answer, and a change of the world. -/
def counts : ℕ → ℕ → Option (Bool × ℕ) × ℕ
  | 0, w => (some (true, 1), w + 1)
  | _, w => (none, w)

/-- One answer, read from the world. -/
def looks : ℕ → ℕ → Option (ℕ × ℕ) × ℕ
  | 0, w => (some (w, 1), w)
  | _, w => (none, w)

/-- Neither the last of two answers nor the first stands for the call. -/
theorem no_side_stands (side : Bool) :
    ¬ ∀ next : Option Bool → Caller Unit Bool (Option Bool),
      run sides (.ask next) (some 0) () = run known (.ask next) (some (some side)) () := by
  rw [stands_iff]
  rintro ⟨rest, first, nothing⟩
  simp only [sides, Prod.mk.injEq, Option.some.injEq] at first
  obtain ⟨⟨-, rfl⟩, -⟩ := first
  simpa [sides] using nothing ()

theorem no_answer_with_an_effect_stands :
    ¬ ∀ next : Option Bool → Caller ℕ Bool (Option Bool),
      run counts (.ask next) (some 0) 0 = run known (.ask next) (some (some true)) 0 := by
  rw [stands_iff]
  rintro ⟨rest, first, -⟩
  simp [counts] at first

/-- What was read from one world does not stand for the call in another. -/
theorem no_reading_stands_elsewhere :
    ¬ ∀ next : Option ℕ → Caller ℕ ℕ (Option ℕ),
      run looks (.ask next) (some 0) 1 = run known (.ask next) (some (some 0)) 1 := by
  rw [stands_iff]
  rintro ⟨rest, first, -⟩
  simp [looks] at first

/-- One answer at once, and a second that is read from the world when it is asked for. -/
def looksLater : ℕ → ℕ → Option (ℕ × ℕ) × ℕ
  | 0, w => (some (0, 1), w)
  | 1, w => (some (w, 2), w)
  | _, w => (none, w)

/-- **No list of answers stands for a computation that still has to read**: its caller can change what it
reads before it asks again. -/
theorem no_answers_stand_while_it_reads (answers : List ℕ) :
    ¬ ∀ (caller : Caller ℕ ℕ (Option ℕ)) (w : ℕ),
      run looksLater caller (some 0) w = run given caller (some answers) w := by
  rw [given_iff]
  intro gives
  match answers with
  | [] => simpa [looksLater] using gives 0
  | [_] =>
    obtain ⟨after, first, rest⟩ := gives 0
    simp only [looksLater, Prod.mk.injEq, Option.some.injEq] at first
    obtain ⟨⟨-, rfl⟩, -⟩ := first
    simpa [looksLater] using rest 0
  | _ :: second :: _ =>
    obtain ⟨after, first, rest⟩ := gives 0
    simp only [looksLater, Prod.mk.injEq, Option.some.injEq] at first
    obtain ⟨⟨-, rfl⟩, -⟩ := first
    obtain ⟨_, zero, -⟩ := rest 0
    obtain ⟨_, one, -⟩ := rest 1
    simp only [looksLater, Prod.mk.injEq, Option.some.injEq] at zero one
    omega

/-- In the world where it was read it does. -/
theorem reading_stands_here (next : Option ℕ → Caller ℕ ℕ (Option ℕ)) :
    run looks (.ask next) (some 0) 1 = run known (.ask next) (some (some 1)) 1 :=
  stands (rest := 1) rfl (fun _ => rfl) next

end Control

/-! ## What can be seen when an answer comes back -/

section Returns

variable {A : Type}

/-- An answer that comes back, whether it is the first, and whether alternatives are left. -/
structure Return (A : Type) where
  answer : A
  first : Bool
  left : Bool

/-- The returns of a call with these answers. -/
def returnsFrom : Bool → List A → List (Return A)
  | _, [] => []
  | first, answer :: rest => ⟨answer, first, !rest.isEmpty⟩ :: returnsFrom false rest

/-- The returns of a call with these answers, from its start. -/
def returns (answers : List A) : List (Return A) := returnsFrom true answers

theorem not_first {answers : List A} {one : Return A} (later : one ∈ returnsFrom false answers) :
    one.first = false := by
  induction answers with
  | nil => simp [returnsFrom] at later
  | cons answer rest ih =>
    rcases List.mem_cons.mp later with rfl | later
    · rfl
    · exact ih later

/-- **The first answer, with no alternatives left, is the only one**, and the only one looks so. -/
theorem only_answer_iff {answers : List A} {answer : A} :
    (⟨answer, true, false⟩ : Return A) ∈ returns answers ↔ answers = [answer] := by
  cases answers with
  | nil => simp [returns, returnsFrom]
  | cons head rest =>
    constructor
    · intro come
      rcases List.mem_cons.mp come with same | later
      · simp only [Return.mk.injEq, true_and] at same
        obtain ⟨rfl, nothing⟩ := same
        have : rest = [] := by simpa using nothing.symm
        rw [this]
      · exact absurd (not_first later) (by simp)
    · rintro same
      simp only [List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp [returns, returnsFrom]

theorem last_return_from (first : Bool) (before : List A) (answer : A) :
    ∃ one ∈ returnsFrom first (before ++ [answer]), one.answer = answer ∧ one.left = false := by
  induction before generalizing first with
  | nil => exact ⟨_, List.mem_cons_self .., rfl, rfl⟩
  | cons head rest ih =>
    obtain ⟨one, come, rest⟩ := ih false
    exact ⟨one, List.mem_cons_of_mem _ come, rest⟩

/-- Whatever came before it, the last answer comes back with no alternatives left. -/
theorem last_return (before : List A) (answer : A) :
    ∃ one ∈ returns (before ++ [answer]), one.answer = answer ∧ one.left = false :=
  last_return_from true before answer

/-- **So the number of answers cannot be told from the last one** and from there being no alternatives
left. -/
theorem no_count_from_the_end [Inhabited A] :
    ¬ ∃ count : A → ℕ, ∀ answers : List A, ∀ one ∈ returns answers, one.left = false →
      count one.answer = answers.length := by
  rintro ⟨count, right⟩
  obtain ⟨one, come, same, nothing⟩ := last_return [] (default : A)
  obtain ⟨two, come', same', nothing'⟩ := last_return [default] (default : A)
  have single := right _ one come nothing
  have double := right _ two come' nothing'
  rw [same] at single
  rw [same', single] at double
  simp at double

end Returns

/-! ## What has to be kept -/

section Memory

open Mettapedia.GSLT.Scope.CoarsestTypedMemory

variable {A : Type}

/-- **A caller that goes on asking needs all answers to come, in their order.** -/
theorem mergeable_all_iff {some' other : List A} :
    Mergeable (fun (_ : List A) (_ : Unit) => True) (fun _ => List.tail)
      (fun answers (next : Option A) => answers.head? = next) some' other ↔ some' = other := by
  constructor
  · intro mergeable
    have related : ∀ n, generated (fun (_ : List A) (_ : Unit) => True) (fun _ => List.tail) some' other
        (some'.drop n) (other.drop n) := by
      intro n
      induction n with
      | zero => exact generated_base _ _ some' other
      | succ n ih =>
        have step := generated_closed (fun (_ : List A) (_ : Unit) => True) (fun _ => List.tail) some'
          other ih () trivial trivial
        simpa only [List.tail_drop] using step
    refine List.ext_getElem? fun n => ?_
    have same := (mergeable (related n) (some'.drop n).head?).mp rfl
    simpa only [List.head?_drop] using same.symm
  · rintro rfl
    exact mergeable_refl _ _ _ some'

/-- A caller that asks once needs the next answer. -/
theorem mergeable_next_iff {some' other : List A} :
    Mergeable (fun (_ : List A) (_ : Unit) => False) (fun _ => List.tail)
      (fun answers (next : Option A) => answers.head? = next) some' other ↔
      some'.head? = other.head? := by
  constructor
  · intro mergeable
    exact ((mergeable.answers _ _ _ some'.head?).mp rfl).symm
  · intro same u v related next
    have : u.head? = v.head? := generated_le (relation := fun x y : List A => x.head? = y.head?) _ _
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun _ _ _ _ never => never.elim) same related
    exact ⟨this.symm.trans, this.trans⟩

/-- A caller that asks whether there is an answer needs that alone. -/
theorem mergeable_some_iff {some' other : List A} :
    Mergeable (fun (_ : List A) (_ : Unit) => False) (fun _ => List.tail)
      (fun answers (_ : Unit) => answers ≠ []) some' other ↔ (some' = [] ↔ other = []) := by
  constructor
  · intro mergeable
    exact not_iff_not.mp (mergeable.answers _ _ _ ())
  · intro same u v related _
    have : u = [] ↔ v = [] := generated_le (relation := fun x y : List A => x = [] ↔ y = []) _ _
      ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ (fun _ _ _ _ never => never.elim) same related
    exact not_iff_not.mpr this

/-- The three callers keep strictly less, one after the other. -/
theorem kept_strictly :
    ([false, true].head? = [false].head? ∧ [false, true] ≠ [false]) ∧
      (([false] = ([] : List Bool) ↔ [true] = ([] : List Bool)) ∧ [false].head? ≠ [true].head?) := by
  decide

end Memory

/-! ## Calls that differ in the names of their unknowns -/

section Names

variable {N T : Type} [MulAction (Equiv.Perm N) T]

/-- A renaming acts on a term through the names in it. -/
def ActsThrough (names : T → Finset N) : Prop :=
  ∀ (π other : Equiv.Perm N) (term : T), (∀ n ∈ names term, π n = other n) →
    π • term = other • term

/-- Evaluation does not depend on which names a call has: a renamed call has the renamed answers. -/
def Equivariant (gives : T → T → Prop) : Prop :=
  ∀ (π : Equiv.Perm N) (call answer : T), gives call answer →
    gives (π • call) (π • answer)

/-- **An answer of one call is one of a renamed call**, under any renaming that agrees with the call's on
the names of the call. -/
theorem renamed_call {names : T → Finset N} (acts : ActsThrough names) {gives : T → T → Prop}
    (even : Equivariant (N := N) gives) {call answer : T} (seen : gives call answer)
    (π delivery : Equiv.Perm N) (agree : ∀ n ∈ names call, delivery n = π n) :
    gives (π • call) (delivery • answer) := by
  rw [← acts delivery π call agree]
  exact even delivery call answer seen

/-- **The unknowns that the answer brought can take names that nobody has**: with names enough, some
renaming agrees with a given one on the old names and avoids finitely many others on the new ones. -/
theorem new_names [Infinite N] [DecidableEq N] (π : Equiv.Perm N) (old new taken : Finset N)
    (apart : Disjoint old new) :
    ∃ delivery : Equiv.Perm N, (∀ n ∈ old, delivery n = π n) ∧ ∀ n ∈ new, delivery n ∉ taken := by
  induction new using Finset.induction_on with
  | empty => exact ⟨π, fun _ _ => rfl, by simp⟩
  | insert x new absent ih =>
    obtain ⟨delivery, agree, free⟩ := ih (Finset.disjoint_of_subset_right (Finset.subset_insert x new) apart)
    obtain ⟨m, unused⟩ := Infinite.exists_notMem_finset (taken ∪ (old ∪ new).image delivery)
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at unused
    have elsewhere : ∀ n ∈ old ∪ new, n ≠ x → (Equiv.swap (delivery x) m * delivery) n = delivery n := by
      intro n among different
      rw [Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne (fun same => different (delivery.injective same))
        (fun same => unused.2 n (Finset.mem_union.mp among) same)
    have apart_x : x ∉ old := fun inside =>
      Finset.disjoint_left.mp apart inside (Finset.mem_insert_self x new)
    refine ⟨Equiv.swap (delivery x) m * delivery, fun n inside => ?_, fun n inside => ?_⟩
    · rw [elsewhere n (Finset.mem_union_left _ inside) (fun same => apart_x (same ▸ inside))]
      exact agree n inside
    · rcases Finset.mem_insert.mp inside with rfl | inside
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact unused.1
      · rw [elsewhere n (Finset.mem_union_right _ inside) (fun same => absent (same ▸ inside))]
        exact free n inside

namespace Control

/-- Which of two unknowns is the smaller depends on their names. -/
def smaller (call answer : ℕ × ℕ) : Prop :=
  answer = if call.1 < call.2 then (call.1, call.1) else (call.2, call.2)

/-- Whether two unknowns are the same does not. -/
def same (call answer : ℕ × ℕ) : Prop :=
  call.1 = call.2 ∧ answer = call

theorem smaller_not_equivariant : ¬ Equivariant (N := ℕ) smaller := by
  intro even
  have swapped := even (Equiv.swap 0 1) (0, 1) (0, 0) (by simp [smaller])
  simp [smaller] at swapped

theorem same_equivariant : Equivariant (N := ℕ) same := by
  rintro π ⟨x, y⟩ answer ⟨equal, rfl⟩
  exact ⟨congrArg π equal, rfl⟩

end Control

end Names

end Mettapedia.Machines.RepeatedCalls
