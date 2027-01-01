module

public import Mettapedia.Machines.MixedExecution.InStages
public import Mettapedia.Machines.MixedExecution.Scripts

/-!
# Applications in stages: what goes wrong without the conditions

A function has an equation with three operands. `(((f 1) 2) 3)` is written in three stages, and it is decided on
the way whether `f` with two operands has enough. Something adds an equation with two operands. Where may this
happen, if the direct way asks only once?

**Where nothing is wrong:**

* `two_stages_are_free`: with two stages, anywhere.
* `last_stage_is_free`: in the last stage, if every operand has one answer. `last_stage_by_the_theorem` has this
  from the general theorem.

**Where the two differ:**

* `in_a_middle_stage`, and also **`in_the_first_stage`**: it is decided after both of them have run;
* **`in_the_last_stage_with_two_answers`**: an operand of an earlier stage has a second answer, and with it all is
  decided again;
* `by_the_caller_between_two_answers`, `by_the_body_between_two_answers`: in the same way anybody who runs between
  the two answers;
* `the_equation_is_gone`: an equation is removed. The written way stops there, and the next operand does not run.

**What must not be done at the end:**

* `last_decision_at_the_entry`: whether all operands together are enough has to be asked when they have run.
* `written_text_again`: if they are not enough any more, only this decision is left to be made. Whoever does the
  application again as it is written decides the first stage in another program.

In all of these cases it is right to ask again after each stage (`again` in the theorems).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.InStages.Controls

/-- Values: numbers, and what `f` makes of its operands. -/
inductive Val where
  | num (n : ℕ)
  | nil
  | cons (a b : Val)
  /-- The answer of a call. -/
  | made (operands : Val)
  /-- `f` with too few operands. -/
  | few (operands : Val)
  /-- An answer is applied to one more operand. -/
  | applied (answer operand : Val)
  deriving DecidableEq

/-- Operands as one value. -/
def Val.of (values : List Val) : Val := values.foldr .cons .nil

/-- And back. -/
def Val.list : Val → List Val
  | .cons a b => a :: b.list
  | _ => []

theorem Val.list_of (values : List Val) : (Val.of values).list = values := by
  induction values with
  | nil => rfl
  | cons a values ih => exact congrArg (a :: ·) ih

/-- What others see: an equation of `f` with so many operands is added or removed, or a number is printed. -/
inductive Change where
  | adds (width : ℕ)
  | removes (width : ℕ)
  | prints (n : ℕ)
  deriving DecidableEq

/-- The widths of the equations of `f`, if they were `start` in the beginning. -/
def widthsAfter (start : List ℕ) (past : List Change) : List ℕ :=
  past.foldl (fun widths change => match change with
    | .adds n => n :: widths
    | .removes n => widths.filter (· ≠ n)
    | .prints _ => widths) start

/-- One function, which begins with equations of the widths `start`. -/
def functions (start : List ℕ) : Functions Unit Val Change where
  reading past _ n := RegisteredArity.reference true (widthsAfter start past) n
  partialOf _ values := .few (.of values)
  parts
    | .few operands => some ((), operands.list)
    | _ => none
  parts_partialOf _ values := by simp only [Val.list_of]

/-- The other goals. -/
inductive Other where
  /-- Changes, one after the other, and then a value. -/
  | gives (changes : List Change) (v : Val)
  /-- Two answers. -/
  | either (v w : Val)

/-- What waits, besides operands and stages. -/
inductive Waiting where
  /-- The caller changes something after each answer. -/
  | changes (e : Change)
  /-- The answer of a call waits for its operand. -/
  | applies (answer : Val)

abbrev ATask := Task Waiting Other Unit Val Empty Empty Change Unit

/-- What a call answers. -/
def answers (values : List Val) : ATask := .answer (.made (.of values))

/-- The rest of the program. `body` is what a call of `f` does. -/
def rest (body : List Val → ATask) :
    Program (Goal Other Unit Val) (Waits Waiting Other Unit Val) Empty Empty Val Change Unit where
  ask _ s := s.elim
  answered b _ := b.elim
  ended b := b.elim
  raised b _ := b.elim
  after
    | .other (.changes e), a => .shows e (.answer a)
    | .other (.applies a), v => .answer (.applied a v)
    | .stage [g], a => .andThen (.call (g [a])) (.other (.applies a))
    | _, _ => .ends
  general _
    | .other (.gives changes v) => changes.foldr .shows (.answer v)
    | .other (.either v w) => .either (.answer v) (.answer w)
    | .called _ values => body values
    | _ => .raises ()
  native _ _ := none

/-- How the applications are done. -/
inductive Way where
  | written
  | once
  | again

def Way.shortcut : Way → Option Shortcut
  | .written => none
  | .once => some .once
  | .again => some .again

/-- **What is seen in the end**, and the error, if there is one. -/
def seen (start : List ℕ) (body : List Val → ATask) (way : Way) (w : ATask) :
    List (Shown Val Change) × Option Unit :=
  let P := program (functions start) (rest body) fun _ _ _ => way.shortcut
  let c := last (P.machine P.natively) 80 w.start
  (c.shown, c.error)

/-- An operand that is a number. -/
abbrev is (n : ℕ) : Operand Other Unit Val := fun _ => .other (.gives [] (.num n))
/-- One that changes something before. -/
abbrev after (changes : List Change) (n : ℕ) : Operand Other Unit Val := fun _ => .other (.gives changes (.num n))
/-- One with two answers. -/
abbrev both (m n : ℕ) : Operand Other Unit Val := fun _ => .other (.either (.num m) (.num n))

/-- `f`, applied in stages. -/
abbrev stages (first : List (Operand Other Unit Val)) (later : List (List (Operand Other Unit Val))) : ATask :=
  .call (.inStages () first later)

/-- The answer of `(f n …)`. -/
abbrev call (ns : List ℕ) : Val := .made (.of (ns.map .num))

/-! ## Where nothing is wrong -/

/-- **Two stages.** The first operand adds an equation with one operand. The first stage has been decided before, so
`f` is called with both. -/
theorem two_stages_are_free (way : Way) :
    seen [2] answers way (stages [after [.adds 1] 1] [[is 2]]) =
      ([.effect (.adds 1), .answer (call [1, 2])], none) := by
  cases way <;> decide +kernel

/-- **The last stage.** Its operand adds an equation with two operands. Nothing is decided any more but the call. -/
theorem last_stage_is_free (way : Way) :
    seen [3] answers way (stages [is 1] [[is 2], [after [.adds 2] 3]]) =
      ([.effect (.adds 2), .answer (call [1, 2, 3])], none) := by
  cases way <;> decide +kernel

/-- **An operand with two answers in the last stage** is harmless, even if the caller adds the equation in between. -/
theorem two_answers_in_the_last_stage (way : Way) :
    seen [3] answers way (.andThen (stages [is 1] [[is 2], [both 3 4]]) (.other (.changes (.adds 2)))) =
      ([.effect (.adds 2), .answer (call [1, 2, 3]), .effect (.adds 2), .answer (call [1, 2, 4])], none) := by
  cases way <;> decide +kernel

/-- **The same through the theorem**, after any effects after which `f` with one or with two operands has too few. The
operands of the first two stages just give their numbers. The last one may do anything. -/
theorem last_stage_by_the_theorem (body : List Val → ATask) (past : List Change) (last_ : Operand Other Unit Val)
    (now : ∀ n ∈ [1, 2], (functions [3]).reading past () n = .partialApp) :
    let P := program (functions [3]) (rest body) fun _ _ _ => some .once
    StandsFor P.handingOver P.handingOver 0 past (row (functions [3]) () [] [is 1, is 2, last_] .decides)
      (P.general past (.inStages () [is 1] [[is 2], [last_]])) := by
  refine direct (first := [is 1]) (next := [is 2]) (later := [[last_]]) now
    fun g member past values still => ?_
  have number : ∃ n, g = is n := by
    change g ∈ [is 1, is 2] at member
    rcases List.mem_cons.mp member with one | member
    · exact ⟨1, one⟩
    · exact ⟨2, List.mem_singleton.mp member⟩
  obtain ⟨n, rfl⟩ := number
  refine (Gives.answersAtOnce (a := .num n) ?_).mono fun _ same => same ▸ still
  exact .answers (.step rfl (.stay _)) rfl fun later _ => .ends (.stay _) rfl

/-! ## Where the two differ -/

/-- The second operand adds the equation. `(f 1 2)` is a call now, and its answer is applied to 3. -/
theorem in_a_middle_stage :
    let app := stages [is 1] [[after [.adds 2] 2], [is 3]]
    let right := ([.effect (.adds 2), .answer (.applied (call [1, 2]) (.num 3))], none)
    seen [3] answers .written app = right ∧ seen [3] answers .again app = right ∧
      seen [3] answers .once app = ([.effect (.adds 2), .answer (call [1, 2, 3])], none) := by
  decide +kernel

/-- **The first operand adds it.** The first stage has been decided before, but the second one has not. -/
theorem in_the_first_stage :
    let app := stages [after [.adds 2] 1] [[is 2], [is 3]]
    let right := ([.effect (.adds 2), .answer (.applied (call [1, 2]) (.num 3))], none)
    seen [3] answers .written app = right ∧ seen [3] answers .again app = right ∧
      seen [3] answers .once app = ([.effect (.adds 2), .answer (call [1, 2, 3])], none) := by
  decide +kernel

/-- **The last operand adds it, and the first one has two answers.** For the first answer everything has been
decided. For the second one it is decided again. -/
theorem in_the_last_stage_with_two_answers :
    let app := stages [both 1 4] [[is 2], [after [.adds 2] 3]]
    let right := ([.effect (.adds 2), .answer (call [1, 2, 3]), .effect (.adds 2),
      .answer (.applied (call [4, 2]) (.num 3))], none)
    seen [3] answers .written app = right ∧ seen [3] answers .again app = right ∧
      seen [3] answers .once app = ([.effect (.adds 2), .answer (call [1, 2, 3]), .effect (.adds 2),
        .answer (call [4, 2, 3])], none) := by
  decide +kernel

/-- **The caller adds it** after the first answer, and then asks for the next one. -/
theorem by_the_caller_between_two_answers :
    let app := Work.andThen (stages [both 1 4] [[is 2], [is 3]]) (.other (.changes (.adds 2)))
    let right := ([.effect (.adds 2), .answer (call [1, 2, 3]), .effect (.adds 2),
      .answer (.applied (call [4, 2]) (.num 3))], none)
    seen [3] answers .written app = right ∧ seen [3] answers .again app = right ∧
      seen [3] answers .once app = ([.effect (.adds 2), .answer (call [1, 2, 3]), .effect (.adds 2),
        .answer (call [4, 2, 3])], none) := by
  decide +kernel

/-- **The function itself adds it** when it is called. -/
theorem by_the_body_between_two_answers :
    let body : List Val → ATask := fun values => .shows (.adds 2) (answers values)
    let app := stages [both 1 4] [[is 2], [is 3]]
    let right := ([.effect (.adds 2), .answer (call [1, 2, 3]), .effect (.adds 2),
      .answer (.applied (call [4, 2]) (.num 3))], none)
    seen [3] body .written app = right ∧ seen [3] body .again app = right ∧
      seen [3] body .once app = ([.effect (.adds 2), .answer (call [1, 2, 3]), .effect (.adds 2),
        .answer (call [4, 2, 3])], none) := by
  decide +kernel

/-- **An equation is removed.** `f` has equations with one operand and with four. The operand of the second stage
removes the longer one. So three operands are too many, and this is an error. The last operand, which prints 9,
does not run. -/
theorem the_equation_is_gone :
    let app := stages [is 1, is 2] [[after [.removes 4] 3], [after [.prints 9] 4]]
    let right := ([Shown.effect (Change.removes 4)], some ())
    seen [1, 4] answers .written app = right ∧ seen [1, 4] answers .again app = right ∧
      seen [1, 4] answers .once app = ([.effect (.removes 4), .effect (.prints 9)], some ()) := by
  decide +kernel

/-! ## What must not be done at the end -/

/-- **Whether all operands together are enough** is not to be asked at the entry. The second and last operand adds
the equation with two operands. The written way calls `f`. Whoever has decided at the entry has one more partial
application. -/
theorem last_decision_at_the_entry :
    let operands := [is 1, after [.adds 2] 2]
    (∀ way, seen [3] answers way (stages [is 1] [[after [.adds 2] 2]]) =
      ([.effect (.adds 2), .answer (call [1, 2])], none)) ∧
    seen [3] answers .written (row (functions [3]) () [] operands .closes) =
      ([.effect (.adds 2), .answer (.few (.of [.num 1, .num 2]))], none) := by
  refine ⟨fun way => ?_, by decide +kernel⟩
  cases way <;> decide +kernel

/-- **The application must not be done again as it is written.** The last operand removes the equation with two
operands and adds one with one. Only the last decision is left: two operands are too many now. As it is written,
`(f 1)` would be a call in this program. -/
theorem written_text_again :
    (∀ way, seen [2] answers way (stages [is 1] [[after [.removes 2, .adds 1] 2]]) =
      ([.effect (.removes 2), .effect (.adds 1)], some ())) ∧
    seen [1] answers .written (stages [is 1] [[is 2]]) = ([.answer (.applied (call [1]) (.num 2))], none) := by
  refine ⟨fun way => ?_, by decide +kernel⟩
  cases way <;> decide +kernel

end Mettapedia.Machines.MixedExecution.InStages.Controls
