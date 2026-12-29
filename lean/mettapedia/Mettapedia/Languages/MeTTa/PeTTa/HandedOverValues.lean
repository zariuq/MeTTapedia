module

public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingCompilerLocals
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingSequence
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingControls
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr

/-!
# Code that waits, and the values that were handed to it

A piece of code is written in a program, and some of its variables have got their values from around it, as parameters
or from a match. In PeTTa what is written runs, and what a variable holds stays as it is. With `(= (boom) bang)` and
`$v` holding `(boom)`, the code

    (written (boom) handed-over $v)      gives      (written bang handed-over (boom))

This is so in the body of a function (`Controls.in_a_function`) and after a match (`Controls.in_a_match`), and it has to
be so wherever code is kept for later. Think of a stranger's letter that holds `(delete everything)`. A transform that
waits for letters puts it on the pile, and nothing in it runs.

* **Values written into the text are lost among the code** (`Controls.spliced`). Then both `(boom)` run. No way to read
  the text helps (`Controls.no_reading_of_text`): two pieces of code, one with a value and one where the same is
  written, have the same text, and different answers.
* **Code with its values beside it means the same at any time** (`beside_means`). `beside` writes them as PeTTa:
  `(let $v (quote (boom)) (written (boom) handed-over $v))`. Run from the beginning, in whatever world it is by then,
  this gets to the code with its values as they were (`beside_steps`), and only takes a few steps more.
* **A transform that waits** has a firing for its code, and does later what it would have done at once
  (`Controls.later_as_at_once`).

Where a language runs what a variable holds, as HE does, the text is enough and nothing has to be kept apart: code gives
the same with the values written in as it does under them (`BodyClosureFusion.evalUnder_eq_evalEager`).

These are laws of this machine and of any code at all. The values must be what the machine makes of them: they are
resolved, that is no name with a value occurs in one of the values (`Apart`). Substitutions of the machine are of this
kind (`Unifying.Idempotent`).

P. J. Landin, *The mechanical evaluation of expressions*, 1964, keeps code and environment together as a closure for
this reason. Here the closure is a text of the language, so it can be read, matched and removed like any other atom. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.HandedOverValues

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst atomFreeVars)
open LiveEquations (atState Observation)
open Unifying

/-- Names have one value each, and no name occurs in a value. -/
def Apart : Subst → Prop
  | [] => True
  | (name, value) :: rest => FreshLocal name rest ∧ Avoids name value ∧ Unbound rest value ∧ Apart rest

/-- `(let $name (quote VALUE) CODE)`. -/
def held (name : String) (value code : Atom) : Atom :=
  .expression [.symbol "let", .var name, .expression [.symbol "quote", value], code]

/-- **The code with its values beside it**, each in a `let`. The last one that was bound stands innermost. -/
def beside : Subst → Atom → Atom
  | [], code => code
  | (name, value) :: rest, code => beside rest (held name value code)

/-- The machine at some code, in a world and above what waits for its answers. -/
def at_ (base : Configuration) (values : Subst) (code : Atom) (frames : List Frame) : Configuration :=
  { base with control := .evaluate values code, frames := frames }

/-- One `let` of a quoted value takes four steps, and then the code runs with that value. -/
theorem held_steps (registry : SpaceSemantics.Program) (base : Configuration) (values : Subst) (name : String)
    (value code : Atom) (frames : List Frame) (fresh : FreshLocal name values) (avoids : Avoids name value)
    (resolved : Unbound values value) (fuel : Nat) :
    run registry (fuel + 4) (at_ base values (held name value code) frames) =
      run registry fuel (at_ base ((name, value) :: values) code (.sequence [] [] :: frames)) := by
  have same : resolve values value = value := resolve_of_unbound value resolved
  have bound : unifyBinding values (.var name) value = .ok ((name, value) :: values) := by
    rw [unifyBinding_fresh_local fresh value avoids, same]
  have one : step registry (at_ base values (held name value code) frames) =
      some (at_ base values (.expression [.symbol "quote", value]) (.bind (.var name) code :: frames)) := rfl
  have two : step registry (at_ base values (.expression [.symbol "quote", value]) (.bind (.var name) code :: frames)) =
      some { base with control := .returned [⟨value, values⟩], frames := .bind (.var name) code :: frames } := by
    simp [step, at_, same]
  have three : step registry { base with
        control := .returned [⟨value, values⟩], frames := .bind (.var name) code :: frames } =
      some { base with control := .sequence [.evaluate ((name, value) :: values) code] [], frames := frames } := by
    simp [step, bindAnswers, bound]
  have four : step registry { base with
        control := .sequence [.evaluate ((name, value) :: values) code] [], frames := frames } =
      some (at_ base ((name, value) :: values) code (.sequence [] [] :: frames)) := rfl
  rw [run_succ_of_step registry (fuel + 3) _ _ one, run_succ_of_step registry (fuel + 2) _ _ two,
    run_succ_of_step registry (fuel + 1) _ _ three, run_succ_of_step registry fuel _ _ four]

/-- **The code with its values beside it gets to the code with these values**, in the same world, with nothing printed
and nothing used up. What is left of the `let`s waits for the end and does nothing. -/
theorem beside_steps (registry : SpaceSemantics.Program) (base : Configuration) :
    ∀ (values : Subst) (code : Atom) (frames : List Frame) (fuel : Nat), Apart values →
      run registry (fuel + 4 * values.length) (at_ base [] (beside values code) frames) =
        run registry fuel (at_ base values code (List.replicate values.length (.sequence [] []) ++ frames))
  | [], code, frames, fuel, _ => rfl
  | (name, value) :: rest, code, frames, fuel, ⟨fresh, avoids, resolved, apart⟩ => by
      have outer := beside_steps registry base rest (held name value code) frames (fuel + 4) apart
      rw [List.length_cons, show fuel + 4 * (rest.length + 1) = fuel + 4 + 4 * rest.length by omega]
      change run registry (fuel + 4 + 4 * rest.length) (at_ base [] (beside rest (held name value code)) frames) = _
      rw [outer, held_steps registry base rest name value code _ fresh avoids resolved fuel]
      rfl

/-! ## What waits for the end does nothing -/

/-- What the `let`s leave: sequences with nothing more to do. -/
abbrev idle (n : Nat) : List Frame := List.replicate n (.sequence [] [])

theorem recover_idle (frames : List Frame) (earned : List Answer) (n : Nat)
    (uncaught : recoverDynamic earned frames = none) : recoverDynamic earned (frames ++ idle n) = none := by
  induction frames generalizing earned with
  | nil =>
      induction n generalizing earned with
      | zero => rfl
      | succ n ih => exact ih _ rfl
  | cons frame rest ih =>
      cases frame with
      | dynamicCall => simp [recoverDynamic] at uncaught
      | sequence pending completed => exact ih _ uncaught
      | _ => exact ih _ uncaught

/-- Answers pass through it unchanged, in two steps each. -/
theorem idle_passes (registry : SpaceSemantics.Program) (base : Configuration) (answers : List Answer) (n fuel : Nat) :
    run registry (fuel + 2 * n) { base with control := .returned answers, frames := idle n } =
      run registry fuel { base with control := .returned answers, frames := [] } := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have one : step registry { base with control := .returned answers, frames := idle (n + 1) } =
          some { base with control := .sequence [] answers, frames := idle n } := by
        simp [step, idle, List.replicate_succ]
      have two : step registry { base with control := .sequence [] answers, frames := idle n } =
          some { base with control := .returned answers, frames := idle n } := rfl
      rw [show fuel + 2 * (n + 1) = fuel + 2 * n + 1 + 1 by omega, run_succ_of_step registry _ _ _ one,
        run_succ_of_step registry _ _ _ two, ih]

/-- Where the machine can't go on by itself, it can't go on above idle frames either. -/
theorem stuck_above_idle (registry : SpaceSemantics.Program) (source : Configuration) (n : Nat)
    (running : ∀ answers, source.control = .returned answers → source.frames ≠ [])
    (stuck : step registry source = none) : step registry (appendFrames source (idle n)) = none := by
  obtain ⟨state, control, frames, input, output, uses, privateCode⟩ := source
  cases control with
  | fault reason =>
      have uncaught : recoverDynamic [] frames = none := by
        cases seen : recoverDynamic [] frames with
        | none => rfl
        | some pair => simp [step, seen] at stuck
      simp [step, appendFrames, recover_idle frames [] n uncaught]
  | returned answers =>
      cases frames with
      | nil => exact absurd rfl (running answers rfl)
      | cons frame rest =>
          cases frame <;> simp_all [step, appendFrames]
  | dynamic bindings head values =>
      simp only [step, appendFrames] at stuck ⊢
      repeat' split at stuck
      all_goals simp_all
  | arguments bindings target remaining values index =>
      cases remaining with
      | nil =>
          simp only [step, appendFrames] at stuck ⊢
          repeat' split at stuck
          all_goals simp_all
      | cons first rest =>
          simp only [step, appendFrames] at stuck ⊢
          repeat' split at stuck
          all_goals simp_all
  | sequence remaining answers =>
      cases remaining <;> simp [step] at stuck
  | evaluate bindings expression =>
      simp only [step, appendFrames] at stuck ⊢
      repeat' split at stuck
      all_goals simp_all

/-- Without steps it is complete only with answers and nothing that waits for them. -/
theorem complete_without_steps {registry : SpaceSemantics.Program} {source : Configuration}
    {state : Effects.State} {answers input output : List Atom}
    (completed : run registry 0 source = .complete state answers input output) :
    ∃ found, source.control = .returned found ∧ source.frames = [] := by
  obtain ⟨world, control, frames, read, printed, uses, privateCode⟩ := source
  cases control with
  | returned found =>
      cases frames with
      | nil => exact ⟨found, rfl, rfl⟩
      | cons _ _ => simp [run] at completed
  | fault _ => simp only [run] at completed; split at completed <;> simp at completed
  | _ => simp [run] at completed

/-- What can't go on and has no answers never completes. -/
theorem stuck_never_completes {registry : SpaceSemantics.Program} {source : Configuration}
    (running : ∀ answers, source.control = .returned answers → source.frames ≠ [])
    (stuck : step registry source = none) (fuel : Nat) (state : Effects.State) (answers input output : List Atom) :
    run registry fuel source ≠ .complete state answers input output := by
  intro completed
  cases fuel with
  | zero =>
      obtain ⟨found, control, frames⟩ := complete_without_steps completed
      exact running found control frames
  | succ fuel =>
      obtain ⟨world, control, frames, read, printed, uses, privateCode⟩ := source
      cases control with
      | returned found =>
          cases frames with
          | nil => exact running found rfl rfl
          | cons _ _ => simp [run, stuck] at completed
      | fault _ => simp only [run, stuck] at completed; split at completed <;> simp at completed
      | _ => simp [run, stuck] at completed

/-- **Above idle frames a run completes exactly if it does alone, and with the same.** -/
theorem completes_above_idle (registry : SpaceSemantics.Program) (source : Configuration) (n : Nat)
    {state : Effects.State} {answers input output : List Atom} :
    (∃ fuel, run registry fuel (appendFrames source (idle n)) = .complete state answers input output) ↔
      ∃ fuel, run registry fuel source = .complete state answers input output := by
  constructor
  · rintro ⟨fuel, completed⟩
    induction fuel generalizing source n with
    | zero =>
        obtain ⟨found, control, frames⟩ := complete_without_steps completed
        have none : idle n = [] := (List.append_eq_nil_iff.mp frames).2
        rw [none] at completed
        exact ⟨0, by simpa [appendFrames] using completed⟩
    | succ fuel ih =>
        by_cases finished : ∃ found, source.control = .returned found ∧ source.frames = []
        · obtain ⟨found, control, frames⟩ := finished
          cases n with
          | zero => exact ⟨fuel + 1, by simpa [appendFrames, idle] using completed⟩
          | succ n =>
              have one : step registry (appendFrames source (idle (n + 1))) =
                  some (appendFrames { source with control := .sequence [] found } (idle n)) := by
                obtain ⟨world, _, _, read, printed, uses, privateCode⟩ := source
                simp only at control frames
                subst control; subst frames
                simp [step, appendFrames, idle, List.replicate_succ]
              rw [run_succ_of_step registry fuel _ _ one] at completed
              obtain ⟨fuel, alone⟩ := ih _ n completed
              have two : step registry { source with control := .sequence [] found } = some source := by
                obtain ⟨world, _, _, read, printed, uses, privateCode⟩ := source
                simp only at control
                subst control
                rfl
              cases fuel with
              | zero =>
                  obtain ⟨_, impossible, _⟩ := complete_without_steps alone
                  cases impossible
              | succ fuel =>
                  rw [run_succ_of_step registry fuel _ _ two] at alone
                  exact ⟨fuel, alone⟩
        · have running : ∀ answers, source.control = .returned answers → source.frames ≠ [] :=
            fun found control frames => finished ⟨found, control, frames⟩
          cases stepped : step registry source with
          | none =>
              have still : ∀ found, (appendFrames source (idle n)).control = .returned found →
                  (appendFrames source (idle n)).frames ≠ [] := fun found control frames =>
                running found control (List.append_eq_nil_iff.mp frames).1
              exact absurd completed (stuck_never_completes still
                (stuck_above_idle registry source n running stepped) _ _ _ _ _)
          | some target =>
              rw [run_succ_of_step registry fuel _ _ (step_append_frames stepped (idle n))] at completed
              obtain ⟨fuel, alone⟩ := ih target n completed
              exact ⟨fuel + 1, by rw [run_succ_of_step registry fuel _ _ stepped]; exact alone⟩
  · rintro ⟨fuel, completed⟩
    obtain ⟨final, found, path, control, frames, rfl, rfl, rfl, rfl⟩ := completed_run_above_caller completed (idle n)
    obtain ⟨spent, continues⟩ := steps_run_suffix path
    refine ⟨spent + (0 + 2 * n), ?_⟩
    rw [continues]
    have shape : final = { final with control := .returned found, frames := idle n } := by
      obtain ⟨world, _, _, read, printed, uses, privateCode⟩ := final
      simp only at control frames
      subst control; subst frames
      rfl
    rw [shape, idle_passes registry final found n 0]
    rfl

/-- What has completed also completes with more steps allowed. -/
theorem completes_with_more {registry : SpaceSemantics.Program} {source : Configuration} {fuel : Nat}
    {state : Effects.State} {answers input output : List Atom}
    (completed : run registry fuel source = .complete state answers input output) (more : Nat) :
    run registry (fuel + more) source = .complete state answers input output := by
  induction fuel generalizing source with
  | zero =>
      obtain ⟨found, control, frames⟩ := complete_without_steps completed
      obtain ⟨world, _, _, read, printed, uses, privateCode⟩ := source
      simp only at control frames
      subst control; subst frames
      cases more <;> simpa [run] using completed
  | succ fuel ih =>
      by_cases finished : ∃ found, source.control = .returned found ∧ source.frames = []
      · obtain ⟨found, control, frames⟩ := finished
        obtain ⟨world, _, _, read, printed, uses, privateCode⟩ := source
        simp only at control frames
        subst control; subst frames
        rw [show fuel + 1 + more = fuel + more + 1 by omega]
        simpa [run] using completed
      · have running : ∀ answers, source.control = .returned answers → source.frames ≠ [] :=
          fun found control frames => finished ⟨found, control, frames⟩
        cases stepped : step registry source with
        | none => exact absurd completed (stuck_never_completes running stepped _ _ _ _ _)
        | some target =>
            rw [run_succ_of_step registry fuel _ _ stepped] at completed
            rw [show fuel + 1 + more = fuel + more + 1 by omega, run_succ_of_step registry _ _ _ stepped]
            exact ih completed

/-- **Kept with its values beside it, code means at any time what it means under them.** `base` is the world at the time
when it runs, and need not be the one in which the values were handed over. -/
theorem beside_means (registry : SpaceSemantics.Program) (base : Configuration) {values : Subst} (apart : Apart values)
    (code : Atom) {state : Effects.State} {answers input output : List Atom} :
    (∃ fuel, run registry fuel (at_ base [] (beside values code) []) = .complete state answers input output) ↔
      ∃ fuel, run registry fuel (at_ base values code []) = .complete state answers input output := by
  rw [← completes_above_idle registry (at_ base values code []) values.length]
  have steps := fun fuel => beside_steps registry base values code [] fuel apart
  simp only [List.append_nil] at steps
  constructor
  · rintro ⟨fuel, completed⟩
    refine ⟨fuel, ?_⟩
    have more := completes_with_more completed (4 * values.length)
    rw [steps fuel] at more
    simpa [appendFrames, at_] using more
  · rintro ⟨fuel, completed⟩
    refine ⟨fuel + 4 * values.length, ?_⟩
    rw [steps fuel]
    simpa [appendFrames, at_] using completed

/-! ## Small programs -/

namespace Controls

open Unifying.Controls

def boom : Atom := expr [sym "boom"]

/-- One `(boom)` is written, and the other is what `$v` holds. -/
def two : Atom := expr [sym "written", boom, sym "handed-over", var "v"]

/-- What `two` should give if `$v` holds `(boom)`: what is written runs, and what was handed over stays. -/
def right : Atom := expr [sym "written", sym "bang", sym "handed-over", boom]

/-- `(= (boom) bang)`, and `(kept $v)` is `two` for an atom `$v` that is handed over as it is. -/
def program : List Atom :=
  [call ":" [sym "kept", call "->" [sym "Atom", sym "%Undefined%"]], eqn "boom" [] (sym "bang"),
    eqn "kept" [var "v"] two]

theorem apart : Apart [("v", boom)] :=
  ⟨by simp [FreshLocal, SupportedBindings],
    by simp [Avoids, boom, expr, sym, atomFreeVars, atomFreeVars.atomFreeVarsList], fun _ _ => rfl, trivial⟩

/-- In the body of a function what is handed over stays, and so does what a match has brought. -/
theorem in_a_function : answers program [call "kept" [boom]] = [.answers [right]] := by kernel_reflexivity

theorem in_a_match : answers (program ++ [call "note" [boom]]) [matchIn (call "note" [var "v"]) two] =
    [.answers [right]] := by kernel_reflexivity

/-- **Kept with its value beside it** the code gives the same. -/
theorem kept_beside : answers program [beside [("v", boom)] two] = [.answers [right]] := by kernel_reflexivity

/-- **With the value written into its text** both run. -/
theorem spliced : answers program [resolve [("v", boom)] two] =
    [.answers [expr [sym "written", sym "bang", sym "handed-over", sym "bang"]]] := by kernel_reflexivity

/-- What code gives under some values, in the world of the program. -/
def gives (values : Subst) (code : Atom) : Observation :=
  let world := Effects.loaded (load program)
  observed (run (atState (load program) world) 400 (at_ (start world code) values code []))

/-- **No way to read the text is right.** Whatever is made of a text into which the values are written, for some code
and values it is wrong: `two` with `(boom)` for `$v`, and what it says when that is written in, are the same text. -/
theorem no_reading_of_text : ¬ ∃ reads : Atom → Observation, ∀ (values : Subst) (code : Atom), Apart values →
    reads (resolve values code) = gives values code := by
  rintro ⟨reads, correct⟩
  have one := correct [("v", boom)] two apart
  have other := correct [] (resolve [("v", boom)] two) trivial
  have same : resolve [] (resolve [("v", boom)] two) = resolve [("v", boom)] two := by kernel_reflexivity
  rw [same] at other
  have differ : gives [("v", boom)] two ≠ gives [] (resolve [("v", boom)] two) := by decide +kernel
  exact differ (one.symm.trans other)

/-- **A transform that waits.** Its code reads a letter and does `two` with the letter's number, and `$v` was handed
over. It finds nothing, then the letter comes, and it gives what it would have given with the letter there from the
beginning. -/
def waiting : Atom := beside [("v", boom)] (matchIn (call "go" [var "n"]) (expr [two, var "n"]))

theorem later_as_at_once : answers program [waiting, call "add-atom" [sym "&self", call "go" [int 1]], waiting] =
      [.answers [], .answers [truth], .answers [expr [right, int 1]]] ∧
    answers (program ++ [call "go" [int 1]]) [waiting] = [.answers [expr [right, int 1]]] := by
  constructor <;> kernel_reflexivity

end Controls

#print axioms beside_steps
#print axioms completes_above_idle
#print axioms beside_means
#print axioms Controls.in_a_function
#print axioms Controls.in_a_match
#print axioms Controls.kept_beside
#print axioms Controls.spliced
#print axioms Controls.no_reading_of_text
#print axioms Controls.later_as_at_once

end Mettapedia.Languages.MeTTa.PeTTa.HandedOverValues
