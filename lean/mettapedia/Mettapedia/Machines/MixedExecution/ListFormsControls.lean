module

public import Mettapedia.Machines.MixedExecution.ListForms
public import Mettapedia.Machines.MixedExecution.Scripts

/-!
# List forms as recursions: what goes wrong without the conditions

A small language with the two list forms of `ListForms`, each done by a loop or by a recursion.

**The same in both:**

* `effects_and_two_answers`: effects in the order of the elements, and all combinations of the answers;
* `the_code_changes_the_program`: the second element makes a name known, and the third one finds it;
* `elements_share_a_variable`: elements may be anything;
* `fold_with_two_answers`.

**What goes wrong:**

* **`captured_variable`**: the code has captured a variable without a value. The loop has a new one for each element,
  the recursion the same one for all.
* **`compared_too_early`**: whoever compares each result at once with what is wanted does not run the other
  elements, and hides their effects.
* **`error_of_one_element`**: if a function's value is called for each element, each call has a box of its own that
  catches its errors. Without it there is an error, and one box around everything also gives up other alternatives
  (`one_box_is_not_enough`).
* **`cut_of_one_element`**: a cut in the code of one element must not drop the alternatives of the earlier ones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.ListForms.Controls

/-- Values. -/
inductive Val where
  | num (n : ℕ)
  /-- A variable without a value. -/
  | var (x : ℕ)
  /-- The variable that stands for `x` in the copy number `i`. -/
  | copied (i x : ℕ)
  | pair (a b : Val)
  | nil
  | cons (a b : Val)
  deriving DecidableEq

/-- What others see: a number is printed, or a name becomes known. -/
inductive Change where
  | prints (n : ℕ)
  | defines (c : ℕ)
  deriving DecidableEq

/-- A box that catches errors, or one in which a cut acts. -/
inductive Box where
  | catches
  | scope

/-- The other goals. -/
inductive Other where
  /-- Changes, and then a value. -/
  | gives (changes : List Change) (v : Val)
  /-- Two answers. -/
  | either (v w : Val)
  /-- One answer, and a cut that drops another one. -/
  | cuts (v w : Val)
  | raises
  /-- Is this name known now? -/
  | asks (c : ℕ) (v : Val)
  /-- The same goal in a box. -/
  | within (o : Other) (b : Box)

/-- What waits besides. -/
inductive Waiting where
  /-- The result has to be this value. -/
  | wants (v : Val)
  /-- Each result is compared at once. Then come these elements. -/
  | wantsNow (wanted : List Val) (body : Val → Goal Other Val) (items results : List Val)

abbrev ATask := Task Waiting Other Val Box Empty Change Unit

/-- Lists as values. -/
def lists : Lists Val := ⟨.nil, .cons⟩

/-- The rest of the language. -/
def rest : Program (Goal Other Val) (Waits Waiting Other Val) Box Empty Val Change Unit where
  ask _ s := s.elim
  answered b a := (.answer a, some b)
  ended _ := .ends
  raised
    | .catches, _ => .ends
    | .scope, x => .raises x
  after
    | .other (.wants v), a => if a = v then .answer a else .ends
    | .other (.wantsNow wanted body items results), a =>
        if wanted.head? = some a then
          match items with
          | [] => .answer (lists.of (results ++ [a]))
          | x :: items => .andThen (.call (body x)) (.other (.wantsNow wanted.tail body items (results ++ [a])))
        else .ends
    | _, _ => .ends
  general past
    | .other (.gives changes v) => changes.foldr .shows (.answer v)
    | .other (.either v w) => .either (.answer v) (.answer w)
    | .other (.cuts v w) => .either (.cut (.answer v)) (.answer w)
    | .other .raises => .raises ()
    | .other (.asks c v) => .answer (.pair (.num (if .defines c ∈ past then 1 else 0)) v)
    | .other (.within o b) => .within (.call (.other o)) b
    | _ => .ends
  native _ _ := none

/-- A loop, or a recursion that uses the code for the first element. -/
inductive Way where
  | loop
  | recursion

/-- **What is seen in the end**, and the error, if there is one. -/
def seen (way : Way) (w : ATask) : List (Shown Val Change) × Option Unit :=
  let P := match way with
    | .loop => program lists rest (fun _ _ => none) fun _ _ _ => none
    | .recursion => program lists rest (fun body _ => some (body 0)) fun body _ _ => some (body 0)
  let c := last (P.machine P.natively) 200 w.start
  (c.shown, c.error)

/-- Some goal. -/
abbrev it (o : Other) : Goal Other Val := .other o

/-- `map` with this code, for these elements. -/
abbrev map (body : ℕ → Val → Goal Other Val) (items : List Val) : ATask := .call (.mapping body [] items)

/-- A list of values. -/
abbrev listOf (vs : List Val) : Val := lists.of vs

/-! ## The same in both -/

/-- The code prints the number of the element, and the second element has two answers. -/
theorem effects_and_two_answers (way : Way) :
    seen way (map (fun _ => fun
        | .num 2 => it (.either (.num 20) (.num 21))
        | .num n => it (.gives [.prints n] (.num (10 * n)))
        | v => it (.gives [] v)) [.num 1, .num 2, .num 3]) =
      ([.effect (.prints 1), .effect (.prints 3), .answer (listOf [.num 10, .num 20, .num 30]),
        .effect (.prints 3), .answer (listOf [.num 10, .num 21, .num 30])], none) := by
  cases way <;> decide +kernel

/-- **The program changes on the way.** The code for the second element makes the name 5 known. For the first one it was
not known, for the third one it is. -/
theorem the_code_changes_the_program (way : Way) :
    seen way (map (fun _ => fun
        | .num 2 => it (.gives [.defines 5] (.num 2))
        | v => it (.asks 5 v)) [.num 1, .num 2, .num 3]) =
      ([.effect (.defines 5), .answer (listOf [.pair (.num 0) (.num 1), .num 2, .pair (.num 1) (.num 3)])],
        none) := by
  cases way <;> decide +kernel

/-- **Elements may share a variable** without a value. It is the same one in all results. -/
theorem elements_share_a_variable (way : Way) :
    seen way (map (fun _ v => it (.gives [] (.pair (.num 0) v))) [.var 7, .pair (.num 1) (.var 7)]) =
      ([.answer (listOf [.pair (.num 0) (.var 7), .pair (.num 0) (.pair (.num 1) (.var 7))])], none) := by
  cases way <;> decide +kernel

/-- `fold`, with two answers for the first element. -/
theorem fold_with_two_answers (way : Way) :
    seen way (.call (.folding (fun _ a => fun
        | .num 1 => it (.either (.pair a (.num 1)) (.pair a (.num 10)))
        | v => it (.gives [.prints 0] (.pair a v))) 0 (.num 0) [.num 1, .num 2])) =
      ([.effect (.prints 0), .answer (.pair (.pair (.num 0) (.num 1)) (.num 2)),
        .effect (.prints 0), .answer (.pair (.pair (.num 0) (.num 10)) (.num 2))], none) := by
  cases way <;> decide +kernel

/-! ## What goes wrong -/

/-- **The code has captured the variable 7, which has no value.** The loop has two different variables in its results,
the recursion has 7 in both. -/
theorem captured_variable :
    seen .loop (map (fun i v => it (.gives [] (.pair v (.copied i 7)))) [.num 1, .num 2]) =
        ([.answer (listOf [.pair (.num 1) (.copied 0 7), .pair (.num 2) (.copied 1 7)])], none) ∧
      seen .recursion (map (fun _ v => it (.gives [] (.pair v (.var 7)))) [.num 1, .num 2]) =
        ([.answer (listOf [.pair (.num 1) (.var 7), .pair (.num 2) (.var 7)])], none) := by
  decide +kernel

/-- **Compared too early.** The wanted list begins with 9, and the first result is 1. If this is compared at the end,
all numbers are printed. If it is compared at once, only the first one is. -/
theorem compared_too_early :
    let body : Val → Goal Other Val := fun
      | .num n => it (.gives [.prints n] (.num n))
      | v => it (.gives [] v)
    let wanted := [Val.num 9, .num 2, .num 3]
    (∀ way, seen way (.andThen (map (fun _ => body) [.num 1, .num 2, .num 3]) (.other (.wants (listOf wanted)))) =
      ([.effect (.prints 1), .effect (.prints 2), .effect (.prints 3)], none)) ∧
    seen .recursion (.andThen (.call (body (.num 1))) (.other (.wantsNow wanted body [.num 2, .num 3] []))) =
      ([.effect (.prints 1)], none) := by
  refine ⟨fun way => ?_, by decide +kernel⟩
  cases way <;> decide +kernel

/-- **The error of one element.** The code prints 1 for the first element, and raises an error for the second one. If each
call has a box that catches its errors, there is no answer and no error. Without the boxes there is an error. -/
theorem error_of_one_element (way : Way) :
    let code (box : Other → Other) : ℕ → Val → Goal Other Val := fun _ => fun
      | .num 2 => it (box .raises)
      | v => it (box (.gives [.prints 1] v))
    seen way (map (code (.within · .catches)) [.num 1, .num 2]) = ([.effect (.prints 1)], none) ∧
      seen way (map (code id) [.num 1, .num 2]) = ([.effect (.prints 1)], some ()) := by
  cases way <;> decide +kernel

/-- **One box around everything is not the same.** There are two alternatives. In the first one the code raises an error,
in the second one it has two answers. With a box for each call the first one just has no answer. One box around both
gives up the second one, too. -/
theorem one_box_is_not_enough (way : Way) :
    let code (box : Other → Other) : ℕ → Val → Goal Other Val := fun _ => fun
      | .num 1 => it (box .raises)
      | _ => it (box (.either (.num 20) (.num 21)))
    seen way (.either (map (code (.within · .catches)) [.num 1]) (map (code (.within · .catches)) [.num 2])) =
        ([.answer (listOf [.num 20]), .answer (listOf [.num 21])], none) ∧
      seen way (.within (.either (map (code id) [.num 1]) (map (code id) [.num 2])) .catches) = ([], none) := by
  cases way <;> decide +kernel

/-- **The cut of one element.** The first element has two answers. The code for the second one has a cut. In a box of its
own it drops the other answer for this element, and the second answer for the first one is still there. Without the
box this is dropped, too. -/
theorem cut_of_one_element (way : Way) :
    let code (box : Other → Other) : ℕ → Val → Goal Other Val := fun _ => fun
      | .num 1 => it (.either (.num 10) (.num 11))
      | _ => it (box (.cuts (.num 20) (.num 21)))
    seen way (map (code (.within · .scope)) [.num 1, .num 2]) =
        ([.answer (listOf [.num 10, .num 20]), .answer (listOf [.num 11, .num 20])], none) ∧
      seen way (map (code id) [.num 1, .num 2]) = ([.answer (listOf [.num 10, .num 20])], none) := by
  cases way <;> decide +kernel

end Mettapedia.Machines.MixedExecution.ListForms.Controls
