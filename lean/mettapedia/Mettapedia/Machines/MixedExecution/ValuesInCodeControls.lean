module

public import Mettapedia.Machines.MixedExecution.ValuesInCode
public import Mettapedia.Machines.MixedExecution.Scripts

/-!
# Values in code: what goes wrong without the conditions

A small language in which a text has places for values. At each of them the value is taken, or run as code. The
language is an instance of `Places`, `RunsTrees` and `Heads`, so the theorems of `ValuesInCode` speak of it
(`values_for_ever`, `values_for_now`).

**Where the two are the same:**

* `bound_later_is_a_value`: a variable that has no value at the beginning, in the text or inside a value, and is
  bound to a call by the text;
* `unknown_name`: an expression whose head is a name that nobody makes known;
* `shared_by_two_places`: a value that gives itself may stand at several places.

**Where they differ:**

* `value_is_a_call`, `runs_at_each_place`: a known name at the head. At two places it is run twice.
* `made_known_by_the_text`, `made_known_by_the_caller`: the name becomes known before the place is reached.
* **`one_answer_is_not_enough`**: the text has one answer. The caller makes the name known, and what is left of the
  text reaches the place, without ever answering.
* `variable_at_a_head`: the text binds it to a function.
* `function_at_a_head`: a function value, as a leaf or written as an expression.

**What is no place:**

* `value_at_the_head_of_the_text`: a value may be the name of a form, which does not run all its operands.
* `captured`: a value mentions a variable that is a parameter of a function in the text. Put into the text, it means
  the parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.ValuesInCode.Controls

open RunsTrees

/-- Values are written as trees. -/
abbrev Value := Tree Leaf

/-- What others see. -/
inductive Change where
  /-- A name becomes known. -/
  | defines (c : ℕ)
  /-- A variable gets a value. -/
  | sets (x : ℕ) (v : Value)
  | prints (n : ℕ)

/-- **A text.** -/
inductive Text where
  /-- Here stands a value. It is taken, or run as code. -/
  | place (asCode : Bool) (v : Value)
  /-- A variable without a value at the beginning. This is its value when it is reached. -/
  | var (x : ℕ)
  /-- Both are run, and this gives a pair. -/
  | pair (a b : Text)
  /-- Something is changed, and then comes the text. -/
  | first (e : Change) (t : Text)
  /-- First the answers of the one, then those of the other. -/
  | either (a b : Text)
  /-- No answer. -/
  | none
  /-- A form with two operands that runs only the first one. -/
  | form (a b : Text)
  /-- A value is applied to two operands. Both are run. -/
  | applied (head : Value) (a b : Text)

/-- The goals of this language. -/
inductive Goal where
  | text (t : Text)
  | run (v : Value)
  | apply (vs : List Value)

/-- What waits for an answer. -/
inductive Waiting where
  | second (b : Text)
  | pairs (a : Value)
  | secondOf (head : Value) (b : Text)
  | applies (head a : Value)
  | others (done rest : List Value)
  /-- The caller changes something after each answer. -/
  | caller (e : Change)

abbrev Task := Work Goal Waiting Empty Empty Value Change Empty

/-- Is this name known? `start` were known in the beginning. -/
def known (start : List ℕ) (past : List Change) (c : ℕ) : Bool :=
  c ∈ start || past.any fun | .defines d => d == c | _ => false

/-- The value of a variable, if it has one. -/
def valueOf (past : List Change) (x : ℕ) : Option Value :=
  past.findSome? fun | .sets y v => if y = x then some v else none | _ => none

/-- A call: something is printed, and the answer shows that the body has run. -/
def called (c : ℕ) (operands : List Value) : Task :=
  .shows (.prints c) (.answer (.node (.leaf (.constant 1) :: .leaf (.name c) :: operands)))

/-- **What an expression does when it is reached.** -/
def acts (start : List ℕ) (past : List Change) : List Value → Option Task
  | .leaf (.name c) :: operands => if known start past c then some (called c operands) else none
  | .leaf (.var x) :: operands => match valueOf past x with
      | some (.leaf (.name c)) => if known start past c then some (called c operands) else none
      | _ => none
  | .leaf (.function c) :: operands => some (called c operands)
  | _ => none

/-- An expression that stands for a function value: `(function c)`. -/
def isFunction : List Value → Option ℕ
  | [.leaf (.constant 0), .leaf (.function c)] => some c
  | _ => none

/-- **What is done with the values of its parts.** -/
def applied : List Value → Option Task
  | .node us :: operands => (isFunction us).map (called · operands)
  | _ => none

/-- The parts of an expression, one after the other. -/
def parts (done : List Value) : List Value → Task
  | [] => .call (.apply done)
  | v :: rest => .andThen (.call (.run v)) (.others done rest)

/-- **The language.** The names in `start` are known in the beginning. -/
def language (start : List ℕ) : Program Goal Waiting Empty Empty Value Change Empty where
  ask _ s := s.elim
  answered b _ := b.elim
  ended b := b.elim
  raised b _ := b.elim
  after
    | .second b, a => .andThen (.call (.text b)) (.pairs a)
    | .pairs a, b => .answer (.node [.leaf (.constant 2), a, b])
    | .secondOf head b, a => .andThen (.call (.text b)) (.applies head a)
    | .applies head a, b => .answer (.node [head, a, b])
    | .others done rest, v => parts (done ++ [v]) rest
    | .caller e, a => .shows e (.answer a)
  general past
    | .text (.place false v) => .answer v
    | .text (.place true v) => .call (.run v)
    | .text (.var x) => .answer ((valueOf past x).getD (.leaf (.var x)))
    | .text (.pair a b) => .andThen (.call (.text a)) (.second b)
    | .text (.first e t) => .shows e (.call (.text t))
    | .text (.either a b) => .either (.call (.text a)) (.call (.text b))
    | .text .none => .ends
    | .text (.form a _) => .call (.text a)
    | .text (.applied head a b) => .andThen (.call (.text a)) (.secondOf head b)
    | .run (.leaf l) => .answer (.leaf l)
    | .run (.node vs) => (acts start past vs).getD (parts [] vs)
    | .apply vs => (applied vs).getD (.answer (.node vs))
  native _ _ := none

/-! ## The theorems speak of this language -/

/-- It runs values as code. -/
def runsTrees (start : List ℕ) : RunsTrees (language start) Leaf where
  tree := id
  run := .run
  apply := .apply
  others := .others
  acts := acts start
  applied _ := applied
  parts := parts
  parts_nil _ := rfl
  parts_cons _ _ _ := rfl
  after_others _ _ _ := rfl
  run_leaf _ _ := rfl
  run_node _ _ := rfl
  run_apply _ _ := rfl

/-- What an expression does depends on its head. -/
def heads (start : List ℕ) : Heads (runsTrees start) where
  known past c := known start past c = true
  function us := (isFunction us).isSome = true
  acts_only past ts := by
    intro busy
    match ts with
    | [] => exact busy ⟨rfl, rfl⟩
    | .leaf (.constant _) :: _ => exact busy ⟨rfl, rfl⟩
    | .leaf (.name c) :: _ =>
        by_contra unknown
        exact busy ⟨ite_eq_right unknown, rfl⟩
    | .leaf (.var _) :: _ => trivial
    | .leaf (.function _) :: _ => trivial
    | .node us :: operands =>
        by_contra none
        refine busy ⟨rfl, ?_⟩
        change (isFunction us).map _ = Option.none
        rw [Option.not_isSome_iff_eq_none.mp none]
        rfl

open Classical in
/-- The same text, with those values run as code for which this is `allowed`. -/
noncomputable def Text.withCode (allowed : Value → Prop) : Text → Text
  | .place false v => .place (decide (allowed v)) v
  | .place true v => .place true v
  | .var x => .var x
  | .pair a b => .pair (a.withCode allowed) (b.withCode allowed)
  | .first e t => .first e (t.withCode allowed)
  | .either a b => .either (a.withCode allowed) (b.withCode allowed)
  | .none => .none
  | .form a b => .form (a.withCode allowed) (b.withCode allowed)
  | .applied head a b => .applied head (a.withCode allowed) (b.withCode allowed)

/-- A goal with those values as code. -/
noncomputable def Goal.withCode (allowed : Value → Prop) : Goal → Goal
  | .text t => .text (t.withCode allowed)
  | .run v => .run v
  | .apply vs => .apply vs

/-- What waits, with those values as code. -/
noncomputable def Waiting.withCode (allowed : Value → Prop) : Waiting → Waiting
  | .second b => .second (b.withCode allowed)
  | .secondOf head b => .secondOf head (b.withCode allowed)
  | .pairs a => .pairs a
  | .applies head a => .applies head a
  | .others done rest => .others done rest
  | .caller e => .caller e

open Classical in
/-- The places are those with an allowed value. -/
noncomputable def Goal.place (allowed : Value → Prop) : Goal → Option Value
  | .text (.place false v) => if allowed v then some v else none
  | _ => none

/-- The same work, with those values as code. -/
noncomputable abbrev withCode (allowed : Value → Prop) (w : Task) : Task :=
  w.map (Goal.withCode allowed) (Waiting.withCode allowed) id id

theorem parts_same (allowed : Value → Prop) (done vs : List Value) :
    withCode allowed (parts done vs) = parts done vs := by cases vs <;> rfl

theorem acts_same (allowed : Value → Prop) (start : List ℕ) (past : List Change) (vs : List Value) :
    withCode allowed ((acts start past vs).getD (parts [] vs)) = (acts start past vs).getD (parts [] vs) := by
  cases does : acts start past vs with
  | none => exact parts_same allowed [] vs
  | some w =>
      have call : ∃ c operands, w = called c operands := by
        unfold acts at does
        split at does
        · split at does
          · exact ⟨_, _, (Option.some.inj does).symm⟩
          · cases does
        · split at does
          · split at does
            · exact ⟨_, _, (Option.some.inj does).symm⟩
            · cases does
          · cases does
        · exact ⟨_, _, (Option.some.inj does).symm⟩
        · cases does
      obtain ⟨c, operands, rfl⟩ := call
      rfl

theorem applied_same (allowed : Value → Prop) (vs : List Value) :
    withCode allowed ((applied vs).getD (.answer (.node vs))) = (applied vs).getD (.answer (.node vs)) := by
  match vs with
  | [] | .leaf _ :: _ => rfl
  | .node us :: operands =>
      simp only [applied]
      cases isFunction us <;> rfl

/-- **The places of this language**: the values that are `allowed` may be taken or run as code. -/
noncomputable def places (start : List ℕ) (allowed : Value → Prop) : Places (language start) where
  place := Goal.place allowed
  code := Goal.withCode allowed
  codeThen := Waiting.withCode allowed
  codeBox := id
  codeState := id
  takes past g a there := by
    match g, there with
    | .text (.place false v), there =>
        simp only [Goal.place] at there
        split at there
        · exact congrArg Work.answer (Option.some.inj there)
        · cases there
  other past g no := by
    match g with
    | .text (.place false v) =>
        have ok : ¬ allowed v := fun ok => by simp [Goal.place, ok] at no
        have same : Goal.withCode allowed (.text (.place false v)) = .text (.place false v) := by
          simp [Goal.withCode, Text.withCode, ok]
        rw [same]
        rfl
    | .text (.place true _) | .text (.var _) | .text (.pair _ _) | .text (.first _ _) | .text (.either _ _)
    | .text .none | .text (.form _ _) | .text (.applied _ _ _) | .run (.leaf _) => rfl
    | .run (.node vs) => exact (acts_same allowed start past vs).symm
    | .apply vs => exact (applied_same allowed vs).symm
  after k a := by
    cases k with
    | others done rest => exact (parts_same allowed (done ++ [a]) rest).symm
    | _ => rfl
  answered b := b.elim
  ended b := b.elim
  raised b := b.elim
  ask _ s := s.elim

open Classical in
/-- A place with an allowed value as code: the value is run. -/
theorem place_as_code {start : List ℕ} {allowed : Value → Prop} (past : List Change) {g : Goal} {a : Value}
    (there : (places start allowed).place g = some a) :
    allowed a ∧ (language start).general past ((places start allowed).code g) = .call (.run a) := by
  match g, there with
  | .text (.place false v), there =>
      change (if allowed v then some v else none) = some a at there
      split at there
      · next ok =>
          obtain rfl := Option.some.inj there
          refine ⟨ok, ?_⟩
          have code : (places start allowed).code (.text (.place false v)) = .text (.place true v) := by
            simp [places, Goal.withCode, Text.withCode, ok]
          rw [code]
          rfl
      · cases there

/-- **For all time.** Values in which each expression has a number at its head, or an expression that is no function
value, may stay values in every text, whatever the text and its caller do. -/
theorem values_for_ever (start : List ℕ) (past : List Change) (w : Task) :
    let L := places start fun v => Still (heads start).quietEver v
    StandsFor (language start).handingOver (language start).handingOver 0 past w (L.asCode w) := by
  refine Places.values_may_stay (Good := fun _ => True) (fun past g a there _ => ?_)
    (.always (fun _ => trivial) past w)
  obtain ⟨ever, code⟩ := place_as_code past there
  rw [code]
  exact (heads start).still_ever ever past

/-- **For now.** A value with names that are not known now may stay a value if the text settles: it makes none of them
known, and reaches no place after its first answer. -/
theorem values_for_now (start : List ℕ) (past : List Change) (v : Value) (w : Task)
    (now : Still ((heads start).quietNow past) v)
    (settles : (places start (· = v)).Settles (fun past => Still ((heads start).quietNow past) v) past w) :
    StandsFor (language start).handingOver (language start).handingOver 0 past w
      ((places start (· = v)).asCode w) := by
  refine Places.values_may_stay (Good := fun past => Still ((heads start).quietNow past) v)
    (fun past g a there now => ?_) (.of_settles now settles)
  obtain ⟨rfl, code⟩ := place_as_code past there
  rw [code]
  exact (heads start).still_now now

/-- The text that is only this value settles: it changes nothing, and after its answer nothing is left. -/
theorem one_place_settles (start : List ℕ) (past : List Change) (v : Value) {Good : List Change → Prop} :
    (places start (· = v)).Settles Good past (.call (.text (.place false v))) := by
  refine ⟨fun _ w => w = .call (.text (.place false v)) ∨ w = .answer v, ?_, .inl rfl⟩
  rintro past w (rfl | rfl)
  · exact .inr rfl
  · intro later _
    refine ⟨fun _ w => w = .ends, ?_, rfl⟩
    rintro past w rfl
    exact ⟨fun g _ begins => (by cases begins), trivial⟩

/-! ## What is seen -/

/-- Signs to write down what is seen, so that it can be compared. -/
inductive Sign where
  | begins
  | ends
  | leaf (l : Leaf)
  | defined (c : ℕ)
  | set (x : ℕ)
  | printed (n : ℕ)
  | answer
  deriving DecidableEq

mutual
/-- A value in signs. -/
def write : Value → List Sign
  | .leaf l => [.leaf l]
  | .node vs => .begins :: writeAll vs
def writeAll : List Value → List Sign
  | [] => [.ends]
  | v :: vs => write v ++ writeAll vs
end

/-- **What is seen of a text in the end**, with the values taken or run as code. -/
def seen (start : List ℕ) (w : Task) : List Sign :=
  let P := language start
  (last (P.machine P.general) 200 w.start).shown.flatMap fun
    | .effect (.defines c) => [.defined c]
    | .effect (.sets x _) => [.set x]
    | .effect (.prints n) => [.printed n]
    | .answer v => .answer :: write v

/-- The number `n` as a value. -/
abbrev num (n : ℕ) : Value := .leaf (.constant n)
/-- `(c n)`, with a name at the head. -/
abbrev call (c n : ℕ) : Value := .node [.leaf (.name c), num n]
/-- What the call of `c` with `n` answers. -/
abbrev result (c n : ℕ) : Value := .node [num 1, .leaf (.name c), num n]
/-- A text. -/
abbrev text (t : Text) : Task := .call (.text t)
/-- The pair of two values. -/
abbrev pairOf (a b : Value) : Value := .node [num 2, a, b]

/-! ### Where the two are the same -/

/-- **Bound later.** The variable 7 has no value at the beginning. It stands in the text, and also inside the value
`(0 7)`. The text binds it to `(5 1)`, and 5 is known. Nothing runs. -/
theorem bound_later_is_a_value (asCode : Bool) :
    let v : Value := .node [num 0, .leaf (.var 7)]
    seen [5] (text (.first (.sets 7 (call 5 1)) (.pair (.var 7) (.place asCode v)))) =
      .set 7 :: .answer :: write (pairOf (call 5 1) v) := by
  cases asCode <;> decide +kernel

/-- **An unknown name**, and nobody makes it known. -/
theorem unknown_name (asCode : Bool) :
    seen [] (text (.pair (.place asCode (call 5 1)) (.place false (num 3)))) =
      .answer :: write (pairOf (call 5 1) (num 3)) := by
  cases asCode <;> decide +kernel

/-- **Two places** may share a value that gives itself. -/
theorem shared_by_two_places (asCode : Bool) :
    let v : Value := .node [num 0, call 5 1, .leaf (.name 5)]
    seen [] (text (.pair (.place asCode v) (.place asCode v))) = .answer :: write (pairOf v v) := by
  cases asCode <;> decide +kernel

/-! ### Where they differ -/

/-- The value is a call: 5 is known. -/
theorem value_is_a_call :
    let t (asCode : Bool) := text (.place asCode (call 5 1))
    seen [5] (t true) = .printed 5 :: .answer :: write (result 5 1) ∧
      seen [5] (t false) = .answer :: write (call 5 1) := by
  decide +kernel

/-- At two places it runs twice. -/
theorem runs_at_each_place :
    let t (asCode : Bool) := text (.pair (.place asCode (call 5 1)) (.place asCode (call 5 1)))
    seen [5] (t true) = .printed 5 :: .printed 5 :: .answer :: write (pairOf (result 5 1) (result 5 1)) ∧
      seen [5] (t false) = .answer :: write (pairOf (call 5 1) (call 5 1)) := by
  decide +kernel

/-- **The text makes the name known**, before the place is reached. At the beginning the value did nothing. -/
theorem made_known_by_the_text :
    let t (asCode : Bool) := text (.first (.defines 5) (.place asCode (call 5 1)))
    seen [] (t true) = .defined 5 :: .printed 5 :: .answer :: write (result 5 1) ∧
      seen [] (t false) = .defined 5 :: .answer :: write (call 5 1) := by
  decide +kernel

/-- **The caller makes it known** after the first answer, and asks for the next one. -/
theorem made_known_by_the_caller :
    let w (asCode : Bool) := Work.andThen (text (.either (.place asCode (call 5 1)) (.place asCode (call 5 2))))
      (.caller (.defines 5))
    seen [] (w true) = .defined 5 :: .answer :: write (call 5 1) ++
        .printed 5 :: .defined 5 :: .answer :: write (result 5 2) ∧
      seen [] (w false) = .defined 5 :: .answer :: write (call 5 1) ++
        .defined 5 :: .answer :: write (call 5 2) := by
  decide +kernel

/-- **To have one answer is not enough.** The text answers 3. The caller makes the name known, and asks for more. What
is left of the text reaches the place, and then has no answer. If the value is run there, its call prints 5. -/
theorem one_answer_is_not_enough :
    let w (asCode : Bool) := Work.andThen
      (text (.either (.place false (num 3)) (.pair (.place asCode (call 5 1)) .none))) (.caller (.defines 5))
    seen [] (w true) = .defined 5 :: .answer :: write (num 3) ++ [.printed 5] ∧
      seen [] (w false) = .defined 5 :: .answer :: write (num 3) := by
  decide +kernel

/-- **A variable at a head** inside the value has no value at the beginning. The text binds it to 5, which is known. -/
theorem variable_at_a_head :
    let v : Value := .node [.leaf (.var 7), num 1]
    let t (asCode : Bool) := text (.first (.sets 7 (.leaf (.name 5))) (.place asCode v))
    seen [5] (t true) = .set 7 :: .printed 5 :: .answer :: write (result 5 1) ∧
      seen [5] (t false) = .set 7 :: .answer :: write v := by
  decide +kernel

/-- **A function value at a head**, as a leaf, and as an expression, although no name at all is known. -/
theorem function_at_a_head :
    let leaf : Value := .node [.leaf (.function 5), num 1]
    let written : Value := .node [.node [num 0, .leaf (.function 5)], num 1]
    let t (asCode : Bool) (v : Value) := text (.place asCode v)
    (seen [] (t true leaf) = .printed 5 :: .answer :: write (result 5 1) ∧
      seen [] (t false leaf) = .answer :: write leaf) ∧
    (seen [] (t true written) = .printed 5 :: .answer :: write (result 5 1) ∧
      seen [] (t false written) = .answer :: write written) := by
  decide +kernel

/-! ### What is no place -/

/-- **The head of the text.** A variable stands there, and its value is the name of a form that runs only its first
operand. Put into the text, this is the form, and 1 is printed. If the value is applied, both operands run. -/
theorem value_at_the_head_of_the_text :
    let first : Text := .first (.prints 1) (.place false (num 1))
    let second : Text := .first (.prints 2) (.place false (num 2))
    seen [] (text (.form first second)) = .printed 1 :: .answer :: write (num 1) ∧
      seen [] (text (.applied (.leaf (.name 9)) first second)) =
        .printed 1 :: .printed 2 :: .answer :: write (.node [.leaf (.name 9), num 1, num 2]) := by
  decide +kernel

/-! ### Parameters -/

/-- Code with functions that have parameters. -/
inductive Code where
  | num (n : ℕ)
  | var (x : ℕ)
  | pair (a b : Code)
  /-- The function with this parameter, applied to `operand`. -/
  | applied (parameter : ℕ) (body operand : Code)
  deriving DecidableEq

/-- Values. A variable without a value is one. -/
inductive Known where
  | num (n : ℕ)
  | var (x : ℕ)
  | pair (a b : Known)
  deriving DecidableEq

/-- What some code gives, if these variables have values. -/
def Code.gives (values : List (ℕ × Known)) : Code → Known
  | .num n => .num n
  | .var x => (values.lookup x).getD (.var x)
  | .pair a b => .pair (a.gives values) (b.gives values)
  | .applied x body operand => body.gives ((x, operand.gives values) :: values)

/-- A value as code. -/
def Known.code : Known → Code
  | .num n => .num n
  | .var x => .var x
  | .pair a b => .pair a.code b.code

/-- The value of `x` is put into the text. -/
def Code.put (x : ℕ) (v : Known) : Code → Code
  | .num n => .num n
  | .var y => if y = x then v.code else .var y
  | .pair a b => .pair (a.put x v) (b.put x v)
  | .applied y body operand => .applied y (if y = x then body else body.put x v) (operand.put x v)

/-- **A value is captured.** The variable 1 has the value `(0 2)`, which mentions the variable 2. In the text 2 is the
parameter of a function that is applied to 9. Put into the text, the value means the parameter. -/
theorem captured :
    let v : Known := .pair (.num 0) (.var 2)
    let t : Code := .applied 2 (.pair (.var 1) (.var 2)) (.num 9)
    (t.put 1 v).gives [] = .pair (.pair (.num 0) (.num 9)) (.num 9) ∧
      t.gives [(1, v)] = .pair (.pair (.num 0) (.var 2)) (.num 9) := by
  decide +kernel

/-- If the value does not mention the parameter, both give the same. -/
theorem not_captured :
    let v : Known := .pair (.num 0) (.var 3)
    let t : Code := .applied 2 (.pair (.var 1) (.var 2)) (.num 9)
    (t.put 1 v).gives [] = t.gives [(1, v)] := by
  decide +kernel

end Mettapedia.Machines.MixedExecution.ValuesInCode.Controls
