module

public import Mettapedia.Machines.MixedExecution.DirectMatch

/-!
# Small programs with calls in the pattern of a let

Which goals come from the text, in which order, and what goes wrong otherwise. Symbols are numbers with
names. `same` gives back its argument, `(= (same $x) $x)`; `say` prints; `cons` builds a list.

* `reads_all_data_at_once`, `value_is_a_let`, `cons_comes_last`: the goals of some programs.
* **`name_in_the_pattern`**, **`head_of_two_lists`**: two programs in which the pattern may not be matched
  directly, since a head is bound to a function by the meeting, or by a list of the pattern that comes
  earlier. In the first the direct match has no answer, and in the second another one.
* `name_is_wanted`: a third one, in which the caller's wanted result binds the head.
* `list_in_front`, `other_head`: patterns that pass the test, and may always be matched directly.
* `one_variable_for_two`: new variables have to be new.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.LetPatterns.Examples

open AnswerRecipes (Tm)

/-! ## Names -/

/-- `pair`, a symbol that is no function. -/
abbrev pair : ℕ := 1
/-- `k`, another one. -/
abbrev k : ℕ := 2
/-- The numbers 1 and 2. -/
abbrev one : ℕ := 3
/-- The numbers 1 and 2. -/
abbrev two : ℕ := 4
/-- Three functions. -/
abbrev same : ℕ := 5
/-- Three functions. -/
abbrev say : ℕ := 6
/-- Three functions. -/
abbrev cons : ℕ := 7

/-- Which symbols are functions. -/
def isFun (c : ℕ) : Bool := c == same || c == say || c == cons

/-- Variables of the programs. -/
inductive Var
  | f
  | g
  | v
  | x
  | y
  | z
  deriving DecidableEq

open Var

/-- A list. -/
abbrev list (head : Code Var) (args : List (Code Var)) : Code Var := .list head args

/-- A variable of the program, as a term. -/
abbrev var (a : Var) : Tm (Names Var) := .var (.inl a)

/-- A new variable, as a term. -/
abbrev new (n : ℕ) : Tm (Names Var) := .var (.inr n)

/-- `(head args …)` as a term. -/
abbrev tuple (head : Tm (Names Var)) (args : List (Tm (Names Var))) : Tm (Names Var) :=
  .app head (args.foldr .app nil)

/-! ## Which goals come from the text -/

/-- **All data are read at once**, also behind a call. In `(pair ($f 1) (k $f))` the list `(k $f)` is part of
what meets the value, and `($f 1)` comes afterwards. So `(let (pair ($f 1) (k $f)) $x $f)` gives `f` if `$x` is
`(pair (made 1) (k f))`. -/
theorem reads_all_data_at_once :
    written isFun (list (.sym pair) [list (.var f) [.sym one], list (.sym k) [.var f]]) 0 =
      ⟨tuple (.sym pair) [new 0, tuple (.sym k) [var f]],
        [.apply (.inl f) (.app (.sym one) nil) (new 0)], 1⟩ := by
  decide

/-- **A value that is itself a let** shows its body, and its goals come where the calls of the value come. In
`(let (pair ($f 1) $y) (let $z (say 2) (pair $z ($g $z))) $y)` the pattern meets `(pair $z T₂)`; then come the
call of the pattern, the inner let with its call, the call in its body, and the outer body. -/
theorem value_is_a_let :
    (written isFun (.letIn (list (.sym pair) [list (.var f) [.sym one], .var y])
      (.letIn (.var z) (list (.sym say) [.sym two]) (list (.sym pair) [.var z, list (.var g) [.var z]]))
      (.var y)) 0) =
      ⟨var y,
        [.meet (tuple (.sym pair) [new 0, var y]) (tuple (.sym pair) [var z, new 2]),
          .apply (.inl f) (.app (.sym one) nil) (new 0),
          .meet (var z) (new 1),
          .call say (.app (.sym two) nil) (new 1),
          .apply (.inl g) (.app (var z) nil) (new 2)], 3⟩ := by
  decide

/-- **A list that is built by a function comes last.** The caller of
`(= (h $x) (let (pair (say $z)) $x (cons $z ())))` wants the result `wanted`. This meets a new variable, and the
list meets it only when `cons` has its turn, after `say` has printed. -/
theorem cons_comes_last (wanted : Tm (Names Var)) :
    bodyGoals isFun wanted (.letIn (list (.sym pair) [list (.sym say) [.var z]]) (.var x)
      (list (.sym cons) [.var z, .sym 0])) 0 =
      [.meet wanted (new 1),
        .meet (tuple (.sym pair) [new 0]) (var x),
        .call say (.app (var z) nil) (new 0),
        .call cons (.app (var z) (.app nil nil)) (new 1)] := by
  have goals : (written isFun (.letIn (list (.sym pair) [list (.sym say) [.var z]]) (.var x)
      (list (.sym cons) [.var z, .sym 0])) 0) = ⟨new 1,
        [.meet (tuple (.sym pair) [new 0]) (var x), .call say (.app (var z) nil) (new 0),
          .call cons (.app (var z) (.app nil nil)) (new 1)], 2⟩ := by
    decide
  rw [bodyGoals, goals]

/-! ## Where the pattern may not be matched directly -/

/-- `(pair $f ($f $x))` -/
def nameInPattern : Code Var := list (.sym pair) [.var f, list (.var f) [.var x]]

/-- **The name of the function stands in the value**: `(let (pair $f ($f $x)) (pair same 1) $x)`. The meeting
binds `$f` to `same`, and then `($f $x)` is a call.

* The test finds this: `$f` occurs before it is a head.
* At its turn `$f` is a function.
* The call wants the result 1. Since `same` gives back its argument, `$x` is 1.
* The direct match has no answer, since the list `($f $x)` is not 1. -/
theorem name_in_the_pattern :
    let value : Tm (Names Var) := tuple (.sym pair) [.sym same, .sym one]
    let met := equal (written isFun nameInPattern 0).visible value Set.univ
    (written isFun nameInPattern 0).goals = [.apply (.inl f) (.app (var x) nil) (new 0)] ∧
      firstTime [] [] (.meet (written isFun nameInPattern 0).visible value ::
        (written isFun nameInPattern 0).goals) = false ∧
      FunctionNow isFun (.inl f) met ∧
      (equal (new 0) (var x) met).Nonempty ∧ (∀ θ ∈ equal (new 0) (var x) met, θ (.inl x) = .sym one) ∧
      equal nameInPattern.data value Set.univ = ∅ := by
  have read : written isFun nameInPattern 0 =
      ⟨tuple (.sym pair) [var f, new 0], [.apply (.inl f) (.app (var x) nil) (new 0)], 1⟩ := by
    decide
  dsimp only
  rw [read]
  refine ⟨rfl, by decide, ⟨same, by decide, ?_⟩, ⟨fun y => ?_, ⟨trivial, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro θ ⟨-, met⟩
    simp only [value, List.foldr, Tm.app.injEq, true_and, and_true] at met
    exact met.1
  · exact match y with
      | .inl f => .sym same
      | _ => .sym one
  · rfl
  · rfl
  · rintro θ ⟨⟨-, met⟩, wanted⟩
    simp only [value, List.foldr, Tm.app.injEq, true_and, and_true] at met wanted
    exact wanted ▸ met.2
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro θ ⟨-, met⟩
    simp only [nameInPattern, list, Code.data, dataOf, value, List.foldr, Tm.app.injEq, and_true,
      reduceCtorEq, and_false] at met

/-- `(pair ($f $x) ($f $y))` -/
def twoLists : Code Var := list (.sym pair) [list (.var f) [.var x], list (.var f) [.var y]]

/-- `(pair (same 1) (same 2))`, as data that is already known. -/
def twoCalls : Val := .app (.sym pair) (.app (.app (.sym same) (.app (.sym one) nil))
  (.app (.app (.sym same) (.app (.sym two) nil)) nil))

/-- **One head for two lists**: `(let (pair ($f $x) ($f $y)) $v $y)`, where `$v` is `(pair (same 1) (same 2))`.
The first list is data, and binds `$f`. When the turn of the second comes, `$f` is a function.

* The test finds this: `$f` occurs in the first list before it is the head of the second.
* The call wants the result `(same 2)`, and gives back its argument, so `$y` is `(same 2)`.
* The direct match says that `$y` is 2. -/
theorem head_of_two_lists :
    let known : Known Var := {θ | θ (.inl v) = twoCalls}
    let first := knownAfter [.meet (tuple (.sym pair) [new 0, new 1]) (var v),
      .apply (.inl f) (.app (var x) nil) (new 0)] known
    written isFun twoLists 0 = ⟨tuple (.sym pair) [new 0, new 1],
        [.apply (.inl f) (.app (var x) nil) (new 0), .apply (.inl f) (.app (var y) nil) (new 1)], 2⟩ ∧
      firstTime [.inl v] [] (.meet (written isFun twoLists 0).visible (var v) ::
        (written isFun twoLists 0).goals) = false ∧
      FunctionNow isFun (.inl f) first ∧
      (∀ θ ∈ equal (new 1) (var y) first, θ (.inl y) = .app (.sym same) (.app (.sym two) nil)) ∧
      (∀ θ ∈ equal twoLists.data (var v) known, θ (.inl y) = .sym two) ∧
      (equal twoLists.data (var v) known).Nonempty := by
  have second : ∀ θ : Names Var → Val,
      θ ∈ knownAfter [.meet (tuple (.sym pair) [new 0, new 1]) (var v),
        .apply (.inl f) (.app (var x) nil) (new 0)] {θ | θ (.inl v) = twoCalls} →
      θ (.inl f) = .sym same ∧ θ (.inr 1) = .app (.sym same) (.app (.sym two) nil) := by
    rintro θ ⟨⟨known, met⟩, wanted⟩
    simp only [Set.mem_ofPred_eq] at known
    simp only [value, List.foldr, known, twoCalls, Tm.app.injEq, true_and, and_true] at met wanted
    rw [met.1] at wanted
    simp only [Tm.app.injEq] at wanted
    exact ⟨wanted.1.symm, met.2⟩
  dsimp only
  refine ⟨by decide, by decide, ⟨same, by decide, fun θ inside => (second θ inside).1⟩, ?_, ?_, ?_⟩
  · rintro θ ⟨inside, wanted⟩
    exact Eq.trans (Eq.symm wanted) (second θ inside).2
  · rintro θ ⟨known, met⟩
    simp only [Set.mem_ofPred_eq] at known
    simp only [twoLists, list, Code.data, dataOf, value, known, twoCalls, Tm.app.injEq, true_and,
      and_true] at met
    exact met.2.2
  · refine ⟨fun y => ?_, ?_, ?_⟩
    · exact match y with
        | .inl v => twoCalls
        | .inl f => .sym same
        | .inl x => .sym one
        | _ => .sym two
    · rfl
    · rfl

/-- **The wanted result names the function**: `(= (h $v) (let ($f $x) $v $f))`, called by somebody who wants
`same`. The wanted result meets the body `$f` before anything else, and `($f $x)` is a call. The test finds
this, if what the wanted result has met counts as something that has occurred. -/
theorem name_is_wanted :
    bodyGoals isFun (.sym same) (.letIn (list (.var f) [.var x]) (.var v) (.var f)) 0 =
      [.meet (.sym same) (var f), .meet (new 0) (var v), .apply (.inl f) (.app (var x) nil) (new 0)] ∧
      FunctionNow isFun (.inl f) (equal (.sym same) (var f) (Set.univ : Known Var)) ∧
      firstTime [] [] (bodyGoals isFun (.sym same)
        (.letIn (list (.var f) [.var x]) (.var v) (.var f)) 0) = false := by
  have read : written isFun (.letIn (list (.var f) [.var x]) (.var v) (.var f)) 0 =
      ⟨var f, [.meet (new 0) (var v), .apply (.inl f) (.app (var x) nil) (new 0)], 1⟩ := by
    decide
  rw [bodyGoals, read]
  exact ⟨rfl, ⟨same, by decide, fun θ inside => Eq.symm inside.2⟩, by decide⟩

/-! ## Where it always may -/

/-- **A list in front**: `(($f $x) $y)` passes the test, whatever it meets, as long as `$f` has not occurred
before. The head of the outer list is the result of the inner one, which is a list then. -/
theorem list_in_front :
    (written isFun (list (list (.var f) [.var x]) [.var y]) 0).goals =
      [.apply (.inl f) (.app (var x) nil) (new 0), .apply (.inr 0) (.app (var y) nil) (new 1)] ∧
      firstTime [.inl v] [] (.meet (written isFun (list (list (.var f) [.var x]) [.var y]) 0).visible
        (var v) :: (written isFun (list (list (.var f) [.var x]) [.var y]) 0).goals) = true := by
  decide

/-- **Two heads**: `(pair ($f $x) ($g $f))` passes it, too. `$f` occurs again, but later. -/
theorem other_head :
    firstTime [.inl v] []
      (.meet (written isFun (list (.sym pair) [list (.var f) [.var x], list (.var g) [.var f]]) 0).visible
        (var v) ::
      (written isFun (list (.sym pair) [list (.var f) [.var x], list (.var g) [.var f]]) 0).goals) =
        true := by
  decide

/-! ## New variables have to be new -/

/-- **One new variable for two calls** says that both have the same result. `(pair T₀ T₁)` meets `(pair 1 2)`,
and `(pair T₀ T₀)` does not. -/
theorem one_variable_for_two :
    (equal (tuple (.sym pair) [new 0, new 1]) (tuple (.sym pair) [.sym one, .sym two])
      (Set.univ : Known Var)).Nonempty ∧
      equal (tuple (.sym pair) [new 0, new 0]) (tuple (.sym pair) [.sym one, .sym two])
        (Set.univ : Known Var) = ∅ := by
  constructor
  · refine ⟨fun y => ?_, trivial, ?_⟩
    · exact match y with
        | .inr 0 => .sym one
        | _ => .sym two
    · rfl
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro θ ⟨-, met⟩
    simp only [value, List.foldr, Tm.app.injEq, true_and, and_true] at met
    have := met.1.symm.trans met.2
    simp at this

end Mettapedia.Machines.MixedExecution.LetPatterns.Examples
