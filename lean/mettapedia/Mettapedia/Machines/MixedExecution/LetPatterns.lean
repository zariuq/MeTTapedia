module

public import Mettapedia.Machines.AnswerRecipes.Recipes
public import Mettapedia.Machines.MixedExecution.Interchangeable

/-!
# Calls in the pattern of a let

In `(let P V B)` the pattern `P` may contain calls, and so may the value `V`. Lists of data and calls look
alike: `($f $x)` is a call if `$f` is a function, and otherwise a list of two elements.

## How a let is done

1. **Everything that is written is read once** (`written`). A list whose head is a symbol that is no function,
   or itself a list, is data. A list whose head is a function is a call, and a list whose head is a variable
   may turn out to be one. In the place of each of these two stands a new variable. The rest is what is
   *visible*, also behind calls and between them.
2. **The visible part of the pattern meets the visible part of the value.** For a value that is itself a let,
   or some expressions in order, the visible part is that of its last expression.
3. **Then the calls are made, and only they**: first those of the pattern, then those of the value; for each
   list first those in its head, then those in its arguments from left to right, then the list itself. The
   result of each meets the new variable that stands for it. Data are not looked at again.
4. Then comes the body. If the let is the body of a function, its visible part has met the result that the
   caller wants before all this.

A list whose head is a variable is decided **when its turn comes**: if the head is bound to a function then, it
is a call, and otherwise it is data and meets its variable (`Goal.apply`).

## What is proved

In `Machines.MixedExecution.DirectMatch`:

* **`direct_match`**: the pattern may be matched against the value as it is, without any goal, if each of its
  heads is no function when its turn comes (`DataAtTheirTurn`). This holds with the count of steps of
  `StandsFor`, so it may be done at all places at once, also in functions that call themselves. It holds
  whatever the functions do and whatever comes after the let.
* **`direct_match_only_if`**: if one of the heads is a function when its turn comes, and the value contains no
  call, then there are functions for which the two differ. So the condition is exact.
* **`firstTime_data`**: a test that can be made when the program is compiled. Each head variable has to occur
  for the first time where it is a head: not before the let, nor in the wanted result, nor in the visible
  part of the pattern or of the value, nor in a call of the pattern that comes earlier. A head that is the
  result of an earlier list needs no test.
* `Examples`: the order of the goals for small programs, and programs in which direct matching is wrong.

Here: how code is read, what its goals do, and that goals that call nothing are passed without anybody seeing
it (`data_passed`, `data_fails`). `Machines.MixedExecution.EarlierComparison` says when something that would be compared after the calls may be
compared before them.

## The store

What is known of the variables is the set of all their values that satisfy the equations made so far
(`Known`). A meeting takes away the values for which the two sides differ, and fails if none are left. This is
what unification computes (`GSLT.LanguageDef.DestinationPassing.ExactStore`), without its order. A variable is
bound to a function if it has this value in all that are left.

What the functions do is not fixed: they may have any number of answers, in an order, effects, errors, and may
never come to an end.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.LetPatterns

open AnswerRecipes (Tm)
open Mettapedia.Machines.CreditSimulation

/-! ## Code, and what is read of it -/

/-- **Code as it is written.** Symbols are numbers. -/
inductive Code (V : Type) where
  | var (x : V)
  | sym (c : ℕ)
  /-- `(head arg …)` -/
  | list (head : Code V) (args : List (Code V))
  /-- `(let pattern value body)` -/
  | letIn (pattern value body : Code V)
  /-- `(progn first last)` -/
  | inOrder (first last : Code V)

/-- The variables of the program, and new ones, which stand for calls. -/
abbrev Names (V : Type) := V ⊕ ℕ

/-- The empty list. A list is `app head rest`, where `rest` holds the arguments and ends with `nil`. -/
abbrev nil {Y : Type} : Tm Y := .sym 0

/-- **What has to be done, one after the other.** -/
inductive Goal (V : Type) where
  /-- Two terms meet. -/
  | meet (s t : Tm (Names V))
  /-- A function is called. Its result meets `result`. -/
  | call (f : ℕ) (args result : Tm (Names V))
  /-- A list whose head is a variable: a call if the head is a function now, and otherwise data. -/
  | apply (head : Names V) (args result : Tm (Names V))
  /-- From here on nobody mentions the new variables from `first` up to `next`. Nothing is done here. -/
  | forget (first next : ℕ)
  deriving DecidableEq

/-- What is read of some code: its visible part, its calls, and the next new variable. -/
structure Written (V : Type) where
  visible : Tm (Names V)
  goals : List (Goal V)
  next : ℕ
  deriving DecidableEq

variable {V : Type}

/-- A list, after its head and its arguments have been read. -/
def listed (isFun : ℕ → Bool) (head args : Written V) : Written V :=
  match head.visible with
  | .sym c =>
      if isFun c then
        ⟨.var (.inr args.next),
          head.goals ++ args.goals ++ [.call c args.visible (.var (.inr args.next))], args.next + 1⟩
      else ⟨.app (.sym c) args.visible, head.goals ++ args.goals, args.next⟩
  | .var y =>
      ⟨.var (.inr args.next),
        head.goals ++ args.goals ++ [.apply y args.visible (.var (.inr args.next))], args.next + 1⟩
  | .app s t => ⟨.app (.app s t) args.visible, head.goals ++ args.goals, args.next⟩

mutual
/-- **What is read of some code**, if new variables begin with `n`. `isFun` says which symbols are
functions now. -/
def written (isFun : ℕ → Bool) : Code V → ℕ → Written V
  | .var x, n => ⟨.var (.inl x), [], n⟩
  | .sym c, n => ⟨.sym c, [], n⟩
  | .list head args, n =>
      listed isFun (written isFun head n) (writtenAll isFun args (written isFun head n).next)
  | .letIn pattern value body, n =>
      let p := written isFun pattern n
      let v := written isFun value p.next
      let b := written isFun body v.next
      ⟨b.visible, .meet p.visible v.visible :: (p.goals ++ (v.goals ++ b.goals)), b.next⟩
  | .inOrder first last, n =>
      let f := written isFun first n
      let l := written isFun last f.next
      ⟨l.visible, f.goals ++ l.goals, l.next⟩
/-- The same for the arguments of a list, from left to right. -/
def writtenAll (isFun : ℕ → Bool) : List (Code V) → ℕ → Written V
  | [], n => ⟨nil, [], n⟩
  | a :: as, n =>
      let f := written isFun a n
      let r := writtenAll isFun as f.next
      ⟨.app f.visible r.visible, f.goals ++ r.goals, r.next⟩
end

/-- **The goals of a function's body**, if the caller wants the result `wanted`: first this meets the visible
part of the body. -/
def bodyGoals (isFun : ℕ → Bool) (wanted : Tm (Names V)) (body : Code V) (n : ℕ) : List (Goal V) :=
  .meet wanted (written isFun body n).visible :: (written isFun body n).goals

/-- **The goals of a let**: the visible parts of pattern and value meet; then come the calls of the pattern,
those of the value, and the body. -/
theorem goals_of_let (isFun : ℕ → Bool) (pattern value body : Code V) (n : ℕ) :
    let p := written isFun pattern n
    let v := written isFun value p.next
    let b := written isFun body v.next
    (written isFun (.letIn pattern value body) n).goals =
      .meet p.visible v.visible :: (p.goals ++ (v.goals ++ b.goals)) := by
  simp only [written]

/-- **A value that is itself a let** shows the visible part of its body, and all its goals come at the place
of the calls of the value. -/
theorem visible_of_let (isFun : ℕ → Bool) (pattern value body : Code V) (n : ℕ) :
    (written isFun (.letIn pattern value body) n).visible =
      (written isFun body (written isFun value (written isFun pattern n).next).next).visible := by
  simp only [written]

/-- **And one that is some expressions in order** shows the visible part of the last. -/
theorem visible_of_inOrder (isFun : ℕ → Bool) (first last : Code V) (n : ℕ) :
    (written isFun (.inOrder first last) n).visible =
      (written isFun last (written isFun first n).next).visible := by
  simp only [written]

/-! ## What is known of the variables -/

/-- Values. -/
abbrev Val := Tm Empty

/-- **What is known**: the values of all variables that satisfy the equations made so far. -/
abbrev Known (V : Type) := Set (Names V → Val)

/-- The value of a term. -/
def value {Y : Type} (θ : Y → Val) : Tm Y → Val
  | .var y => θ y
  | .sym c => .sym c
  | .app s t => .app (value θ s) (value θ t)

theorem value_congr {Y : Type} {θ θ' : Y → Val} {t : Tm Y} (same : ∀ y ∈ t.vars, θ y = θ' y) :
    value θ t = value θ' t := by
  induction t with
  | var y => exact same y (List.mem_singleton_self y)
  | sym c => rfl
  | app s t ihs iht =>
      exact congrArg₂ Tm.app (ihs fun y inside => same y (List.mem_append_left _ inside))
        (iht fun y inside => same y (List.mem_append_right _ inside))

/-- What is known after two terms have met. -/
def equal (s t : Tm (Names V)) (σ : Known V) : Known V := {θ | θ ∈ σ ∧ value θ s = value θ t}

/-- The variable is bound to a function. -/
def FunctionNow (isFun : ℕ → Bool) (y : Names V) (σ : Known V) : Prop :=
  ∃ f, isFun f = true ∧ ∀ θ ∈ σ, θ y = .sym f

/-- Not one of the new variables from `a` up to `b`. -/
def Outside (a b : ℕ) (y : Names V) : Prop := ∀ n, a ≤ n → n < b → y ≠ .inr n

/-- What is known if nothing is said of the new variables from `a` up to `b`. -/
def forgotten (a b : ℕ) (σ : Known V) : Known V :=
  {θ | ∃ θ' ∈ σ, ∀ y, Outside a b y → θ' y = θ y}

/-- Nothing is known yet of the new variables from `a` up to `b`. -/
def New (a b : ℕ) (σ : Known V) : Prop :=
  ∀ θ ∈ σ, ∀ θ', (∀ y, Outside a b y → θ' y = θ y) → θ' ∈ σ

/-! ## Goals, one after the other -/

section Rows

variable {B S E X : Type*}

/-- The work of doing goals one after the other. -/
abbrev Row (V : Type) (B S E X : Type*) :=
  Work (Goal V × Known V) (List (Goal V)) B S (Known V) E X

/-- **Goals, one after the other**, if so much is known. The answer is what is known in the end. -/
def row : List (Goal V) → Known V → Row V B S E X
  | [], σ => .answer σ
  | g :: gs, σ => .andThen (.call (g, σ)) gs

open Classical in
/-- An answer, if there are values left. -/
noncomputable def answerIf (σ : Known V) : Row V B S E X := if σ.Nonempty then .answer σ else .ends

variable (isFun : List E → ℕ → Bool)
  (fn : List E → ℕ → Tm (Names V) → Tm (Names V) → Known V → Row V B S E X)

open Classical in
/-- **How a goal is begun**, after the effects `past`. `isFun` says which symbols are functions then, and `fn`
what a function does with its arguments, the result that is wanted, and what is known. -/
noncomputable def begun (past : List E) : Goal V × Known V → Row V B S E X
  | (.meet s t, σ) => answerIf (equal s t σ)
  | (.call f args result, σ) => fn past f args result σ
  | (.apply y args result, σ) =>
      if bound : FunctionNow (isFun past) y σ then fn past bound.choose args result σ
      else answerIf (equal result (.app (.var y) args) σ)
  | (.forget a b, σ) => answerIf (forgotten a b σ)

/-- A program whose goals come one after the other. Its evaluators and boxes are those of `P`. -/
noncomputable def inRows (P : Program (Goal V × Known V) (List (Goal V)) B S (Known V) E X) :
    Program (Goal V × Known V) (List (Goal V)) B S (Known V) E X :=
  { P with after := row, general := begun isFun fn }

/-! ### Goals that are no calls -/

/-- What is known after a goal, if every list is data. -/
def Goal.then_ : Goal V → Known V → Known V
  | .meet s t, σ => equal s t σ
  | .call f args result, σ => equal result (.app (.sym f) args) σ
  | .apply y args result, σ => equal result (.app (.var y) args) σ
  | .forget a b, σ => forgotten a b σ

/-- **Each goal calls nothing when its turn comes**: no head is a function then. -/
def DataAtTheirTurn (isFun : ℕ → Bool) : List (Goal V) → Known V → Prop
  | [], _ => True
  | g :: gs, σ =>
      (match g with
        | .call _ _ _ => False
        | .apply y _ _ => ¬ FunctionNow isFun y σ
        | _ => True) ∧
      ((g.then_ σ).Nonempty → DataAtTheirTurn isFun gs (g.then_ σ))

/-- What is known after goals that call nothing. -/
def knownAfter (gs : List (Goal V)) (σ : Known V) : Known V := gs.foldl (fun σ g => g.then_ σ) σ

theorem equal_empty (s t : Tm (Names V)) : equal s t (∅ : Known V) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ inside => inside.1

theorem forgotten_empty (a b : ℕ) : forgotten a b (∅ : Known V) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, inside, _⟩ => inside

theorem then_empty (g : Goal V) : g.then_ (∅ : Known V) = ∅ := by
  cases g with
  | meet s t => exact equal_empty s t
  | call f args result => exact equal_empty _ _
  | apply y args result => exact equal_empty _ _
  | forget a b => exact forgotten_empty a b

theorem knownAfter_empty (gs : List (Goal V)) : knownAfter gs (∅ : Known V) = ∅ := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [knownAfter, List.foldl_cons, then_empty]; exact ih

variable {isFun} {fn} {P : Program (Goal V × Known V) (List (Goal V)) B S (Known V) E X}

/-- A goal that calls nothing gives one answer, or none. -/
theorem begun_data {past : List E} {g : Goal V} {gs : List (Goal V)} {σ : Known V}
    (data : DataAtTheirTurn (isFun past) (g :: gs) σ) :
    begun isFun fn past (g, σ) = answerIf (g.then_ σ) := by
  cases g with
  | meet s t => rfl
  | call => exact data.1.elim
  | apply y args result => exact dite_eq_right data.1
  | forget a b => rfl

/-- The first step of a row begins its first goal. -/
theorem row_begins (past : List E) (g : Goal V) (gs : List (Goal V)) (σ : Known V) :
    (inRows isFun fn P).handingOver past (row (g :: gs) σ) =
      .works (.andThen (begun isFun fn past (g, σ)) gs) := rfl

/-- One goal that gives one answer: the other goals come after two steps. -/
theorem row_answers {past : List E} {g : Goal V} {gs : List (Goal V)} {σ σ' : Known V}
    (answers : begun isFun fn past (g, σ) = .answer σ') :
    Quietly ((inRows isFun fn P).handingOver past) 2 (row (g :: gs) σ)
      (.either (row gs σ') (.andThen .ends gs)) :=
  .step (w₁ := .andThen (.answer σ') gs)
    (by simp only [row, Program.does, inRows, answers, Program.thenGoals]) (.step rfl (.stay _))

/-- One goal that gives none: the end comes after one step. -/
theorem row_fails {past : List E} {g : Goal V} {gs : List (Goal V)} {σ : Known V}
    (fails : begun isFun fn past (g, σ) = .ends) :
    Quietly ((inRows isFun fn P).handingOver past) 1 (row (g :: gs) σ) (.andThen .ends gs) :=
  .step (w₁ := .andThen .ends gs)
    (by simp only [row, Program.does, inRows, fails, Program.thenGoals]) (.stay _)

/-- **Goals that call nothing are passed**: what stands for the goals after them, with what is then known,
stands for all of them. -/
theorem data_passed {past : List E} {gs hs : List (Goal V)} {σ : Known V}
    (data : DataAtTheirTurn (isFun past) gs σ) (left : (knownAfter gs σ).Nonempty) {v : Row V B S E X}
    (stands : StandsFor (inRows isFun fn P).handingOver (inRows isFun fn P).handingOver 0 past v
      (row hs (knownAfter gs σ))) :
    StandsFor (inRows isFun fn P).handingOver (inRows isFun fn P).handingOver 0 past v
      (row (gs ++ hs) σ) := by
  induction gs generalizing σ with
  | nil => exact stands
  | cons g gs ih =>
      have some : (g.then_ σ).Nonempty := by
        by_contra none
        rw [knownAfter, List.foldl_cons, Set.not_nonempty_iff_eq_empty.mp none] at left
        exact absurd left (by
          have := knownAfter_empty (V := V) gs
          rw [knownAfter] at this
          rw [this]
          exact Set.not_nonempty_empty)
      have others := ih (data.2 some) left stands
      have answers : begun isFun fn past (g, σ) = .answer (g.then_ σ) := by
        rw [begun_data data]
        exact ite_eq_left some
      refine .before (row_answers answers) (.mono ?_ (zero_le (a := (0 : ℕ∞) + (2 : ℕ))))
      have both := others.trans (StandsFor.leftover (v := .andThen .ends (gs ++ hs)) (fun _ => rfl) past _)
      rwa [zero_add] at both

/-- **Goals that call nothing, if they do not fit together**: the end comes, and nobody sees anything. -/
theorem data_fails {past : List E} {gs hs : List (Goal V)} {σ : Known V}
    (data : DataAtTheirTurn (isFun past) gs σ) (some : σ.Nonempty)
    (nothing : ¬ (knownAfter gs σ).Nonempty) :
    ∃ n w, Quietly ((inRows isFun fn P).handingOver past) (n + 1) (row (gs ++ hs) σ) w ∧
      (inRows isFun fn P).handingOver past w = .ends := by
  induction gs generalizing σ with
  | nil => exact absurd some nothing
  | cons g gs ih =>
      by_cases more : (g.then_ σ).Nonempty
      · have answers : begun isFun fn past (g, σ) = .answer (g.then_ σ) := by
          rw [begun_data data]
          exact ite_eq_left more
        obtain ⟨n, w, ran, stopped⟩ := ih (data.2 more) more nothing
        refine ⟨2 + (n + 1), .andThen .ends (gs ++ hs),
          (row_answers answers).trans ((ran.either (.andThen .ends (gs ++ hs))).last ?_), rfl⟩
        simp only [Program.does, stopped, orElse]
      · have fails : begun isFun fn past (g, σ) = .ends := by
          rw [begun_data data]
          exact ite_eq_right more
        exact ⟨0, _, row_fails fails, rfl⟩

end Rows

end Mettapedia.Machines.MixedExecution.LetPatterns
