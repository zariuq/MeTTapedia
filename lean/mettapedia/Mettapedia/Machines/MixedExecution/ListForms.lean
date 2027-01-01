module

public import Mettapedia.Machines.MixedExecution.Grouping

/-!
# Going through a list

A list form runs some code `E` for each element of a list, one after the other. `map` collects the results in a list,
`fold` hands an accumulator on. Whoever interprets a program does this in a loop. A program can do the same by a
recursion:

    R(())    = ()              R(x :: t)    = E(x) :: R(t)
    R((), a) = a               R(x :: t, a) = R(t, E(a, x))

The loop has its results in its hands, and in the end makes a list of them. The recursion has them in all the calls
that wait, and puts them together on the way back.

* **`map_as_recursion`**, **`fold_as_recursion`**: nobody who watches can tell the two apart, wherever they occur
  (`agrees`). `E` may have effects, errors, several answers or none, and may run for ever; it may change the program,
  and so may others between two answers. An element may be anything, also a variable, or two elements that share one.

## What has to be true

* **What is run for an element is the same goal.** The loop may use new copies of what `E` has captured, one for each
  element. Then these copies must be what was captured itself (`map_with_captures`): so it has to be ground when
  the form is entered. Nothing is asked of the elements.
* What belongs to one element has to stay with it: if `E` is the value of a function, the box that catches the errors of
  its call; and the box in which a cut acts. These are parts of the goal here.
* **The list of the results meets what is wanted when all elements have been run**, and not before. Here it is the
  answer of the form, and what comes after it is the same goal in both.

`ListFormsControls` has a program for each of them that breaks without it. `Machines.MapAtomLowering` is about answers
alone, of code without effects, and about how the code of `E` is kept.

The recursion makes more steps for putting the results together, and for what is left of the waiting calls. This is
counted: making a list of `n` results is taken to cost the loop `2 * n` steps (`Goal.builds`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution.ListForms

open Mettapedia.Machines.CreditSimulation

attribute [local enat_to_nat_top] add_top

/-- Sums and comparisons of credits, which are numbers or `⊤`. -/
local macro "credits" : tactic => `(tactic| (enat_to_nat <;> omega))

universe u

/-- **What there is to do.** -/
inductive Goal (O V : Type u) : Type u where
  /-- Anything else. -/
  | other (o : O)
  /-- The loop of `map`: these results are there, and these elements are left. `body i x` is run for the element `x`
  with the number `i`. -/
  | mapping (body : ℕ → V → Goal O V) (results rest : List V)
  /-- A list is made of the results, in `n` more steps. -/
  | builds (n : ℕ) (results : List V)
  /-- The loop of `fold`: the accumulator is `a`. -/
  | folding (body : ℕ → V → V → Goal O V) (i : ℕ) (a : V) (rest : List V)
  /-- The recursion for `map`. -/
  | mapped (body : V → Goal O V) (items : List V)
  /-- The recursion for `fold`. -/
  | folded (body : V → V → Goal O V) (a : V) (items : List V)

/-- What waits for an answer. -/
inductive Waits (C O V : Type u) where
  | other (c : C)
  /-- The loop of `map` waits for the result of an element. -/
  | collects (body : ℕ → V → Goal O V) (results rest : List V)
  /-- The loop of `fold` waits for the next accumulator. -/
  | accumulates (body : ℕ → V → V → Goal O V) (i : ℕ) (rest : List V)
  /-- When the result of an element is there, the recursion goes on with these elements. -/
  | goesOn (body : V → Goal O V) (items : List V)
  /-- This result comes before the others. -/
  | puts (result : V)
  | goesOnWith (body : V → V → Goal O V) (items : List V)

/-- How lists are values. -/
structure Lists (V : Type u) where
  nil : V
  cons : V → V → V

/-- A list as a value. -/
def Lists.of {V : Type u} (L : Lists V) (vs : List V) : V := vs.foldr L.cons L.nil

section Programs

variable {C O V : Type u} {B S E X : Type*}

/-- The work of these programs. -/
abbrev Task (C O V : Type u) (B S E X : Type*) := Work (Goal O V) (Waits C O V) B S V E X

variable (L : Lists V) (base : Program (Goal O V) (Waits C O V) B S V E X)

/-- `R(items)` -/
def mapStep (body : V → Goal O V) : List V → Task C O V B S E X
  | [] => .answer L.nil
  | x :: rest => .andThen (.call (body x)) (.goesOn body rest)

/-- `R(items, a)` -/
def foldStep (body : V → V → Goal O V) (a : V) : List V → Task C O V B S E X
  | [] => .answer a
  | x :: rest => .andThen (.call (body a x)) (.goesOnWith body rest)

/-- **A program with list forms.** The rest is as in `base`. `use` and `useFold` say which of them are done by a
recursion, and with which code. -/
def program (use : (ℕ → V → Goal O V) → List V → Option (V → Goal O V))
    (useFold : (ℕ → V → V → Goal O V) → V → List V → Option (V → V → Goal O V)) :
    Program (Goal O V) (Waits C O V) B S V E X where
  ask := base.ask
  answered := base.answered
  ended := base.ended
  raised := base.raised
  after
    | .other c, a => base.after (.other c) a
    | .collects body results rest, v => .call (.mapping body (results ++ [v]) rest)
    | .accumulates body i rest, a => .call (.folding body (i + 1) a rest)
    | .goesOn body items, v => .andThen (.call (.mapped body items)) (.puts v)
    | .puts v, l => .answer (L.cons v l)
    | .goesOnWith body items, a => .call (.folded body a items)
  general past
    | .other o => base.general past (.other o)
    | .mapping _ results [] => .call (.builds (2 * results.length) results)
    | .mapping body results (x :: rest) =>
        .andThen (.call (body results.length x)) (.collects body results rest)
    | .builds 0 results => .answer (L.of results)
    | .builds (n + 1) results => .call (.builds n results)
    | .folding _ _ a [] => .answer a
    | .folding body i a (x :: rest) => .andThen (.call (body i a x)) (.accumulates body i rest)
    | .mapped body items => mapStep L body items
    | .folded body a items => foldStep body a items
  native past
    | .other o => base.native past (.other o)
    | .mapping body [] items => (use body items).map fun body' => mapStep L body' items
    | .folding body 0 a items => (useFold body a items).map fun body' => foldStep body' a items
    | _ => none

end Programs

section Laws

variable {C O V : Type u} {B S E X : Type*} {L : Lists V} {base : Program (Goal O V) (Waits C O V) B S V E X}
  {use : (ℕ → V → Goal O V) → List V → Option (V → Goal O V)}
  {useFold : (ℕ → V → V → Goal O V) → V → List V → Option (V → V → Goal O V)}

/-- What has answered and has nothing more to give costs one step when others come back to it. -/
theorem answer_and_nothing (past : List E) (a : V) (k : Waits C O V) :
    StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver 1 past
      (.either (.answer a) (.andThen .ends k)) (.answer a) := by
  refine .of_step (.answers (n := 0) (k' := 1) (.stay _) rfl (fun later _ => ?_) (by credits))
  have ended : StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver 0
      later (.andThen .ends k) .ends := .of_step (.ends (.stay _) rfl)
  have one := ended.after (n := 1) (v := .either .ends (.andThen .ends k)) (.step rfl (.stay _))
  exact one.mono (by credits)

/-- **On the way back** the results are put together, two steps for each of them. -/
theorem way_back (past : List E) (results : List V) (l : V) :
    StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver
      ((2 * results.length : ℕ) : ℕ∞) past (thenAll (.answer l) (results.map .puts))
      (.answer (results.foldl (fun l v => L.cons v l) l)) := by
  induction results generalizing l with
  | nil => exact .refl _ past _
  | cons v results ih =>
      have one : StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver
          (1 + (1 : ℕ)) past (.andThen (.answer l) (.puts v)) (.answer (L.cons v l)) :=
        (answer_and_nothing past (L.cons v l) (.puts v)).after (.step rfl (.stay _))
      have all := (one.thenAll (results.map .puts)).trans (ih (L.cons v l))
      refine all.mono (le_of_eq ?_)
      simp only [List.length_cons]
      push_cast
      ring

/-- The loop makes the list. -/
theorem makes_list (past : List E) (n : ℕ) (results : List V) :
    Quietly ((program L base use useFold).handingOver past) (n + 1) (.call (.builds n results))
      (.answer (L.of results)) := by
  induction n with
  | zero => exact .step rfl (.stay _)
  | succ n ih => exact .step rfl ih

/-- The recursion, with the results that wait, stands for the loop that has them. -/
theorem mapped_for_mapping {body' : ℕ → V → Goal O V} {body : V → Goal O V} (same : ∀ i, body' i = body)
    (rest : List V) : ∀ (results : List V) (past : List E),
    StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver 0 past
      (thenAll (.call (.mapped body rest)) (results.reverse.map .puts)) (.call (.mapping body' results rest)) := by
  induction rest with
  | nil =>
      intro results past
      have back := way_back (L := L) (base := base) (use := use) (useFold := useFold) past results.reverse L.nil
      have value : results.reverse.foldl (fun l v => L.cons v l) L.nil = L.of results := by
        rw [Lists.of, List.foldr_eq_foldl_reverse]
      rw [value] at back
      have first : Quietly ((program L base use useFold).handingOver past) 1 (.call (.mapped body []))
          (.answer L.nil) := .step rfl (.stay _)
      have left := back.after (first.thenAll (results.reverse.map .puts))
      have right : Quietly ((program L base use useFold).handingOver past) (2 * results.length + 1 + 1)
          (.call (.mapping body' results [])) (.answer (L.of results)) := .step rfl (makes_list past _ results)
      refine .before right (left.mono ?_)
      rw [List.length_reverse]
      push_cast
      credits
  | cons x rest ih =>
      intro results past
      have first : (program L base use useFold).handingOver past
          (thenAll (.call (.mapped body (x :: rest))) (results.reverse.map .puts)) =
            .works (thenAll (.andThen (.call (body x)) (.goesOn body rest)) (results.reverse.map .puts)) :=
        does_thenAll (P := program L base use useFold) (past := past) (w := .call (.mapped body (x :: rest))) _
      refine .of_step ?_
      rw [first]
      refine .works (n := 1) (k' := 0) (.step rfl (.stay _)) ?_ (by simp)
      have here : body' results.length = body := same _
      change StandsFor _ _ 0 past _ (.andThen (.call (body' results.length x)) (Waits.collects body' results rest))
      rw [here]
      refine .afterAll (Good := fun _ => True) (.always (fun _ => trivial) past _) fun past v _ => ?_
      have next := ih (results ++ [v]) past
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons] at next
      exact next

/-- **`map` as a recursion.** What is run for an element is the same goal in both. -/
theorem map_as_recursion {body' : ℕ → V → Goal O V} {body : V → Goal O V} (same : ∀ i, body' i = body)
    (items : List V) (past : List E) :
    StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver 0 past
      (mapStep L body items) ((program L base use useFold).general past (.mapping body' [] items)) := by
  cases items with
  | nil =>
      have right : Quietly ((program L base use useFold).handingOver past) 1
          ((program L base use useFold).general past (.mapping body' [] [])) (.answer (L.of [])) :=
        makes_list past 0 []
      exact .before right ((StandsFor.refl _ past _).mono zero_le)
  | cons x rest =>
      change StandsFor _ _ 0 past (.andThen (.call (body x)) (Waits.goesOn body rest))
        (.andThen (.call (body' 0 x)) (Waits.collects body' [] rest))
      rw [same]
      exact .afterAll (ks := []) (Good := fun _ => True) (.always (fun _ => trivial) past _)
        fun past v _ => mapped_for_mapping same rest [v] past

/-- **`fold` as a recursion.** -/
theorem fold_as_recursion {body' : ℕ → V → V → Goal O V} {body : V → V → Goal O V} (same : ∀ i, body' i = body)
    (items : List V) : ∀ (i : ℕ) (a : V) (past : List E),
    StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver 0 past
      (foldStep body a items) ((program L base use useFold).general past (.folding body' i a items)) := by
  induction items with
  | nil => exact fun _ _ past => .refl _ past _
  | cons x rest ih =>
      intro i a past
      change StandsFor _ _ 0 past (.andThen (.call (body a x)) (Waits.goesOnWith body rest))
        (.andThen (.call (body' i a x)) (Waits.accumulates body' i rest))
      rw [same]
      refine .afterAll (ks := []) (Good := fun _ => True) (.always (fun _ => trivial) past _)
        fun past a _ => .of_step (.works (n := 1) (k' := 0) (.step rfl (.stay _)) (ih (i + 1) a past) (by simp))

/-- **With what the code has captured.** The loop makes a new copy of it for each element. If each copy is what was
captured itself, since this is ground, the recursion may use it as it is. -/
theorem map_with_captures {K : Type*} {code : K → V → Goal O V} {copy : ℕ → K → K} {captured : K}
    (ground : ∀ i, copy i captured = captured) (items : List V) (past : List E) :
    StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver 0 past
      (mapStep L (code captured) items)
      ((program L base use useFold).general past (.mapping (fun i => code (copy i captured)) [] items)) :=
  map_as_recursion (fun i => congrArg code (ground i)) items past

/-- **A program may do its list forms by recursions wherever it likes**, if the code for an element is the same. -/
theorem agrees
    (others : ∀ past o w, base.native past (.other o) = some w →
      StandsFor (program L base use useFold).handingOver (program L base use useFold).handingOver 0 past w
        ((program L base use useFold).general past (.other o)))
    (sameMap : ∀ body' items body, use body' items = some body → ∀ i, body' i = body)
    (sameFold : ∀ body' a items body, useFold body' a items = some body → ∀ i, body' i = body) :
    (program L base use useFold).Agrees := by
  intro past g w known
  match g, known with
  | .other o, known => exact others past o w known
  | .mapping body' [] items, known =>
      obtain ⟨body, used, rfl⟩ := Option.map_eq_some_iff.mp known
      exact map_as_recursion (sameMap body' items body used) items past
  | .folding body' 0 a items, known =>
      obtain ⟨body, used, rfl⟩ := Option.map_eq_some_iff.mp known
      exact fold_as_recursion (sameFold body' a items body used) items 0 a past

end Laws

end Mettapedia.Machines.MixedExecution.ListForms
