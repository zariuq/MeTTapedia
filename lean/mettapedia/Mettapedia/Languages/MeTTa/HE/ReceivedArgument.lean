module

public import Mettapedia.Languages.MeTTa.HE.DependentTyping

/-!
# A dependent binder names what the function receives

HE passes the argument of a parameter whose type is written `Atom` or `Expression` as written,
and evaluates every other argument before the call. A type constructor whose parameter is
`Atom`, such as `(: Held (-> Atom Type))`, reads its index's syntax: conversion does not rewrite
inside that index, so `(Held (plus Z Z))` and `(Held Z)` are different types although
`(plus Z Z)` evaluates to `Z`.

`DependentTyping` types an application by substituting each argument as written for its
binder, and its conversion rewrites at every position by every equation. Here the positions a
head holds stay as written, evaluation may have several results, and conversion takes only the
steps of a conversion which decides nothing about a variable, so a binder must name what the
function receives.

## The model

* `mayHold head position`: whether an expression with this head may hold its argument at
  `position`. A symbol holds where its parameter is `Atom` or `Expression` (`held`). Any other
  head, such as a variable, may stand for a constructor which holds every argument.
* Evaluation (`RStep`, `Eval`, `Receives`): any instance of an equation rewrites, at the root or
  at a position its head does not hold. An argument may evaluate to several values.
* Conversion (`CStep`, `Conv`): the equivalence closure of the same steps restricted to a root
  step which has one result and holds for every value of the term's variables, as HE's
  conversion takes only deterministic steps which decide nothing about a held variable.
* Eager order (`IStep`, `EagerConv`): HE evaluates the arguments its head does not hold before it
  applies an equation. `EagerConv` is eager normalization of the conversion steps: two atoms convert
  when both evaluate so to one normal form. HE's own search goes further: it evaluates an
  argument with several results along each of them, and converts a type when all of its final
  results are one atom (`branching_not_modelled`). The two coincide only within the pure rewrite
  fragment this module models, with fixed held positions: where the steps HE takes are these
  steps, no term it evaluates has two root results, and evaluation reaches a normal form. The
  demand a call evaluates an argument at, grounded operations and the step budget lie outside
  that fragment.

## Results

* `CStep.subst`, `Conv.subst`: conversion is closed under substitution. A conversion which
  holds while a variable is unknown holds for every value of it.
* `subst_conv_of_unread`: where no position which may hold its argument contains `x`,
  substituting convertible atoms for `x` gives convertible types.
* `readsSyntax_subst`: that stays so when other variables get values.
* `check_holds_for_every_value`: a check made with an unknown value for `x` holds at every value.
* `names_sound`: for each name the rule gives a binder (`Names`), a check which the type at that
  name passes is passed, at each value the function receives, by the type at that value, after
  the unknown, if any, takes that value.
* `exists_istep`, `EagerConv.conv`, `EagerConv.of_conv`: a term with a conversion step has one in
  the eager order, what eager conversion relates `Conv` relates, and in a confluent program `Conv`
  relates nothing more among atoms which evaluate to a normal form.
* `names_sound_eager`: so in a confluent program `names_sound` holds for eager conversion.
* `checked_in_place_sound`, `checked_in_place_sound_eager`: the run's check of names kept as
  written: where a type at the names converts to the same type at the values received, all of
  them at once, a check the first passes is passed by the second. The interpreter puts the
  values in place of the names in each later parameter's type, and checks the result type so.
* `written_checked_sound`, `written_checked_sound_eager`: in this model, the argument converting
  to the value suffices for every such type at once. HE's evaluation of a term can depend on the
  type it occurs in, as a demand chooses among a function's types, so the interpreter checks
  each type.
* Negative controls: `written_not_conv`, the argument as written where a held position reads
  it; `nondeterministic_written_not_conv`, the argument as written where it has two values;
  `separate_checks_not_joint`, comparisons made one binder at a time, which all hold where the
  joint one fails; `unknown_head_not_conv`, a step under an unknown head;
  `held_family_keeps_argument`, a step
  inside an argument a family holds, also where the family has several results, so that it has
  no normal form; `unknown_refuses_later_choice`, a
  later argument choosing the binder's value; `choice_not_confluent`, a program which is not
  confluent, where `Conv` relates normal forms which eager conversion keeps apart;
  `branching_not_modelled`, an argument with two results, which the eager order takes as
  evaluated, while HE evaluates it along both.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ReceivedArgument

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement (applyTypeValuation)
open Mettapedia.Languages.MeTTa.HE.DependentTyping (Equation RootStep)
open Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation (applyTypeValuation_comp)

/-- The positions which a symbol head holds as written: `held head position` for the argument
at `position`, counted from 0. -/
abbrev HeldPositions := String → Nat → Bool

variable (held : HeldPositions) (equations : List Equation)

/-- Whether an expression with this head may hold its argument at `position`: a symbol holds
where `held` says, and any other head may stand for a constructor which holds every argument. -/
def mayHold : Atom → Nat → Bool
  | .symbol head, position => held head position
  | _, _ => true

/-- One evaluation step: any instance of an equation, at the root or at an argument position
which its head does not hold. -/
inductive RStep : Atom → Atom → Prop where
  | root {term result : Atom} : RootStep equations term result → RStep term result
  | inside {head : Atom} {args : List Atom} {index : Nat} {result : Atom}
      (inArgs : index < args.length) :
      mayHold held head index = false → RStep args[index] result →
        RStep (.expression (head :: args)) (.expression (head :: args.set index result))

/-- Evaluation: a sequence of steps. -/
inductive Eval : Atom → Atom → Prop where
  | refl (atom : Atom) : Eval atom atom
  | tail {first middle last : Atom} : Eval first middle → RStep held equations middle last →
      Eval first last

/-- The values an argument evaluates to: the results of evaluation which take no further step.
A function whose parameter evaluates its argument receives one of them. -/
def Receives (arg value : Atom) : Prop :=
  Eval held equations arg value ∧ ∀ next, ¬ RStep held equations value next

/-- A root step holds for every value of the term's variables: each instance of the term steps
only to the same instance of a step of the term itself. -/
def EveryValue (term : Atom) : Prop :=
  ∀ (valuation : String → Atom) (result : Atom),
    RootStep equations (applyTypeValuation valuation term) result →
      ∃ own, RootStep equations term own ∧ result = applyTypeValuation valuation own

/-- A term has at most one root step. -/
def OneResult (term : Atom) : Prop :=
  ∀ result result', RootStep equations term result → RootStep equations term result' →
    result = result'

/-- One conversion step: a root step with one result which holds for every value of the term's
variables, at the root or at an argument position which its head does not hold. -/
inductive CStep : Atom → Atom → Prop where
  | root {term result : Atom} : RootStep equations term result → OneResult equations term →
      EveryValue equations term → CStep term result
  | inside {head : Atom} {args : List Atom} {index : Nat} {result : Atom}
      (inArgs : index < args.length) :
      mayHold held head index = false → CStep args[index] result →
        CStep (.expression (head :: args)) (.expression (head :: args.set index result))

/-- Conversion: the equivalence closure of `CStep`. -/
inductive Conv : Atom → Atom → Prop where
  | step {left right : Atom} : CStep held equations left right → Conv left right
  | refl (atom : Atom) : Conv atom atom
  | symm {left right : Atom} : Conv left right → Conv right left
  | trans {left middle right : Atom} : Conv left middle → Conv middle right → Conv left right

/-- A conversion step is an evaluation step. -/
theorem CStep.toRStep {left right : Atom} (step : CStep held equations left right) :
    RStep held equations left right := by
  induction step with
  | root root _ _ => exact .root root
  | inside inArgs unheld _ ih => exact .inside inArgs unheld ih

/-- An evaluation step is a step of `DependentTyping`. -/
theorem RStep.toStep {left right : Atom} (step : RStep held equations left right) :
    DependentTyping.Step equations left right := by
  induction step with
  | root root => exact .root root
  | @inside head args index result inArgs _ _ ih =>
      have inItems : index + 1 < (head :: args).length := by simp; omega
      have step := DependentTyping.Step.inside (items := head :: args) inItems
        (by simpa using ih)
      simpa using step

/-! ## Conversion holds for every value of a variable -/

variable {held equations}

theorem RootStep.subst (valuation : String → Atom) {term result : Atom}
    (root : RootStep equations term result) :
    RootStep equations (applyTypeValuation valuation term) (applyTypeValuation valuation result) := by
  obtain ⟨equation, member, inner, rfl, rfl⟩ := root
  exact ⟨equation, member, fun name => applyTypeValuation valuation (inner name),
    applyTypeValuation_comp _ _ _, applyTypeValuation_comp _ _ _⟩

/-- **Substituting into a conversion step gives a conversion step.** A root step which holds
for every value of the variables, with one result, keeps both properties in each instance, and
a position which a symbol head does not hold stays so. -/
theorem CStep.subst (valuation : String → Atom) {left right : Atom}
    (step : CStep held equations left right) :
    CStep held equations (applyTypeValuation valuation left) (applyTypeValuation valuation right) := by
  induction step with
  | root root one every =>
      refine .root (RootStep.subst valuation root) ?_ ?_
      · intro first second firstStep secondStep
        obtain ⟨own, ownStep, rfl⟩ := every valuation first firstStep
        obtain ⟨own', ownStep', rfl⟩ := every valuation second secondStep
        rw [one own own' ownStep ownStep']
      · intro outer result step
        rw [applyTypeValuation_comp] at step
        obtain ⟨own, ownStep, rfl⟩ := every _ result step
        exact ⟨applyTypeValuation valuation own, RootStep.subst valuation ownStep,
          (applyTypeValuation_comp _ _ _).symm⟩
  | @inside head args index result inArgs unheld _ ih =>
      cases head with
      | symbol name =>
          have inMapped : index < (args.map (applyTypeValuation valuation)).length := by
            simpa using inArgs
          have step := CStep.inside (held := held) (equations := equations)
            (head := .symbol name) inMapped (by simpa [mayHold] using unheld)
            (by simpa using ih)
          simpa [applyTypeValuation, List.map_set] using step
      | var _ => simp [mayHold] at unheld
      | grounded _ => simp [mayHold] at unheld
      | expression _ => simp [mayHold] at unheld

/-- **Substituting into a conversion gives a conversion.** A conversion which holds while a
variable is unknown holds for every value of it. -/
theorem Conv.subst (valuation : String → Atom) {left right : Atom}
    (conv : Conv held equations left right) :
    Conv held equations (applyTypeValuation valuation left) (applyTypeValuation valuation right) := by
  induction conv with
  | step step => exact .step (step.subst valuation)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-! ## Conversion is a congruence off the positions which may hold -/

/-- Converting an argument which its head does not hold converts the expression. -/
theorem Conv.inside_arg {left right : Atom} (conv : Conv held equations left right) :
    ∀ (head : Atom) (args : List Atom) (index : Nat) (inArgs : index < args.length),
      mayHold held head index = false → args[index] = left →
        Conv held equations (.expression (head :: args))
          (.expression (head :: args.set index right)) := by
  induction conv with
  | step step =>
      intro head args index inArgs unheld at_index
      exact .step (.inside inArgs unheld (at_index ▸ step))
  | refl atom =>
      intro head args index inArgs _ at_index
      rw [← at_index, List.set_getElem_self]
      exact .refl _
  | @symm left right _ ih =>
      intro head args index inArgs unheld at_index
      have inSet : index < (args.set index left).length := by simpa using inArgs
      have back := ih head (args.set index left) index inSet unheld (by simp)
      rw [List.set_set] at back
      have restored : args.set index right = args := by
        rw [← at_index, List.set_getElem_self]
      rw [restored] at back
      exact .symm back
  | @trans left middle right _ _ ih₁ ih₂ =>
      intro head args index inArgs unheld at_index
      have first := ih₁ head args index inArgs unheld at_index
      have inSet : index < (args.set index middle).length := by simpa using inArgs
      have second := ih₂ head (args.set index middle) index inSet unheld (by simp)
      rw [List.set_set] at second
      exact .trans first second

private theorem getElem_prefix (before rest : List Atom) (item : Atom)
    (inItems : before.length < (before ++ item :: rest).length) :
    (before ++ item :: rest)[before.length] = item := by
  simp

private theorem set_prefix (before rest : List Atom) (item item' : Atom) :
    (before ++ item :: rest).set before.length item' = before ++ item' :: rest := by
  induction before with
  | nil => simp
  | cons head tail ih => simp [ih]

/-- Expressions with one head whose arguments are pointwise equal, or convertible where the
head does not hold them, convert. -/
theorem Conv.args_pointwise (head : Atom) :
    ∀ (args args' before : List Atom),
      args.length = args'.length →
      (∀ (index : Nat) (inArgs : index < args.length) (inArgs' : index < args'.length),
        args[index] = args'[index] ∨
          (mayHold held head (before.length + index) = false ∧
            Conv held equations args[index] args'[index])) →
      Conv held equations (.expression (head :: (before ++ args)))
        (.expression (head :: (before ++ args')))
  | [], [], before, _, _ => .refl _
  | arg :: rest, arg' :: rest', before, lengths, pointwise => by
      have inItems : before.length < (before ++ arg :: rest).length := by simp
      have first : Conv held equations (.expression (head :: (before ++ arg :: rest)))
          (.expression (head :: (before ++ arg' :: rest))) := by
        rcases pointwise 0 (by simp) (by simp) with same | ⟨unheld, conv⟩
        · simp only [List.getElem_cons_zero] at same
          rw [same]
          exact .refl _
        · have inside := Conv.inside_arg conv head (before ++ arg :: rest)
            before.length inItems (by simpa using unheld) (getElem_prefix before rest arg inItems)
          rw [set_prefix] at inside
          exact inside
      have second := Conv.args_pointwise head rest rest' (before ++ [arg'])
        (by simpa using lengths)
        (fun index inRest inRest' => by
          have shifted := pointwise (index + 1) (by simp; omega) (by simp; omega)
          simp only [List.getElem_cons_succ] at shifted
          simpa [Nat.add_assoc, Nat.add_comm 1 index] using shifted)
      simp only [List.append_assoc, List.singleton_append] at second
      exact .trans first second
  | [], _ :: _, _, lengths, _ => by simp at lengths
  | _ :: _, [], _, lengths, _ => by simp at lengths

/-! ## Where the binder is read as syntax -/

mutual
/-- Whether the variable `x` occurs in an atom. -/
def occurs (x : String) : Atom → Bool
  | .var name => name == x
  | .expression items => occursIn x items
  | _ => false

/-- Whether `x` occurs in a list of atoms. -/
def occursIn (x : String) : List Atom → Bool
  | [] => false
  | item :: rest => occurs x item || occursIn x rest
end

variable (held) in
mutual
/-- Whether a type reads `x` as syntax: `x` occurs in an argument which its head may hold, or
in the head of an expression. -/
def readsSyntax (x : String) : Atom → Bool
  | .expression (head :: args) => occurs x head || readsArgs x head 0 args
  | _ => false

/-- Whether the arguments of an expression with this head, from `index` on, read `x`. -/
def readsArgs (x : String) (head : Atom) : Nat → List Atom → Bool
  | _, [] => false
  | index, arg :: rest =>
      (if mayHold held head index then occurs x arg else readsSyntax x arg) ||
        readsArgs x head (index + 1) rest
end

/-- The valuation which substitutes `value` for `x` and leaves every other variable. -/
def bindVar (x : String) (value : Atom) : String → Atom :=
  fun name => if name = x then value else .var name

private theorem atom_size_pos (atom : Atom) : 0 < sizeOf atom := by
  cases atom <;> simp

private theorem atom_size_lt_of_mem {atom : Atom} :
    ∀ {atoms : List Atom}, atom ∈ atoms → sizeOf atom < sizeOf atoms
  | head :: tail, hmem => by
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp
        omega
      · have hlt := atom_size_lt_of_mem htail
        simp
        omega

theorem occursIn_eq_false_iff (x : String) :
    ∀ (items : List Atom), occursIn x items = false ↔ ∀ item ∈ items, occurs x item = false
  | [] => by simp [occursIn]
  | item :: rest => by
      simp only [occursIn, Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp]
      rw [occursIn_eq_false_iff x rest]

variable (held) in
theorem readsArgs_eq_false_iff (x : String) (head : Atom) :
    ∀ (args : List Atom) (index : Nat),
      readsArgs held x head index args = false ↔
        ∀ (position : Nat) (inArgs : position < args.length),
          (if mayHold held head (index + position) then occurs x args[position]
            else readsSyntax held x args[position]) = false
  | [], index => by simp [readsArgs]
  | arg :: rest, index => by
      rw [readsArgs, Bool.or_eq_false_iff, readsArgs_eq_false_iff x head rest (index + 1)]
      constructor
      · rintro ⟨first, later⟩ position inArgs
        cases position with
        | zero => simpa using first
        | succ position =>
            have := later position (by simpa using inArgs)
            simpa [Nat.add_assoc, Nat.add_comm 1 position] using this
      · intro all
        refine ⟨all 0 (by simp), fun position inRest => ?_⟩
        have := all (position + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 position] using this

/-- A type in which `x` does not occur does not read it. -/
theorem readsSyntax_of_not_occurs (x : String) :
    ∀ (atom : Atom), occurs x atom = false → readsSyntax held x atom = false := by
  intro atom
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n → occurs x current = false →
      readsSyntax held x current = false by
    exact key (sizeOf atom) atom le_rfl
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize absent
      cases current with
      | symbol => simp [readsSyntax]
      | var => simp [readsSyntax]
      | grounded => simp [readsSyntax]
      | expression atoms =>
          cases atoms with
          | nil => simp [readsSyntax]
          | cons head args =>
              have each := (occursIn_eq_false_iff x (head :: args)).mp (by simpa [occurs] using absent)
              simp only [readsSyntax, each head (by simp), Bool.false_or]
              rw [readsArgs_eq_false_iff]
              intro position inArgs
              have argAbsent := each args[position] (by simp)
              split
              · exact argAbsent
              · apply ih args[position] _ argAbsent
                have hlt := atom_size_lt_of_mem (List.getElem_mem inArgs)
                simp at hsize
                omega

/-- Substituting for a variable which does not occur changes nothing. -/
theorem subst_of_not_occurs (x : String) (value : Atom) (atom : Atom)
    (absent : occurs x atom = false) : applyTypeValuation (bindVar x value) atom = atom := by
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n → occurs x current = false →
      applyTypeValuation (bindVar x value) current = current by
    exact key (sizeOf atom) atom le_rfl absent
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize absent
      cases current with
      | symbol name => simp [applyTypeValuation]
      | var name =>
          have : name ≠ x := by simpa [occurs] using absent
          simp [applyTypeValuation, bindVar, this]
      | grounded value => simp [applyTypeValuation]
      | expression atoms =>
          have each := (occursIn_eq_false_iff x atoms).mp (by simpa [occurs] using absent)
          simp only [applyTypeValuation, Atom.expression.injEq]
          conv => rhs; rw [← List.map_id atoms]
          apply List.map_congr_left
          intro child hchild
          apply ih child _ (each child hchild)
          have hlt := atom_size_lt_of_mem hchild
          have hatoms : sizeOf atoms ≤ n := by
            simp at hsize
            omega
          omega

/-- A substitution which introduces no `x` keeps `x` out of an atom without it. -/
theorem occurs_subst (x : String) (valuation : String → Atom)
    (introduces : ∀ name, name ≠ x → occurs x (valuation name) = false) :
    ∀ (atom : Atom), occurs x atom = false → occurs x (applyTypeValuation valuation atom) = false := by
  intro atom
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n → occurs x current = false →
      occurs x (applyTypeValuation valuation current) = false by
    exact key (sizeOf atom) atom le_rfl
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize absent
      cases current with
      | symbol => simp [applyTypeValuation, occurs]
      | grounded => simp [applyTypeValuation, occurs]
      | var name =>
          have : name ≠ x := by simpa [occurs] using absent
          simpa [applyTypeValuation] using introduces name this
      | expression atoms =>
          have each := (occursIn_eq_false_iff x atoms).mp (by simpa [occurs] using absent)
          simp only [applyTypeValuation, occurs]
          rw [occursIn_eq_false_iff]
          intro item hitem
          obtain ⟨child, hchild, rfl⟩ := List.mem_map.mp hitem
          apply ih child _ (each child hchild)
          have hlt := atom_size_lt_of_mem hchild
          have hatoms : sizeOf atoms ≤ n := by
            simp at hsize
            omega
          omega

/-- **Whether a type reads `x` is decided before the other variables have values.** When the
type does not read `x`, no values for its other variables make it read `x`: a variable at a
head may already hold every argument. -/
theorem readsSyntax_subst (x : String) (valuation : String → Atom)
    (keeps : valuation x = .var x)
    (introduces : ∀ name, name ≠ x → occurs x (valuation name) = false) :
    ∀ (type : Atom), readsSyntax held x type = false →
      readsSyntax held x (applyTypeValuation valuation type) = false := by
  intro type
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n → readsSyntax held x current = false →
      readsSyntax held x (applyTypeValuation valuation current) = false by
    exact key (sizeOf type) type le_rfl
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize unread
      cases current with
      | symbol => simp [applyTypeValuation, readsSyntax]
      | grounded => simp [applyTypeValuation, readsSyntax]
      | var name =>
          by_cases same : name = x
          · subst same
            simp [applyTypeValuation, keeps, readsSyntax]
          · have absent : occurs x (valuation name) = false := introduces name same
            exact readsSyntax_of_not_occurs x _ (by simpa [applyTypeValuation] using absent)
      | expression atoms =>
          cases atoms with
          | nil => simp [applyTypeValuation, readsSyntax]
          | cons head args =>
              simp only [readsSyntax, Bool.or_eq_false_iff] at unread
              obtain ⟨headAbsent, argsUnread⟩ := unread
              have argsFacts := (readsArgs_eq_false_iff held x head args 0).mp argsUnread
              simp only [applyTypeValuation, List.map_cons, readsSyntax, Bool.or_eq_false_iff]
              refine ⟨occurs_subst x valuation introduces head headAbsent, ?_⟩
              rw [readsArgs_eq_false_iff]
              intro position inArgs
              have inOriginal : position < args.length := by simpa using inArgs
              have fact := argsFacts position inOriginal
              simp only [Nat.zero_add] at fact ⊢
              simp only [List.getElem_map]
              have hlt := atom_size_lt_of_mem (List.getElem_mem inOriginal)
              have hsmall : sizeOf args[position] ≤ n := by simp at hsize; omega
              -- The argument stays unread: as syntax where the head may hold it, else inside.
              have absentOrUnread :
                  occurs x args[position] = false ∨
                    (mayHold held head position = false ∧
                      readsSyntax held x args[position] = false) := by
                by_cases holds : mayHold held head position
                · left
                  simpa [holds] using fact
                · right
                  exact ⟨by simpa using holds, by simpa [holds] using fact⟩
              rcases absentOrUnread with absent | ⟨unheld, argUnread⟩
              · have substAbsent := occurs_subst x valuation introduces _ absent
                split
                · exact substAbsent
                · exact readsSyntax_of_not_occurs x _ substAbsent
              · cases head with
                | symbol name =>
                    simp only [applyTypeValuation]
                    simp only [unheld, Bool.false_eq_true, ↓reduceIte]
                    exact ih args[position] hsmall argUnread
                | var _ => simp [mayHold] at unheld
                | grounded _ => simp [mayHold] at unheld
                | expression _ => simp [mayHold] at unheld

/-! ## The name a binder takes -/

/-- **Where no position which may hold it reads the binder, the argument as written may
stay.** Substituting convertible atoms for `x` gives convertible types. -/
theorem subst_conv_of_unread {x : String} {written value : Atom}
    (converts : Conv held equations written value) (type : Atom)
    (unread : readsSyntax held x type = false) :
    Conv held equations (applyTypeValuation (bindVar x written) type)
      (applyTypeValuation (bindVar x value) type) := by
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n → readsSyntax held x current = false →
      Conv held equations (applyTypeValuation (bindVar x written) current)
        (applyTypeValuation (bindVar x value) current) by
    exact key (sizeOf type) type le_rfl unread
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize unread
      cases current with
      | symbol name => simpa [applyTypeValuation] using Conv.refl (held := held) (equations := equations) _
      | grounded value => simpa [applyTypeValuation] using Conv.refl (held := held) (equations := equations) _
      | var name =>
          by_cases same : name = x
          · simpa [applyTypeValuation, bindVar, same] using converts
          · simpa [applyTypeValuation, bindVar, same] using Conv.refl (held := held) (equations := equations) _
      | expression atoms =>
          cases atoms with
          | nil => simpa [applyTypeValuation] using Conv.refl (held := held) (equations := equations) _
          | cons head args =>
              simp only [readsSyntax, Bool.or_eq_false_iff] at unread
              obtain ⟨headAbsent, argsUnread⟩ := unread
              have argsFacts := (readsArgs_eq_false_iff held x head args 0).mp argsUnread
              have headSame : ∀ (a : Atom), applyTypeValuation (bindVar x a) head = head :=
                fun a => subst_of_not_occurs x a head headAbsent
              simp only [applyTypeValuation, List.map_cons, headSame]
              have hargs : sizeOf args ≤ n := by
                simp at hsize
                omega
              have pointwise := Conv.args_pointwise (held := held) (equations := equations) head
                (args.map (applyTypeValuation (bindVar x written)))
                (args.map (applyTypeValuation (bindVar x value))) [] (by simp)
                (fun index inArgs inArgs' => by
                  have inOriginal : index < args.length := by simpa using inArgs
                  have fact := argsFacts index inOriginal
                  simp only [Nat.zero_add] at fact
                  simp only [List.getElem_map, List.length_nil, Nat.zero_add]
                  by_cases holds : mayHold held head index
                  · left
                    simp only [holds, ↓reduceIte] at fact
                    rw [subst_of_not_occurs x written _ fact, subst_of_not_occurs x value _ fact]
                  · right
                    simp only [holds, Bool.false_eq_true, ↓reduceIte] at fact
                    refine ⟨by simpa using holds, ?_⟩
                    apply ih args[index] _ fact
                    have hlt := atom_size_lt_of_mem (List.getElem_mem inOriginal)
                    omega)
              simpa using pointwise

/-- Substituting a fresh variable for `x`, and then the value for that variable, is
substituting the value for `x`. -/
theorem unknown_instance (x fresh : String) (value : Atom) (type : Atom)
    (freshAbsent : occurs fresh type = false) :
    applyTypeValuation (bindVar fresh value) (applyTypeValuation (bindVar x (.var fresh)) type) =
      applyTypeValuation (bindVar x value) type := by
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n → occurs fresh current = false →
      applyTypeValuation (bindVar fresh value) (applyTypeValuation (bindVar x (.var fresh)) current) =
        applyTypeValuation (bindVar x value) current by
    exact key (sizeOf type) type le_rfl freshAbsent
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize absent
      cases current with
      | symbol name => simp [applyTypeValuation]
      | grounded value => simp [applyTypeValuation]
      | var name =>
          have notFresh : name ≠ fresh := by simpa [occurs] using absent
          by_cases same : name = x
          · simp [applyTypeValuation, bindVar, same]
          · simp [applyTypeValuation, bindVar, same, notFresh]
      | expression atoms =>
          have each := (occursIn_eq_false_iff fresh atoms).mp (by simpa [occurs] using absent)
          simp only [applyTypeValuation, List.map_map, Atom.expression.injEq]
          apply List.map_congr_left
          intro child hchild
          apply ih child _ (each child hchild)
          have hlt := atom_size_lt_of_mem hchild
          have hatoms : sizeOf atoms ≤ n := by
            simp at hsize
            omega
          omega

/-- **A check made with an unknown value holds at every value.** If the type with a fresh
variable `fresh` for `x` converts to `other`, the type at any value converts to `other` with
that value for `fresh`: the check held without choosing the value, so the value the call
receives cannot contradict it. -/
theorem check_holds_for_every_value {x fresh : String} {type other : Atom}
    (freshAbsent : occurs fresh type = false)
    (check : Conv held equations (applyTypeValuation (bindVar x (.var fresh)) type) other)
    (value : Atom) :
    Conv held equations (applyTypeValuation (bindVar x value) type)
      (applyTypeValuation (bindVar fresh value) other) := by
  have instance_ := check.subst (bindVar fresh value)
  rwa [unknown_instance x fresh value type freshAbsent] at instance_

private theorem applyTypeValuation_var (atom : Atom) :
    applyTypeValuation (fun name => .var name) atom = atom := by
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n →
      applyTypeValuation (fun name => .var name) current = current by
    exact key (sizeOf atom) atom le_rfl
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize
      cases current with
      | symbol => simp
      | var => simp
      | grounded => simp
      | expression atoms =>
          simp only [applyTypeValuation, Atom.expression.injEq]
          conv => rhs; rw [← List.map_id atoms]
          apply List.map_congr_left
          intro child hchild
          apply ih child
          have hlt := atom_size_lt_of_mem hchild
          simp at hsize
          omega

variable (held equations) in
/-- What the rule names a binder `x` whose position evaluates the argument `arg`, where `later`
is a type after it. -/
inductive Names (x : String) (later arg : Atom) : Atom → Prop where
  /-- The argument's value, where every value the argument has is that atom. -/
  | value {known : Atom} : (∀ received, Receives held equations arg received → received = known) →
      Names x later arg known
  /-- The argument as written, where `later` does not read `x` and the argument converts to
  each value it has. -/
  | written : readsSyntax held x later = false →
      (∀ received, Receives held equations arg received → Conv held equations arg received) →
      Names x later arg arg
  /-- An unknown value: a variable which `later` does not contain. -/
  | unknown {fresh : String} : occurs fresh later = false → Names x later arg (.var fresh)

/-- **The name a binder takes is sound.** If the type at the name converts to `other`, then at
each value the function receives, the type converts to `other` after the unknown, if the name
is one, takes that value. A check passed at run time before the arguments are evaluated is so
passed by every call the evaluation makes. -/
theorem names_sound {x : String} {later arg name other received : Atom}
    (names : Names held equations x later arg name)
    (receives : Receives held equations arg received)
    (check : Conv held equations (applyTypeValuation (bindVar x name) later) other) :
    ∃ valuation : String → Atom,
      Conv held equations (applyTypeValuation (bindVar x received) later)
        (applyTypeValuation valuation other) := by
  cases names with
  | value same =>
      refine ⟨fun name => .var name, ?_⟩
      rw [same received receives, applyTypeValuation_var]
      exact check
  | written unread converts =>
      refine ⟨fun name => .var name, ?_⟩
      rw [applyTypeValuation_var]
      exact .trans (.symm (subst_conv_of_unread (converts received receives) later unread)) check
  | @unknown fresh freshAbsent =>
      exact ⟨bindVar fresh received, check_holds_for_every_value freshAbsent check received⟩

/-! ## The eager order of evaluation

HE evaluates the arguments of an expression which its head does not hold before it applies an
equation to the expression. `IStep` takes a root step only then. Each such step is a conversion
step, and a term with a conversion step has one of these too, so they have one normal form; for a
confluent program, eager conversion, by which two atoms evaluate in this order to one normal form,
relates the atoms which `Conv` relates and which evaluate to a normal form. -/

variable (held equations) in
/-- No conversion step applies to the atom. -/
def CNormal (atom : Atom) : Prop := ∀ next, ¬ CStep held equations atom next

variable (held equations) in
/-- Every argument which the head does not hold is in normal form. -/
def ArgsReady : Atom → Prop
  | .expression (head :: args) => ∀ (index : Nat) (inArgs : index < args.length),
      mayHold held head index = false → CNormal held equations args[index]
  | _ => True

variable (held equations) in
/-- A conversion step in the eager order: a root step only once the arguments are in normal
form. -/
inductive IStep : Atom → Atom → Prop where
  | root {term result : Atom} : RootStep equations term result → OneResult equations term →
      EveryValue equations term → ArgsReady held equations term → IStep term result
  | inside {head : Atom} {args : List Atom} {index : Nat} {result : Atom}
      (inArgs : index < args.length) :
      mayHold held head index = false → IStep args[index] result →
        IStep (.expression (head :: args)) (.expression (head :: args.set index result))

theorem IStep.toCStep {left right : Atom} (step : IStep held equations left right) :
    CStep held equations left right := by
  induction step with
  | root root one every _ => exact .root root one every
  | inside inArgs unheld _ ih => exact .inside inArgs unheld ih

private theorem arg_size_lt {head : Atom} {args : List Atom} {index : Nat}
    (inArgs : index < args.length) :
    sizeOf args[index] < sizeOf (Atom.expression (head :: args)) := by
  have member : args[index] ∈ head :: args := List.mem_cons_of_mem _ (List.getElem_mem inArgs)
  have hlt := atom_size_lt_of_mem member
  have hexpr : sizeOf (head :: args) < sizeOf (Atom.expression (head :: args)) := by simp
  omega

/-- **A term with a conversion step has a step in the eager order.** -/
theorem exists_istep {left right : Atom} (step : CStep held equations left right) :
    ∃ next, IStep held equations left next := by
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n →
      (∃ next, CStep held equations current next) → ∃ next, IStep held equations current next by
    exact key _ left le_rfl ⟨right, step⟩
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize ⟨next, step⟩
      cases step with
      | root root one every =>
          by_cases ready : ArgsReady held equations current
          · exact ⟨_, .root root one every ready⟩
          · cases current with
            | expression atoms =>
                cases atoms with
                | nil => exact absurd trivial ready
                | cons head args =>
                    simp only [ArgsReady, not_forall] at ready
                    obtain ⟨index, inArgs, unheld, notNormal⟩ := ready
                    simp only [CNormal, not_forall, not_not] at notNormal
                    obtain ⟨argNext, argStep⟩ := notNormal
                    have hsmall := arg_size_lt (head := head) inArgs
                    obtain ⟨argI, argIStep⟩ := ih args[index] (by omega) ⟨argNext, argStep⟩
                    exact ⟨_, .inside inArgs unheld argIStep⟩
            | symbol => exact absurd trivial ready
            | var => exact absurd trivial ready
            | grounded => exact absurd trivial ready
      | @inside head args index result inArgs unheld argStep =>
          have hsmall := arg_size_lt (head := head) inArgs
          obtain ⟨argI, argIStep⟩ := ih args[index] (by omega) ⟨result, argStep⟩
          exact ⟨_, .inside inArgs unheld argIStep⟩

/-- An atom with no step in the eager order has no conversion step. -/
theorem cnormal_of_no_istep {atom : Atom} (none : ∀ next, ¬ IStep held equations atom next) :
    CNormal held equations atom := fun next step => by
  obtain ⟨other, istep⟩ := exists_istep step
  exact none other istep

variable (held equations) in
/-- Conversion steps in sequence. -/
inductive CStar : Atom → Atom → Prop where
  | refl (atom : Atom) : CStar atom atom
  | tail {first middle last : Atom} : CStar first middle → CStep held equations middle last →
      CStar first last

variable (held equations) in
/-- Steps in the eager order in sequence. -/
inductive IStar : Atom → Atom → Prop where
  | refl (atom : Atom) : IStar atom atom
  | tail {first middle last : Atom} : IStar first middle → IStep held equations middle last →
      IStar first last

theorem IStar.toCStar {first last : Atom} (star : IStar held equations first last) :
    CStar held equations first last := by
  induction star with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih step.toCStep

theorem CStar.conv {first last : Atom} (star : CStar held equations first last) :
    Conv held equations first last := by
  induction star with
  | refl => exact .refl _
  | tail _ step ih => exact .trans ih (.step step)

theorem CStar.trans {first middle last : Atom} (head : CStar held equations first middle)
    (tail : CStar held equations middle last) : CStar held equations first last := by
  induction tail with
  | refl => exact head
  | tail _ step ih => exact .tail ih step

theorem CStar.single {left right : Atom} (step : CStep held equations left right) :
    CStar held equations left right := .tail (.refl _) step

/-- Nothing follows a normal form. -/
theorem CStar.eq_of_normal {first last : Atom} (normal : CNormal held equations first)
    (star : CStar held equations first last) : last = first := by
  induction star with
  | refl => rfl
  | tail _ step ih =>
      subst ih
      exact absurd step (normal _)

variable (held equations) in
/-- The program's conversion steps are confluent. -/
def CConfluent : Prop :=
  ∀ first left right, CStar held equations first left → CStar held equations first right →
    ∃ last, CStar held equations left last ∧ CStar held equations right last

/-- **Church–Rosser.** In a confluent program, convertible atoms have a common reduct. -/
theorem Conv.joinable (confluent : CConfluent held equations) {left right : Atom}
    (conv : Conv held equations left right) :
    ∃ last, CStar held equations left last ∧ CStar held equations right last := by
  induction conv with
  | step step => exact ⟨_, .single step, .refl _⟩
  | refl atom => exact ⟨atom, .refl _, .refl _⟩
  | symm _ ih =>
      obtain ⟨last, left, right⟩ := ih
      exact ⟨last, right, left⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨first, toFirst, middleToFirst⟩ := ih₁
      obtain ⟨second, middleToSecond, toSecond⟩ := ih₂
      obtain ⟨last, firstToLast, secondToLast⟩ :=
        confluent _ _ _ middleToFirst middleToSecond
      exact ⟨last, toFirst.trans firstToLast, toSecond.trans secondToLast⟩

variable (held equations) in
/-- An atom evaluates in the eager order to a normal form. -/
def Normalizes (atom : Atom) : Prop :=
  ∃ normal, IStar held equations atom normal ∧ CNormal held equations normal

variable (held equations) in
/-- Eager conversion: both atoms evaluate in the eager order to one normal form. -/
def EagerConv (left right : Atom) : Prop :=
  ∃ normal, IStar held equations left normal ∧ IStar held equations right normal ∧
    CNormal held equations normal

/-- What eager conversion relates, `Conv` relates. -/
theorem EagerConv.conv {left right : Atom} (he : EagerConv held equations left right) :
    Conv held equations left right := by
  obtain ⟨normal, toLeft, toRight, _⟩ := he
  exact .trans toLeft.toCStar.conv (.symm toRight.toCStar.conv)

/-- **In a confluent program, eager conversion relates what `Conv` relates**, of the atoms which
evaluate to a normal form. -/
theorem EagerConv.of_conv (confluent : CConfluent held equations) {left right : Atom}
    (conv : Conv held equations left right) (leftNormal : Normalizes held equations left)
    (rightNormal : Normalizes held equations right) : EagerConv held equations left right := by
  obtain ⟨common, toCommonLeft, toCommonRight⟩ := conv.joinable confluent
  obtain ⟨leftForm, leftStar, leftIsNormal⟩ := leftNormal
  obtain ⟨rightForm, rightStar, rightIsNormal⟩ := rightNormal
  obtain ⟨meetLeft, formToMeet, commonToMeet⟩ :=
    confluent _ _ _ leftStar.toCStar toCommonLeft
  have meetLeftIs := formToMeet.eq_of_normal leftIsNormal
  subst meetLeftIs
  obtain ⟨meetRight, formToMeet', commonToMeet'⟩ :=
    confluent _ _ _ rightStar.toCStar toCommonRight
  have meetRightIs := formToMeet'.eq_of_normal rightIsNormal
  subst meetRightIs
  obtain ⟨last, leftToLast, rightToLast⟩ := confluent _ _ _ commonToMeet commonToMeet'
  have leftLast := leftToLast.eq_of_normal leftIsNormal
  have rightLast := rightToLast.eq_of_normal rightIsNormal
  rw [leftLast] at rightLast
  subst rightLast
  exact ⟨_, leftStar, rightStar, leftIsNormal⟩

/-- **The name a binder takes is sound for eager conversion**, in a confluent program: a check
eager conversion passes with the name, it passes at each value the function receives, after the
unknown, if the name is one, takes that value, wherever both sides evaluate to a normal form. -/
theorem names_sound_eager (confluent : CConfluent held equations) {x : String}
    {later arg name other received : Atom}
    (names : Names held equations x later arg name)
    (receives : Receives held equations arg received)
    (check : EagerConv held equations (applyTypeValuation (bindVar x name) later) other) :
    ∃ valuation : String → Atom,
      (Normalizes held equations (applyTypeValuation (bindVar x received) later) →
        Normalizes held equations (applyTypeValuation valuation other) →
        EagerConv held equations (applyTypeValuation (bindVar x received) later)
          (applyTypeValuation valuation other)) := by
  obtain ⟨valuation, conv⟩ := names_sound names receives check.conv
  exact ⟨valuation, fun leftNormal rightNormal => EagerConv.of_conv confluent conv leftNormal rightNormal⟩

/-! ## The run's check of a name kept as written

The check keeps an argument with variables as written where no later type reads it and it
expects conversion to take the argument to its value, which it cannot see before the variables
have values. When the call runs, the interpreter puts the values received in place of those
names in each later parameter's type, so a later argument is checked as at those values, and it
checks that the result type at the values converts to the result type at the names, all of them
at once: HE's evaluation of a term can depend on the type it occurs in, as a demand chooses
among a function's types, which this model does not have, and comparisons made one binder at a
time do not make the joint one (`separate_checks_not_joint`). -/

/-- **The run's check of names kept as written is sound.** Where a type at the names
(`names`) converts to the same type at the values received (`values`), a check which the first
passes is passed by the second. -/
theorem checked_in_place_sound {names values : String → Atom} {later other : Atom}
    (inPlace : Conv held equations (applyTypeValuation names later)
      (applyTypeValuation values later))
    (check : Conv held equations (applyTypeValuation names later) other) :
    Conv held equations (applyTypeValuation values later) other :=
  .trans (.symm inPlace) check

/-- **So for eager conversion**, in a confluent program: the run finds one normal form for the
type at the names and the type at the values. -/
theorem checked_in_place_sound_eager (confluent : CConfluent held equations)
    {names values : String → Atom} {later other : Atom}
    (inPlace : EagerConv held equations (applyTypeValuation names later)
      (applyTypeValuation values later))
    (check : EagerConv held equations (applyTypeValuation names later) other) :
    EagerConv held equations (applyTypeValuation values later) other := by
  have conv := checked_in_place_sound inPlace.conv check.conv
  obtain ⟨normal, _, valueToNormal, isNormal⟩ := inPlace
  obtain ⟨normal', _, otherToNormal, isNormal'⟩ := check
  exact EagerConv.of_conv confluent conv ⟨normal, valueToNormal, isNormal⟩
    ⟨normal', otherToNormal, isNormal'⟩

/-- **In this model the argument converting to the value suffices for every type at once.**
Where `later` does not read `x`, a check which the type at the argument as written passes is
passed by the type at the value the function receives, once conversion takes the argument to
that value. -/
theorem written_checked_sound {x : String} {later arg other received : Atom}
    (unread : readsSyntax held x later = false)
    (toValue : CStar held equations arg received)
    (check : Conv held equations (applyTypeValuation (bindVar x arg) later) other) :
    Conv held equations (applyTypeValuation (bindVar x received) later) other :=
  .trans (.symm (subst_conv_of_unread toValue.conv later unread)) check

/-- **So for eager conversion**, in a confluent program, where the argument evaluates in the
eager order to the value received. -/
theorem written_checked_sound_eager (confluent : CConfluent held equations) {x : String}
    {later arg other received : Atom}
    (unread : readsSyntax held x later = false)
    (toValue : IStar held equations arg received)
    (check : EagerConv held equations (applyTypeValuation (bindVar x arg) later) other)
    (valueNormal : Normalizes held equations (applyTypeValuation (bindVar x received) later))
    (otherNormal : Normalizes held equations other) :
    EagerConv held equations (applyTypeValuation (bindVar x received) later) other :=
  EagerConv.of_conv confluent (written_checked_sound unread toValue.toCStar check.conv)
    valueNormal otherNormal

/-! ## Negative controls -/

section Example

/-- `(: Held (-> Atom Type))`: `Held` holds its argument. -/
def heldExample : HeldPositions := fun head position => head == "Held" && position == 0

/-- `(= (plus Z $m) $m)`. -/
def plusEquations : List Equation :=
  [(.expression [.symbol "plus", .symbol "Z", .var "m"], .var "m")]

/-- A root redex of `plusEquations`, reduced. -/
def reduceRoot : Atom → Atom
  | .expression [.symbol "plus", .symbol "Z", m] => m
  | atom => atom

mutual
/-- The normal form of an atom in `plusEquations`, which holds the arguments of `Held` and of
every head which is not a symbol. -/
def plusNormal : Atom → Atom
  | .expression (head :: args) => reduceRoot (.expression (head :: plusNormalArgs head 0 args))
  | atom => atom

/-- The arguments of an expression with this head, from `index` on, each brought to normal
form unless held. -/
def plusNormalArgs (head : Atom) : Nat → List Atom → List Atom
  | _, [] => []
  | index, arg :: rest =>
      (if mayHold heldExample head index then arg else plusNormal arg) ::
        plusNormalArgs head (index + 1) rest
end

theorem plusNormalArgs_set (head : Atom) {result : Atom} :
    ∀ (args : List Atom) (start index : Nat) (inArgs : index < args.length),
      mayHold heldExample head (start + index) = false →
      plusNormal args[index] = plusNormal result →
        plusNormalArgs head start (args.set index result) = plusNormalArgs head start args
  | [], _, _, inArgs, _, _ => by simp at inArgs
  | arg :: rest, start, 0, _, unheld, same => by
      simp only [List.set_cons_zero, plusNormalArgs]
      simp only [Nat.add_zero] at unheld
      simp only [List.getElem_cons_zero] at same
      simp [unheld, same]
  | arg :: rest, start, index + 1, inArgs, unheld, same => by
      simp only [List.set_cons_succ, plusNormalArgs]
      have later := plusNormalArgs_set head rest (start + 1) index (by simpa using inArgs)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 index] using unheld)
        (by simpa using same)
      rw [later]

/-- An evaluation step keeps the normal form. -/
theorem plusNormal_rstep {term result : Atom}
    (step : RStep heldExample plusEquations term result) : plusNormal term = plusNormal result := by
  induction step with
  | root root =>
      obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
      simp only [plusEquations, List.mem_singleton] at member
      subst member
      simp [applyTypeValuation, plusNormal, plusNormalArgs, mayHold, heldExample, reduceRoot]
  | @inside head args index result inArgs unheld _ ih =>
      simp only [plusNormal]
      rw [plusNormalArgs_set head args 0 index inArgs (by simpa using unheld) ih]

/-- Convertible atoms have one normal form. -/
theorem plusNormal_conv {left right : Atom}
    (conv : Conv heldExample plusEquations left right) : plusNormal left = plusNormal right := by
  induction conv with
  | step step => exact plusNormal_rstep step.toRStep
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `(plus Z Z)`. -/
def plusZZ : Atom := .expression [.symbol "plus", .symbol "Z", .symbol "Z"]

/-- `(Held $n)`, the result type of `(: f (-> (: $n Nat) (Held $n)))`. -/
def heldN : Atom := .expression [.symbol "Held", .var "n"]

theorem heldN_reads : readsSyntax heldExample "n" heldN = true := by
  simp [heldN, readsSyntax, readsArgs, mayHold, heldExample, occurs]

theorem plus_receives : Receives heldExample plusEquations plusZZ (.symbol "Z") := by
  refine ⟨.tail (.refl _) (.root ⟨_, List.mem_singleton_self _, fun _ => .symbol "Z", ?_, ?_⟩), ?_⟩
  · simp [plusZZ, applyTypeValuation]
  · simp [applyTypeValuation]
  · intro next step
    cases step with
    | root root =>
        obtain ⟨equation, member, valuation, same, _⟩ := root
        simp only [plusEquations, List.mem_singleton] at member
        subst member
        simp [applyTypeValuation] at same

/-- **The argument as written fails where a held position reads it.** `f` receives `Z` and
its result has the type `(Held Z)`; naming the argument as written gives `(Held (plus Z Z))`,
which does not convert to it. -/
theorem written_not_conv :
    Receives heldExample plusEquations plusZZ (.symbol "Z") ∧
      ¬ Conv heldExample plusEquations (applyTypeValuation (bindVar "n" plusZZ) heldN)
        (applyTypeValuation (bindVar "n" (.symbol "Z")) heldN) := by
  refine ⟨plus_receives, fun conv => ?_⟩
  have same := plusNormal_conv conv
  simp [heldN, plusZZ, bindVar, applyTypeValuation, plusNormal, plusNormalArgs, mayHold,
    heldExample, reduceRoot] at same

/-- **Conversion takes no step under an unknown head.** `($F (plus Z Z))` does not convert to
`($F Z)`: with `Held` for `$F` it would make `(Held (plus Z Z))` convert to `(Held Z)`. -/
theorem unknown_head_not_conv :
    ¬ Conv heldExample plusEquations (.expression [.var "F", plusZZ])
        (.expression [.var "F", .symbol "Z"]) := by
  intro conv
  have instance_ := conv.subst (bindVar "F" (.symbol "Held"))
  apply written_not_conv.2
  simpa [applyTypeValuation, bindVar, heldN, plusZZ] using instance_

/-- `(= (Held $x) A)`, `(= (Held $x) B)` and `(= (plus Z $m) $m)`: `Held` has two results. -/
def heldFamilyEquations : List Equation :=
  [(.expression [.symbol "Held", .var "x"], .symbol "A"),
   (.expression [.symbol "Held", .var "x"], .symbol "B"),
   (.expression [.symbol "plus", .symbol "Z", .var "m"], .var "m")]

/-- A conversion step of `heldFamilyEquations` keeps the normal form: a root step of `Held` has
two results, so it is no conversion step. -/
theorem plusNormal_family_cstep {term result : Atom}
    (step : CStep heldExample heldFamilyEquations term result) :
    plusNormal term = plusNormal result := by
  induction step with
  | root root one _ =>
      obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
      simp only [heldFamilyEquations, List.mem_cons, List.not_mem_nil, or_false] at member
      have toA : RootStep heldFamilyEquations
          (applyTypeValuation valuation (.expression [.symbol "Held", .var "x"])) (.symbol "A") :=
        ⟨_, List.mem_cons_self .., valuation, rfl, by simp [applyTypeValuation]⟩
      have toB : RootStep heldFamilyEquations
          (applyTypeValuation valuation (.expression [.symbol "Held", .var "x"])) (.symbol "B") :=
        ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), valuation, rfl,
          by simp [applyTypeValuation]⟩
      rcases member with rfl | rfl | rfl
      · simpa using one _ _ toA toB
      · simpa using one _ _ toA toB
      · simp [applyTypeValuation, plusNormal, plusNormalArgs, mayHold, heldExample, reduceRoot]
  | @inside head args index result inArgs unheld _ ih =>
      simp only [plusNormal]
      rw [plusNormalArgs_set head args 0 index inArgs (by simpa using unheld) ih]

/-- Convertible atoms of `heldFamilyEquations` have one normal form. -/
theorem plusNormal_family_conv {left right : Atom}
    (conv : Conv heldExample heldFamilyEquations left right) :
    plusNormal left = plusNormal right := by
  induction conv with
  | step step => exact plusNormal_family_cstep step
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Conversion keeps what a family holds, also where the family has several results.** With
`(= (Held $x) A)` and `(= (Held $x) B)`, `(Held (plus Z Z))` takes no root step, and still does
not convert to `(Held Z)`: a step inside an expression reduces only an argument which its head
does not hold, and never the head. -/
theorem held_family_keeps_argument :
    ¬ Conv heldExample heldFamilyEquations (.expression [.symbol "Held", plusZZ])
        (.expression [.symbol "Held", .symbol "Z"]) := by
  intro conv
  have same := plusNormal_family_conv conv
  simp [plusZZ, plusNormal, plusNormalArgs, mayHold, heldExample, reduceRoot] at same

/-- **A later argument cannot choose the binder's value.** With an unknown for the binder of
`(: use (-> (: $n Nat) (Held $n) R))`, the second parameter's type `(Held $u)` does not convert
to `(Held (S Z))`, since `(Held Z)` does not, though `(S Z)` would fit it. -/
theorem unknown_refuses_later_choice :
    ¬ Conv heldExample plusEquations (applyTypeValuation (bindVar "n" (.var "u")) heldN)
        (.expression [.symbol "Held", .expression [.symbol "S", .symbol "Z"]]) ∧
      Conv heldExample plusEquations
        (applyTypeValuation (bindVar "n" (.expression [.symbol "S", .symbol "Z"])) heldN)
        (.expression [.symbol "Held", .expression [.symbol "S", .symbol "Z"]]) := by
  refine ⟨fun check => ?_, ?_⟩
  · have atZ := check_holds_for_every_value (x := "n") (type := heldN) (by simp [heldN, occurs, occursIn])
      check (.symbol "Z")
    have same := plusNormal_conv atZ
    simp [heldN, bindVar, applyTypeValuation, plusNormal, plusNormalArgs, mayHold, heldExample,
      reduceRoot] at same
  · simpa [heldN, bindVar, applyTypeValuation] using
      Conv.refl (held := heldExample) (equations := plusEquations)
        (.expression [.symbol "Held", .expression [.symbol "S", .symbol "Z"]])

/-- `(= (pick z) Z)` and `(= (pick z) (S Z))`. -/
def pickEquations : List Equation :=
  [(.expression [.symbol "pick", .symbol "z"], .symbol "Z"),
   (.expression [.symbol "pick", .symbol "z"], .expression [.symbol "S", .symbol "Z"])]

/-- `(pick z)`. -/
def pickZ : Atom := .expression [.symbol "pick", .symbol "z"]

/-- No term has a conversion step in `pickEquations`: its only redex has two results. -/
theorem pick_no_cstep {left right : Atom} : ¬ CStep heldExample pickEquations left right := by
  intro step
  induction step with
  | root root one _ =>
      obtain ⟨equation, member, valuation, rfl, _⟩ := root
      simp only [pickEquations, List.mem_cons, List.not_mem_nil, or_false]
        at member
      have toZ : RootStep pickEquations
          (applyTypeValuation valuation equation.1) (.symbol "Z") := by
        refine ⟨_, List.mem_cons_self .., valuation, ?_, by simp [applyTypeValuation]⟩
        rcases member with rfl | rfl <;> simp [applyTypeValuation]
      have toSZ : RootStep pickEquations
          (applyTypeValuation valuation equation.1) (.expression [.symbol "S", .symbol "Z"]) := by
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), valuation, ?_,
          by simp [applyTypeValuation]⟩
        rcases member with rfl | rfl <;> simp [applyTypeValuation]
      simpa using one _ _ toZ toSZ
  | inside _ _ _ ih => exact ih

theorem pick_conv_eq {left right : Atom} (conv : Conv heldExample pickEquations left right) :
    left = right := by
  induction conv with
  | step step => exact absurd step pick_no_cstep
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pick_root_lhs {term result : Atom} (root : RootStep pickEquations term result) :
    term = pickZ := by
  obtain ⟨equation, member, valuation, rfl, _⟩ := root
  simp only [pickEquations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp [applyTypeValuation, pickZ]

private theorem Z_no_rstep (next : Atom) : ¬ RStep heldExample pickEquations (.symbol "Z") next := by
  intro step
  cases step with
  | root root => simpa [pickZ] using pick_root_lhs root

private theorem SZ_no_rstep (next : Atom) :
    ¬ RStep heldExample pickEquations (.expression [.symbol "S", .symbol "Z"]) next := by
  intro step
  cases step with
  | root root => simpa [pickZ] using pick_root_lhs root
  | @inside _ _ index _ inArgs _ inner =>
      have zero : index = 0 := by simpa using inArgs
      subst zero
      exact Z_no_rstep _ (by simpa using inner)

theorem pick_receives (value : Atom)
    (choice : value = .symbol "Z" ∨ value = .expression [.symbol "S", .symbol "Z"]) :
    Receives heldExample pickEquations pickZ value := by
  refine ⟨.tail (.refl _) (.root ?_), ?_⟩
  · rcases choice with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ => .symbol "Z", by simp [pickZ, applyTypeValuation],
        by simp [applyTypeValuation]⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun _ => .symbol "Z",
        by simp [pickZ, applyTypeValuation], by simp [applyTypeValuation]⟩
  · intro next
    rcases choice with rfl | rfl
    · exact Z_no_rstep next
    · exact SZ_no_rstep next

/-- **The argument as written fails where it has two values.** `(pick z)` evaluates to `Z` and
to `(S Z)`, and conversion relates it to neither, so it is no name for the value the function
receives even where no position reads its syntax; the rule names an unknown value there. -/
theorem nondeterministic_written_not_conv :
    Receives heldExample pickEquations pickZ (.symbol "Z") ∧
      Receives heldExample pickEquations pickZ (.expression [.symbol "S", .symbol "Z"]) ∧
      ¬ ∀ received, Receives heldExample pickEquations pickZ received →
        Conv heldExample pickEquations pickZ received := by
  refine ⟨pick_receives _ (.inl rfl), pick_receives _ (.inr rfl), fun converts => ?_⟩
  have := pick_conv_eq (converts _ (pick_receives _ (.inl rfl)))
  simp [pickZ] at this

/-- `(= (F (Choice)) X)`, `(= (Choice) A)` and `(= (F A) Y)`, where `F` holds nothing. -/
def choiceEquations : List Equation :=
  [(.expression [.symbol "F", .expression [.symbol "Choice"]], .symbol "X"),
   (.expression [.symbol "Choice"], .symbol "A"),
   (.expression [.symbol "F", .symbol "A"], .symbol "Y")]

/-- No head holds an argument. -/
def holdsNothing : HeldPositions := fun _ _ => false

private theorem choice_root {term result : Atom} (root : RootStep choiceEquations term result) :
    (term = .expression [.symbol "F", .expression [.symbol "Choice"]] ∧ result = .symbol "X") ∨
      (term = .expression [.symbol "Choice"] ∧ result = .symbol "A") ∨
      (term = .expression [.symbol "F", .symbol "A"] ∧ result = .symbol "Y") := by
  obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
  simp only [choiceEquations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> simp [applyTypeValuation]

private theorem choice_closed_step {term result : Atom}
    (closed : ∀ valuation : String → Atom, applyTypeValuation valuation term = term)
    (only : ∀ other, RootStep choiceEquations term other → other = result)
    (root : RootStep choiceEquations term result)
    (resultClosed : ∀ valuation : String → Atom, applyTypeValuation valuation result = result) :
    CStep holdsNothing choiceEquations term result := by
  refine .root root (fun first second firstStep secondStep => ?_) (fun valuation other step => ?_)
  · rw [only first firstStep, only second secondStep]
  · rw [closed valuation] at step
    exact ⟨result, root, by rw [only other step, resultClosed valuation]⟩

private theorem choice_symbol_normal (name : String) :
    ∀ next, ¬ IStep holdsNothing choiceEquations (.symbol name) next := by
  intro next step
  cases step with
  | root root =>
      rcases choice_root root with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

private theorem choice_symbol_istar {name : String} {last : Atom}
    (star : IStar holdsNothing choiceEquations (.symbol name) last) : last = .symbol name := by
  induction star with
  | refl => rfl
  | tail _ step ih =>
      subst ih
      exact absurd step (choice_symbol_normal name _)

/-- **`Conv` relates what eager conversion does not, in a program which is not confluent.** HE
evaluates `(Choice)` before applying an equation to `(F (Choice))`, so `(F (Choice))` is `Y` for
HE, and `X` and `Y` are different normal forms; a step at the root of `(F (Choice))` is a
conversion step, so `Conv` relates `X` and `Y`. The program is not confluent, so
`EagerConv.of_conv` and `names_sound_eager` do not apply to it. -/
theorem choice_not_confluent :
    Conv holdsNothing choiceEquations (.symbol "X") (.symbol "Y") ∧
      ¬ EagerConv holdsNothing choiceEquations (.symbol "X") (.symbol "Y") ∧
      ¬ CConfluent holdsNothing choiceEquations := by
  have fChoice : CStep holdsNothing choiceEquations
      (.expression [.symbol "F", .expression [.symbol "Choice"]]) (.symbol "X") :=
    choice_closed_step (fun _ => by simp [applyTypeValuation])
      (fun other step => by
        rcases choice_root step with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | rfl | simp at h)
      ⟨_, List.mem_cons_self .., fun _ => .symbol "X", by simp [applyTypeValuation], by simp [applyTypeValuation]⟩
      (fun _ => by simp [applyTypeValuation])
  have choice : CStep holdsNothing choiceEquations (.expression [.symbol "Choice"]) (.symbol "A") :=
    choice_closed_step (fun _ => by simp [applyTypeValuation])
      (fun other step => by
        rcases choice_root step with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | rfl | simp at h)
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ => .symbol "A",
        by simp [applyTypeValuation], by simp [applyTypeValuation]⟩
      (fun _ => by simp [applyTypeValuation])
  have fA : CStep holdsNothing choiceEquations (.expression [.symbol "F", .symbol "A"]) (.symbol "Y") :=
    choice_closed_step (fun _ => by simp [applyTypeValuation])
      (fun other step => by
        rcases choice_root step with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | rfl | simp at h)
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        fun _ => .symbol "Y", by simp [applyTypeValuation], by simp [applyTypeValuation]⟩
      (fun _ => by simp [applyTypeValuation])
  have inside : CStep holdsNothing choiceEquations
      (.expression [.symbol "F", .expression [.symbol "Choice"]])
      (.expression [.symbol "F", .symbol "A"]) := by
    have step := CStep.inside (held := holdsNothing) (equations := choiceEquations)
      (head := .symbol "F") (args := [.expression [.symbol "Choice"]]) (index := 0)
      (by simp) (by simp [mayHold, holdsNothing]) (by simpa using choice)
    simpa using step
  have normalX : CNormal holdsNothing choiceEquations (.symbol "X") :=
    cnormal_of_no_istep (choice_symbol_normal "X")
  have normalY : CNormal holdsNothing choiceEquations (.symbol "Y") :=
    cnormal_of_no_istep (choice_symbol_normal "Y")
  refine ⟨.trans (.symm (.step fChoice)) (.trans (.step inside) (.step fA)), ?_, ?_⟩
  · rintro ⟨normal, toX, toY, _⟩
    have isX := choice_symbol_istar toX
    have isY := choice_symbol_istar toY
    rw [isX] at isY
    simp at isY
  · intro confluent
    obtain ⟨last, xToLast, yToLast⟩ := confluent _ _ _ (.single fChoice)
      ((CStar.single inside).tail fA)
    have lastX := xToLast.eq_of_normal normalX
    have lastY := yToLast.eq_of_normal normalY
    rw [lastX] at lastY
    simp at lastY

/-- `(= (Choice) A)`, `(= (Choice) B)`, `(= (F (Choice)) X)`, `(= (F A) Y)` and `(= (F B) Y)`. -/
def branchEquations : List Equation :=
  [(.expression [.symbol "Choice"], .symbol "A"),
   (.expression [.symbol "Choice"], .symbol "B"),
   (.expression [.symbol "F", .expression [.symbol "Choice"]], .symbol "X"),
   (.expression [.symbol "F", .symbol "A"], .symbol "Y"),
   (.expression [.symbol "F", .symbol "B"], .symbol "Y")]

private theorem branch_root {term result : Atom} (root : RootStep branchEquations term result) :
    (term = .expression [.symbol "Choice"] ∧ (result = .symbol "A" ∨ result = .symbol "B")) ∨
      (term = .expression [.symbol "F", .expression [.symbol "Choice"]] ∧ result = .symbol "X") ∨
      (term = .expression [.symbol "F", .symbol "A"] ∧ result = .symbol "Y") ∨
      (term = .expression [.symbol "F", .symbol "B"] ∧ result = .symbol "Y") := by
  obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
  simp only [branchEquations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> simp [applyTypeValuation]

/-- **HE's search is not the eager order.** `(Choice)` has two root results, so it has no
conversion step and counts as evaluated, and the eager order applies `(F (Choice))`'s own
equation, giving `X`. HE evaluates `(Choice)` along both results: `(F A)` and `(F B)` are both
`Y`, one final result. -/
theorem branching_not_modelled :
    IStep holdsNothing branchEquations
        (.expression [.symbol "F", .expression [.symbol "Choice"]]) (.symbol "X") ∧
      RStep holdsNothing branchEquations
        (.expression [.symbol "F", .expression [.symbol "Choice"]])
        (.expression [.symbol "F", .symbol "A"]) ∧
      RStep holdsNothing branchEquations
        (.expression [.symbol "F", .expression [.symbol "Choice"]])
        (.expression [.symbol "F", .symbol "B"]) ∧
      RStep holdsNothing branchEquations (.expression [.symbol "F", .symbol "A"]) (.symbol "Y") ∧
      RStep holdsNothing branchEquations (.expression [.symbol "F", .symbol "B"]) (.symbol "Y") := by
  have toA : RootStep branchEquations (.expression [.symbol "Choice"]) (.symbol "A") :=
    ⟨_, List.mem_cons_self .., fun _ => .symbol "A", by simp [applyTypeValuation],
      by simp [applyTypeValuation]⟩
  have toB : RootStep branchEquations (.expression [.symbol "Choice"]) (.symbol "B") :=
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ => .symbol "B",
      by simp [applyTypeValuation], by simp [applyTypeValuation]⟩
  have inside : ∀ result, RootStep branchEquations (.expression [.symbol "Choice"]) result →
      RStep holdsNothing branchEquations
        (.expression [.symbol "F", .expression [.symbol "Choice"]])
        (.expression [.symbol "F", result]) := fun result root => by
    have step := RStep.inside (held := holdsNothing) (equations := branchEquations)
      (head := .symbol "F") (args := [.expression [.symbol "Choice"]]) (index := 0)
      (by simp) (by simp [mayHold, holdsNothing]) (.root root)
    simpa using step
  refine ⟨.root ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      fun _ => .symbol "X", by simp [applyTypeValuation], by simp [applyTypeValuation]⟩ ?_ ?_ ?_,
    inside _ toA, inside _ toB,
    .root ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))), fun _ => .symbol "Y", by simp [applyTypeValuation],
      by simp [applyTypeValuation]⟩,
    .root ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)))), fun _ => .symbol "Y",
      by simp [applyTypeValuation], by simp [applyTypeValuation]⟩⟩
  · intro first second firstStep secondStep
    rcases branch_root firstStep with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases branch_root secondStep with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
      first | rfl | simp at h | simp at h'
  · intro valuation result step
    have closed : applyTypeValuation valuation
        (.expression [.symbol "F", .expression [.symbol "Choice"]]) =
          .expression [.symbol "F", .expression [.symbol "Choice"]] := by
      simp [applyTypeValuation]
    rw [closed] at step
    rcases branch_root step with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · simp at h
    · exact ⟨.symbol "X", ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..)), fun _ => .symbol "X", by simp [applyTypeValuation],
        by simp [applyTypeValuation]⟩, by simp [applyTypeValuation]⟩
    · simp at h
    · simp at h
  · show ∀ (index : Nat) (inArgs : index < [Atom.expression [.symbol "Choice"]].length),
      mayHold holdsNothing (.symbol "F") index = false →
        CNormal holdsNothing branchEquations [Atom.expression [.symbol "Choice"]][index]
    intro index inArgs _ next step
    have zero : index = 0 := by simpa using inArgs
    subst zero
    simp only [List.getElem_cons_zero] at step
    cases step with
    | root _ one _ =>
        have := one _ _ toA toB
        simp at this
    | inside inArgs _ _ => simp at inArgs

/-- `(= (T s s) A)`, `(= (T b s) A)`, `(= (T s b) A)` and `(= (T b b) B)`. -/
def twoIndexEquations : List Equation :=
  [(.expression [.symbol "T", .symbol "s", .symbol "s"], .symbol "A"),
   (.expression [.symbol "T", .symbol "b", .symbol "s"], .symbol "A"),
   (.expression [.symbol "T", .symbol "s", .symbol "b"], .symbol "A"),
   (.expression [.symbol "T", .symbol "b", .symbol "b"], .symbol "B")]

/-- A root redex of `twoIndexEquations`, reduced. -/
def reduceTwoIndex : Atom → Atom
  | .expression [.symbol "T", .symbol "s", .symbol "s"] => .symbol "A"
  | .expression [.symbol "T", .symbol "b", .symbol "s"] => .symbol "A"
  | .expression [.symbol "T", .symbol "s", .symbol "b"] => .symbol "A"
  | .expression [.symbol "T", .symbol "b", .symbol "b"] => .symbol "B"
  | atom => atom

mutual
/-- The normal form of an atom in `twoIndexEquations`, where no symbol holds an argument and
every head which is not a symbol holds all of them. -/
def twoIndexNormal : Atom → Atom
  | .expression (head :: args) =>
      reduceTwoIndex (.expression (head :: twoIndexNormalArgs head 0 args))
  | atom => atom

/-- The arguments of an expression with this head, from `index` on, each brought to normal
form unless held. -/
def twoIndexNormalArgs (head : Atom) : Nat → List Atom → List Atom
  | _, [] => []
  | index, arg :: rest =>
      (if mayHold holdsNothing head index then arg else twoIndexNormal arg) ::
        twoIndexNormalArgs head (index + 1) rest
end

theorem twoIndexNormalArgs_set (head : Atom) {result : Atom} :
    ∀ (args : List Atom) (start index : Nat) (inArgs : index < args.length),
      mayHold holdsNothing head (start + index) = false →
      twoIndexNormal args[index] = twoIndexNormal result →
        twoIndexNormalArgs head start (args.set index result) = twoIndexNormalArgs head start args
  | [], _, _, inArgs, _, _ => by simp at inArgs
  | arg :: rest, start, 0, _, unheld, same => by
      simp only [List.set_cons_zero, twoIndexNormalArgs]
      simp only [Nat.add_zero] at unheld
      simp only [List.getElem_cons_zero] at same
      simp [unheld, same]
  | arg :: rest, start, index + 1, inArgs, unheld, same => by
      simp only [List.set_cons_succ, twoIndexNormalArgs]
      have later := twoIndexNormalArgs_set head rest (start + 1) index (by simpa using inArgs)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 index] using unheld)
        (by simpa using same)
      rw [later]

/-- A conversion step keeps the normal form. -/
theorem twoIndexNormal_cstep {term result : Atom}
    (step : CStep holdsNothing twoIndexEquations term result) :
    twoIndexNormal term = twoIndexNormal result := by
  induction step with
  | root root _ _ =>
      obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
      simp only [twoIndexEquations, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;>
        simp [applyTypeValuation, twoIndexNormal, twoIndexNormalArgs, mayHold, holdsNothing,
          reduceTwoIndex]
  | @inside head args index result inArgs unheld _ ih =>
      simp only [twoIndexNormal]
      rw [twoIndexNormalArgs_set head args 0 index inArgs (by simpa using unheld) ih]

/-- Convertible atoms have one normal form. -/
theorem twoIndexNormal_conv {left right : Atom}
    (conv : Conv holdsNothing twoIndexEquations left right) :
    twoIndexNormal left = twoIndexNormal right := by
  induction conv with
  | step step => exact twoIndexNormal_cstep step
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `(T x y)` for two symbols. -/
def twoIndex (x y : String) : Atom := .expression [.symbol "T", .symbol x, .symbol y]

private theorem twoIndex_root {term result : Atom} (root : RootStep twoIndexEquations term result) :
    (term = twoIndex "s" "s" ∧ result = .symbol "A") ∨ (term = twoIndex "b" "s" ∧ result = .symbol "A") ∨
      (term = twoIndex "s" "b" ∧ result = .symbol "A") ∨ (term = twoIndex "b" "b" ∧ result = .symbol "B") := by
  obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
  simp only [twoIndexEquations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp [applyTypeValuation, twoIndex]

/-- Each `(T x y)` of an equation steps to its one result. -/
private theorem twoIndex_cstep {x y : String} {result : Atom}
    (root : RootStep twoIndexEquations (twoIndex x y) result) :
    CStep holdsNothing twoIndexEquations (twoIndex x y) result := by
  have closed : ∀ valuation : String → Atom, applyTypeValuation valuation (twoIndex x y) = twoIndex x y :=
    fun _ => by simp [applyTypeValuation, twoIndex]
  have only : ∀ other, RootStep twoIndexEquations (twoIndex x y) other → other = result := by
    intro other step
    rcases twoIndex_root step with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      rcases twoIndex_root root with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      simp_all [twoIndex]
  have resultClosed : ∀ valuation : String → Atom, applyTypeValuation valuation result = result := by
    intro valuation
    rcases twoIndex_root root with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [applyTypeValuation]
  refine .root root (fun first second firstStep secondStep => ?_) (fun valuation other step => ?_)
  · rw [only first firstStep, only second secondStep]
  · rw [closed valuation] at step
    exact ⟨result, root, by rw [only other step, resultClosed valuation]⟩

private theorem twoIndex_to_A (x y : String) (index : (x = "s" ∧ y = "s") ∨ (x = "b" ∧ y = "s") ∨
    (x = "s" ∧ y = "b")) : Conv holdsNothing twoIndexEquations (twoIndex x y) (.symbol "A") := by
  refine .step (twoIndex_cstep ?_)
  rcases index with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, List.mem_cons_self .., fun _ => .symbol "s", by simp [applyTypeValuation, twoIndex],
      by simp [applyTypeValuation]⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ => .symbol "s",
      by simp [applyTypeValuation, twoIndex], by simp [applyTypeValuation]⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      fun _ => .symbol "s", by simp [applyTypeValuation, twoIndex], by simp [applyTypeValuation]⟩

/-- **Comparisons made one binder at a time do not make the joint one.** With names `s` for
both binders of `(T $x $y)` and the value `b` received for each, the type at the names converts
to the type with either value in place, but not to the type at both values: `(T s s)`,
`(T b s)` and `(T s b)` are `A`, and `(T b b)` is `B`. -/
theorem separate_checks_not_joint :
    Conv holdsNothing twoIndexEquations (twoIndex "s" "s") (twoIndex "b" "s") ∧
      Conv holdsNothing twoIndexEquations (twoIndex "s" "s") (twoIndex "s" "b") ∧
      ¬ Conv holdsNothing twoIndexEquations (twoIndex "s" "s") (twoIndex "b" "b") := by
  refine ⟨.trans (twoIndex_to_A "s" "s" (.inl ⟨rfl, rfl⟩))
      (.symm (twoIndex_to_A "b" "s" (.inr (.inl ⟨rfl, rfl⟩)))),
    .trans (twoIndex_to_A "s" "s" (.inl ⟨rfl, rfl⟩))
      (.symm (twoIndex_to_A "s" "b" (.inr (.inr ⟨rfl, rfl⟩)))), fun conv => ?_⟩
  have same := twoIndexNormal_conv conv
  simp [twoIndex, twoIndexNormal, twoIndexNormalArgs, mayHold, holdsNothing, reduceTwoIndex] at same

end Example

end Mettapedia.Languages.MeTTa.HE.ReceivedArgument
