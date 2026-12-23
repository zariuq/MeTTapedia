module

public import Mettapedia.Languages.MM0.GSLTCompleteness
public import Mettapedia.Languages.MM0.Kernel.SymbolSupport

/-!
# The value of an MM0 expression

Two expressions of a table can differ by the names of bound variables and by unfolding definitions. This file
assigns to every expression a value that shows neither: a term without names in which every defined term is
replaced by its body. A value is a function of the number of binders that it stands under.

An argument of a term is evaluated below the bound variables of the declaration. So its value is a function of
a stack, which says what the bound variables stand for, the newest first. A definition is evaluated by
evaluating its body, and an argument then meets the stack that the body has built. This is the reading that
MM0's checker gives to an unfolding: it replaces the variables of the body by the arguments as they are
written, also when one variable stands at two bound places.

* `typed_induction`: induction over the applications in a typed expression.
* `eval_local`: the value depends only on what the variables that occur stand for.
* `eval_substitute`: evaluating after a substitution is evaluating with the values of what is substituted.
* `eval_congr`: the value depends on the readings of the variables only where these are in scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.Preterm
  (applyArgs HasType FitsBinder Occurs HasVar SymbolsWithin Substitutes hasVar_applyArgs_iff
    symbolsWithin_applyArgs substitutes_applyArgs_iff)
open Mettapedia.Languages.MM0.GSLTPresentation
  (boundPositions regularPositions boundDeps mem_boundPositions_iff mem_regularPositions_iff mem_boundDeps_iff)

/-! ## Lists by position -/

theorem forall₂_at {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (u : Nat) :
    (l[u]? = none ∧ l'[u]? = none) ∨ ∃ a b, l[u]? = some a ∧ l'[u]? = some b ∧ R a b := by
  induction h generalizing u with
  | nil => simp
  | cons r _ ih => cases u with
    | zero => exact .inr ⟨_, _, rfl, rfl, r⟩
    | succ u => simpa using ih u

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {u : Nat} {a : α} (known : l[u]? = some a) : ∃ b, l'[u]? = some b ∧ R a b := by
  rcases forall₂_at h u with ⟨no, _⟩ | ⟨a', b, ha, hb, r⟩
  · simp [no] at known
  · obtain rfl := Option.some.inj (ha.symm.trans known); exact ⟨b, hb, r⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {u : Nat} {b : β} (known : l'[u]? = some b) : ∃ a, l[u]? = some a ∧ R a b := by
  rcases forall₂_at h u with ⟨_, no⟩ | ⟨a, b', ha, hb, r⟩
  · simp [no] at known
  · obtain rfl := Option.some.inj (hb.symm.trans known); exact ⟨a, ha, r⟩

/-! ## Induction over applications -/

section
variable {signature : TermSignature} {ctx : Context} {motive : Preterm → Nat → Prop}

/-- **A typed expression is a variable or a term applied to all its arguments.** -/
theorem typed_induction (var : ∀ x b, ctx[x]? = some b → motive (.var x) b.sort)
    (term : ∀ f d as, signature f = some d → List.Forall₂ (FitsBinder signature ctx) as d.arguments →
      (∀ (u : Nat) (a : Preterm) (s : Nat) (deps : Finset Nat), as[u]? = some a →
        d.arguments[u]? = some (.regular s deps) → motive a s) → motive (applyArgs (.term f) as) d.resultSort)
    {e : Preterm} {s : Nat} (typed : HasType signature ctx e [] s) : motive e s := by
  suffices ∀ {e rest s}, HasType signature ctx e rest s → ∀ as,
      List.Forall₂ (FitsBinder signature ctx) as rest →
      (∀ (u : Nat) (a : Preterm) (s : Nat) (deps : Finset Nat), as[u]? = some a →
        rest[u]? = some (.regular s deps) → motive a s) → motive (applyArgs e as) s from
    this typed [] .nil (fun _ _ _ _ h => by simp at h)
  intro e rest s typed
  induction typed with
  | @var x b known => intro as fits _; cases fits; exact var x b known
  | term known => intro as fits given; exact term _ _ as known fits given
  | bound _ known ih =>
    intro as fits given
    refine ih (_ :: as) (.cons (.bound known) fits) fun u a s deps ha hs => ?_
    cases u with
    | zero => simp at hs
    | succ u => exact given u a s deps (by simpa using ha) (by simpa using hs)
  | regular _ typed ih ih' =>
    intro as fits given
    refine ih (_ :: as) (.cons (.regular typed) fits) fun u a s deps ha hs => ?_
    cases u with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at ha hs
      obtain ⟨rfl, _⟩ := hs
      exact ha ▸ ih' [] .nil (fun _ _ _ _ h => by simp at h)
    | succ u => exact given u a s deps (by simpa using ha) (by simpa using hs)
end

/-! ## Values -/

/-- Terms without names. A variable bound inside the term is an index, counted from the inside; a variable
that is free in it keeps its position in the context. -/
inductive Nameless where
  | index (i : Nat)
  | name (x : Nat)
  | symbol (f : Nat)
  | app (f a : Nameless)
  | abs (t : Nameless)

/-- A term as a function of the number of binders around it. -/
abbrev Value := Nat → Nameless

/-- The variable of the binder that has `l` binders outside it. -/
def level (l : Nat) : Value := fun n => .index (n - (l + 1))

/-- What the bound variables stand for, the newest first. -/
abbrev Stack := List (Nat × Value)

/-- An expression as a function of what its bound variables stand for. -/
abbrev Closure := Stack → Value

/-- What the variable `x` stands for. A variable that is not on the stack is free. -/
def lookup (x : Nat) (L : Stack) : Value := (L.lookup x).getD fun _ => .name x

/-- The variables on the stack. -/
def keys (L : Stack) : List Nat := L.map Prod.fst

/-- The name of an expression that is a variable. -/
def nameOf : Preterm → Option Nat
  | .var x => some x
  | _ => none

/-- The names of those arguments that are variables. -/
def namesOf (as : List Preterm) (u : Nat) : Option Nat := (as[u]?).bind nameOf

/-- A stack for the variables of a declaration, seen from an application of the declared term: the variable at
position `u` becomes the variable that is given as argument `u`. -/
def enter (names : Nat → Option Nat) (M : Stack) : Stack := M.filterMap fun p => (names p.1).map fun x => (x, p.2)

/-- An argument on its way to its term. -/
structure Argument where
  name : Option Nat
  value : Closure

/-- **The value of an expression.** `S` gives the values of terms from the values of their arguments, `κ` those
of variables. The value of an argument is a function of a stack for the variables of the declaration. -/
def eval (S : Nat → (Nat → Closure) → Value) (κ : Nat → Closure) : Preterm → List Argument → Closure
  | .var x, _ => κ x
  | .term f, args => fun L => S f fun u M => match args[u]? with
      | some a => a.value (enter (fun v => (args[v]?).bind Argument.name) M ++ L)
      | none => lookup u M
  | .app g a, args => eval S κ g (⟨nameOf a, eval S κ a []⟩ :: args)

/-- The arguments of an application, as functions of a stack for the variables of the declaration. -/
def closures (S : Nat → (Nat → Closure) → Value) (κ : Nat → Closure) (as : List Preterm) (L : Stack)
    (u : Nat) : Closure := fun M => match as[u]? with
  | some a => eval S κ a [] (enter (namesOf as) M ++ L)
  | none => lookup u M

section
variable {S S' : Nat → (Nat → Closure) → Value} {κ : Nat → Closure}

theorem eval_applyArgs (g : Preterm) (as : List Preterm) (args : List Argument) :
    eval S κ (applyArgs g as) args = eval S κ g (as.map (fun a => ⟨nameOf a, eval S κ a []⟩) ++ args) := by
  induction as generalizing g with
  | nil => rfl
  | cons a as ih => exact ih (.app g a)

theorem eval_spine (f : Nat) (as : List Preterm) (L : Stack) :
    eval S κ (applyArgs (.term f) as) [] L = S f (closures S κ as L) := by
  rw [eval_applyArgs, List.append_nil]
  refine congrArg (S f) (funext fun u => funext fun M => ?_)
  have names : (fun v => ((as.map (fun a => (⟨nameOf a, eval S κ a []⟩ : Argument)))[v]?).bind Argument.name) =
      namesOf as := by
    funext v
    simp only [namesOf, List.getElem?_map]
    cases as[v]? <;> rfl
  rw [names, closures, List.getElem?_map]
  cases as[u]? <;> rfl

theorem closures_at {as : List Preterm} {u : Nat} {a : Preterm} (known : as[u]? = some a) (L M : Stack) :
    closures S κ as L u M = eval S κ a [] (enter (namesOf as) M ++ L) := by
  simp [closures, known]

/-- Only the terms that occur matter. -/
theorem eval_symbols {allowed : Nat → Prop} (same : ∀ f, allowed f → S f = S' f) {e : Preterm}
    (within : SymbolsWithin allowed e) (args : List Argument) : eval S κ e args = eval S' κ e args := by
  induction e generalizing args with
  | var x => rfl
  | term f => simp only [eval, same f within]
  | app g a hg ha => simp only [eval, ha within.2, hg within.1]
end

/-! ## Stacks -/

theorem lookup_cons (x : Nat) (p : Nat × Value) (L : Stack) :
    lookup x (p :: L) = if x = p.1 then p.2 else lookup x L := by
  obtain ⟨y, v⟩ := p
  by_cases h : x = y
  · simp [lookup, h]
  · have : (x == y) = false := by simpa using h
    simp [lookup, List.lookup_cons, this, h]

@[simp] theorem lookup_nil (x : Nat) : lookup x [] = fun _ => .name x := rfl
@[simp] theorem keys_nil : keys [] = [] := rfl
@[simp] theorem keys_append (L L' : Stack) : keys (L ++ L') = keys L ++ keys L' := List.map_append
@[simp] theorem keys_cons (p : Nat × Value) (L : Stack) : keys (p :: L) = p.1 :: keys L := rfl

theorem lookup_free {x : Nat} {L : Stack} (h : x ∉ keys L) : lookup x L = fun _ => .name x := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [keys_cons, List.mem_cons, not_or] at h
    rw [lookup_cons, ite_eq_right h.1, ih h.2]

theorem lookup_append (x : Nat) (L L' : Stack) :
    lookup x (L ++ L') = if x ∈ keys L then lookup x L else lookup x L' := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.cons_append, lookup_cons, ih, keys_cons, List.mem_cons]
    by_cases h : x = p.1 <;> simp [h]

@[simp] theorem enter_nil (names : Nat → Option Nat) : enter names [] = [] := rfl

theorem enter_cons (names : Nat → Option Nat) (p : Nat × Value) (M : Stack) :
    enter names (p :: M) = ((names p.1).map fun x => (x, p.2)).toList ++ enter names M := by
  cases h : names p.1 <;> simp [enter, h]

theorem enter_append (names : Nat → Option Nat) (M N : Stack) :
    enter names (M ++ N) = enter names M ++ enter names N := List.filterMap_append

theorem enter_enter (names names' : Nat → Option Nat) (M : Stack) :
    enter names' (enter names M) = enter (fun u => (names u).bind names') M := by
  simp only [enter, List.filterMap_filterMap]
  refine congrArg (fun f => List.filterMap f M) (funext fun p => ?_)
  cases names p.1 <;> rfl

theorem mem_keys_enter {names : Nat → Option Nat} {M : Stack} {y : Nat} :
    y ∈ keys (enter names M) ↔ ∃ u ∈ keys M, names u = some y := by
  induction M with
  | nil => simp
  | cons p M ih =>
    rw [enter_cons, keys_append, List.mem_append, ih]
    cases h : names p.1 with
    | none => simp [h]
    | some x => simp [h, eq_comm]

theorem enter_congr {names names' : Nat → Option Nat} {M : Stack} (same : ∀ u ∈ keys M, names u = names' u) :
    enter names M = enter names' M := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    simp only [keys_cons, List.mem_cons, forall_eq_or_imp] at same
    rw [enter_cons, enter_cons, same.1, ih same.2]

/-- A variable finds the same value on two entered stacks when the same positions are given to it. -/
theorem lookup_enter {names names' : Nat → Option Nat} {M : Stack} {y : Nat} (L : Stack)
    (same : ∀ u ∈ keys M, names u = some y ↔ names' u = some y) :
    lookup y (enter names M ++ L) = lookup y (enter names' M ++ L) := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    simp only [keys_cons, List.mem_cons, forall_eq_or_imp] at same
    have ih := ih same.2
    rw [enter_cons, enter_cons]
    cases h : names p.1 with
    | none =>
      cases h' : names' p.1 with
      | none => exact ih
      | some x' =>
        have ne : y ≠ x' := by
          rintro rfl
          simp [h, h'] at same
        simpa [lookup_cons, ne] using ih
    | some x =>
      by_cases hx : y = x
      · subst hx
        simp [same.1.mp h, lookup_cons]
      · cases h' : names' p.1 with
        | none => simpa [lookup_cons, hx] using ih
        | some x' =>
          have ne : y ≠ x' := by
            rintro rfl
            exact hx (Option.some.inj ((same.1.mpr h').symm.trans h))
          simpa [lookup_cons, hx, ne] using ih

/-- A variable that is given at one position only finds the value of this position. -/
theorem lookup_enter_at {names : Nat → Option Nat} {M : Stack} {x y : Nat} (L : Stack) (inside : x ∈ keys M)
    (only : ∀ u ∈ keys M, names u = some y ↔ u = x) : lookup y (enter names M ++ L) = lookup x M := by
  induction M with
  | nil => simp at inside
  | cons p M ih =>
    simp only [keys_cons, List.mem_cons, forall_eq_or_imp] at only inside
    rw [enter_cons, lookup_cons]
    by_cases hx : x = p.1
    · rw [ite_eq_left hx, only.1.mpr hx.symm]
      simp [lookup_cons]
    · rw [ite_eq_right hx]
      have ih := ih (inside.resolve_left hx) only.2
      cases h : names p.1 with
      | none => exact ih
      | some z =>
        have ne : y ≠ z := by
          rintro rfl
          exact hx (only.1.mp h).symm
        simpa [lookup_cons, ne] using ih

/-! ## Contexts -/

/-- The sort of the variable at position `u`. -/
def sortAt (ctx : Context) (u : Nat) : Nat := ((ctx[u]?).map Binder.sort).getD 0

theorem sortAt_of {ctx : Context} {u : Nat} {b : Binder} (known : ctx[u]? = some b) : sortAt ctx u = b.sort := by
  simp [sortAt, known]

/-- The bound variables that the value of a variable depends on: a bound variable depends on itself, a regular
one on its declared dependencies. -/
def needs (ctx : Context) (x : Nat) : List Nat := match ctx[x]? with
  | some (.regular _ deps) => boundDeps ctx deps
  | _ => [x]

theorem needs_regular {ctx : Context} {x s : Nat} {deps : Finset Nat} (known : ctx[x]? = some (.regular s deps)) :
    needs ctx x = boundDeps ctx deps := by simp [needs, known]

theorem needs_bound {ctx : Context} {x s : Nat} (known : ctx[x]? = some (.bound s)) : needs ctx x = [x] := by
  simp [needs, known]

/-- No regular variable is on the stack. -/
def Proper (ctx : Context) (L : Stack) : Prop := ∀ y ∈ keys L, ∀ s deps, ctx[y]? ≠ some (.regular s deps)

theorem Proper.nil {ctx : Context} : Proper ctx [] := fun _ h => by simp at h

theorem Proper.append {ctx : Context} {L L' : Stack} (h : Proper ctx L) (h' : Proper ctx L') :
    Proper ctx (L ++ L') := fun y hy => by
  rcases List.mem_append.mp (keys_append L L' ▸ hy) with hy | hy
  exacts [h y hy, h' y hy]

section
variable {signature : TermSignature} {ctx : Context}

/-- What stands at a bound place is a bound variable. -/
theorem name_at_bound {as : List Preterm} {arguments : Context}
    (fits : List.Forall₂ (FitsBinder signature ctx) as arguments) {u s : Nat}
    (known : arguments[u]? = some (.bound s)) :
    ∃ y, as[u]? = some (.var y) ∧ namesOf as u = some y ∧ ctx[y]? = some (.bound s) := by
  obtain ⟨a, ha, fit⟩ := forall₂_right fits known
  cases fit with
  | bound found => exact ⟨_, ha, by simp [namesOf, ha, nameOf], found⟩

theorem regular_at {as : List Preterm} {arguments : Context}
    (fits : List.Forall₂ (FitsBinder signature ctx) as arguments) {u s : Nat} {deps : Finset Nat}
    (known : arguments[u]? = some (.regular s deps)) :
    ∃ a, as[u]? = some a ∧ HasType signature ctx a [] s := by
  obtain ⟨a, ha, fit⟩ := forall₂_right fits known
  cases fit with
  | regular typed => exact ⟨_, ha, typed⟩

theorem namesOf_eq {as : List Preterm} {u y : Nat} (h : namesOf as u = some y) : as[u]? = some (.var y) := by
  simp only [namesOf] at h
  cases ha : as[u]? with
  | none => simp [ha] at h
  | some a =>
    cases a with
    | var x => simp only [ha, Option.bind_some, nameOf, Option.some.injEq] at h; rw [h]
    | term => simp [ha, nameOf] at h
    | app => simp [ha, nameOf] at h

theorem Proper.enter {as : List Preterm} {arguments : Context}
    (fits : List.Forall₂ (FitsBinder signature ctx) as arguments) {M : Stack} (proper : Proper arguments M) :
    Proper ctx (enter (namesOf as) M) := by
  intro y hy s deps regular
  obtain ⟨u, hu, name⟩ := mem_keys_enter.mp hy
  obtain ⟨b, hb, fit⟩ := forall₂_left fits (namesOf_eq name)
  cases fit with
  | bound found => simp [found] at regular
  | regular _ => exact proper u hu _ _ hb
end

/-! ## What a value depends on -/

/-- A reading of the variables of a context: a bound variable stands for what is on the stack, and a regular
one depends on the stack through its dependencies only. -/
structure Faithful (ctx : Context) (κ : Nat → Closure) : Prop where
  bound : ∀ {x s}, ctx[x]? = some (.bound s) → κ x = lookup x
  regular : ∀ {x s deps}, ctx[x]? = some (.regular s deps) → ∀ {L L'},
    (∀ y ∈ boundDeps ctx deps, lookup y L = lookup y L') → κ x L = κ x L'

section
variable {S : Nat → (Nat → Closure) → Value} {κ : Nat → Closure} {signature : TermSignature} {ctx : Context}

/-- **The value depends only on what the variables that occur stand for.** -/
theorem eval_local (faithful : Faithful ctx κ) {e : Preterm} {s : Nat} (typed : HasType signature ctx e [] s)
    {L L' : Stack} (same : ∀ y s, ctx[y]? = some (.bound s) → HasVar ctx y e → lookup y L = lookup y L') :
    eval S κ e [] L = eval S κ e [] L' := by
  refine typed_induction (motive := fun e _ => ∀ L L',
    (∀ y s, ctx[y]? = some (.bound s) → HasVar ctx y e → lookup y L = lookup y L') →
      eval S κ e [] L = eval S κ e [] L') ?_ ?_ typed L L' same
  · intro x b known L L' same
    cases b with
    | bound s =>
      show κ x L = κ x L'
      rw [faithful.bound known]
      exact same x s known (.bound known)
    | regular s deps =>
      refine faithful.regular known fun y hy => ?_
      obtain ⟨⟨t, ht⟩, hd⟩ := (mem_boundDeps_iff _ _ _).mp hy
      exact same y t ht (.regular known hd)
  · intro f d as known fits ih L L' same
    rw [eval_spine, eval_spine]
    refine congrArg (S f) (funext fun u => funext fun M => ?_)
    cases ha : as[u]? with
    | none => simp [closures, ha]
    | some a =>
      rw [closures_at ha, closures_at ha]
      have inside : ∀ y s, ctx[y]? = some (.bound s) → HasVar ctx y a →
          lookup y (enter (namesOf as) M ++ L) = lookup y (enter (namesOf as) M ++ L') := by
        intro y s hy has
        rw [lookup_append, lookup_append, same y s hy
          ((hasVar_applyArgs_iff ..).mpr (.inr ⟨a, List.mem_of_getElem? ha, has⟩))]
      obtain ⟨b, hb, fit⟩ := forall₂_left fits ha
      cases fit with
      | bound found =>
        simp only [eval, faithful.bound found]
        exact inside _ _ found (.bound found)
      | regular typed => exact ih u a _ _ ha hb _ _ inside

/-- **Evaluating after a substitution.** The substituted expression has the value that the expression has when
its variables stand for what is substituted. -/
theorem eval_substitute {σ : Substitution} (L : Stack) {e e' : Preterm} {s : Nat}
    (typed : HasType signature ctx e [] s) (h : Substitutes σ e e') (M : Stack) :
    eval S κ e' [] (enter (fun u => (σ u).bind nameOf) M ++ L) =
      eval S (fun x M => eval S κ ((σ x).getD (.var x)) [] (enter (fun u => (σ u).bind nameOf) M ++ L)) e [] M := by
  refine typed_induction (motive := fun e _ => ∀ e' M, Substitutes σ e e' →
    eval S κ e' [] (enter (fun u => (σ u).bind nameOf) M ++ L) =
      eval S (fun x M => eval S κ ((σ x).getD (.var x)) [] (enter (fun u => (σ u).bind nameOf) M ++ L)) e [] M)
    ?_ ?_ typed e' M h
  · intro x b _ e' M h
    cases h with
    | var found => simp [eval, found]
  · intro f d as known fits ih e' M h
    obtain ⟨head, as', rfl, hh, images⟩ := (substitutes_applyArgs_iff ..).mp h
    cases hh
    rw [eval_spine, eval_spine]
    refine congrArg (S f) (funext fun u => funext fun N => ?_)
    have names : namesOf as' = fun u => (namesOf as u).bind fun x => (σ x).bind nameOf := by
      funext v
      rcases forall₂_at images v with ⟨no, no'⟩ | ⟨a, a', ha, ha', image⟩
      · simp [namesOf, no, no']
      · cases image with
        | var found => simp [namesOf, ha, ha', nameOf, found]
        | term => simp [namesOf, ha, ha', nameOf]
        | app => simp [namesOf, ha, ha', nameOf]
    rcases forall₂_at images u with ⟨no, no'⟩ | ⟨a, a', ha, ha', image⟩
    · simp [closures, no, no']
    · rw [closures_at ha, closures_at ha', names, ← enter_enter, ← List.append_assoc, ← enter_append]
      obtain ⟨b, hb, fit⟩ := forall₂_left fits ha
      cases fit with
      | bound _ =>
        cases image with
        | var found => simp [eval, found]
      | regular _ => exact ih u a _ _ ha hb _ _ image

/-! ## Scope -/

/-- The bound variables that an expression uses and does not bind itself are among `X`. -/
inductive Scoped (signature : TermSignature) (ctx : Context) : List Nat → Preterm → Prop
  | var {X : List Nat} {x : Nat} {b : Binder} : ctx[x]? = some b → (∀ y ∈ needs ctx x, y ∈ X) →
      Scoped signature ctx X (.var x)
  | term {X : List Nat} {f : Nat} {d : TermDecl} {as : List Preterm} : signature f = some d →
      List.Forall₂ (FitsBinder signature ctx) as d.arguments →
      (∀ (u : Nat) (a : Preterm) (s : Nat) (deps : Finset Nat), as[u]? = some a →
        d.arguments[u]? = some (.regular s deps) →
          Scoped signature ctx ((boundDeps d.arguments deps).filterMap (namesOf as) ++ X) a) →
      Scoped signature ctx X (applyArgs (.term f) as)

/-- Two families of arguments that agree wherever the bound variables of the declaration that an argument
depends on are on the stack. -/
def Agree (arguments : Context) (cs cs' : Nat → Closure) : Prop :=
  ∀ u, u < arguments.length → ∀ M, Proper arguments M → (∀ y ∈ needs arguments u, y ∈ keys M) → cs u M = cs' u M

/-- The value of a term depends on its arguments only where these are used. -/
def Respects (signature : TermSignature) (S : Nat → (Nat → Closure) → Value) (f : Nat) : Prop :=
  ∀ d, signature f = some d → ∀ cs cs', Agree d.arguments cs cs' → S f cs = S f cs'

/-- **The value depends on the readings of the variables only where these are in scope.** -/
theorem eval_congr {κ' : Nat → Closure} {X : List Nat} {e : Preterm} (within : Scoped signature ctx X e)
    (respects : SymbolsWithin (Respects signature S) e)
    (same : ∀ x b, ctx[x]? = some b → ∀ L, Proper ctx L → (∀ y ∈ needs ctx x, y ∈ keys L) → κ x L = κ' x L)
    {L : Stack} (proper : Proper ctx L) (inside : ∀ y ∈ X, y ∈ keys L) :
    eval S κ e [] L = eval S κ' e [] L := by
  induction within generalizing L with
  | var known needed => exact same _ _ known L proper fun y hy => inside y (needed y hy)
  | @term X f d as known fits _ ih =>
    rw [symbolsWithin_applyArgs] at respects
    rw [eval_spine, eval_spine]
    refine respects.1 d known _ _ fun u hu M properM bound => ?_
    obtain ⟨a, ha, fit⟩ := forall₂_right fits (List.getElem?_eq_getElem hu)
    rw [closures_at ha, closures_at ha]
    have hb := List.getElem?_eq_getElem hu
    generalize d.arguments[u] = b at fit hb
    cases fit with
    | @bound y s found =>
      refine same y _ found _ ((properM.enter fits).append proper) fun z hz => ?_
      rw [needs_bound found, List.mem_singleton] at hz
      subst hz
      rw [keys_append, List.mem_append, mem_keys_enter]
      exact .inl ⟨u, bound u (by simp [needs_bound hb]), by simp [namesOf, ha, nameOf]⟩
    | @regular a s deps typed =>
      refine ih u a s deps ha hb (respects.2 a (List.mem_of_getElem? ha)) ((properM.enter fits).append proper)
        fun y hy => ?_
      rw [keys_append, List.mem_append, mem_keys_enter]
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨v, hv, name⟩ := List.mem_filterMap.mp hy
        exact .inl ⟨v, bound v (needs_regular hb ▸ hv), name⟩
      · exact .inr (inside y hy)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
