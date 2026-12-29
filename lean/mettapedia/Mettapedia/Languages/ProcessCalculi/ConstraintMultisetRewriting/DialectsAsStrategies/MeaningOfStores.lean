module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAsFunctions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RelatedSearches

/-!
# What a store means to the rest of a search

A call that has returned leaves a store behind. If the search has run it, this store is full of the
variables of the clauses that were entered, and the outputs may be bound through many of them. If
the call was evaluated as a function, the store is the one before the call, with the outputs bound
to the values that were found. The two stores have little in common. This module proves that the
rest of the search cannot tell them apart.

## The idea

Whoever looks at a store sees the values that some terms may have together (`TermValues.seen`). The
rest of the search knows the terms of the goals that wait, and whoever asked the query knows its
terms. If all these terms may have the same values in two stores, then every unification comes out
alike, every clause is entered from both or from none, and what is entered then is again alike. So
the two searches go hand in hand, and show the same.

For this the primitives and tests must not see more than values, which has to be said of each of
them (`SeesValues`).

## What is proved

* `prologLanguage_related`: Prolog's control does nothing with an atomic goal but to do it when its
  turn comes. So any relation of atomic goals that is kept by what they do is kept by the search.
* `AlikeStates.goesOnFor`: two states of a search whose data have the same values go on for each
  other, step for step, for everybody who sees the values of the query in the answers.
* `Orderly`, `orderly_start`, `orderly_keeps`: every store knows the terms of its goals, from the
  start on.
* `same_store`: two stores that say the same of the store at a call are as good as each other after
  this call.
* `Evaluates.bind`: when a call was evaluated as a function, unify its outputs with the values that
  were found, in the store at the call. This never fails, and gives such a store.
* **`Evaluates.only_answer_bound`, `Evaluates.first_answer_bound`**: with this store the search may
  go on in place of the call. It shows the same answers in the same order and number, and has the
  same end, and the steps of the call are saved.

## What is assumed

`SeesValues`. It holds for tests of the type of a term, for arithmetic, and for tests whether two
terms are the same.

## What is not covered

What sees more of a store than the values of terms: the order of two unbound variables, their names
when they are printed, also in an error, and goals that wait for a variable. Whoever compares or
prints unbound variables sees when they were made, and this is not the same after a call that was
evaluated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing
open Mettapedia.Machines.CreditSimulation (Machine GoesOnFor)
open Search.Commitment

/-! ## Goals that are written differently -/

theorem forall₂_maps {X Y Y' : Type} {r : Y → Y' → Prop} {f : X → Y} {f' : X → Y'}
    (same : ∀ x, r (f x) (f' x)) (l : List X) : List.Forall₂ r (l.map f) (l.map f') :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun x _ => same x))

section Written

variable {A A' : Type} {r r' : A → A' → Prop} {S T : Type}

/-- **Two bodies that are the same but for their atomic goals**, and these are related by `r`, one
by one. -/
inductive Body.Forall₂ (r : A → A' → Prop) : Body A → Body A' → Prop
  | nil : Body.Forall₂ r .nil .nil
  | fail {rest : Body A} {rest' : Body A'} :
      Body.Forall₂ r rest rest' → Body.Forall₂ r (.fail rest) (.fail rest')
  | cut {rest : Body A} {rest' : Body A'} :
      Body.Forall₂ r rest rest' → Body.Forall₂ r (.cut rest) (.cut rest')
  | atom {a : A} {a' : A'} {rest : Body A} {rest' : Body A'} :
      r a a' → Body.Forall₂ r rest rest' → Body.Forall₂ r (.atom a rest) (.atom a' rest')
  | disj {l n rest : Body A} {l' n' rest' : Body A'} :
      Body.Forall₂ r l l' → Body.Forall₂ r n n' → Body.Forall₂ r rest rest' →
        Body.Forall₂ r (.disj l n rest) (.disj l' n' rest')
  | ifThen {t y rest : Body A} {t' y' rest' : Body A'} :
      Body.Forall₂ r t t' → Body.Forall₂ r y y' → Body.Forall₂ r rest rest' →
        Body.Forall₂ r (.ifThen t y rest) (.ifThen t' y' rest')
  | ifThenElse {t y n rest : Body A} {t' y' n' rest' : Body A'} :
      Body.Forall₂ r t t' → Body.Forall₂ r y y' → Body.Forall₂ r n n' →
        Body.Forall₂ r rest rest' →
          Body.Forall₂ r (.ifThenElse t y n rest) (.ifThenElse t' y' n' rest')
  | softIfThenElse {t y n rest : Body A} {t' y' n' rest' : Body A'} :
      Body.Forall₂ r t t' → Body.Forall₂ r y y' → Body.Forall₂ r n n' →
        Body.Forall₂ r rest rest' →
          Body.Forall₂ r (.softIfThenElse t y n rest) (.softIfThenElse t' y' n' rest')

/-- **Two goals that wait, the same but for their atomic goals.** They mention the same scope. -/
inductive Pending.Forall₂ (r : A → A' → Prop) : Pending A S → Pending A' S → Prop
  | fail : Pending.Forall₂ r .fail .fail
  | commit {s : S} : Pending.Forall₂ r (.commit s) (.commit s)
  | atom {a : A} {a' : A'} : r a a' → Pending.Forall₂ r (.atom a) (.atom a')
  | disj {l n : Body A} {l' n' : Body A'} {s : S} :
      Body.Forall₂ r l l' → Body.Forall₂ r n n' →
        Pending.Forall₂ r (.disj l n s) (.disj l' n' s)
  | ifThen {t y : Body A} {t' y' : Body A'} {s : S} :
      Body.Forall₂ r t t' → Body.Forall₂ r y y' →
        Pending.Forall₂ r (.ifThen t y s) (.ifThen t' y' s)
  | ifThenElse {t y n : Body A} {t' y' n' : Body A'} {s : S} :
      Body.Forall₂ r t t' → Body.Forall₂ r y y' → Body.Forall₂ r n n' →
        Pending.Forall₂ r (.ifThenElse t y n s) (.ifThenElse t' y' n' s)
  | softIfThenElse {t y n : Body A} {t' y' n' : Body A'} {s : S} :
      Body.Forall₂ r t t' → Body.Forall₂ r y y' → Body.Forall₂ r n n' →
        Pending.Forall₂ r (.softIfThenElse t y n s) (.softIfThenElse t' y' n' s)

theorem Body.Forall₂.imp (later : ∀ a a', r a a' → r' a a') {b : Body A} {b' : Body A'}
    (same : Body.Forall₂ r b b') : Body.Forall₂ r' b b' := by
  induction same with
  | nil => exact .nil
  | fail _ ih => exact .fail ih
  | cut _ ih => exact .cut ih
  | atom first _ ih => exact .atom (later _ _ first) ih
  | disj _ _ _ l n rest => exact .disj l n rest
  | ifThen _ _ _ t y rest => exact .ifThen t y rest
  | ifThenElse _ _ _ _ t y n rest => exact .ifThenElse t y n rest
  | softIfThenElse _ _ _ _ t y n rest => exact .softIfThenElse t y n rest

/-- One text, with the atomic goals changed in two ways. -/
theorem Body.Forall₂.of_map {B : Type} {f : B → A} {f' : B → A'} (same : ∀ a, r (f a) (f' a))
    (b : Body B) : Body.Forall₂ r (b.map f) (b.map f') := by
  induction b with
  | nil => exact .nil
  | fail _ ih => exact .fail ih
  | cut _ ih => exact .cut ih
  | atom a _ ih => exact .atom (same a) ih
  | disj _ _ _ l n rest => exact .disj l n rest
  | ifThen _ _ _ t y rest => exact .ifThen t y rest
  | ifThenElse _ _ _ _ t y n rest => exact .ifThenElse t y n rest
  | softIfThenElse _ _ _ _ t y n rest => exact .softIfThenElse t y n rest

theorem Body.Forall₂.goals {b : Body A} {b' : Body A'} (same : Body.Forall₂ r b b') (s : S) :
    List.Forall₂ (Pending.Forall₂ r) (b.goals s) (b'.goals s) := by
  induction same with
  | nil => exact .nil
  | fail _ ih => exact .cons .fail ih
  | cut _ ih => exact .cons .commit ih
  | atom first _ ih => exact .cons (.atom first) ih
  | disj l n _ _ _ ih => exact .cons (.disj l n) ih
  | ifThen t y _ _ _ ih => exact .cons (.ifThen t y) ih
  | ifThenElse t y n _ _ _ _ ih => exact .cons (.ifThenElse t y n) ih
  | softIfThenElse t y n _ _ _ _ ih => exact .cons (.softIfThenElse t y n) ih

theorem Pending.Forall₂.imp (later : ∀ a a', r a a' → r' a a') {p : Pending A S}
    {p' : Pending A' S} (same : Pending.Forall₂ r p p') : Pending.Forall₂ r' p p' := by
  cases same with
  | fail => exact .fail
  | commit => exact .commit
  | atom same => exact .atom (later _ _ same)
  | disj l n => exact .disj (l.imp later) (n.imp later)
  | ifThen t y => exact .ifThen (t.imp later) (y.imp later)
  | ifThenElse t y n => exact .ifThenElse (t.imp later) (y.imp later) (n.imp later)
  | softIfThenElse t y n => exact .softIfThenElse (t.imp later) (y.imp later) (n.imp later)

/-- Names do not matter. -/
theorem Pending.Forall₂.renamed (f : S → T) {p : Pending A S} {p' : Pending A' S}
    (same : Pending.Forall₂ r p p') : Pending.Forall₂ r (rename f p) (rename f p') := by
  cases same with
  | fail => exact .fail
  | commit => exact .commit
  | atom same => exact .atom same
  | disj l n => exact .disj l n
  | ifThen t y => exact .ifThen t y
  | ifThenElse t y n => exact .ifThenElse t y n
  | softIfThenElse t y n => exact .softIfThenElse t y n

end Written

section Terms

variable {X Y Y' Rel Op S T : Type}

/-- The same primitive, test or unification, of related terms. -/
inductive Local.Forall₂ (r : Y → Y' → Prop) : Local Y Op → Local Y' Op → Prop
  | prim {op : Op} {args : List Y} {args' : List Y'} {result : Y} {result' : Y'} :
      List.Forall₂ r args args' → r result result' →
        Local.Forall₂ r (.prim op args result) (.prim op args' result')
  | test {op : Op} {args : List Y} {args' : List Y'} :
      List.Forall₂ r args args' → Local.Forall₂ r (.test op args) (.test op args')
  | unify {t u : Y} {t' u' : Y'} : r t t' → r u u' → Local.Forall₂ r (.unify t u) (.unify t' u')

/-- The same atomic goal, of related terms. -/
inductive Atom.Forall₂ (r : Y → Y' → Prop) : Atom Rel Op Y → Atom Rel Op Y' → Prop
  | call {rel : Rel} {args : List Y} {args' : List Y'} :
      List.Forall₂ r args args' → Atom.Forall₂ r (.call rel args) (.call rel args')
  | op {goal : Local Y Op} {goal' : Local Y' Op} :
      Local.Forall₂ r goal goal' → Atom.Forall₂ r (.op goal) (.op goal')

theorem Atom.Forall₂.imp {r r' : Y → Y' → Prop} (later : ∀ t t', r t t' → r' t t')
    (a : Atom Rel Op Y) (a' : Atom Rel Op Y') (same : Atom.Forall₂ r a a') :
    Atom.Forall₂ r' a a' := by
  cases same with
  | call args => exact .call (args.imp later)
  | op goal =>
      cases goal with
      | prim args result => exact .op (.prim (args.imp later) (later _ _ result))
      | test args => exact .op (.test (args.imp later))
      | unify left right => exact .op (.unify (later _ _ left) (later _ _ right))

theorem Atom.Forall₂.of_map {r : Y → Y' → Prop} {f : X → Y} {f' : X → Y'}
    (same : ∀ x, r (f x) (f' x)) (a : Atom Rel Op X) : Atom.Forall₂ r (a.map f) (a.map f') := by
  cases a with
  | call rel args => exact .call (forall₂_maps same args)
  | op goal =>
      cases goal with
      | prim op args result => exact .op (.prim (forall₂_maps same args) (same result))
      | test op args => exact .op (.test (forall₂_maps same args))
      | unify t u => exact .op (.unify (same t) (same u))

/-- The terms that are written in a goal. -/
def Atom.terms : Atom Rel Op X → List X
  | .call _ args => args
  | .op (.prim _ args result) => result :: args
  | .op (.test _ args) => args
  | .op (.unify left right) => [left, right]

def Body.terms : Body (Atom Rel Op X) → List X
  | .nil => []
  | .fail rest => rest.terms
  | .cut rest => rest.terms
  | .atom a rest => a.terms ++ rest.terms
  | .disj l r rest => l.terms ++ r.terms ++ rest.terms
  | .ifThen t y rest => t.terms ++ y.terms ++ rest.terms
  | .ifThenElse t y n rest => t.terms ++ y.terms ++ n.terms ++ rest.terms
  | .softIfThenElse t y n rest => t.terms ++ y.terms ++ n.terms ++ rest.terms

def Pending.terms : Pending (Atom Rel Op X) S → List X
  | .fail => []
  | .commit _ => []
  | .atom a => a.terms
  | .disj l r _ => l.terms ++ r.terms
  | .ifThen t y _ => t.terms ++ y.terms
  | .ifThenElse t y n _ => t.terms ++ y.terms ++ n.terms
  | .softIfThenElse t y n _ => t.terms ++ y.terms ++ n.terms

theorem Pending.terms_rename (f : S → T) (p : Pending (Atom Rel Op X) S) :
    (rename f p).terms = p.terms := by
  cases p <;> rfl

theorem terms_renamed (f : S → T) (goals : List (Pending (Atom Rel Op X) S)) :
    (goals.map (rename f)).flatMap Pending.terms = goals.flatMap Pending.terms := by
  rw [List.flatMap_map]
  exact congrArg (fun g => goals.flatMap g) (funext fun p => Pending.terms_rename f p)

/-! ### Goals that are related to themselves -/

variable {r : X → X → Prop}

theorem all_append {P Q : Prop} {p : X → Prop} {l l' : List X} (first : P ↔ ∀ t ∈ l, p t)
    (second : Q ↔ ∀ t ∈ l', p t) : P ∧ Q ↔ ∀ t ∈ l ++ l', p t :=
  (and_congr first second).trans List.forall_mem_append.symm

theorem Atom.forall₂_same {a : Atom Rel Op X} : Atom.Forall₂ r a a ↔ ∀ t ∈ a.terms, r t t := by
  cases a with
  | call rel args =>
      refine Iff.trans ⟨fun same => ?_, fun args => .call args⟩ List.forall₂_same
      cases same with
      | call args => exact args
  | op goal =>
      cases goal with
      | prim op args result =>
          have split : (∀ t ∈ result :: args, r t t) ↔ r result result ∧ List.Forall₂ r args args :=
            List.forall_mem_cons.trans (and_congr_right' List.forall₂_same.symm)
          refine Iff.trans ⟨fun same => ?_, fun both => .op (.prim both.2 both.1)⟩ split.symm
          cases same with
          | op same =>
              cases same with
              | prim args result => exact ⟨result, args⟩
      | test op args =>
          refine Iff.trans ⟨fun same => ?_, fun args => .op (.test args)⟩ List.forall₂_same
          cases same with
          | op same =>
              cases same with
              | test args => exact args
      | unify t u =>
          constructor
          · intro same
            cases same with
            | op same =>
                cases same with
                | unify left right => simpa [Atom.terms] using ⟨left, right⟩
          · intro all
            exact .op (.unify (all t (by simp [Atom.terms])) (all u (by simp [Atom.terms])))

theorem Body.forall₂_same {b : Body (Atom Rel Op X)} :
    Body.Forall₂ (Atom.Forall₂ r) b b ↔ ∀ t ∈ b.terms, r t t := by
  induction b with
  | nil => exact ⟨fun _ t member => by simp [Body.terms] at member, fun _ => .nil⟩
  | fail rest ih =>
      refine Iff.trans ⟨fun same => ?_, fun rest => .fail rest⟩ ih
      cases same with
      | fail rest => exact rest
  | cut rest ih =>
      refine Iff.trans ⟨fun same => ?_, fun rest => .cut rest⟩ ih
      cases same with
      | cut rest => exact rest
  | atom a rest ih =>
      refine Iff.trans ⟨fun same => ?_, fun both => .atom both.1 both.2⟩
        (all_append Atom.forall₂_same ih)
      cases same with
      | atom first rest => exact ⟨first, rest⟩
  | disj l n rest ih₁ ih₂ ih₃ =>
      refine Iff.trans ⟨fun same => ?_, fun all => .disj all.1.1 all.1.2 all.2⟩
        (all_append (all_append ih₁ ih₂) ih₃)
      cases same with
      | disj l n rest => exact ⟨⟨l, n⟩, rest⟩
  | ifThen t y rest ih₁ ih₂ ih₃ =>
      refine Iff.trans ⟨fun same => ?_, fun all => .ifThen all.1.1 all.1.2 all.2⟩
        (all_append (all_append ih₁ ih₂) ih₃)
      cases same with
      | ifThen t y rest => exact ⟨⟨t, y⟩, rest⟩
  | ifThenElse t y n rest ih₁ ih₂ ih₃ ih₄ =>
      refine Iff.trans ⟨fun same => ?_,
        fun all => .ifThenElse all.1.1.1 all.1.1.2 all.1.2 all.2⟩
        (all_append (all_append (all_append ih₁ ih₂) ih₃) ih₄)
      cases same with
      | ifThenElse t y n rest => exact ⟨⟨⟨t, y⟩, n⟩, rest⟩
  | softIfThenElse t y n rest ih₁ ih₂ ih₃ ih₄ =>
      refine Iff.trans ⟨fun same => ?_,
        fun all => .softIfThenElse all.1.1.1 all.1.1.2 all.1.2 all.2⟩
        (all_append (all_append (all_append ih₁ ih₂) ih₃) ih₄)
      cases same with
      | softIfThenElse t y n rest => exact ⟨⟨⟨t, y⟩, n⟩, rest⟩

theorem Pending.forall₂_same {p : Pending (Atom Rel Op X) S} :
    Pending.Forall₂ (Atom.Forall₂ r) p p ↔ ∀ t ∈ p.terms, r t t := by
  cases p with
  | fail => exact ⟨fun _ t member => by simp [Pending.terms] at member, fun _ => .fail⟩
  | commit s => exact ⟨fun _ t member => by simp [Pending.terms] at member, fun _ => .commit⟩
  | atom a =>
      refine Iff.trans ⟨fun same => ?_, fun same => .atom same⟩ Atom.forall₂_same
      cases same with
      | atom same => exact same
  | disj l n s =>
      refine Iff.trans ⟨fun same => ?_, fun both => .disj both.1 both.2⟩
        (all_append Body.forall₂_same Body.forall₂_same)
      cases same with
      | disj l n => exact ⟨l, n⟩
  | ifThen t y s =>
      refine Iff.trans ⟨fun same => ?_, fun both => .ifThen both.1 both.2⟩
        (all_append Body.forall₂_same Body.forall₂_same)
      cases same with
      | ifThen t y => exact ⟨t, y⟩
  | ifThenElse t y n s =>
      refine Iff.trans ⟨fun same => ?_, fun all => .ifThenElse all.1.1 all.1.2 all.2⟩
        (all_append (all_append Body.forall₂_same Body.forall₂_same) Body.forall₂_same)
      cases same with
      | ifThenElse t y n => exact ⟨⟨t, y⟩, n⟩
  | softIfThenElse t y n s =>
      refine Iff.trans ⟨fun same => ?_, fun all => .softIfThenElse all.1.1 all.1.2 all.2⟩
        (all_append (all_append Body.forall₂_same Body.forall₂_same) Body.forall₂_same)
      cases same with
      | softIfThenElse t y n => exact ⟨⟨t, y⟩, n⟩

end Terms

/-! ## Prolog's control looks into no atomic goal -/

section Control

variable {A A' σ σ' ε : Type} {I : Type*} [Preorder I]

/-- **What two atomic goals do is related**: they raise the same error, or they leave as many
alternatives, related one by one. -/
inductive Atomic.Related (r : Body A × σ → Body A' × σ' → Prop) :
    Except ε (List (Body A × σ)) → Except ε (List (Body A' × σ')) → Prop
  | error {e : ε} : Atomic.Related r (.error e) (.error e)
  | ok {bodies : List (Body A × σ)} {bodies' : List (Body A' × σ')} :
      List.Forall₂ r bodies bodies' → Atomic.Related r (.ok bodies) (.ok bodies')

/-- **Prolog's control does nothing with an atomic goal but to do it.** `Stores i τ τ'`: the two
stores have `i` in common, and `Same i a a'`: then the two atomic goals stand for each other. If
what they do is related, Prolog's goals are, whatever cuts and conditions there are. -/
theorem prologLanguage_related {Shown : σ → σ' → Prop} {Stores : I → σ → σ' → Prop}
    {Same : I → A → A' → Prop} {atomic : List σ → Atomic A σ ε}
    {atomic' : List σ' → Atomic A' σ' ε}
    (later : ∀ {i j : I}, i ≤ j → ∀ a a', Same i a a' → Same j a a')
    (answer : ∀ {i : I} {τ : σ} {τ' : σ'}, Stores i τ τ' → Shown τ τ')
    (act : ∀ {found : List σ} {found' : List σ'} {i : I} {τ : σ} {τ' : σ'} {a : A} {a' : A'},
      List.Forall₂ Shown found found' → Stores i τ τ' → Same i a a' →
        Atomic.Related (fun n n' => ∃ j, i ≤ j ∧ Stores j n.2 n'.2 ∧
          Body.Forall₂ (Same j) n.1 n'.1) (atomic found a τ) (atomic' found' a' τ')) :
    GoalLanguage.Related Shown Stores (fun i _ => Pending.Forall₂ (Same i)) (prologLanguage atomic)
      (prologLanguage atomic') where
  renamed f := fun same => same.renamed f
  later more := fun same => same.imp (later more)
  answer := answer
  act := by
    intro found found' i S p p' τ τ' answers stores same
    have here : ∀ {T : Type} {K : List (Pending A T)} {K' : List (Pending A' T)},
        List.Forall₂ (Pending.Forall₂ (Same i)) K K' →
          Agenda.RelatedFrom Stores (fun i _ => Pending.Forall₂ (Same i)) i T ⟨K, τ⟩ ⟨K', τ'⟩ :=
      fun goals => ⟨i, le_rfl, stores, goals⟩
    cases same with
    | fail => exact .split .nil
    | commit => exact .commit (here .nil)
    | atom same =>
        have both := act answers stores same
        simp only [prologLanguage, control]
        generalize atomic found _ τ = m at both ⊢
        generalize atomic' found' _ τ' = m' at both ⊢
        cases both with
        | error => exact .raise
        | ok bodies =>
            refine .split (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
              (bodies.imp ?_)))
            rintro n n' ⟨j, more, stores, same⟩
            exact .inr ⟨j, more, stores, List.rel_append (same.goals none) .nil⟩
    | disj l n =>
        exact .split (.cons (.inr (here (List.rel_append (l.goals _) .nil)))
          (.cons (.inr (here (List.rel_append (n.goals _) .nil))) .nil))
    | ifThen t y =>
        exact .split (.cons (.inr (here (List.rel_append (t.goals _)
          (.cons .commit (List.rel_append (y.goals _) .nil))))) .nil)
    | ifThenElse t y n =>
        exact .fork (here (List.rel_append (t.goals _)
          (.cons .commit (List.rel_append (y.goals _) .nil))))
          (here (List.rel_append (n.goals _) .nil))
    | softIfThenElse t y n =>
        exact .fork (here (List.rel_append (t.goals _)
          (.cons .commit (List.rel_append (y.goals _) .nil))))
          (here (List.rel_append (n.goals _) .nil))
  catches _ _ := .none

end Control

/-! ## Stores in which the terms in use have the same values -/

section Data

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (query : List Term)

/-- **Two stores in which paired terms have the same values.** The terms of the query are written
the same in both. -/
structure SameStores (pairs : Term → Term → Prop) (σ σ' : Store) : Prop where
  values : V.SameValues σ σ' pairs
  asked : ∀ q ∈ query, pairs q q

/-- **A program that sees only the values of terms**, in the stores and in the answers.

* `program`, `unknown`: which clauses there are, and which procedures are unknown, depends only on
  the values of the query in the answers found so far.
* `primError`, `testError`, `test`: a primitive or a test raises the same error, and a test comes
  out the same, on terms that have the same values.
* `prim`: the value of a primitive on such terms has the same values again. -/
structure SeesValues (W : World L Store Rel Op ε (Text L Rel Op)) : Prop where
  program : ∀ {found found' : List Store}, found.map (V.seen query) = found'.map (V.seen query) →
    W.program found = W.program found'
  unknown : ∀ {found found' : List Store}, found.map (V.seen query) = found'.map (V.seen query) →
    (W.errors found).unknown = (W.errors found').unknown
  primError : ∀ {found found' : List Store}, found.map (V.seen query) = found'.map (V.seen query) →
    ∀ {pairs : Term → Term → Prop} {σ σ' : Store}, V.SameValues σ σ' pairs → ∀ (op : Op)
      {args args' : List Term}, List.Forall₂ pairs args args' →
        (W.errors found).prim op args σ = (W.errors found').prim op args' σ'
  testError : ∀ {found found' : List Store}, found.map (V.seen query) = found'.map (V.seen query) →
    ∀ {pairs : Term → Term → Prop} {σ σ' : Store}, V.SameValues σ σ' pairs → ∀ (op : Op)
      {args args' : List Term}, List.Forall₂ pairs args args' →
        (W.errors found).test op args σ = (W.errors found').test op args' σ'
  prim : ∀ {pairs : Term → Term → Prop} {σ σ' : Store}, V.SameValues σ σ' pairs → ∀ (op : Op)
    {args args' : List Term}, List.Forall₂ pairs args args' →
      Option.Rel (fun t t' => V.SameValues σ σ' fun u u' => pairs u u' ∨ u = t ∧ u' = t')
        (S.prim op args σ) (S.prim op args' σ')
  test : ∀ {pairs : Term → Term → Prop} {σ σ' : Store}, V.SameValues σ σ' pairs → ∀ (op : Op)
    {args args' : List Term}, List.Forall₂ pairs args args' →
      (S.test op args σ = some true ↔ S.test op args' σ' = some true)

/-- What is left after two atomic goals: bodies with paired terms, in stores with more pairs. -/
abbrev PairedFrom (pairs : Term → Term → Prop) (n n' : Body (Atom Rel Op Term) × Store) : Prop :=
  ∃ pairs', pairs ≤ pairs' ∧ SameStores V query pairs' n.2 n'.2 ∧
    Body.Forall₂ (Atom.Forall₂ pairs') n.1 n'.1

/-- Two branches of a search whose data have the same values. -/
abbrev PairedBranches (T : Type) (b b' : Branch (Atom Rel Op Term) Store T) : Prop :=
  Agenda.Related (SameStores V query) (fun pairs _ => Pending.Forall₂ (Atom.Forall₂ pairs)) T b b'

variable {V query} {W : World L Store Rel Op ε (Text L Rel Op)} {found found' : List Store}
  {pairs : Term → Term → Prop} {σ σ' : Store}

theorem perform_test {R : Errors Term Store Rel Op ε} {op : Op} {args : List Term}
    (calm : R.test op args σ = none) :
    perform S R (.test op args) σ = if S.test op args σ = some true then .yes σ else .no := by
  simp only [perform, calm]
  cases S.test op args σ with
  | none => rfl
  | some b => cases b <;> rfl

/-- **Primitives, tests and unifications come out alike.** -/
theorem perform_paired (sees : SeesValues V query W)
    (shown : found.map (V.seen query) = found'.map (V.seen query))
    (stores : SameStores V query pairs σ σ') {goal goal' : Local Term Op}
    (same : Local.Forall₂ pairs goal goal') :
    Atomic.Related (PairedFrom (Rel := Rel) V query pairs)
      (perform S (W.errors found) goal σ).bodies (perform S (W.errors found') goal' σ').bodies := by
  have yes : ∀ {τ τ' : Store}, V.SameValues τ τ' pairs →
      Atomic.Related (ε := ε) (PairedFrom (Rel := Rel) V query pairs) (Outcome.yes τ).bodies
        (Outcome.yes τ').bodies :=
    fun values => .ok (.cons ⟨pairs, le_rfl, ⟨values, stores.asked⟩, .nil⟩ .nil)
  cases same with
  | unify left right =>
      rcases stores.values.unify left right with ⟨one, other⟩ | ⟨σ₁, σ₁', one, other, values⟩
      · simp only [perform, one, other]
        exact .ok .nil
      · simp only [perform, one, other]
        exact yes values
  | @test op args args' same =>
      have calm := sees.testError shown stores.values op same
      cases raised : (W.errors found).test op args σ with
      | some e =>
          rw [raised] at calm
          simp only [perform, raised, ← calm]
          exact .error
      | none =>
          rw [raised] at calm
          rw [perform_test raised, perform_test calm.symm]
          by_cases holds : S.test op args σ = some true
          · rw [ite_eq_left holds, ite_eq_left ((sees.test stores.values op same).mp holds)]
            exact yes stores.values
          · rw [ite_eq_right holds,
              ite_eq_right fun other => holds ((sees.test stores.values op same).mpr other)]
            exact .ok .nil
  | @prim op args args' result result' same results =>
      have calm := sees.primError shown stores.values op same
      have value := sees.prim stores.values op same
      cases raised : (W.errors found).prim op args σ with
      | some e =>
          rw [raised] at calm
          simp only [perform, raised, ← calm]
          exact .error
      | none =>
          rw [raised] at calm
          simp only [perform, raised, ← calm]
          generalize S.prim op args σ = v at value ⊢
          generalize S.prim op args' σ' = v' at value ⊢
          cases value with
          | none => exact .ok .nil
          | some values =>
              rcases values.unify (.inl results) (.inr ⟨rfl, rfl⟩) with
                ⟨one, other⟩ | ⟨σ₁, σ₁', one, other, after⟩
              · simp only [one, other]
                exact .ok .nil
              · simp only [one, other]
                exact yes (after.mono
                  (fun paired => ⟨after.known (.inl paired), after.known' (.inl paired)⟩)
                  fun agree _ _ paired => agree (.inl paired))

/-- **A clause is entered from both stores or from none**, and its text gets paired terms. -/
theorem enterOne_paired (stores : SameStores V query pairs σ σ') {args args' : List Term}
    (same : List.Forall₂ pairs args args') (rule : Rule L (Text L Rel Op)) :
    Option.Rel (fun a a' => PairedFrom V query pairs (a.body.map (instAtom L a.frame), a.store)
      (a'.body.map (instAtom L a'.frame), a'.store)) (enterOne S args σ rule)
      (enterOne S args' σ' rule) := by
  have new := stores.values.fresh rule.slots
  have more : V.SameValues (S.fresh σ rule.slots).2 (S.fresh σ' rule.slots).2 fun t t' =>
      pairs t t' ∨ ∃ p : L.Tmpl rule.slots, t = L.inst p (S.fresh σ rule.slots).1 ∧
        t' = L.inst p (S.fresh σ' rule.slots).1 := by
    refine new.mono ?_ ?_
    · rintro t t' (paired | ⟨p, rfl, rfl⟩)
      · exact ⟨new.known (.inl paired), new.known' (.inl paired)⟩
      · exact ⟨V.knows_inst p fun i => new.known (.inr ⟨i, rfl, rfl⟩),
          V.knows_inst p fun i => new.known' (.inr ⟨i, rfl, rfl⟩)⟩
    · rintro v v' agree t t' (paired | ⟨p, rfl, rfl⟩)
      · exact agree (.inl paired)
      · rw [V.value_inst, V.value_inst]
        exact congrArg (V.inst p) (funext fun i => agree (.inr ⟨i, rfl, rfl⟩))
  have heads := forall₂_maps (r := fun t t' => pairs t t' ∨ ∃ p : L.Tmpl rule.slots,
    t = L.inst p (S.fresh σ rule.slots).1 ∧ t' = L.inst p (S.fresh σ' rule.slots).1)
    (f := fun p => L.inst p (S.fresh σ rule.slots).1)
    (f' := fun p => L.inst p (S.fresh σ' rule.slots).1) (fun p => .inr ⟨p, rfl, rfl⟩) rule.params
  have calls := same.imp (S := fun t t' => pairs t t' ∨ ∃ p : L.Tmpl rule.slots,
    t = L.inst p (S.fresh σ rule.slots).1 ∧ t' = L.inst p (S.fresh σ' rule.slots).1)
    fun _ _ paired => .inl paired
  rcases more.unifyAll heads calls with ⟨one, other⟩ | ⟨σ₁, σ₁', one, other, values⟩
  · have none₁ : enterOne S args σ rule = none := congrArg (Option.map _) one
    have none₂ : enterOne S args' σ' rule = none := congrArg (Option.map _) other
    rw [none₁, none₂]
    exact .none
  · have some₁ : enterOne S args σ rule = some ⟨rule.slots, (S.fresh σ rule.slots).1, σ₁,
        rule.body⟩ := congrArg (Option.map _) one
    have some₂ : enterOne S args' σ' rule = some ⟨rule.slots, (S.fresh σ' rule.slots).1, σ₁',
        rule.body⟩ := congrArg (Option.map _) other
    rw [some₁, some₂]
    exact .some ⟨_, fun _ _ => .inl, ⟨values, fun q member => .inl (stores.asked q member)⟩,
      .of_map (Atom.Forall₂.of_map fun p => .inr ⟨p, rfl, rfl⟩) rule.body⟩

variable [DecidableEq Rel]

/-- **Atomic goals on paired terms do the same**, and pair what they make. -/
theorem solve_paired (sees : SeesValues V query W)
    (shown : found.map (V.seen query) = found'.map (V.seen query))
    (stores : SameStores V query pairs σ σ') {a a' : Atom Rel Op Term}
    (same : Atom.Forall₂ pairs a a') :
    Atomic.Related (PairedFrom V query pairs) (solve L S (W.program found) (W.errors found) a σ)
      (solve L S (W.program found') (W.errors found') a' σ') := by
  cases same with
  | @op goal goal' same =>
      have here := perform_paired sees shown stores same
      simp only [solve]
      generalize perform S (W.errors found) goal σ = o at here ⊢
      generalize perform S (W.errors found') goal' σ' = o' at here ⊢
      cases o <;> cases o' <;> exact here
  | @call rel args args' same =>
      simp only [solve, sees.program shown, sees.unknown shown]
      cases (W.errors found').unknown rel with
      | some e => exact .error
      | none =>
          refine .ok (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_))
          rw [enter_eq, enter_eq]
          refine List.rel_filterMap (R := Eq) ?_ (List.forall₂_same.mpr fun _ _ => rfl)
          rintro rule _ rfl
          exact enterOne_paired stores same rule

/-- **The goals of a program that sees only values, keep the pairs.** -/
theorem searchGoals_paired (sees : SeesValues V query W) :
    GoalLanguage.Related (fun σ σ' => V.seen query σ = V.seen query σ') (SameStores V query)
      (fun pairs _ => Pending.Forall₂ (Atom.Forall₂ pairs)) (searchGoals L S W)
      (searchGoals L S W) :=
  prologLanguage_related (fun more => Atom.Forall₂.imp more)
    (fun stores => stores.values.seen (List.forall₂_same.mpr stores.asked))
    fun answers stores same => solve_paired sees (map_eq_of_related (fun _ _ same => same) answers)
      stores same

theorem prologRules_paired (sees : SeesValues V query W) :
    RelatedRules (fun σ σ' => V.seen query σ = V.seen query σ') (PairedBranches V query)
      (prologRules L S W) (prologRules L S W) := by
  have rel := (searchGoals_paired sees).rules
  rw [searchGoals_rules] at rel
  exact rel

/-! ### States of the search -/

variable (V query) in
/-- **Two states of a search that hold their data in different ways**: the query has the same values
in the answers, and at the same places wait branches whose terms have the same values. -/
structure AlikeStates (c c' : PrologState Term Store Rel Op ε) : Prop where
  found : c.found.map (V.seen query) = c'.found.map (V.seen query)
  waiting : List.Forall₂ (fun e e' => e.1 = e'.1 ∧
    Sum.LiftRel (fun σ σ' => V.seen query σ = V.seen query σ') (PairedBranches V query (List ℕ))
      e.2 e'.2) c.pending c'.pending
  raised : c.raised = c'.raised

variable (V query) in
/-- **Two states of a search look alike** to everybody who does not see the names of nodes, and sees
of a term only its value: the query has the same values in the answers; the same branches wait, in
the same order, with the same goals about terms that have the same values; and each scope that a
branch mentions covers the same of them. -/
abbrev LookAlike (c c' : PrologState Term Store Rel Op ε) : Prop :=
  (addresses.view c).Related (fun σ σ' => V.seen query σ = V.seen query σ') (PairedBranches V query)
    (addresses.view c')

theorem AlikeStates.lookAlike (sees : SeesValues V query W)
    {c c' : PrologState Term Store Rel Op ε} (alike : AlikeStates V query c c') :
    LookAlike V query c c' := by
  have answers : List.Forall₂ (· = ·) (c.found.map (V.seen query)) (c'.found.map (V.seen query)) :=
    alike.found ▸ List.forall₂_same.mpr fun _ _ => rfl
  exact ⟨List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp answers),
    (viewPending_related (prologRules_paired sees).renamed addresses alike.waiting).2,
      alike.raised⟩

/-- **They go on for each other**, step for step, for everybody who sees the values of the query in
the answers. -/
theorem AlikeStates.goesOnFor (sees : SeesValues V query W) {c c' : PrologState Term Store Rel Op ε}
    (alike : AlikeStates V query c c') (apart : Apart c.pending) (apart' : Apart c'.pending) :
    GoesOnFor ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query)))
      ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query))) 1 0 c c' :=
  (prologRules_paired sees).goesOnFor (fun _ _ same => same) (fun _ => control_natural _)
    (fun _ => control_natural _) apart apart' (alike.lookAlike sees)

end Data

/-! ## Stores that know the terms in use -/

section Order

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) (query : List Term)

/-- **Goals that are in order in a store**: the store is good, and it knows all terms in use, those
of the query and those of the goals. -/
structure InOrder {T : Type} (goals : List (Pending (Atom Rel Op Term) T)) (σ : Store) : Prop where
  good : V.Good σ
  knows : ∀ t ∈ query ++ goals.flatMap Pending.terms, V.Knows σ t

/-- **A state of the search that is in order**: no two scopes are confused, and all goals that wait
are in order in their stores. -/
structure Orderly (c : PrologState Term Store Rel Op ε) : Prop where
  apart : Apart c.pending
  inOrder : ∀ u b, (u, .inr b) ∈ c.pending → InOrder V query b.goals b.store

variable {V query} {W : World L Store Rel Op ε (Text L Rel Op)}

/-- **To be in order is to be paired with oneself.** -/
theorem paired_self {T : Type} {b : Branch (Atom Rel Op Term) Store T} :
    PairedBranches V query T b b ↔ InOrder V query b.goals b.store := by
  constructor
  · rintro ⟨pairs, stores, goals⟩
    refine ⟨stores.values.good, fun t member => ?_⟩
    rcases List.mem_append.mp member with member | member
    · exact stores.values.known (stores.asked t member)
    · obtain ⟨p, inside, written⟩ := List.mem_flatMap.mp member
      exact stores.values.known
        (Pending.forall₂_same.mp (List.forall₂_same.mp goals p inside) t written)
  · rintro ⟨good, knows⟩
    refine ⟨fun t t' => t = t' ∧ V.Knows b.store t,
      ⟨.refl good, fun q member => ⟨rfl, knows q (List.mem_append_left _ member)⟩⟩, ?_⟩
    refine List.forall₂_same.mpr fun p inside => Pending.forall₂_same.mpr fun t written => ?_
    exact ⟨rfl, knows t (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, inside, written⟩))⟩

theorem paired_self_rename {T T' : Type} (f : T → T') (b : Branch (Atom Rel Op Term) Store T) :
    PairedBranches V query T' (rename f b) (rename f b) ↔ PairedBranches V query T b b := by
  rw [paired_self, paired_self, rename_agenda]
  constructor
  · rintro ⟨good, knows⟩
    exact ⟨good, fun t member => knows t (by rwa [terms_renamed])⟩
  · rintro ⟨good, knows⟩
    exact ⟨good, fun t member => knows t (by rwa [terms_renamed] at member)⟩

/-- **A search stays in order.** -/
theorem orderly_keeps [DecidableEq Rel] (sees : SeesValues V query W) :
    (treeMachine (prologRules L S W)).Keeps (Orderly V query) := by
  intro c c' orderly one
  obtain ⟨apart, all⟩ := (prologRules_paired sees).kept (fun _ => rfl) paired_self_rename
    (fun _ => control_natural _)
    ⟨orderly.apart, fun u b member => paired_self.mpr (orderly.inOrder u b member)⟩ one
  exact ⟨apart, fun u b member => paired_self.mp (all u b member)⟩

/-- **A search starts in order**, if the store knows the frame of the query, and the terms that are
to be seen in the answers. -/
theorem orderly_start (q : Query Term Store (Text L Rel Op)) (good : V.Good q.store)
    (frame : ∀ i, V.Knows q.store (q.frame i)) (seen : ∀ t ∈ query, V.Knows q.store t) :
    Orderly V query (prologStart q : PrologState Term Store Rel Op ε) where
  apart := apart_prologStart q
  inOrder u b member := by
    obtain ⟨-, same⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    obtain rfl := Sum.inr.inj same
    refine paired_self.mp ⟨fun t t' => t = t' ∧ V.Knows q.store t,
      ⟨.refl good, fun t member => ⟨rfl, seen t member⟩⟩, ?_⟩
    exact Body.Forall₂.goals (.of_map (Atom.Forall₂.of_map fun p =>
      ⟨rfl, V.knows_inst p frame⟩) q.body) _

variable {found : List Store} {raised : Option ε} {u : List ℕ} {σ σ' : Store}
  {p : Pending (Atom Rel Op Term) (List ℕ)} {K : List (Pending (Atom Rel Op Term) (List ℕ))}
  {rest : Waiting (Branch (Atom Rel Op Term) Store) Store}

theorem InOrder.later (inOrder : InOrder V query (p :: K) σ) (good : V.Good σ')
    (keeps : ∀ t, V.Knows σ t → V.Knows σ' t) : InOrder V query K σ' := by
  refine ⟨good, fun t member => keeps t (inOrder.knows t ?_)⟩
  rcases List.mem_append.mp member with member | member
  · exact List.mem_append_left _ member
  · refine List.mem_append_right _ ?_
    rw [List.flatMap_cons]
    exact List.mem_append_right _ member

/-- The first goal is done, and the store still knows what it knew. -/
theorem Orderly.later (orderly : Orderly V query ⟨found, (u, .inr ⟨p :: K, σ⟩) :: rest, raised⟩)
    (good : V.Good σ') (keeps : ∀ t, V.Knows σ t → V.Knows σ' t) :
    Orderly V query ⟨found, (u, .inr ⟨K, σ'⟩) :: rest, raised⟩ where
  apart := orderly.apart.below List.prefix_rfl fun _ ⟨a, member, mentioned⟩ =>
    ⟨a, List.mem_cons_of_mem _ member, mentioned⟩
  inOrder w b member := by
    rcases List.mem_cons.mp member with same | member
    · obtain ⟨-, same⟩ := Prod.mk.inj same
      obtain rfl := Sum.inr.inj same
      exact (orderly.inOrder u _ (List.mem_cons_self ..)).later good keeps
    · exact orderly.inOrder w b (List.mem_cons_of_mem _ member)

/-- Some of the branches that wait are forgotten. -/
theorem Orderly.fewer {x : Store ⊕ Branch (Atom Rel Op Term) Store (List ℕ)}
    (orderly : Orderly V query ⟨found, (u, x) :: rest, raised⟩)
    (keep : List ℕ × (Store ⊕ Branch (Atom Rel Op Term) Store (List ℕ)) → Bool) :
    Orderly V query ⟨found, (u, x) :: rest.filter keep, raised⟩ where
  apart := by
    obtain ⟨first, above, others⟩ := apart_cons.mp orderly.apart
    exact apart_cons.mpr ⟨fun e member => first e (List.mem_filter.mp member).1, above,
      others.filter keep⟩
  inOrder w b member := by
    rcases List.mem_cons.mp member with same | member
    · exact orderly.inOrder w b (same ▸ List.mem_cons_self ..)
    · exact orderly.inOrder w b (List.mem_cons_of_mem _ (List.mem_filter.mp member).1)

/-- **Two stores that say the same of the store `σ₀` at a call are as good as each other** after the
call, if `σ₀` knows the goals `K` that come next, and the query. How the two were made does not
matter. -/
theorem same_store_alike {σ₀ : Store} {empty empty' : Fin 0 → Term} {C : X.Valuation → Prop}
    (told : V.Says σ₀ empty (fun v _ => C v) σ) (told' : V.Says σ₀ empty' (fun v _ => C v) σ')
    (known : InOrder V query K σ₀)
    (orderly : Orderly V query ⟨found, (u, .inr ⟨K, σ⟩) :: rest, raised⟩) :
    AlikeStates V query ⟨found, (u, .inr ⟨K, σ'⟩) :: rest, raised⟩
      ⟨found, (u, .inr ⟨K, σ⟩) :: rest, raised⟩ := by
  refine ⟨rfl, .cons ⟨rfl, .inr ?_⟩ ?_, rfl⟩
  · refine ⟨fun t t' => t = t' ∧ V.Knows σ₀ t, ⟨told'.sameValues told, fun q member =>
      ⟨rfl, known.knows q (List.mem_append_left _ member)⟩⟩, ?_⟩
    refine List.forall₂_same.mpr fun p inside => Pending.forall₂_same.mpr fun t written => ?_
    exact ⟨rfl, known.knows t
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, inside, written⟩))⟩
  · refine List.forall₂_same.mpr fun e member => ⟨rfl, ?_⟩
    obtain ⟨w, x⟩ := e
    cases x with
    | inl a => exact .inl rfl
    | inr b => exact .inr (paired_self.mpr (orderly.inOrder w b (List.mem_cons_of_mem _ member)))

theorem same_store [DecidableEq Rel] (sees : SeesValues V query W) {σ₀ : Store}
    {empty empty' : Fin 0 → Term} {C : X.Valuation → Prop}
    (told : V.Says σ₀ empty (fun v _ => C v) σ) (told' : V.Says σ₀ empty' (fun v _ => C v) σ')
    (known : InOrder V query K σ₀)
    (orderly : Orderly V query ⟨found, (u, .inr ⟨K, σ⟩) :: rest, raised⟩) :
    GoesOnFor ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query)))
      ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query))) 1 0
      ⟨found, (u, .inr ⟨K, σ'⟩) :: rest, raised⟩ ⟨found, (u, .inr ⟨K, σ⟩) :: rest, raised⟩ :=
  (same_store_alike told told' known orderly).goesOnFor sees
    (orderly.apart.below List.prefix_rfl fun _ mentioned => mentioned) orderly.apart

end Order

/-! ## The outputs of a call -/

section Outputs

variable {α β Ω Value T T' : Type}

/-- Of some things `ts`, one for each argument of a call, those that belong to the outputs: the
arguments for which `as` has nothing. -/
def outputsOf : List (Option α) → List T → List T
  | none :: as, t :: ts => t :: outputsOf as ts
  | some _ :: as, _ :: ts => outputsOf as ts
  | _, _ => []

theorem outputsOf_map (f : T → T') (as : List (Option α)) (ts : List T) :
    outputsOf as (ts.map f) = (outputsOf as ts).map f := by
  induction as generalizing ts with
  | nil => rfl
  | cons a as ih =>
      cases ts with
      | nil => cases a <;> rfl
      | cons t ts =>
          cases a with
          | none => exact congrArg (f t :: ·) (ih ts)
          | some x => exact ih ts

/-- Which arguments are outputs does not depend on what is known of the others. -/
theorem outputsOf_map_left (f : α → β) (as : List (Option α)) (ts : List T) :
    outputsOf (as.map (Option.map f)) ts = outputsOf as ts := by
  induction as generalizing ts with
  | nil => rfl
  | cons a as ih =>
      cases ts with
      | nil => cases a <;> rfl
      | cons t ts =>
          cases a with
          | none => exact congrArg (t :: ·) (ih ts)
          | some x => exact ih ts

theorem mem_of_outputsOf {as : List (Option α)} {ts : List T} {t : T}
    (member : t ∈ outputsOf as ts) : t ∈ ts := by
  induction as generalizing ts with
  | nil => simp [outputsOf] at member
  | cons a as ih =>
      cases ts with
      | nil => cases a <;> simp [outputsOf] at member
      | cons t' ts =>
          cases a with
          | none =>
              rcases List.mem_cons.mp member with rfl | member
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih member)
          | some x => exact List.mem_cons_of_mem _ (ih member)

/-- Two lists of arguments with the same inputs differ in the outputs, if at all. -/
theorem Meets.eq_iff {as : Pattern Ω Value} {ω : Ω} {l l' : List Value} (meets : Meets as ω l)
    (meets' : Meets as ω l') : l = l' ↔ outputsOf as l = outputsOf as l' := by
  unfold Meets at meets meets'
  induction meets generalizing l' with
  | nil =>
      cases meets'
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @cons a y as l first _ ih =>
      cases meets' with
      | @cons _ y' _ l' first' rest' =>
          cases a with
          | none => simp only [outputsOf, List.cons.injEq, ih rest']
          | some x =>
              obtain rfl : y = y' := (first x rfl).trans (first' x rfl).symm
              simp only [outputsOf, List.cons.injEq, true_and, ih rest']

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {D : Set Ω} {R : Errors Term Store Rel Op ε}
  {tries : ClausesTried Rel Ω V}

/-- **What was found out agrees with what was known**: no value is taken back, and the inputs of a
call come back as they were. -/
def Claim.Agrees (D : Set Ω) : Claim Rel Ω V → Prop
  | .body _ _ env _ result => ∀ env' ∈ result, ∀ ω ∈ D, ∀ f, Fits env' ω f → Fits env ω f
  | .clauses _ _ as result => ∀ out ∈ result, ∀ ω ∈ D, Meets as ω (out.map fun x => x ω)

theorem Performs.agrees {k : ℕ} {env env' : Knowledge Ω V.Value k} {goal : Local (L.Tmpl k) Op}
    (performs : Performs V D R env goal (some env')) :
    ∀ ω ∈ D, ∀ f, Fits env' ω f → Fits env ω f := by
  cases performs with
  | unify adds => exact fun ω inside f fits => ((adds ω inside f).mp fits).1
  | holds _ => exact fun _ _ _ fits => fits
  | value _ adds => exact fun ω inside f fits => ((adds ω inside f).mp fits).1

/-- `any`: some values, for the variables of which nothing is known at the end. -/
theorem Evaluates.agrees (any : ∀ k, Fin k → V.Value) {c b : Bool} {m n : ℕ}
    {claim : Claim Rel Ω V} (eval : Evaluates V D R tries c m n b claim) : claim.Agrees D := by
  induction eval with
  | done =>
      rintro _ ⟨⟩ ω _ f fits
      exact fits
  | fail | goalFails _ | callFails _ _ _ _ _ | callRefuted _ _ _ | leftCuts _ _ | ifThenFails _ _
  | noClause | clauseCuts _ _ _ => rintro _ ⟨⟩
  | cut _ ih => exact ih
  | goal did _ ih =>
      exact fun env' same ω inside f fits =>
        did.agrees ω inside f (ih env' same ω inside f fits)
  | call _ _ _ _ adds _ _ ih =>
      exact fun env' same ω inside f fits =>
        ((adds ω inside f).mp (ih env' same ω inside f fits)).1
  | left _ _ ih => exact ih
  | onlyLeft _ _ ih _ => exact ih
  | right _ _ _ ih => exact ih
  | ifThen _ _ ih ih' | thenBranch _ _ ih ih' | softThenBranch _ _ ih ih' =>
      exact fun env' same ω inside f fits =>
        ih _ rfl ω inside f (ih' env' same ω inside f fits)
  | elseBranch _ _ _ ih => exact ih
  | softElseBranch _ _ _ ih => exact ih
  | misses _ _ ih => exact ih
  | nextClause _ _ _ _ ih => exact ih
  | @returns _ _ _ _ _ _ _ _ _ env' _ _ enters _ _ yields ih
  | @returnsOnly _ _ _ _ _ _ _ _ _ _ _ _ env' _ enters _ yields _ ih _ =>
      rintro _ ⟨⟩ ω inside
      obtain ⟨f, fits⟩ := env'.possible ω (any _)
      have meets := (enters ω inside _).mp (ih _ rfl ω inside f fits)
      rw [yields ω inside f fits] at meets
      exact meets

variable {world : X.Valuation → Ω} {σ : Store} {args : List Term} {as : Pattern Ω V.Value}
  {out : List (Ω → V.Value)} {c b : Bool} {m n : ℕ} {d : Demand}
  {rules : List (Rule L (Text L Rel Op))}

/-- **What has to be done when the evaluation of a call has returned**: unify the outputs of the
call with terms that have the values found, in the store at the call. This never fails, and the
store then says of the arguments that they have these values, and nothing else. -/
theorem Evaluates.bind (eval : Evaluates V D R tries c m n b (.clauses d rules as (some out)))
    (called : Called V D world σ args as) {results : List Term}
    (known : ∀ t ∈ results, V.Knows σ t)
    (values : ∀ v ∈ X.solutions σ,
      results.map (V.value v) = (outputsOf as out).map fun x => x (world v)) :
    ∃ σ', unifyAll S (outputsOf as args) results σ = some σ' ∧
      Returned V world σ args out σ' := by
  obtain ⟨v₀, start⟩ := X.wellFormed_nonempty (V.wellFormed called.good)
  have agrees : ∀ ω ∈ D, Meets as ω (out.map fun x => x ω) :=
    eval.agrees (fun k i => V.value v₀ ((S.fresh σ k).1 i)) out rfl
  have same : ∀ v ∈ X.solutions σ, args.map (V.value v) = (out.map fun x => x (world v)) ↔
      (outputsOf as args).map (V.value v) = results.map (V.value v) := fun v member => by
    obtain ⟨inside, meets⟩ := called.inside v member
    rw [meets.eq_iff (agrees _ inside), outputsOf_map, outputsOf_map, values v member]
  obtain ⟨accept, reject⟩ := TermValues.says_unifyAll called.good
    (fun t member => called.known t (mem_of_outputsOf member)) known same Fin.elim0
  cases unified : unifyAll S (outputsOf as args) results σ with
  | some σ' => exact ⟨σ', rfl, accept σ' unified⟩
  | none =>
      obtain ⟨v, member, sameWorld, valued⟩ :=
        called.free v₀ start _ (agrees _ (called.inside v₀ start).1)
      refine absurd ?_ (reject unified v member)
      rw [valued, sameWorld]

end Outputs

/-! ## A call in place, with its outputs bound -/

section InPlace

variable {Term Store Rel Op ε Ω : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {D : Set Ω}
  {world : X.Valuation → Ω} {query : List Term} {W : World L Store Rel Op ε (Text L Rel Op)}
  {tries : ClausesTried Rel Ω V} {rules : List (Rule L (Text L Rel Op))} {found : List Store}
  {c b : Bool} {m n : ℕ} {d : Demand} {rel : Rel} {as : Pattern Ω V.Value} {out : List (Ω → V.Value)}
  {σ σ' : Store} {args : List Term} {u : List ℕ}
  {K : List (Pending (Atom Rel Op Term) (List ℕ))}
  {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {raised : Option ε}

/-- **A call with one answer and no other may be evaluated as a function.** At any moment of a
search, whatever comes after the call and whatever else waits, the search may go on after the call
in any store that says of the arguments that they have the values found: that in which the outputs
are just bound to these values (`Evaluates.bind`), for example. Whoever sees the values of the query
in the answers sees the same answers in the same order and number, and the same end, and `n + 1`
steps are saved. The state is again in order (`Orderly.later`). -/
theorem Evaluates.only_answer_bound (sees : SeesValues V query W) (steady : Steady W found)
    (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses .only rules as (some out)))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (orderly : Orderly V query ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩)
    (returned : Returned V world σ args out σ') :
    ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query))).Saves (n + 1)
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
      ⟨found, (u, .inr ⟨K, σ'⟩) :: rest, raised⟩ := by
  obtain ⟨w, σ₁, below, returned₁, saves⟩ :=
    eval.only_answer steady sifts tried known called orderly.apart raised
  have after := orderly.later returned₁.good returned₁.keeps
  have back := go_on_above (rules := prologRules L S W) (fun _ => control_natural _) after.apart
    below found raised
  have known' := (orderly.inOrder u _ (List.mem_cons_self ..)).later called.good
    fun _ known => known
  exact ((saves.trans (.of_goesOnFor back)).watch _).trans
    (.of_goesOnFor (same_store sees returned₁ returned known' after))

/-- **A call without an answer.** The search may go on with what else waits, and shows the same. -/
theorem Evaluates.no_answer_seen (steady : Steady W found)
    (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses d rules as none))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (orderly : Orderly V query
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩) :
    ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query))).Saves (n + 1)
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
      ⟨found, rest, raised⟩ :=
  (eval.no_answer steady sifts tried known called orderly.apart raised).watch _

/-- **A call of which only the first answer counts**: a commitment comes next, which forgets all
other answers. The search may go on after the commitment, in a store as above. -/
theorem Evaluates.first_answer_bound {s : List ℕ} (within : s <+: u) (sees : SeesValues V query W)
    (steady : Steady W found) (sifts : Sifts V D tries W found)
    (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses .first rules as (some out)))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (orderly : Orderly V query
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: .commit s :: K, σ⟩) :: rest, raised⟩)
    (returned : Returned V world σ args out σ') :
    ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query))).Saves (n + 2)
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: .commit s :: K, σ⟩) :: rest, raised⟩
      ⟨found, (u, .inr ⟨K, σ'⟩) :: rest.filter (fun e => !addresses.covers s e.1), raised⟩ := by
  obtain ⟨w, σ₁, below, returned₁, saves⟩ :=
    eval.first_answer within steady sifts tried known called orderly.apart raised
  have after := ((orderly.later returned₁.good returned₁.keeps).later returned₁.good
    fun _ known => known).fewer fun e => !addresses.covers s e.1
  have back := go_on_above (rules := prologRules L S W) (fun _ => control_natural _) after.apart
    below found raised
  have known' := ((orderly.inOrder u _ (List.mem_cons_self ..)).later called.good
    fun _ known => known).later called.good fun _ known => known
  exact ((saves.trans (.of_goesOnFor back)).watch _).trans
    (.of_goesOnFor (same_store sees returned₁ returned known' after))

end InPlace

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.prologLanguage_related
#print axioms ISOProlog.ClausesWithControl.AlikeStates.goesOnFor
#print axioms ISOProlog.ClausesWithControl.orderly_keeps
#print axioms ISOProlog.ClausesWithControl.same_store
#print axioms ISOProlog.ClausesWithControl.Evaluates.bind
#print axioms ISOProlog.ClausesWithControl.Evaluates.only_answer_bound
#print axioms ISOProlog.ClausesWithControl.Evaluates.no_answer_seen
#print axioms ISOProlog.ClausesWithControl.Evaluates.first_answer_bound

end Axioms
