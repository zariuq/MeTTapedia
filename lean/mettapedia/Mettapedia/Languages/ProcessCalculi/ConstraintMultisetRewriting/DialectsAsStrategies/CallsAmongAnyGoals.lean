module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.OtherGoals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.AlternativesOfCalls

/-!
# Prolog with any other goals

`Evaluates.among_others` says that a call may be evaluated in every language that has Prolog's goals
among its own. This module builds these languages, so that what is assumed can be said of the other
goals alone.

`prologAmong`: Prolog's goals, and goals of any other kind beside them. After something has been
shown, a program, errors and a look at the clauses are in force (`Present`). They may depend on
everything that has been shown. So a goal of the other kind that adds a clause, sets a flag or writes
a note shows that it does so, and what Prolog's goals do afterwards depends on it.

**Clauses may contain any goals.** A clause that writes calls a procedure of which Prolog alone knows
nothing: this is an error for `solveLooking` (`Errors.unknown`), and the other goals say what is done
instead (`OtherGoals.stands`). An evaluation never goes through an error, so it declines there.

**All that is assumed of the other goals** is that scopes are only names to them (`OtherGoals`), and
that they see of terms only the values (`SeesValuesAmong`). They may ask whether anything waits, and
act on the answer.

## What is proved

* `prologAmong_related`: in such a language no goal can tell stores apart that say the same.
* **`Evaluates.among_any_goals`**: a call may be evaluated for its only answer, at any moment, whatever
  the other goals have done before and will do later. One alternative that fails waits beside the
  answer if the mark is set, and none if not. The same is shown in the same order and number, and the
  end is the same, whatever is asked on the way.

The evaluation is that of the program and the clauses that are in force when the call is made. Of what
may change later only one thing is assumed: primitives and tests raise the same errors.

This is about one call in the search over the tree. `EvaluationsAmongAnyGoals` says the same of a search
on a stack, in which any number of calls is evaluated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation
open Search.Commitment

/-! ## A search that looks at the clauses sees only values -/

section Paired

variable {Term Store Rel Op ε : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {P : Program L Rel (Text L Rel Op)} {R : Errors Term Store Rel Op ε} {look : Look L Store Rel Op}
  {pairs : Term → Term → Prop} {σ σ' : Store}

/-- Atomic goals on paired terms do the same, if the look at the clauses sees only values, too. -/
theorem solveLooking_paired (sees : SeesValues V query ⟨fun _ => P, fun _ => R⟩)
    (looks : ∀ (rel : Rel) {args args' : List Term}, List.Forall₂ pairs args args' →
      ∀ rule, look rel args σ rule = look rel args' σ' rule)
    (stores : SameStores V query pairs σ σ') {a a' : Atom Rel Op Term}
    (same : Atom.Forall₂ pairs a a') :
    Atomic.Related (PairedFrom V query pairs) (solveLooking S P R look a σ)
      (solveLooking S P R look a' σ') := by
  cases same with
  | op same => exact perform_paired (found := []) (found' := []) sees rfl stores same
  | @call rel args args' same =>
      simp only [solveLooking]
      cases R.unknown rel with
      | some e => exact .error
      | none =>
          rw [show look rel args σ = look rel args' σ' from funext (looks rel same)]
          refine .ok (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
            (List.forall₂_same.mpr fun rule _ => ?_)))
          have entered := enterOne_paired stores same rule
          simp only [tryClause]
          generalize enterOne S args σ rule = one at entered ⊢
          generalize enterOne S args' σ' rule = other at entered ⊢
          cases entered with
          | none => exact ⟨pairs, le_rfl, stores, .fail .nil⟩
          | some both => exact both

end Paired

/-! ## The languages -/

section Languages

variable {Term Store Rel Op ε ω : Type} {L : TemplateLanguage Term}

/-- **What is in force** after something has been shown: the program, the errors that goals raise, and
how closely the search looks at a clause before it makes an alternative for it. -/
structure Present (L : TemplateLanguage Term) (Store Rel Op ε ω : Type) : Type where
  program : List ω → Program L Rel (Text L Rel Op)
  errors : List ω → Errors Term Store Rel Op ε
  look : List ω → Look L Store Rel Op

variable [DecidableEq Rel] (S : StoreAlgebra Term Store Op) (now : Present L Store Rel Op ε ω)
  {O : Type → Type} [Scoped O] (others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε)
  (shows : Store → ω)

/-- What atomic goals do after `found` has been shown. -/
abbrev Present.atomics (found : List ω) : Atomic (Atom Rel Op Term) Store ε :=
  solveLooking S (now.program found) (now.errors found) (now.look found)

/-- **Prolog with any other goals.** `shows` is what is shown of a store in which no goal is left. -/
abbrev prologAmong : GoalLanguage (EitherForm (Pending (Atom Rel Op Term)) O) Store ω ε :=
  others.language (fun found => moment (now.atomics S found)) shows shows

theorem prologAmong_natural : (prologAmong S now others shows).Natural :=
  others.natural fun _ => prologLanguage_natural _

variable {S} {X : ExactStore S} (V : TermValues L X) (query : List Term) (A : ω → ω → Prop)
  (Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop)

/-- Goals of either kind that are related: those of Prolog if their terms are paired, the others as
`Same` says. -/
abbrev SameGoals : (Term → Term → Prop) → ∀ T : Type, EitherForm (Pending (Atom Rel Op Term)) O T →
    EitherForm (Pending (Atom Rel Op Term)) O T → Prop :=
  OtherGoals.BothKinds (fun pairs _ => Pending.Forall₂ (Atom.Forall₂ pairs)) Same

/-- **Everybody sees only the values of terms.** `A` relates what is shown, and `Same` the goals of the
other kind whose terms are paired.

* `world`, `values`, `look`: what is in force depends only on the values in what has been shown, and
  the program and the look see only the values of terms;
* `answer`: what is shown of stores in which the query has the same values, is related;
* `stands`: what is done in the place of an error sees only the values of terms;
* the other conditions are about the goals of the other kind: if they are related, they do related
  things, catch the same errors and ask related questions. -/
structure SeesValuesAmong : Prop where
  world : ∀ {found found' : List ω}, List.Forall₂ A found found' →
    now.program found = now.program found' ∧ now.errors found = now.errors found' ∧
      now.look found = now.look found'
  values : ∀ found, SeesValues V query ⟨fun _ => now.program found, fun _ => now.errors found⟩
  look : ∀ (found : List ω) {pairs : Term → Term → Prop} {σ σ' : Store}, V.SameValues σ σ' pairs →
    ∀ (rel : Rel) {args args' : List Term}, List.Forall₂ pairs args args' →
      ∀ rule, now.look found rel args σ rule = now.look found rel args' σ' rule
  answer : ∀ {pairs : Term → Term → Prop} {σ σ' : Store}, SameStores V query pairs σ σ' →
    A (shows σ) (shows σ')
  renamed : ∀ {pairs : Term → Term → Prop} {T T' : Type} (g : T → T') {a a' : O T},
    Same pairs T a a' → Same pairs T' (rename g a) (rename g a')
  later : ∀ {pairs pairs' : Term → Term → Prop}, pairs ≤ pairs' → ∀ {T : Type} {a a' : O T},
    Same pairs T a a' → Same pairs' T a a'
  act : ∀ {found found' : List ω} {pairs : Term → Term → Prop} {T : Type} {a a' : O T}
    {σ σ' : Store}, List.Forall₂ A found found' → SameStores V query pairs σ σ' →
      Same pairs T a a' → (others.act found T a σ).Related A
        (Agenda.RelatedFrom (SameStores V query) (SameGoals Same) pairs) (others.act found' T a' σ')
  stands : ∀ {found found' : List ω} {pairs : Term → Term → Prop} {T : Type}
    {p p' : Pending (Atom Rel Op Term) T} {σ σ' : Store} (e : ε), List.Forall₂ A found found' →
      SameStores V query pairs σ σ' → Pending.Forall₂ (Atom.Forall₂ pairs) p p' →
        (others.stands found T p e σ).Related A
          (Agenda.RelatedFrom (SameStores V query) (SameGoals Same) pairs)
            (others.stands found' T p' e σ')
  catches : ∀ {pairs : Term → Term → Prop} {T : Type} {a a' : O T} (e : ε), Same pairs T a a' →
    Option.Rel (fun r r' => r.1 = r'.1 ∧
        Agenda.RelatedFrom (SameStores V query) (SameGoals Same) pairs T r.2 r'.2)
      (others.catches T e a) (others.catches T e a')
  ask : ∀ {pairs : Term → Term → Prop} {σ σ' : Store} {a a' : O Cover},
    SameStores V query pairs σ σ' → Same pairs Cover a a' →
      Option.Rel (fun q q' => q.1 = q'.1 ∧
          List.Forall₂ (SameGoals (Rel := Rel) (Op := Op) Same pairs Cover) q.2.1 q'.2.1 ∧
            List.Forall₂ (SameGoals (Rel := Rel) (Op := Op) Same pairs Cover) q.2.2 q'.2.2)
        (others.ask Cover a) (others.ask Cover a')

variable {now others shows V query A Same}

/-- **No goal can tell stores apart that say the same.** -/
theorem prologAmong_related (sees : SeesValuesAmong now others shows V query A Same) :
    (prologAmong S now others shows).Related A (SameStores V query) (SameGoals Same)
      (prologAmong S now others shows) := by
  refine others.related (A₀ := fun σ σ' => A (shows σ) (shows σ')) (fun g _ _ same => same.renamed g)
    sees.renamed (fun more _ _ _ same => same.imp (Atom.Forall₂.imp more)) sees.later sees.answer id
      ?_ sees.stands sees.act sees.catches
  intro found found' pairs T p p' σ σ' before stores same
  obtain ⟨program, errors, looks⟩ := sees.world before
  have part := prologLanguage_related (Shown := fun σ σ' => A (shows σ) (shows σ'))
    (Stores := SameStores V query) (Same := fun pairs => Atom.Forall₂ pairs)
    (atomic := fun _ : List Store => now.atomics S found)
    (atomic' := fun _ : List Store => now.atomics S found')
    (fun more => Atom.Forall₂.imp more) sees.answer fun {_ _ pairs τ τ' a a'} _ stores same => by
      have paired := solveLooking_paired (sees.values found) (sees.look found stores.values) stores
        same
      rw [Present.atomics, Present.atomics, ← program, ← errors, ← looks]
      exact paired
  exact part.act (found := []) (found' := []) .nil stores same

omit [DecidableEq Rel] in
/-- And no question tells them apart. -/
theorem prologAmong_questions (sees : SeesValuesAmong now others shows V query A Same) :
    others.questions.Related (SameStores V query) (SameGoals (Rel := Rel) (Op := Op) Same) :=
  others.questions_related sees.ask

end Languages

/-! ## A call among any other goals -/

section Calls

variable {Term Store Rel Op ε ω ω' Ω : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {now : Present L Store Rel Op ε ω} {O : Type → Type} [Scoped O]
  {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε} {shows : Store → ω}
  {A : ω → ω → Prop} {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop} {look : ω → ω'}
  {D : Set Ω} {world : X.Valuation → Ω} {tries : ClausesTried Rel Ω V} {c b : Bool} {m n : ℕ}
  {rel : Rel} {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))}
  {out : List (Ω → V.Value)} {args : List Term} {σ σ' : Store} {found : List ω} {u : List ℕ}
  {K : List (EitherForm (Pending (Atom Rel Op Term)) O (List ℕ))}
  {rest : Waiting (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store) ω}

variable (now V D world tries found) in
/-- **The evaluation tries the clauses that the look lets through** when `found` has been shown; and
the procedures that it inspects in refutations are the same at every later moment (`Looked`). -/
abbrev Present.Looked : Prop :=
  ISOProlog.ClausesWithControl.Looked V D world tries
    (fun later : {found' // found <+: found'} => now.program later) (fun later => now.errors later)
      (fun later => now.look later) ⟨found, List.prefix_rfl⟩

variable (now) in
/-- From the moment on when `found` has been shown, atomic goals do what an evaluation of the program
that is in force then takes them to do. `steady`: primitives and tests raise the same errors at every
later moment. `looked`: the evaluation tries just the clauses that the look lets through. -/
theorem Present.does (steady : ∀ found', found <+: found' →
      (now.errors found').prim = (now.errors found).prim ∧
        (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) :
    Does V D world (now.errors found) tries
      (fun later : {found' // found <+: found'} => now.atomics S later) ⟨found, List.prefix_rfl⟩
        True :=
  does_looking (ι := {found' // found <+: found'}) (i₀ := ⟨found, List.prefix_rfl⟩)
    (programs := fun later => now.program later) (errors := fun later => now.errors later)
      (looks := fun later => now.look later) (fun later => steady later later.2) looked

/-- **In Prolog with any other goals, a call may be evaluated for its only answer, and nobody can
tell.** `found` is what has been shown before, by answers and by other goals; `K` are the goals after
the call, of either kind; `rest` is all that waits.

The evaluation is that of the program in force now (`eval`), and tries just the clauses that the look
lets through (`looked`). Then the search may go on after the call in a store `σ'` with the results.
If the mark `b` is set, one alternative that fails waits beside it; if not, none. The search shows the
same in the same order and number, and has the same end, whatever the other goals do and whatever they
ask. At least `n + 1` steps are saved. -/
theorem Evaluates.among_any_goals (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o)
    (steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
      (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) (tried : tries rel as rules)
    (eval : Evaluates V D (now.errors found) tries c m n b (.clauses .only rules as (some out)))
    (known : (now.errors found).unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest))
    (returned : Returned V world σ args out σ') (asked : ∀ t ∈ query, V.Knows σ t)
    (goals : ∀ a ∈ K, SameGoals Same (fun t t' => t = t' ∧ V.Knows σ t) (List ℕ) a a)
    (waiting : ∀ v b, (v, .inr b) ∈ rest →
      Agenda.Related (SameStores V query) (SameGoals Same) (List ℕ) b b) (raised : Option ε) :
    ((askingTree (others.questions.agenda Store) (prologAmong S now others shows).rules).watch
        (shownAs look)).Saves (n + 1)
      ⟨found, (u, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩
      ⟨found, answerWith u b ⟨K, σ'⟩ ⟨.inl .fail :: K, σ⟩ ++ rest, raised⟩ := by
  have stores : ∀ {τ τ' : Store}, V.SameValues τ τ' (fun t t' => t = t' ∧ V.Knows σ t) →
      SameStores V query (fun t t' => t = t' ∧ V.Knows σ t) τ τ' := fun values =>
    ⟨values, fun q member => ⟨rfl, asked q member⟩⟩
  refine eval.among_others (goal := firstForm) (shows := shows)
    (moments := fun later => now.atomics S later) (prologAmong_natural S now others shows)
    (prologAmong_related sees) (prologAmong_questions sees) agree same
    (fun later => others.part (parts := fun found => moment (now.atomics S found)) (f := shows)
      (answer := shows) (fun _ _ _ _ => rfl) later) (now.does steady looked) trivial tried known called
    apart (fun σ₁ returned₁ => ⟨_, stores (returned.sameValues returned₁), goals⟩) waiting ?_ raised
  exact ⟨_, stores (.refl called.good), .cons .fail (List.forall₂_same.mpr goals)⟩

end Calls

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.solveLooking_paired
#print axioms ISOProlog.ClausesWithControl.prologAmong_related
#print axioms ISOProlog.ClausesWithControl.Evaluates.among_any_goals

end Axioms
