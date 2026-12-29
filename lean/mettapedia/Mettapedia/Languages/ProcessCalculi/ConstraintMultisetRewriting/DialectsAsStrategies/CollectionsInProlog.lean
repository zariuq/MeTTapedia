module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsAmongAnyGoals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.AnswersInOrder
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalsThatCollect

/-!
# Collections of answers in Prolog

`findall/3` and `aggregate_all/3` are calls of procedures that Prolog's clauses do not define. Beside
any other goals that a system has, they ask for a collection (`Gatherings`). This module says what the
general theorems about collections come to in Prolog.

## What is proved

* `collecting_in_prolog`, `collecting_naturally`: Prolog with collections beside any other goals is a
  language with collections, so all that `CollectionsOfAnswers` says is true of it.
* **`calls_give`**: calls of procedures that have nothing but facts, one after the other, give the answers
  of the nested loop over the facts that match (`matching`), in this order, whatever else is in the
  program.
* **`calls_known`**: so the answers to a collection of such calls are known when it is opened. Then
  `In.folds` says that the collector may be run over the matching facts, without a search, and
  `In.raises_known` what an error in one of them comes to.
* **`collections_see_values`, `collections_write_terms`**: collections see no more of terms than their
  values, if what they read of an answer does. So everything that is proved of Prolog beside other goals
  is true with collections among them.
* **`evaluated_with_collections`**: so a call may be evaluated wherever it comes, also inside the goal of
  a collection, and nobody can tell: not even from which answers each collection gets.

## What is assumed

The look of the search at the clauses leaves out only facts that the call does not match (`Looks`). What
is read of an answer, and how the result is put into the store, does not depend on the names of
variables (`Gatherings`' `SeesNoMore`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Search.Commitment

/-! ## Prolog with collections -/

section Languages

variable {Term Store Rel Op ε ω Q T V W : Type} [DecidableEq Rel]
  {L : TemplateLanguage Term} (S : StoreAlgebra Term Store Op) (now : Present L Store Rel Op ε ω)
  {O : Type → Type} [Scoped O] (others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε)
  (shows : Store → ω) (D : Gatherings (Pending (Atom Rel Op Term)) O Q T V W Store ε)

omit [DecidableEq Rel] in
/-- What is in force depends on what has been shown besides the notes of collections. -/
def Present.besides (now : Present L Store Rel Op ε ω) (T V : Type) :
    Present L Store Rel Op ε (ω ⊕ Note T V) where
  program found := now.program (plainly found)
  errors found := now.errors (plainly found)
  look found := now.look (plainly found)

/-- **Prolog with collections and any other goals.** -/
abbrev prologCollecting :
    GoalLanguage (EitherForm (Pending (Atom Rel Op Term)) (Collecting Q O)) Store
      (ω ⊕ Note T V) ε :=
  prologAmong S (now.besides T V) (others.collecting D) fun τ => .inl (shows τ)

/-- **The goals of collections do there what they are meant to do**, whatever the other goals ask. -/
theorem collecting_in_prolog :
    (D.collections ω).In (prologCollecting S now others shows D) (others.collecting D).questions :=
  collecting_in others D (fun found => moment (now.atomics S found)) shows shows

theorem collecting_naturally : (prologCollecting S now others shows D).Natural :=
  prologAmong_natural S (now.besides T V) (others.collecting D) _

end Languages

/-! ## Calls of facts -/

section Facts

variable {Term Store Rel Op ε : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {P : Program L Rel (Text L Rel Op)}
  {R : Errors Term Store Rel Op ε} {look : Look L Store Rel Op}

variable (S P) in
/-- **The clauses that a call matches**, in their order: the store in which each of them is entered. -/
def matching (rel : Rel) (args : List Term) (σ : Store) : List Store :=
  (rulesOf P rel).filterMap fun rule => (enterOne S args σ rule).map (·.store)

variable (S P) in
/-- **The answers of calls of facts, one call after the other**: a nested loop over the facts that
match. -/
def nested : List (Rel × List Term) → Store → List Store
  | [], σ => [σ]
  | c :: calls, σ => (matching S P c.1 c.2 σ).flatMap (nested calls)

variable (S P R look) in
/-- **The procedure has nothing but facts**, it exists, and the look of the search leaves out only facts
that a call does not match. -/
structure Tabled (rel : Rel) : Prop where
  known : R.unknown rel = none
  facts : ∀ rule ∈ rulesOf P rel, rule.body = .nil
  looks : ∀ rule ∈ rulesOf P rel, ∀ args σ, look rel args σ rule = false →
    enterOne S args σ rule = none

/-- **A call of facts gives the facts that match**, each in the store in which it is entered. -/
theorem call_gives {rel : Rel} (table : Tabled S P R look rel) (args : List Term) (σ : Store) :
    Gives (moment (solveLooking S P R look)) [] [.atom (.call rel args)] σ
      (matching S P rel args σ) := by
  have fails : ∀ τ : Store, Gives (moment (solveLooking S P R look)) []
      [(.fail : Pending (Atom Rel Op Term) (List ℕ))] τ [] := fun τ => .of_fail rfl
  have whole := Gives.of_split (L := moment (solveLooking S P R look)) (found := []) (τ := σ)
    (a := .atom (.call rel args)) (branches := (rulesOf P rel).filter (look rel args σ))
    (goals := fun rule => match enterOne S args σ rule with
      | some _ => []
      | none => [.fail])
    (store := fun rule => match enterOne S args σ rule with
      | some a => a.store
      | none => σ)
    (gives := fun rule => ((enterOne S args σ rule).map (·.store)).toList) ?_ ?_
  · have same : ((rulesOf P rel).filter (look rel args σ)).flatMap (fun rule =>
        ((enterOne S args σ rule).map (·.store)).toList) = matching S P rel args σ := by
      have all := table.looks
      unfold matching
      generalize rulesOf P rel = rules at all ⊢
      induction rules with
      | nil => rfl
      | cons rule rules ih =>
          have rest := ih fun rule' member => all rule' (List.mem_cons_of_mem _ member)
          rw [List.filterMap_cons]
          cases looked : look rel args σ rule with
          | false =>
              rw [List.filter_cons_of_neg (by simp [looked]), rest,
                all rule (List.mem_cons_self ..) args σ looked]
              rfl
          | true =>
              rw [List.filter_cons_of_pos looked, List.flatMap_cons, rest]
              cases (enterOne S args σ rule).map (·.store) <;> rfl
    rwa [same] at whole
  · change control (solveLooking S P R look) (List ℕ) ⟨[.atom (.call rel args)], σ⟩ = _
    simp only [control, solveLooking, table.known, List.map_map, List.map_nil, List.append_nil]
    refine congrArg Move.split (List.map_congr_left fun rule member => ?_)
    have fact := table.facts rule (List.mem_filter.mp member).1
    simp only [Function.comp_apply, tryClause]
    cases entered : enterOne S args σ rule with
    | none => rfl
    | some a =>
        have body : a.body.map (instAtom L a.frame) = .nil := by
          have shape := entered
          unfold enterOne at shape
          obtain ⟨σ', -, rfl⟩ := Option.map_eq_some_iff.mp shape
          change rule.body.map _ = _
          rw [fact]
          rfl
        simp only [entering, body]
        rfl
  · intro rule _
    cases enterOne S args σ rule with
    | none => exact fails σ
    | some a => exact .nil

/-- **Calls of facts, one after the other, give the answers of the nested loop.** -/
theorem calls_give (calls : List (Rel × List Term))
    (tables : ∀ c ∈ calls, Tabled S P R look c.1) (σ : Store) :
    Gives (moment (solveLooking S P R look)) [] (calls.map fun c => .atom (.call c.1 c.2)) σ
      (nested S P calls σ) := by
  induction calls generalizing σ with
  | nil => exact .nil
  | cons c calls ih =>
      exact (call_gives (tables c (List.mem_cons_self ..)) c.2 σ).append fun τ _ =>
        ih (fun c member => tables c (List.mem_cons_of_mem _ member)) τ

end Facts

/-! ## A collection of calls of facts -/

section Known

variable {Term Store Rel Op ε ω Q T V W : Type} [DecidableEq Rel]
  {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} {now : Present L Store Rel Op ε ω}
  {O : Type → Type} [Scoped O] {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε}
  {shows : Store → ω} {D : Gatherings (Pending (Atom Rel Op Term)) O Q T V W Store ε}
  {found : List (ω ⊕ Note T V)} {q : Q} {σ : Store} {v : List ℕ}

omit [DecidableEq Rel] in
/-- Calls are the same goals beside collections. -/
theorem read_calls (calls : List (Rel × List Term)) :
    (calls.map fun c => (.inl (.atom (.call c.1 c.2)) :
        EitherForm (Pending (Atom Rel Op Term)) O (List ℕ))).map (besides (Q := Q)).read =
      (calls.map fun c => .atom (.call c.1 c.2)).map
        (firstForm (B₂ := Collecting Q O)).read := by
  induction calls with
  | nil => rfl
  | cons c calls ih => exact congrArg (List.cons _) ih

omit [DecidableEq Rel] in
theorem plainly_notes (n : ℕ) (log : List Store) :
    plainly ((D.collections ω).opening found q ++ (D.collections ω).notes n q log) =
      plainly found := by
  have notes : ∀ log : List Store, plainly ((D.collections ω).notes n q log) = [] := fun log => by
    induction log with
    | nil => rfl
    | cons τ log ih => exact ih
  unfold plainly at notes ⊢
  rw [List.filterMap_append, List.filterMap_append, notes, List.append_nil]
  exact List.append_nil _

/-- **The answers to a collection of calls of facts are known when it is opened**: those of the nested
loop over the facts that are in force then. -/
theorem calls_known (calls : List (Rel × List Term))
    (body : D.body q σ (List ℕ) v = calls.map fun c => .inl (.atom (.call c.1 c.2)))
    (tables : ∀ c ∈ calls, Tabled S (now.program (plainly found)) (now.errors (plainly found))
      (now.look (plainly found)) c.1) :
    (D.collections ω).KnownAnswers (prologCollecting S now others shows D)
      (others.collecting D).questions found q σ v
        (nested S (now.program (plainly found)) calls σ) := by
  refine .of_part (L₀ := moment (now.atomics S (plainly found))) (r := firstForm)
    (asks := (others.collecting D).questions) (f := fun τ => .inl (shows τ))
    (calls_give calls tables σ) ?_ fun log => ?_
  · change (D.body q σ (List ℕ) v).map _ = _
    rw [body]
    exact read_calls calls
  · have part := (others.collecting D).part
      (parts := fun found => moment ((now.besides T V).atomics S found))
      (f := fun τ => .inl (shows τ)) (answer := fun τ => .inl (shows τ)) (fun _ _ _ _ => rfl)
      ((D.collections ω).opening found q ++
        (D.collections ω).notes ((D.collections ω).records found).length q log)
    have same : (now.besides T V).atomics S ((D.collections ω).opening found q ++
        (D.collections ω).notes ((D.collections ω).records found).length q log) =
          now.atomics S (plainly found) := by
      change now.atomics S (plainly _) = _
      rw [plainly_notes]
    rw [same] at part
    exact part

end Known

/-! ## Collections see only values -/

section Values

variable {Term Store Rel Op ε ω Q T V W : Type} [DecidableEq Rel]
  {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op} {X : ExactStore S}
  {Vals : TermValues L X} {query : List Term} {now : Present L Store Rel Op ε ω}
  {O : Type → Type} [Scoped O]
  {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε} {shows : Store → ω}
  {D : Gatherings (Pending (Atom Rel Op Term)) O Q T V W Store ε} {A : ω → ω → Prop}
  {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {Asked : (Term → Term → Prop) → Q → Q → Prop} {Kinds : T → T → Prop}

omit [DecidableEq Rel] in
/-- **Everybody sees only the values of terms, with collections among the goals.** `sees`: the goals
beside Prolog's see only values. `collects`: what is read of an answer, the goals of a collection, the
place of the result, and which calls ask for collections depend only on values. -/
theorem collections_see_values (sees : SeesValuesAmong now others shows Vals query A Same)
    (collects : SeesNoMore D (SameStores Vals query)
      (fun pairs _ => Pending.Forall₂ (Atom.Forall₂ pairs)) Same Asked Kinds) :
    SeesValuesAmong (now.besides T V) (others.collecting D) (fun τ => .inl (shows τ)) Vals query
      (SameShown A Kinds) (SameCollecting Same Asked) where
  world before := sees.world (plainly_related before)
  values found := sees.values (plainly found)
  look found := sees.look (plainly found)
  answer stores := sees.answer stores
  renamed := by
    rintro pairs S₁ S₂ g (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩)
      (a' | q' | ⟨n', q'⟩ | ⟨n', q'⟩ | ⟨n', q'⟩) same <;> try exact same.elim
    · exact sees.renamed g same
    all_goals exact same
  later := by
    rintro pairs pairs' more S₁ (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩)
      (a' | q' | ⟨n', q'⟩ | ⟨n', q'⟩ | ⟨n', q'⟩) same <;> try exact same.elim
    · exact sees.later more same
    · exact collects.later more same
    all_goals exact ⟨same.1, collects.later more same.2⟩
  act before stores same := collecting_act collects sees.act before stores same
  stands e before stores same := collecting_stands collects sees.stands e before stores same
  catches e same := collecting_catches sees.catches e same
  ask stores same := collecting_ask sees.ask stores same

/-- The terms that are written in the goals beside Prolog's, with collections among them. `written` are
the terms of what a collection is asked for. -/
def termsCollecting (terms : ∀ T : Type, O T → List Term) (written : Q → List Term) (S₁ : Type) :
    Collecting Q O S₁ → List Term
  | .other a => terms S₁ a
  | .collect q | .gather _ q | .item _ q | .close _ q => written q

omit [DecidableEq Rel] in
/-- **The terms of these goals are known**, if they are known of the other goals and of what a collection
is asked for. -/
theorem collections_write_terms {terms : ∀ T : Type, O T → List Term} {written : Q → List Term}
    (others_written : TermsWritten Same terms)
    (asked : ∀ {pairs : Term → Term → Prop} {q : Q},
      Asked pairs q q ↔ ∀ t ∈ written q, pairs t t) :
    TermsWritten (SameCollecting (Q := Q) Same Asked) (termsCollecting terms written) where
  renamed := by
    rintro S₁ S₂ g (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩)
    · exact others_written.renamed g a
    all_goals rfl
  same_iff := by
    rintro pairs S₁ (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩)
    · exact others_written.same_iff
    · exact asked
    all_goals exact ⟨fun same => asked.mp same.2, fun all => ⟨rfl, asked.mpr all⟩⟩

end Values

/-! ## Calls inside collections may be evaluated -/

section Evaluated

open Mettapedia.Machines.CreditSimulation (GoesOnFor Tariff Attempt WithAccount)

variable {Term Store Rel Op ε ω ω' Q T V W N : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {Vals : TermValues L X} {query : List Term}
  {now : Present L Store Rel Op ε ω} {O : Type → Type} [Scoped O]
  {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε} {shows : Store → ω}
  {D : Gatherings (Pending (Atom Rel Op Term)) O Q T V W Store ε}

omit [DecidableEq Rel] in
theorem plainly_prefix {found found' : List (ω ⊕ Note T V)} (before : found <+: found') :
    plainly found <+: plainly found' := by
  obtain ⟨later, rfl⟩ := before
  exact ⟨plainly later, (List.filterMap_append ..).symm⟩

/-- **An index that agrees with the search agrees with it when there are collections**, too: what is
in force depends on what has been shown besides their notes. -/
theorem IndexAgrees.besides {index : List ω → (k : ℕ) → ClauseIndex L Rel Op k} {bound : ℕ}
    (agrees : IndexAgrees Vals now index bound) (T V : Type) :
    IndexAgrees Vals (now.besides T V) (fun found => index (plainly found)) bound where
  looked found k parts :=
    { now := (agrees.looked (plainly found) k parts).now
      lasting := fun later =>
        (agrees.looked (plainly found) k parts).lasting ⟨_, plainly_prefix later.2⟩ }
  within found k := agrees.within (plainly found) k

variable {A : ω → ω → Prop}
  {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {Asked : (Term → Term → Prop) → Q → Q → Prop} {terms : ∀ T : Type, O T → List Term}
  {written : Q → List Term} {uses : ∀ T : Type, O T → List (Use T)} {look : ω → ω'}
  {Far : Tariff} {rate bound : ℕ} {allowed : N → ℤ → ℕ → Bool}
  {plan : N → Progress ℕ (ω ⊕ Note T V) (Agenda (EitherForm (Pending (Atom Rel Op Term))
    (Collecting Q O)) Store Height) ε → Option (Attempt (Progress ℕ (ω ⊕ Note T V) (Agenda (EitherForm
      (Pending (Atom Rel Op Term)) (Collecting Q O)) Store Height) ε))}
  {learn : N → WithAccount (Progress ℕ (ω ⊕ Note T V) (Agenda (EitherForm (Pending (Atom Rel Op Term))
      (Collecting Q O)) Store Height) ε) → WithAccount (Progress ℕ (ω ⊕ Note T V) (Agenda (EitherForm
        (Pending (Atom Rel Op Term)) (Collecting Q O)) Store Height) ε) → N}
  {b₀ : Agenda (EitherForm (Pending (Atom Rel Op Term)) (Collecting Q O)) Store Unit}

/-- **Every query with collections may be asked with evaluations or without.** A call may be evaluated
wherever it comes, also among the goals of a collection. Nobody can tell, not even somebody who sees
the notes of the collections, and so which answers each of them gets, in which order. In addition to
what `evaluated_among_any_goals` assumes, collections see only the values of terms (`collects`). -/
theorem evaluated_with_collections (sees : SeesValuesAmong now others shows Vals query A Same)
    (collects : SeesNoMore D (SameStores Vals query)
      (fun pairs _ => Pending.Forall₂ (Atom.Forall₂ pairs)) Same Asked Eq)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (known : TermsWritten Same terms)
    (asked : ∀ {pairs : Term → Term → Prop} {q : Q}, Asked pairs q q ↔ ∀ t ∈ written q, pairs t t)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < Far.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < Far.pace)
    (right : ∀ {n y t}, StackInOrder Vals query (termsCollecting terms written) (usesCollecting uses) y →
      plan n y = some t → EvaluationAmong (S := S) Vals (now.besides T V) rate bound y t)
    (start : BranchInOrder Vals query (termsCollecting terms written) b₀) (n₀ : N) (b : ℕ) :
    GoesOnFor
      (stackEvaluating S (now.besides T V) (others.collecting D) (fun τ => .inl (shows τ))
        (Sum.map look id) Far allowed plan learn)
      ((onStack S (now.besides T V) (others.collecting D) fun τ => .inl (shows τ)).watch
        (shownAs (Sum.map look id))) Far.factor b (⟨fromBottom b₀, 0, 0, b⟩, n₀) (fromBottom b₀) := by
  refine evaluated_among_any_goals (collections_see_values sees collects) ?_ ?_
    (collections_write_terms known asked) (collecting_nests nests Pending.uses_rename) positive holds
      enough right start n₀ b
  · rintro (o | (t | ⟨n, v⟩)) (o' | (t' | ⟨n', v'⟩)) related <;> try exact related.elim
    · exact congrArg Sum.inl (agree o o' related)
    · obtain rfl : t = t' := related
      rfl
    · obtain ⟨rfl, rfl⟩ := related
      rfl
  · rintro (o | (t | ⟨n, v⟩))
    · exact same o
    · exact rfl
    · exact ⟨rfl, rfl⟩

end Evaluated

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.collecting_in_prolog
#print axioms ISOProlog.ClausesWithControl.call_gives
#print axioms ISOProlog.ClausesWithControl.calls_give
#print axioms ISOProlog.ClausesWithControl.calls_known
#print axioms ISOProlog.ClausesWithControl.collections_see_values
#print axioms ISOProlog.ClausesWithControl.collections_write_terms
#print axioms ISOProlog.ClausesWithControl.evaluated_with_collections

end Axioms
