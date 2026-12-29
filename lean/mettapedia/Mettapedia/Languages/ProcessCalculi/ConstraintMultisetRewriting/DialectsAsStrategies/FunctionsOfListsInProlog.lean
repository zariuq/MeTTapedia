module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CollectionsInProlog
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.FunctionsOfAllAnswers

/-!
# `findall/3` and then a function of the list, in Prolog

`findall(X, G, L), sum_list(L, S)`: if `L` occurs nowhere else, the list is made only for its sum.
`Step.FunctionsOfAllAnswers` says for any language when the two goals may be replaced by one collection
that comes to the sum. This module says it for Prolog beside any other goals. What is assumed then are
facts about terms.

## What is proved

* **`free_place`**: a variable that nobody else knows can be unified with anything new, and afterwards
  all other terms have the values that they had. So nobody sees the list who does not know its variable.
* `goes_on_related`: related goals in related stores may stand for each other.
* **`another_kind`**: so the kind that is shown when a collection is opened may be another one, if the
  same is done with the answers. A compiler that knows that only a function of the list is wanted may
  say so there.
* `builtins`, `builtins_see_values`: goals that do something to the store at once, like `sum_list/2`.
* **`list_then_function`**: `findall/3` and then a goal that computes a function of the list may be
  replaced by the collection that comes to the function. Nobody can tell the difference, whether the
  search ends or not, whatever the goal writes, and whatever other goals wait or come after.

What is left is a collection of a kind that says that only the function is wanted. By
`collecting_running` a machine may then keep the state of a collector that computes it, and no list. An
error in the function has to wait until the end there, as `sum_list/2` raises it after `findall/3`.

## What is assumed

* The variable of the list occurs in no goal that comes after, in no other branch that waits, and not in
  the query (`hidden`, which `free_place` gives).
* The goal that computes the function does at once what the collection does in the same store
  (`computes`), and asks nothing (`silent`).

All other goals may ask whether anything waits, as a cleanup does: those whose answers are collected, and
those that stand around the two goals or come after them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation (GoesOnFor)
open Search.Commitment

/-! ## A place that nobody else knows -/

section Place

variable {Term Store Op : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {σ : Store} {l : Term} {others : Set Term}

/-- **What is put into a place that nobody else knows, nobody else can see.** `l` may still have any
value, whatever the values of the `others` are. Then a call with the argument `l` enters a clause with
the head `w`, whatever this is; the store says then that `l` is an instance of `w`; and the others have
the values that they had before. -/
theorem free_place {B : ℕ → Type} (free : V.Free σ [l] others) (good : V.Good σ)
    (knows : V.Knows σ l) (known : ∀ t ∈ others, V.Knows σ t) {k : ℕ} (w : L.Tmpl k) (body : B k) :
    ∃ a, enterOne S [l] σ ⟨k, [w], body⟩ = some a ∧
      V.Says σ (S.fresh σ k).1 (fun v f => [w].map (fun p => V.inst p f) = [l].map (V.value v))
        a.store ∧
      V.SameValues σ a.store fun t t' => t = t' ∧ t ∈ others := by
  obtain ⟨accept, reject⟩ := V.says_enter good (args := [l]) (fun a member => by
    obtain rfl := List.mem_singleton.mp member
    exact knows) [w]
  -- in some solution `l` is an instance of `w`, and the others have the values that they had
  have reach : ∀ v ∈ X.solutions σ, ∃ v₁ ∈ X.solutions σ,
      (∀ t ∈ others, V.value v₁ t = V.value v t) ∧
        ∃ f : Fin k → V.Value, [w].map (fun p => V.inst p f) = [l].map (V.value v₁) := by
    intro v member
    obtain ⟨v₁, inside, same, values⟩ := free v member [V.inst w fun _ => V.value v l] rfl
    exact ⟨v₁, inside, same, _, values.symm⟩
  cases unified : unifyAll S (instArgs L [w] (S.fresh σ k).1) [l] (S.fresh σ k).2 with
  | none =>
      obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed good)
      obtain ⟨v₁, inside, -, f, equal⟩ := reach v member
      exact absurd equal (reject unified v₁ inside f)
  | some σ' =>
      have told := accept σ' unified
      refine ⟨⟨k, (S.fresh σ k).1, σ', body⟩, congrArg (Option.map _) unified, told, good,
        told.good, ?_, ?_, fun v member => ?_, fun v member => ⟨v, (told.sound v member).1, ?_⟩⟩
      · rintro t _ ⟨rfl, other⟩
        exact known t other
      · rintro t _ ⟨rfl, other⟩
        exact told.keeps t (known t other)
      · obtain ⟨v₁, inside, same, f, equal⟩ := reach v member
        obtain ⟨v₂, there, alike, -⟩ := told.complete v₁ inside f equal
        refine ⟨v₂, there, ?_⟩
        rintro t _ ⟨rfl, other⟩
        exact (same t other).symm.trans (alike t (known t other)).symm
      · rintro t _ ⟨rfl, -⟩
        rfl

end Place

/-! ## Related goals stand for each other -/

section Goals

variable {G : Type → Type} [Scoped G] {σ ω ω' ε : Type} {L : GoalLanguage G σ ω ε}
  {asks : GoalQuestions G} {I : Type*} [Preorder I] {A : ω → ω → Prop} {Stores : I → σ → σ → Prop}
  {Goals : I → ∀ S : Type, G S → G S → Prop} {look : ω → ω'} {found : List ω}
  {b b' : Agenda G σ (List ℕ)} {u w : List ℕ} {rest : Waiting (Agenda G σ) ω}

/-- **A branch goes on for one that is related to it**, whatever waits besides, and whatever is asked; and
the other one may wait at a node below. -/
theorem goes_on_related (natural : L.Natural) (rel : L.Related A Stores Goals L)
    (questions : asks.Related Stores Goals) (agree : ∀ o o', A o o' → look o = look o')
    (same : ∀ o, A o o)
    (apart : Apart ((u, .inr b) :: rest)) (apart' : Apart ((u, .inr b') :: rest)) (below : u <+: w)
    (alike : Agenda.Related Stores Goals (List ℕ) b b')
    (waiting : ∀ v b, (v, .inr b) ∈ rest → Agenda.Related Stores Goals (List ℕ) b b)
    (raised : Option ε) :
    GoesOnFor ((L.search asks).watch (shownAs look)) ((L.search asks).watch (shownAs look)) 1 0
      ⟨found, (u, .inr b) :: rest, raised⟩ ⟨found, (w, .inr b') :: rest, raised⟩ := by
  refine rel.rules.asked_goesOnFor questions.agenda agree natural.rules natural.rules apart
    (apart'.below below fun _ named => named) ?_
  rw [view_below apart' below found raised]
  exact ⟨List.forall₂_same.mpr fun o _ => same o,
    .cons (.inr (rel.rules.renamed _ alike)) (view_others rel same waiting), rfl⟩

/-- The move of a goal that does something to the store at once, if this comes of it. -/
def atOnce {S : Type} : Except ε (Option σ) → Move (Agenda G σ) ω ε S
  | .ok (some τ) => .next ⟨[], τ⟩
  | .ok none => .split []
  | .error e => .raise e

omit [Scoped G] in
theorem atOnce_right {S : Type} (o : Except ε (Option σ)) :
    Collections.AtOnce (atOnce o : Move (Agenda G σ) ω ε S) o := by
  rcases o with e | _ | τ
  · exact .raises e
  · exact .fails
  · exact .next τ

end Goals

/-! ## Goals that do something at once -/

section Builtins

/-- **A goal that does something to the store at once**, and nothing else. It names no scope. -/
structure Builtin (B S : Type) : Type where
  goal : B

instance (B : Type) : Scoped (Builtin B) where
  rename _ b := ⟨b.goal⟩
  Mentions _ _ := False
  rename_id _ := rfl
  rename_rename _ _ _ := rfl
  mentions_rename mentioned := mentioned.elim
  restrict b _ _ := ⟨⟨b.goal⟩, rfl⟩

variable {G₀ : Type → Type} [Scoped G₀] {B σ ω ε : Type}

/-- **Goals that do something at once, beside a small language.** `does` says what comes of them, and
`named` which calls that the small language does not know are such goals. -/
def builtins (does : B → σ → Except ε (Option σ)) (named : ∀ S : Type, G₀ S → Option B)
    (named_rename : ∀ {S S' : Type} (g : S → S') (a : G₀ S), named S' (rename g a) = named S a) :
    OtherGoals G₀ (Builtin B) σ ω ε where
  act _ _ b τ := atOnce (does b.goal τ)
  stands _ S a e τ :=
    match named S a with
    | some b => .next ⟨[.inr ⟨b⟩], τ⟩
    | none => .raise e
  catches _ _ _ := none
  ask _ _ := none
  act_rename _ _ _ g b τ := by
    change atOnce (does b.goal τ) = (atOnce (does b.goal τ)).rename g
    rcases does b.goal τ with e | _ | τ' <;> rfl
  stands_rename _ _ _ g a e τ := by
    rw [named_rename]
    cases named _ a <;> rfl
  catches_rename _ _ _ := rfl
  ask_rename _ _ := rfl

variable {Term Store Rel Op : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {Vals : TermValues L X} {query : List Term}
  {now : Present L Store Rel Op ε ω} {shows : Store → ω} {A : ω → ω → Prop}
  {does : B → Store → Except ε (Option Store)}
  {named : ∀ S : Type, Pending (Atom Rel Op Term) S → Option B}
  {named_rename : ∀ {S S' : Type} (g : S → S') (a : Pending (Atom Rel Op Term) S),
    named S' (rename g a) = named S a}
  {Same : (Term → Term → Prop) → B → B → Prop}

omit [DecidableEq Rel] in
/-- **They see only the values of terms, if what they do does.** In related stores related goals of this
kind come to related stores (`alike`), and related calls name related goals (`names`). -/
theorem builtins_see_values
    (world : ∀ {found found' : List ω}, List.Forall₂ A found found' →
      now.program found = now.program found' ∧ now.errors found = now.errors found' ∧
        now.look found = now.look found')
    (values : ∀ found, SeesValues Vals query ⟨fun _ => now.program found, fun _ => now.errors found⟩)
    (look : ∀ (found : List ω) {pairs : Term → Term → Prop} {σ σ' : Store},
      Vals.SameValues σ σ' pairs → ∀ (rel : Rel) {args args' : List Term},
        List.Forall₂ pairs args args' →
          ∀ rule, now.look found rel args σ rule = now.look found rel args' σ' rule)
    (answer : ∀ {pairs : Term → Term → Prop} {σ σ' : Store}, SameStores Vals query pairs σ σ' →
      A (shows σ) (shows σ'))
    (later : ∀ {pairs pairs' : Term → Term → Prop}, pairs ≤ pairs' → ∀ {b b' : B},
      Same pairs b b' → Same pairs' b b')
    (alike : ∀ {pairs : Term → Term → Prop} {σ σ' : Store} {b b' : B},
      SameStores Vals query pairs σ σ' → Same pairs b b' →
        SameOutcome (fun τ τ' => ∃ pairs', pairs ≤ pairs' ∧ SameStores Vals query pairs' τ τ')
          (does b σ) (does b' σ'))
    (names : ∀ {pairs : Term → Term → Prop} {T : Type} {p p' : Pending (Atom Rel Op Term) T},
      Pending.Forall₂ (Atom.Forall₂ pairs) p p' → Option.Rel (Same pairs) (named T p) (named T p')) :
    SeesValuesAmong now (builtins does named named_rename) shows Vals query A
      (fun pairs _ b b' => Same pairs b.goal b'.goal) where
  world := world
  values := values
  look := look
  answer := answer
  renamed _ _ _ same := same
  later more _ _ _ same := later more same
  act := by
    intro _ _ pairs T b b' σ σ' _ stores same
    have outcome := alike stores same
    change Move.Related _ _ (atOnce (does b.goal σ)) (atOnce (does b'.goal σ'))
    generalize does b.goal σ = one at outcome ⊢
    generalize does b'.goal σ' = other at outcome ⊢
    cases outcome with
    | error e => exact .raise
    | none => exact .split .nil
    | some both =>
        obtain ⟨pairs', more, stores'⟩ := both
        exact .next ⟨pairs', more, stores', .nil⟩
  stands := by
    intro _ _ pairs T p p' σ σ' e _ stores same
    have both := names same
    simp only [builtins]
    generalize named T p = one at both ⊢
    generalize named T p' = other at both ⊢
    cases both with
    | none => exact .raise
    | some same => exact .next ⟨pairs, le_rfl, stores, .cons same .nil⟩
  catches _ _ := .none
  ask _ _ := .none

end Builtins

/-! ## The rule -/

section Rule

variable {Term Store Rel Op ε ω ω' Q T V W : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {Vals : TermValues L X} {query : List Term}
  {now : Present L Store Rel Op ε ω} {O : Type → Type} [Scoped O]
  {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε} {shows : Store → ω}
  {D : Gatherings (Pending (Atom Rel Op Term)) O Q T V W Store ε} {A : ω → ω → Prop}
  {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {Asked : (Term → Term → Prop) → Q → Q → Prop} {Kinds : T → T → Prop} {look : ω ⊕ Note T V → ω'}
  {found : List (ω ⊕ Note T V)} {q q' : Q} {σ : Store} {u : List ℕ}
  {b : EitherForm (Pending (Atom Rel Op Term)) (Collecting Q O) (List ℕ)}
  {K : List (EitherForm (Pending (Atom Rel Op Term)) (Collecting Q O) (List ℕ))}
  {rest : Waiting (Agenda (EitherForm (Pending (Atom Rel Op Term)) (Collecting Q O)) Store)
    (ω ⊕ Note T V)}

omit [DecidableEq Rel] [Scoped O] in
theorem sameShown_self (same : ∀ o, A o o) (kindly : ∀ t, Kinds t t) (o : ω ⊕ Note T V) :
    SameShown A Kinds o o := by
  rcases o with o | (t | ⟨n, v⟩)
  · exact same o
  · exact kindly t
  · exact ⟨rfl, rfl⟩

/-- **One collection may be asked for in the place of a related one.** It may be of another kind, if the
same is done with the answers (`SeesNoMore.collector`), and then only this kind is shown
otherwise. -/
theorem another_kind (sees : SeesValuesAmong now others shows Vals query A Same)
    (collects : SeesNoMore D (SameStores Vals query)
      (fun pairs _ => Pending.Forall₂ (Atom.Forall₂ pairs)) Same Asked Kinds)
    (agree : ∀ o o', SameShown A Kinds o o' → look o = look o') (same : ∀ o, A o o)
    (kindly : ∀ t, Kinds t t)
    (apart : Apart ((u, .inr ⟨.inr (.collect q) :: K, σ⟩) :: rest))
    {pairs : Term → Term → Prop} (stores : SameStores Vals query pairs σ σ)
    (asked : Asked pairs q q')
    (goals : ∀ a ∈ K, SameGoals (SameCollecting Same Asked) pairs (List ℕ) a a)
    (waiting : ∀ v b, (v, .inr b) ∈ rest →
      Agenda.Related (SameStores Vals query) (SameGoals (SameCollecting Same Asked)) (List ℕ) b b)
    (raised : Option ε) :
    GoesOnFor
      (((prologCollecting S now others shows D).search (others.collecting D).questions).watch
        (shownAs look))
      (((prologCollecting S now others shows D).search (others.collecting D).questions).watch
        (shownAs look)) 1 0
      ⟨found, (u, .inr ⟨.inr (.collect q) :: K, σ⟩) :: rest, raised⟩
      ⟨found, (u, .inr ⟨.inr (.collect q') :: K, σ⟩) :: rest, raised⟩ := by
  have names : ∀ s, Mentions (⟨.inr (.collect q') :: K, σ⟩ : Agenda (EitherForm
      (Pending (Atom Rel Op Term)) (Collecting Q O)) Store (List ℕ)) s →
        Mentions (⟨.inr (.collect q) :: K, σ⟩ : Agenda (EitherForm
          (Pending (Atom Rel Op Term)) (Collecting Q O)) Store (List ℕ)) s := by
    rintro s ⟨a, member, named⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact named.elim
    · exact ⟨a, List.mem_cons_of_mem _ member, named⟩
  exact goes_on_related (collecting_naturally S now others shows D)
    (prologAmong_related (S := S) (collections_see_values sees collects))
      (prologAmong_questions (collections_see_values sees collects)) agree
      (sameShown_self same kindly) apart (apart.below List.prefix_rfl names) List.prefix_rfl
        ⟨pairs, stores, .cons asked (List.forall₂_same.mpr goals)⟩ waiting raised

/-- **`findall/3` and then a function of the list may be replaced by one collection**, and nobody can
tell. `q` asks for the list, and `b` is the goal that computes the function; `q'` asks for the value of
the function. Both are of one kind, read the same of an answer, and have the same goal; and no answer
raises an error.

* `list`: the list `xs` fits into its place, and the store is `after xs` then.
* `hidden`: there all terms have the values that they had before, but for those that mention the place;
  what is `known` does not.
* `computes`: `b` does at once what the collection `q'` does in this store.
* `asked`, `goals`, `waiting`: `q'`, the goals after it, and whatever else waits, do not mention the
  place.
* `holds`: whoever catches an error does so in a scope that holds the two goals.

The one collection makes no more steps. Whether the search ends does not matter, nor what the goal
writes, nor whether the function raises an error: this comes at the end in both. -/
theorem list_then_function (sees : SeesValuesAmong now others shows Vals query A Same)
    (collects : SeesNoMore D (SameStores Vals query)
      (fun pairs _ => Pending.Forall₂ (Atom.Forall₂ pairs)) Same Asked Kinds)
    (agree : ∀ o o', SameShown A Kinds o o' → look o = look o') (same : ∀ o, A o o)
    (kindly : ∀ t, Kinds t t) (kind : D.kind q' = D.kind q) (value : D.value q' = D.value q)
    (body : D.body q' = D.body q) (calm : ∀ xs, (D.collector (D.kind q)).raises xs = none)
    (apart : Apart ((u, .inr ⟨.inr (.collect q') :: K, σ⟩) :: rest))
    (passes : ∀ e, (prologCollecting S now others shows D).catches (List ℕ) e b = none)
    (silent : (others.collecting D).questions.ask (List ℕ) b = none)
    (holds : ∀ e s b', (prologCollecting S now others shows D).unwind e K = some (s, b') → s <+: u)
    {known : Term → Prop} {after : List V → Store}
    (list : ∀ xs, (D.collections ω).comesTo q xs σ = .ok (some (after xs)))
    (hidden : ∀ xs, SameStores Vals query (fun t t' => t = t' ∧ known t) σ (after xs))
    (computes : ∀ found' xs, Collections.AtOnce
      ((prologCollecting S now others shows D).act found' (List ℕ) b (after xs))
        ((D.collections ω).comesTo q' xs (after xs)))
    (asked : Asked (fun t t' => t = t' ∧ known t) q' q')
    (goals : ∀ a ∈ K,
      SameGoals (SameCollecting Same Asked) (fun t t' => t = t' ∧ known t) (List ℕ) a a)
    (waiting : ∀ v b, (v, .inr b) ∈ rest →
      Agenda.Related (SameStores Vals query) (SameGoals (SameCollecting Same Asked)) (List ℕ) b b)
    (raised : Option ε) :
    GoesOnFor
      (((prologCollecting S now others shows D).search (others.collecting D).questions).watch
        (shownAs look))
      (((prologCollecting S now others shows D).search (others.collecting D).questions).watch
        (shownAs look)) 1 0
      ⟨found, (u, .inr ⟨.inr (.collect q') :: K, σ⟩) :: rest, raised⟩
      ⟨found, (u, .inr ⟨.inr (.collect q) :: b :: K, σ⟩) :: rest, raised⟩ := by
  have natural := collecting_naturally S now others shows D
  have rel := prologAmong_related (S := S) (collections_see_values sees collects)
  have bodies : (D.collections ω).body q' = (D.collections ω).body q := by
    change (fun τ S s => (D.body q' τ S s).map _) = fun τ S s => (D.body q τ S s).map _
    rw [body]
  refine Collections.In.function_of_list (shownAs look) (collecting_in_prolog S now others shows D)
    natural (apart_cons.mp apart).1 kind value bodies calm passes silent holds (τ₁ := after)
      (outcome := fun xs => (D.collections ω).comesTo q' xs (after xs)) list computes
        fun log xs => ?_
  have outcome := comesTo_related (ω := ω) collects (hidden xs) asked xs
  generalize (D.collections ω).comesTo q' xs σ = one at outcome ⊢
  generalize (D.collections ω).comesTo q' xs (after xs) = other at outcome ⊢
  cases outcome with
  | error e => rfl
  | none => trivial
  | some both =>
      obtain ⟨pairs, more, stores⟩ := both
      intro w below
      have down : u <+: u ++ [1] ++ [1] := List.append_assoc u [1] [1] ▸ List.prefix_append u [1, 1]
      have fewer : ∀ (τ : Store) (s : List ℕ), Mentions (⟨K, τ⟩ : Agenda (EitherForm
          (Pending (Atom Rel Op Term)) (Collecting Q O)) Store (List ℕ)) s →
            Mentions (⟨.inr (.collect q') :: K, σ⟩ : Agenda (EitherForm
              (Pending (Atom Rel Op Term)) (Collecting Q O)) Store (List ℕ)) s := by
        rintro τ s ⟨a, member, named⟩
        exact ⟨a, List.mem_cons_of_mem _ member, named⟩
      exact goes_on_related natural rel
        (prologAmong_questions (collections_see_values sees collects)) agree
        (sameShown_self same kindly)
        (apart.below down (fewer _)) (apart.below down (fewer _)) below
          ⟨pairs, stores, List.forall₂_same.mpr fun a member => rel.later more (goals a member)⟩
            waiting raised

end Rule

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.free_place
#print axioms ISOProlog.ClausesWithControl.goes_on_related
#print axioms ISOProlog.ClausesWithControl.builtins_see_values
#print axioms ISOProlog.ClausesWithControl.another_kind
#print axioms ISOProlog.ClausesWithControl.list_then_function

end Axioms
