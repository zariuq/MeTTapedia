module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAmongAnyGoals
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsOfTerms

/-!
# Calls evaluated beside a search with any other goals, on a stack

`EvaluationsOnCredit` puts evaluations beside a search over the tree in which all goals are Prolog's.
Programs have other goals besides: they write, add and remove clauses, set flags, catch errors, run a
goal with a cleanup, and ask whether anything waits. And the search is carried out with a stack of the
branches that wait, where such a question is whether the stack is higher than it was at some moment.
This module says the same of these. The other goals may stand in the query and in every clause; an
evaluation that comes to one of them declines.

## What is proved

* `StackInOrder`: what holds of every state that the search on a stack comes to, from any query.
  `stack_keeps`: every step keeps it, whatever the other goals do.
* **`Evaluates.only_on_a_stack`**: at any moment a call may be evaluated for its only answer. If the
  evaluation says that the search would have left something (its mark), a goal that fails takes the
  place of the call, and the search goes on above it; if not, it goes on in the place of the call. The
  same is shown in the same order and number, and the end is the same, whatever the other goals do and
  whatever they ask. The new state is in order again, so the next call may be evaluated, too.
* `Evaluates.first_on_a_stack`: if a commitment to a scope that holds the call comes next, its first
  answer is enough, and there is no mark to look at.
* `Evaluates.none_on_a_stack`: a call without an answer. `Begun.still_on_a_stack`: an evaluation that
  has not ended yet has not got through more than the search has to do.
* **`evaluations_among_any_goals`**: the search that makes such evaluations as it likes, and gives one
  up when more is copied than the account holds, shows the same in the same order and number and has the
  same end as the search without them. **`evaluated_among_any_goals`**: so it is with every query.
  `evaluated_among_any_goals_ends`, `evaluated_among_any_goals_shows`: it is not slower than by the
  factor of the tariff, and by what the account holds in the beginning.
* `tryOnStack_right`: what the evaluator reports for the next call is right in this sense, whatever is
  proposed, if the call is read in the right way, and if the clauses that it tries are those that the
  search makes alternatives for.

## What is assumed

Of the other goals: scopes are only names to them (`OtherGoals`); they see only the values of terms
(`SeesValuesAmong`, `TermsWritten`); they commit to no scope that is no longer there (`OtherGoals.Nests`).
Of the evaluations: the clauses that are tried are just those that the look of the search lets through,
and primitives and tests raise the same errors at every later moment (`EvaluableAmong`). The program
may change at any moment.

## What is not covered

Goals that see more than the values of terms, such as the names or the ages of variables, or that
change a term that others have (`nb_setarg/3`). Questions about anything but the presence of
alternatives, such as their number.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation
  (Machine Simulates GoesOnFor Tariff Attempt WithAccount Covers remembering_simulates_self)
open Search.Commitment

/-! ## Branches that are in order -/

section InOrder

variable {Term Store Rel Op : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {query : List Term} {O : Type → Type} [Scoped O]
  {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop} {terms : ∀ T : Type, O T → List Term}
  {T T' : Type}

variable (Same terms) in
/-- **The terms that are written in the goals of the other kind.** Such a goal is related to itself if
its terms are, one by one, and no name of a scope is a term. -/
structure TermsWritten : Prop where
  renamed : ∀ {T T' : Type} (g : T → T') (a : O T), terms T' (rename g a) = terms T a
  same_iff : ∀ {pairs : Term → Term → Prop} {T : Type} {a : O T},
    Same pairs T a a ↔ ∀ t ∈ terms T a, pairs t t

variable (terms) in
/-- The terms that are written in a goal of either kind. -/
def termsAmong (T : Type) : EitherForm (Pending (Atom Rel Op Term)) O T → List Term
  | .inl p => p.terms
  | .inr a => terms T a

theorem TermsWritten.goal_iff (written : TermsWritten Same terms) {pairs : Term → Term → Prop}
    {a : EitherForm (Pending (Atom Rel Op Term)) O T} :
    SameGoals Same pairs T a a ↔ ∀ t ∈ termsAmong terms T a, pairs t t := by
  rcases a with p | a
  · exact Pending.forall₂_same
  · exact written.same_iff

theorem TermsWritten.goal_renamed (written : TermsWritten Same terms) (g : T → T')
    (a : EitherForm (Pending (Atom Rel Op Term)) O T) :
    termsAmong terms T' (rename g a) = termsAmong terms T a := by
  rcases a with p | a
  · exact Pending.terms_rename g p
  · exact written.renamed g a

variable (V query terms) in
/-- **A branch that is in order**: its store is good, and knows the query and all terms of its
goals. -/
structure BranchInOrder (b : Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store T) : Prop where
  good : V.Good b.store
  asked : ∀ t ∈ query, V.Knows b.store t
  knows : ∀ a ∈ b.goals, ∀ t ∈ termsAmong terms T a, V.Knows b.store t

variable {b : Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store T}

/-- To be in order is to be related to oneself. -/
theorem TermsWritten.related_iff (written : TermsWritten Same terms) :
    Agenda.Related (SameStores V query) (SameGoals Same) T b b ↔
      BranchInOrder V query terms b := by
  constructor
  · rintro ⟨pairs, stores, goals⟩
    exact ⟨stores.values.good, fun t member => stores.values.known (stores.asked t member),
      fun a inside t member => stores.values.known
        (written.goal_iff.mp (List.forall₂_same.mp goals a inside) t member)⟩
  · rintro ⟨good, asked, knows⟩
    exact ⟨fun t t' => t = t' ∧ V.Knows b.store t,
      ⟨.refl good, fun t member => ⟨rfl, asked t member⟩⟩, List.forall₂_same.mpr fun a inside =>
        written.goal_iff.mpr fun t member => ⟨rfl, knows a inside t member⟩⟩

theorem TermsWritten.inOrder_iff (written : TermsWritten Same terms) (g : T → T') :
    BranchInOrder V query terms (rename g b) ↔ BranchInOrder V query terms b := by
  constructor
  · rintro ⟨good, asked, knows⟩
    refine ⟨good, asked, fun a inside t member =>
      knows (rename g a) (List.mem_map_of_mem inside) t ?_⟩
    rwa [written.goal_renamed]
  · rintro ⟨good, asked, knows⟩
    refine ⟨good, asked, fun a inside t member => ?_⟩
    obtain ⟨a₀, there, rfl⟩ := List.mem_map.mp inside
    rw [written.goal_renamed] at member
    exact knows a₀ there t member

variable {a : EitherForm (Pending (Atom Rel Op Term)) O T}
  {K K' : List (EitherForm (Pending (Atom Rel Op Term)) O T)} {σ σ' : Store}

omit [Scoped O] in
/-- The branch goes on with some of its goals in a store that knows what the old one knew. -/
theorem BranchInOrder.later (first : BranchInOrder V query terms ⟨K, σ⟩) (fewer : K' ⊆ K)
    (good : V.Good σ') (keeps : ∀ t, V.Knows σ t → V.Knows σ' t) :
    BranchInOrder V query terms ⟨K', σ'⟩ :=
  ⟨good, fun t member => keeps t (first.asked t member),
    fun a inside t member => keeps t (first.knows a (fewer inside) t member)⟩

omit [Scoped O] in
/-- A goal that fails has no terms. -/
theorem BranchInOrder.fails (first : BranchInOrder V query terms ⟨a :: K, σ⟩) :
    BranchInOrder V query terms ⟨.inl .fail :: K, σ⟩ :=
  ⟨first.good, first.asked, fun a' inside t member => by
    rcases List.mem_cons.mp inside with rfl | inside
    · exact (List.not_mem_nil member).elim
    · exact first.knows a' (List.mem_cons_of_mem _ inside) t member⟩

end InOrder

/-! ## The search on a stack -/

section Stack

variable {Term Store Rel Op ε ω ω' Ω : Type} {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {O : Type → Type} [Scoped O] {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {terms : ∀ T : Type, O T → List Term} {uses : ∀ T : Type, O T → List (Use T)}

variable (V query terms uses) in
/-- **A state of the search on a stack that is in order**: the scopes are nested, all that waits is in
order, and the search over the tree knows a state that looks the same, in which all is in order, too.
The tree is only there to say what holds; no machine has to know it. -/
structure StackInOrder
    (y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε) :
    Prop where
  stacked : Stacked (fun j b => Nested j (b.goals.flatMap
    (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses Height))) y.pending
  inOrder : ∀ v b, (v, .inr b) ∈ y.pending → BranchInOrder V query terms b
  tree : ∃ x : Progress (List ℕ) ω
      (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store (List ℕ)) ε,
    Apart x.pending ∧ addresses.view x = heights.view y ∧
      ∀ v b, (v, .inr b) ∈ x.pending → BranchInOrder V query terms b

variable [DecidableEq Rel] {now : Present L Store Rel Op ε ω}
  {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε} {shows : Store → ω}
  {A : ω → ω → Prop} {look : ω → ω'}

variable (S now others shows) in
/-- **The search on a stack**, where the other goals ask whether the stack is higher than it was at some
moment. -/
abbrev onStack : Machine
    (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε)
      (List ω × Option ε) :=
  askingMachine heights (others.questions.agenda Store) (prologAmong S now others shows).rules

/-- **Every query begins in order**, if its store is good and knows its terms. -/
theorem fromBottom_inOrder (now : Present L Store Rel Op ε ω) (shows : Store → ω)
    (nests : others.Nests (fun _ => Pending.uses) uses) (written : TermsWritten Same terms)
    {b₀ : Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Unit}
    (start : BranchInOrder V query terms b₀) :
    StackInOrder V query terms uses (fromBottom (ω := ω) (ε := ε) b₀) where
  stacked := fromBottom_stacked (L := prologAmong S now others shows)
    (nests.language fun _ => prologLanguage_nests _) b₀
  inOrder v b member := by
    obtain ⟨-, same⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    obtain rfl := Sum.inr.inj same
    exact (written.inOrder_iff _).mpr start
  tree := ⟨fromRoot b₀, fromRoot_apart b₀, fromRoot_view b₀, fun v b member => by
    obtain ⟨-, same⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    obtain rfl := Sum.inr.inj same
    exact (written.inOrder_iff _).mpr start⟩

/-- **Every step keeps a state in order**, whatever the other goals do and whatever they ask. -/
theorem stack_keeps (sees : SeesValuesAmong now others shows V query A Same) (same : ∀ o, A o o)
    (written : TermsWritten Same terms) (nests : others.Nests (fun _ => Pending.uses) uses) :
    (onStack S now others shows).Keeps (StackInOrder V query terms uses) := by
  rintro y y' ⟨stacked, inOrder, x, apart, looks, tidy⟩ one
  have natural := prologAmong_natural S now others shows
  have nested : (prologAmong S now others shows).Nests
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses) :=
    nests.language fun _ => prologLanguage_nests _
  have related := (prologAmong_related (S := S) sees).rules
  have asked : others.questions.Related (SameStores V query)
      (SameGoals (Rel := Rel) (Op := Op) Same) := by
    intro i τ τ' a a' stores same
    exact prologAmong_questions sees stores same
  have questions : RelatedQuestions (Agenda.Related (SameStores V query) (SameGoals Same))
      (others.questions.agenda Store) (others.questions.agenda Store) := by
    intro b b' same
    exact asked.agenda same
  have rename_iff : ∀ {T T' : Type} (g : T → T')
      (b : Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store T),
      Agenda.Related (SameStores V query) (SameGoals Same) T' (rename g b) (rename g b) ↔
        Agenda.Related (SameStores V query) (SameGoals Same) T b b := fun g b =>
    written.related_iff.trans ((written.inOrder_iff g).trans written.related_iff.symm)
  obtain ⟨x', -, ⟨apart', tidy'⟩, ⟨stacked', inOrder'⟩, looks'⟩ := asking_alike (n := 1)
    (asks := others.questions.agenda Store) addresses_lawful heights_lawful natural.rules
    (Good := fun c => Apart c.pending ∧ ∀ v b, (v, .inr b) ∈ c.pending →
      Agenda.Related (SameStores V query) (SameGoals Same) (List ℕ) b b)
    (Good' := fun c => Stacked (fun j b => Nested j (b.goals.flatMap
        (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses Height))) c.pending ∧
      ∀ v b, (v, .inr b) ∈ c.pending →
        Agenda.Related (SameStores V query) (SameGoals Same) Height b b)
    (fun c good => (addresses_keep natural.rules).fits c good.1)
    (fun c good => (heights_keep nested.rules_nesting).fits c good.1)
    (fun c good => ⟨askingStep_apart natural.rules good.1,
      related.asking_kept questions same rename_iff natural.rules addresses good.2⟩)
    (fun c good => ⟨askingStep_stacked nested.rules_nesting
      (fun inside asked => GoalQuestions.Nests.agenda nests.questions inside asked) good.1,
        related.asking_kept questions same rename_iff natural.rules heights good.2⟩)
    ⟨apart, fun v b member => written.related_iff.mpr (tidy v b member)⟩
    ⟨stacked, fun v b member => written.related_iff.mpr (inOrder v b member)⟩ looks
    ((Machine.run_one ..).trans one)
  exact ⟨stacked', fun v b member => written.related_iff.mp (inOrder' v b member), x', apart', looks',
    fun v b member => written.related_iff.mp (tidy' v b member)⟩

/-! ### Where the one search has a call before it, the other has the same -/

omit [DecidableEq Rel] in
theorem looks_like_call {T S₀ T₁ S₁ : Type} {N : Naming T S₀} {N' : Naming T₁ S₁}
    {a : Atom Rel Op Term} {σ : Store} {found : List ω} {raised : Option ε} {t : T₁}
    {K : List (EitherForm (Pending (Atom Rel Op Term)) O S₁)}
    {rest : List (T₁ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store S₁))}
    {x : Progress T ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store S₀) ε}
    (looks : N.view x = N'.view ⟨found, (t, .inr ⟨.inl (.atom a) :: K, σ⟩) :: rest, raised⟩) :
    ∃ u K₀ rest₀, x = ⟨found, (u, .inr ⟨.inl (.atom a) :: K₀, σ⟩) :: rest₀, raised⟩ ∧
      K₀.map (rename (N.cover u (rest₀.map Prod.fst))) =
        K.map (rename (N'.cover t (rest.map Prod.fst))) ∧
        N.viewPending rest₀ = N'.viewPending rest := by
  obtain ⟨found', pending, raised'⟩ := x
  obtain ⟨rfl, waits, rfl⟩ := Seen.mk.inj looks
  rcases pending with _ | ⟨⟨u, o | ⟨goals, τ⟩⟩, rest₀⟩
  · cases waits
  · cases (List.cons.inj waits).1
  · obtain ⟨sameGoals, rfl⟩ := Agenda.mk.inj (Sum.inr.inj (List.cons.inj waits).1)
    rcases goals with _ | ⟨p | o, K₀⟩
    · cases sameGoals
    · have first := Sum.inl.inj (List.cons.inj sameGoals).1
      cases p with
      | atom a' =>
          obtain rfl := Pending.atom.inj first
          exact ⟨u, K₀, rest₀, rfl, (List.cons.inj sameGoals).2, (List.cons.inj waits).2⟩
      | _ => cases first
    · cases (List.cons.inj sameGoals).1

omit [DecidableEq Rel] in
/-- And the same commitment, to a scope that holds the one call if its partner holds the other. -/
theorem looks_like_commitment {T S₀ T₁ S₁ : Type} {N : Naming T S₀} {N' : Naming T₁ S₁} {t : T}
    {t' : T₁} {below : List T} {below' : List T₁} {s' : S₁}
    {K₀ : List (EitherForm (Pending (Atom Rel Op Term)) O S₀)}
    {K : List (EitherForm (Pending (Atom Rel Op Term)) O S₁)}
    (looks : K₀.map (rename (N.cover t below)) =
      ((.inl (.commit s') : EitherForm (Pending (Atom Rel Op Term)) O S₁) :: K).map
        (rename (N'.cover t' below'))) :
    ∃ s K₁, K₀ = .inl (.commit s) :: K₁ ∧ N.covers s t = N'.covers s' t' := by
  rcases K₀ with _ | ⟨p | o, K₁⟩
  · cases looks
  · have first := Sum.inl.inj (List.cons.inj looks).1
    cases p with
    | commit s =>
        have scopes := Pending.commit.inj first
        exact ⟨s, K₁, rfl, congrArg Prod.fst scopes⟩
    | _ => cases first
  · cases (List.cons.inj looks).1

/-- The scope to which a goal commits, if it is a commitment. -/
def commitsTo (T : Type) : EitherForm (Pending (Atom Rel Op Term)) O T → Option T
  | .inl (.commit s) => some s
  | _ => none

omit [DecidableEq Rel] in
theorem commitsTo_rename {S₀ T : Type} (g : S₀ → T)
    (a : EitherForm (Pending (Atom Rel Op Term)) O S₀) :
    commitsTo T (rename g a) = (commitsTo S₀ a).map g := by
  rcases a with p | a
  · cases p <;> rfl
  · rfl

omit [DecidableEq Rel] [Scoped O] in
/-- After a commitment the scopes are nested for the goals that come after it. -/
theorem commitsTo_nested {j : ℕ} {a : EitherForm (Pending (Atom Rel Op Term)) O Height} {s : Height}
    {rest : List (Use Height)} (here : commitsTo Height a = some s)
    (nested : Nested j (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses Height a ++ rest)) :
    Nested (heights.kept j s) rest := by
  rcases a with p | a
  · cases p with
    | commit s' =>
        obtain rfl := Option.some.inj here
        exact nested.2
    | _ => cases here
  · cases here

end Stack

/-! ## What may come of an evaluation -/

section Outcomes

variable {Term Store Rel Op ε ω ω' Ω : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {O : Type → Type} [Scoped O] {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {terms : ∀ T : Type, O T → List Term} {uses : ∀ T : Type, O T → List (Use T)}
  {now : Present L Store Rel Op ε ω} {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε}
  {shows : Store → ω} {A : ω → ω → Prop} {look : ω → ω'} {D : Set Ω} {world : X.Valuation → Ω}
  {tries : ClausesTried Rel Ω V} {c b : Bool} {m n : ℕ} {d : Demand} {rel : Rel}
  {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))} {out : List (Ω → V.Value)}
  {args : List Term} {σ σ' : Store} {found : List ω} {j : ℕ} {s : Height}
  {K : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
  {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
  {raised : Option ε}

omit [DecidableEq Rel] [Scoped O] in
/-- What holds of the answer, of the branch that fails and of all that waits besides, holds of all
branches after the answer. -/
theorem all_after_answer {T B : Type} {t₀ t₁ t₂ : T} {waits : Bool} {goes fails : B}
    {rest : List (T × (ω ⊕ B))} {P : B → Prop} (first : P goes) (second : P fails)
    (others : ∀ v b, (v, .inr b) ∈ rest → P b) :
    ∀ v b, (v, .inr b) ∈ (cond waits [(t₀, .inr goes), (t₁, .inr fails)] [(t₂, .inr goes)] ++ rest :
      List (T × (ω ⊕ B))) → P b := by
  intro v b member
  rcases List.mem_append.mp member with member | member
  · cases waits with
    | false =>
        obtain ⟨-, same⟩ := Prod.mk.inj (List.mem_singleton.mp member)
        exact Sum.inr.inj same ▸ first
    | true =>
        rcases List.mem_cons.mp member with same | member
        · obtain ⟨-, same⟩ := Prod.mk.inj same
          exact Sum.inr.inj same ▸ first
        · obtain ⟨-, same⟩ := Prod.mk.inj (List.mem_singleton.mp member)
          exact Sum.inr.inj same ▸ second
  · exact others v b member

/-- **On a stack a call may be evaluated for its only answer, and nobody can tell.** The call comes
next, with `j` places below it, in a state that is in order. What the other goals have done until then,
and will do, does not matter.

The evaluation is that of the program in force now (`eval`), and tries just the clauses that the look
of the search lets through (`looked`). It has found the only answer, and `σ'` is a store with the
results. If the mark `b` is set, a goal that fails takes the place of the call, and the search goes on
above it; if not, it goes on in the place of the call. The same is shown in the same order and number,
and the end is the same, however often other goals ask whether the stack is higher than it was at some
moment. At least `n + 1` steps are saved, and the new state is in order. -/
theorem Evaluates.only_on_a_stack (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses)
    (steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
      (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) (tried : tries rel as rules)
    (eval : Evaluates V D (now.errors found) tries c m n b (.clauses .only rules as (some out)))
    (known : (now.errors found).unknown rel = none) (called : Called V D world σ args as)
    (returned : Returned V world σ args out σ')
    (inOrder : StackInOrder V query terms uses
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩) :
    ((onStack S now others shows).watch (shownAs look)).Saves (n + 1)
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩
        ⟨found, answerOn j b ⟨K, σ'⟩ ⟨.inl .fail :: K, σ⟩ ++ rest, raised⟩ ∧
      StackInOrder V query terms uses
        ⟨found, answerOn j b ⟨K, σ'⟩ ⟨.inl .fail :: K, σ⟩ ++ rest, raised⟩ := by
  obtain ⟨stacked, here, x, apart, looks, tidy⟩ := inOrder
  obtain ⟨u, K₀, rest₀, rfl, -, -⟩ := looks_like_call looks
  have nested : (prologAmong S now others shows).Nests
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses) :=
    nests.language fun _ => prologLanguage_nests _
  have first := tidy u _ (List.mem_cons_self ..)
  have mine := here j _ (List.mem_cons_self ..)
  have besides : ∀ v b, (v, .inr b) ∈ rest₀ → BranchInOrder V query terms b := fun v b member =>
    tidy v b (List.mem_cons_of_mem _ member)
  have closed : ∀ {S T : Type} (g : S → T),
      rename (B := EitherForm (Pending (Atom Rel Op Term)) O) g (.inl .fail) = .inl .fail :=
    fun _ => rfl
  obtain ⟨apart', stacked', looks'⟩ := answer_looks (f := fun _ => .inl .fail) closed nested
    (fun _ => rfl) b σ' apart stacked looks
  refine ⟨GoalLanguage.answer_on_a_stack (f := fun _ => .inl .fail) closed
    (prologAmong_natural S now others shows) nested nests.questions (fun _ => rfl) look apart stacked
      looks (eval.among_any_goals sees agree same steady looked tried known called apart returned
        first.asked (fun a member => written.goal_iff.mpr fun t inside =>
          ⟨rfl, first.knows a (List.mem_cons_of_mem _ member) t inside⟩)
            (fun v b member => written.related_iff.mpr (besides v b member)) raised), stacked', ?_, _,
              apart', looks', ?_⟩
  · exact all_after_answer (mine.later (List.subset_cons_self ..) returned.good returned.keeps)
      mine.fails fun v b member => here v b (List.mem_cons_of_mem _ member)
  · exact all_after_answer (first.later (List.subset_cons_self ..) returned.good returned.keeps)
      first.fails besides

/-- **A call of which only the first answer counts**, on a stack: a commitment to a scope that holds the
call comes next (`within`). It is made at once, and takes away whatever the call would have left. So
there is no mark to look at. -/
theorem Evaluates.first_on_a_stack (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (within : heights.covers s j = true)
    (steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
      (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) (tried : tries rel as rules)
    (eval : Evaluates V D (now.errors found) tries c m n b (.clauses .first rules as (some out)))
    (known : (now.errors found).unknown rel = none) (called : Called V D world σ args as)
    (returned : Returned V world σ args out σ')
    (inOrder : StackInOrder V query terms uses
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: .inl (.commit s) :: K, σ⟩) :: rest,
        raised⟩) :
    ((onStack S now others shows).watch (shownAs look)).Saves (n + 2)
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: .inl (.commit s) :: K, σ⟩) :: rest, raised⟩
        ⟨found, (heights.kept j s, .inr ⟨K, σ'⟩) :: rest.filter fun e => !heights.covers s e.1,
          raised⟩ ∧
      StackInOrder V query terms uses
        ⟨found, (heights.kept j s, .inr ⟨K, σ'⟩) :: rest.filter fun e => !heights.covers s e.1,
          raised⟩ := by
  obtain ⟨stacked, here, x, apart, looks, tidy⟩ := inOrder
  obtain ⟨u, K₀, rest₀, rfl, sameGoals, -⟩ := looks_like_call looks
  obtain ⟨s₀, K₁, rfl, covers⟩ := looks_like_commitment sameGoals
  have holds : s₀ <+: u := by
    rw [within] at covers
    exact of_decide_eq_true covers
  have natural := prologAmong_natural S now others shows
  have nested : (prologAmong S now others shows).Nests
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses) :=
    nests.language fun _ => prologLanguage_nests _
  have first := tidy u _ (List.mem_cons_self ..)
  have mine := here j _ (List.mem_cons_self ..)
  have besides : ∀ v b, (v, .inr b) ∈ rest₀ → BranchInOrder V query terms b := fun v b member =>
    tidy v b (List.mem_cons_of_mem _ member)
  have fewer : ∀ {T : Type} {a c : EitherForm (Pending (Atom Rel Op Term)) O T}
      {K : List (EitherForm (Pending (Atom Rel Op Term)) O T)}, K ⊆ a :: c :: K := by
    intro T a c K x member
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
  obtain ⟨apart', stacked', looks'⟩ := commitment_looks (scope := commitsTo) commitsTo_rename nested
    commitsTo_nested σ' rfl rfl apart stacked looks
  have stores : ∀ {τ τ' : Store}, V.SameValues τ τ' (fun t t' => t = t' ∧ V.Knows σ t) →
      SameStores V query (fun t t' => t = t' ∧ V.Knows σ t) τ τ' := fun values =>
    ⟨values, fun q member => ⟨rfl, first.asked q member⟩⟩
  have saves := eval.first_among_others (goal := firstForm) (shows := shows)
    (moments := fun later : {found' // found <+: found'} => now.atomics S later) holds natural
    (prologAmong_related sees) (prologAmong_questions sees) agree same
    (others.part (parts := fun found => moment (now.atomics S found)) (f := shows) (answer := shows)
      (fun _ _ _ _ => rfl) found) (now.does steady looked) tried known called apart
    (fun σ₁ returned₁ => ⟨_, stores (returned.sameValues returned₁), fun a member =>
      written.goal_iff.mpr fun t inside => ⟨rfl, first.knows a (fewer member) t inside⟩⟩)
    (fun v b member => written.related_iff.mpr (besides v b member)) raised
  refine ⟨saves_on_heights natural.rules nested.rules_nesting
    (fun inside asked => GoalQuestions.Nests.agenda nests.questions inside asked) look apart apart' stacked stacked' looks
      looks' saves, stacked', ?_, _, apart', looks', ?_⟩
  · intro v b member
    rcases List.mem_cons.mp member with same | member
    · obtain ⟨-, same⟩ := Prod.mk.inj same
      obtain rfl := Sum.inr.inj same
      exact mine.later fewer returned.good returned.keeps
    · exact here v b (List.mem_cons_of_mem _ (List.mem_filter.mp member).1)
  · intro v b member
    rcases List.mem_cons.mp member with same | member
    · obtain ⟨-, same⟩ := Prod.mk.inj same
      obtain rfl := Sum.inr.inj same
      exact first.later fewer returned.good returned.keeps
    · exact besides v b (List.mem_filter.mp member).1

/-- **A call without an answer**, on a stack: the search goes on with what waits below. -/
theorem Evaluates.none_on_a_stack (nests : others.Nests (fun _ => Pending.uses) uses)
    (steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
      (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) (tried : tries rel as rules)
    (eval : Evaluates V D (now.errors found) tries c m n b (.clauses d rules as none))
    (known : (now.errors found).unknown rel = none) (called : Called V D world σ args as)
    (inOrder : StackInOrder V query terms uses
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩) :
    ((onStack S now others shows).watch (shownAs look)).Saves (n + 1)
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩
        ⟨found, rest, raised⟩ ∧
      StackInOrder V query terms uses ⟨found, rest, raised⟩ := by
  obtain ⟨stacked, here, x, apart, looks, tidy⟩ := inOrder
  obtain ⟨u, K₀, rest₀, rfl, -, sameRest⟩ := looks_like_call looks
  have natural := prologAmong_natural S now others shows
  have nested : (prologAmong S now others shows).Nests
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses) :=
    nests.language fun _ => prologLanguage_nests _
  obtain ⟨outside, -, apart'⟩ := apart_cons.mp apart
  have stacked' := (stacked_cons.mp stacked).2.2
  have looks' : addresses.view (⟨found, rest₀, raised⟩ : Progress (List ℕ) ω
      (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store (List ℕ)) ε) =
        heights.view ⟨found, rest, raised⟩ := by
    simp only [Naming.view, sameRest]
  obtain ⟨k, enough, ran⟩ := eval.failure_among_others (goal := firstForm) (shows := shows)
    (all := prologAmong S now others shows) (asks := others.questions)
    (moments := fun later : {found' // found <+: found'} => now.atomics S later)
    (others.part (parts := fun found => moment (now.atomics S found)) (f := shows) (answer := shows)
      (fun _ _ _ _ => rfl) found) (now.does steady looked) tried known called outside
    (K := K₀) raised
  exact ⟨saves_on_heights natural.rules nested.rules_nesting
    (fun inside asked => GoalQuestions.Nests.agenda nests.questions inside asked) look apart apart' stacked stacked' looks
      looks' (((Machine.Saves.of_run ran rfl).watch _).fewer enough), stacked',
        fun v b member => here v b (List.mem_cons_of_mem _ member), _, apart', looks',
          fun v b member => tidy v b (List.mem_cons_of_mem _ member)⟩

/-- **An evaluation that has not ended yet**, on a stack: if it has got through `n` steps, the search has
to make `n + 1` steps before it shows anything or stops. -/
theorem Begun.still_on_a_stack (nests : others.Nests (fun _ => Pending.uses) uses)
    (steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
      (now.errors found').test = (now.errors found).test)
    (looked : now.Looked V D world tries found) (tried : tries rel as rules)
    (begun : Begun V D (now.errors found) tries c m n (.clauses rules as))
    (known : (now.errors found).unknown rel = none) (called : Called V D world σ args as)
    (inOrder : StackInOrder V query terms uses
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩) :
    ((onStack S now others shows).watch (shownAs look)).Still (n + 1)
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩ := by
  obtain ⟨stacked, -, x, apart, looks, -⟩ := inOrder
  obtain ⟨u, K₀, rest₀, rfl, -, -⟩ := looks_like_call looks
  have natural := prologAmong_natural S now others shows
  have nested : (prologAmong S now others shows).Nests
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses) :=
    nests.language fun _ => prologLanguage_nests _
  obtain ⟨k, d, enough, steps⟩ := begun.steps (now.does (S := S) steady looked) tried known called u
  have ran := steps.asked (others.part (parts := fun found => moment (now.atomics S found))
    (f := shows) (answer := shows) (fun _ _ _ _ => rfl) found) K₀ (apart_cons.mp apart).1 raised
  have still : ((askingTree (others.questions.agenda Store)
      (prologAmong S now others shows).rules).watch (shownAs look)).Still (n + 1)
        ⟨found, (u, .inr ⟨.inl (.atom (.call rel args)) :: K₀, σ⟩) :: rest₀, raised⟩ :=
    ⟨k, _, enough, (Machine.watch_run ..).trans ran, rfl⟩
  exact still.between
    (GoalLanguage.asking_on_heights natural nested nests.questions look apart stacked looks).2

end Outcomes

/-! ## The whole search -/

section Whole

variable {Term Store Rel Op ε ω ω' : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} (V : TermValues L X) {query : List Term}
  {O : Type → Type} [Scoped O] {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {terms : ∀ T : Type, O T → List Term} {uses : ∀ T : Type, O T → List (Use T)}
  (now : Present L Store Rel Op ε ω) {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε}
  {shows : Store → ω} {A : ω → ω → Prop} {look : ω → ω'}

/-- **What has to hold at a call that is evaluated among other goals.** `read` is the test at the entry.
The others are known before: the procedure exists; primitives and tests will raise the same errors at
every later moment; the clauses that are tried are those that the look of the search lets through, and
what is inspected in refutations stays as it is (`Looked`); `rules` are the clauses for this call; and
the clauses that are tried for one call cost at most `bound`, with the calls in them that are
inspected. -/
structure EvaluableAmong (bound : ℕ) {k : ℕ} (tries : ClausesTried Rel (Fin k → V.Value) V)
    (found : List ω) (rel : Rel) (args : List Term) (σ : Store) (parts : Fin k → Term)
    (places : List (Option (L.Tmpl k))) (rules : List (Rule L (Text L Rel Op))) : Prop where
  read : ReadAs V σ args parts places
  known : (now.errors found).unknown rel = none
  steady : ∀ found', found <+: found' → (now.errors found').prim = (now.errors found).prim ∧
    (now.errors found').test = (now.errors found).test
  looked : now.Looked V Set.univ (fun v i => V.value v (parts i)) tries found
  tried : tries rel (patternOf V places) rules
  bounded : tries.Within bound

/-- **What may come of an evaluation at a state of the search on a stack**, and how long it may take.
Until the moment `i` it has copied `copied i`. The rest of its time was used for the evaluation itself,
of which one unit of work takes at most `rate` units of time. -/
inductive EvaluationAmong (rate bound : ℕ) :
    Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε →
      Attempt (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε) →
        Prop
  /-- The only answer. If the mark `b` is set, a goal that fails takes the place of the call. -/
  | only {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {found : List ω} {rel : Rel} {args : List Term}
      {σ σ' : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {outs : List (L.Tmpl k)} {j : ℕ}
      {K : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {c b : Bool} {m n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel args σ parts places rules →
      Evaluates V Set.univ (now.errors found) tries c m n b
        (.clauses .only rules (patternOf V places) (some (overParts V outs))) →
      unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * m + copied (i + 1)) →
      EvaluationAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, answerOn j b ⟨K, σ'⟩ ⟨.inl .fail :: K, σ⟩ ++ rest, raised⟩,
          saved)⟩
  /-- The first answer, if a commitment to a scope that holds the call comes next. It is made. -/
  | first {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {found : List ω} {rel : Rel} {args : List Term}
      {σ σ' : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
      {outs : List (L.Tmpl k)} {j : ℕ} {s : Height}
      {K : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {c b : Bool} {m n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel args σ parts places rules →
      heights.covers s j = true →
      Evaluates V Set.univ (now.errors found) tries c m n b
        (.clauses .first rules (patternOf V places) (some (overParts V outs))) →
      unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * m + copied (i + 1)) →
      EvaluationAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: .inl (.commit s) :: K, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, (heights.kept j s, .inr ⟨K, σ'⟩) ::
          rest.filter fun e => !heights.covers s e.1, raised⟩, saved)⟩
  /-- That there is no answer. -/
  | none {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {found : List ω} {rel : Rel} {args : List Term}
      {σ : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {j : ℕ}
      {K : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {c b : Bool} {d : Demand} {m n saved : ℕ} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel args σ parts places rules →
      Evaluates V Set.univ (now.errors found) tries c m n b
        (.clauses d rules (patternOf V places) .none) →
      saved ≤ n + 1 → (∀ i : ℕ, i ≤ work → i ≤ rate * m + copied (i + 1)) →
      EvaluationAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩
        ⟨work, copied, some (⟨found, rest, raised⟩, saved)⟩
  /-- Nothing: it declines, or it is interrupted, or it goes on for ever. -/
  | unfinished {k : ℕ} {tries : ClausesTried Rel (Fin k → V.Value) V}
      {rules : List (Rule L (Text L Rel Op))} {found : List ω} {rel : Rel} {args : List Term}
      {σ : Store} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))} {j : ℕ}
      {K : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {work : ℕ∞} {copied : ℕ → ℕ} :
      EvaluableAmong V now bound tries found rel args σ parts places rules →
      (∀ i : ℕ, i < work → ∃ c m n, Begun V Set.univ (now.errors found) tries c m n
        (.clauses rules (patternOf V places)) ∧ i ≤ rate * m + copied (i + 1)) →
      EvaluationAmong rate bound
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩
        ⟨work, copied, .none⟩
  /-- It has not even begun. This may happen anywhere. -/
  | refused {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
      {work : ℕ∞} {copied : ℕ → ℕ} :
      (∀ i : ℕ, i < work → i < copied (i + 1)) → EvaluationAmong rate bound y ⟨work, copied, .none⟩

variable {V now} {rate bound : ℕ} {T : Tariff}

/-- **An evaluation is an attempt that is right**, at every state that is in order. -/
theorem EvaluationAmong.right (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (enough : rate * (bound + 1) < T.pace)
    {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
    {t : Attempt (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε)}
    (evaluation : EvaluationAmong (S := S) V now rate bound y t)
    (inOrder : StackInOrder V query terms uses y) :
    t.Right ((onStack S now others shows).watch (shownAs look)) T (fun _ a x => a = x)
      (StackInOrder V query terms uses) y := by
  cases evaluation with
  | only here eval unified earned time =>
      obtain ⟨σ₁, unified', returned⟩ := Evaluates.binds here.read eval
      obtain rfl := Option.some.inj (unified.symm.trans unified')
      obtain ⟨saves, later⟩ := eval.only_on_a_stack sees agree same written nests here.steady
        here.looked here.tried here.known here.read.called returned inOrder
      exact found_is_right enough later saves (eval.begun.work_within here.bounded here.tried)
        earned time
  | first here within eval unified earned time =>
      obtain ⟨σ₁, unified', returned⟩ := Evaluates.binds here.read eval
      obtain rfl := Option.some.inj (unified.symm.trans unified')
      obtain ⟨saves, later⟩ := eval.first_on_a_stack sees agree same written nests within here.steady
        here.looked here.tried here.known here.read.called returned inOrder
      exact found_is_right enough later (saves.fewer (Nat.le_succ _))
        (eval.begun.work_within here.bounded here.tried) earned time
  | none here eval earned time =>
      obtain ⟨saves, later⟩ := eval.none_on_a_stack (look := look) nests here.steady here.looked
        here.tried here.known here.read.called inOrder
      exact found_is_right enough later saves (eval.begun.work_within here.bounded here.tried)
        earned time
  | unfinished here time =>
      refine lost_is_right enough fun i more => ?_
      obtain ⟨c, m, n, begun, le⟩ := time i more
      exact ⟨m, n, begun.still_on_a_stack nests here.steady here.looked here.tried here.known
        here.read.called inOrder, begun.work_within here.bounded here.tried, le⟩
  | refused time => exact refused_is_right time

variable {N : Type} {allowed : N → ℤ → ℕ → Bool}
  {plan : N → Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε →
    Option (Attempt (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store
      Height) ε))}
  {learn : N → WithAccount (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store
      Height) ε) → WithAccount (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O)
        Store Height) ε) → N}

variable (S now others shows look T allowed plan learn) in
/-- **The search on a stack that also evaluates calls.** `plan` says at which states an evaluation is
tried, and what comes of it; `allowed` looks at the account. Both may depend on a memory of all that has
happened before, and `learn` says what is remembered. -/
abbrev stackEvaluating : Machine
    (WithAccount (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε) ×
      N) (List ω' × Option ε) :=
  ((onStack S now others shows).watch (shownAs look)).remembering T (fun _ => true) allowed plan learn

/-- **Calls may be evaluated beside a search with any other goals, at any moment, on credit.** The same
is shown in the same order and number, and the end is the same. The search with evaluations is not
slower than by the factor `pace + share + step` and by what the account holds in the beginning. -/
theorem evaluations_among_any_goals (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n y t}, StackInOrder V query terms uses y → plan n y = some t →
      EvaluationAmong (S := S) V now rate bound y t) :
    Simulates (stackEvaluating S now others shows look T allowed plan learn)
      ((onStack S now others shows).watch (shownAs look)) T.factor fun k z y =>
        (StackInOrder V query terms uses z.1.place ∧ z.1.Follows (plan z.2)) ∧
          Covers ((onStack S now others shows).watch (shownAs look)) T 1 (fun _ a x => a = x) k z.1
            y :=
  remembering_simulates_self (asking_onward_map look)
    (fun _ _ inOrder one => stack_keeps sees same written nests inOrder one) positive holds
      fun inOrder planned => (right inOrder planned).right sees agree same written nests enough inOrder

variable {b₀ : Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Unit}

/-- **Every query may be asked with evaluations or without**, whatever its other goals do and whatever
they ask. `b` is what the account holds in the beginning, and `n₀` what is remembered then. -/
theorem evaluated_among_any_goals (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n y t}, StackInOrder V query terms uses y → plan n y = some t →
      EvaluationAmong (S := S) V now rate bound y t)
    (start : BranchInOrder V query terms b₀) (n₀ : N) (b : ℕ) :
    GoesOnFor (stackEvaluating S now others shows look T allowed plan learn)
      ((onStack S now others shows).watch (shownAs look)) T.factor b
        (⟨fromBottom b₀, 0, 0, b⟩, n₀) (fromBottom b₀) :=
  (evaluations_among_any_goals sees agree same written nests positive holds enough right).goesOnFor
    ⟨⟨fromBottom_inOrder now shows nests written start, .inl rfl⟩, Covers.start (κ := 0) rfl b⟩

/-- **In time**: if the search alone ends after `m` steps, the search with evaluations ends after at
most `b + (pace + share + step) * m` units of time, having shown the same, with the same error if there
is one. -/
theorem evaluated_among_any_goals_ends (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n y t}, StackInOrder V query terms uses y → plan n y = some t →
      EvaluationAmong (S := S) V now rate bound y t)
    (start : BranchInOrder V query terms b₀) (n₀ : N) (b : ℕ) {m : ℕ}
    {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
    (ran : (onStack S now others shows).run m (fromBottom b₀) = some y)
    (stopped : (onStack S now others shows).next y = none) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (stackEvaluating S now others shows look T allowed plan learn).run n
          (⟨fromBottom b₀, 0, 0, b⟩, n₀) = some z ∧
        (stackEvaluating S now others shows look T allowed plan learn).next z = none ∧
          z.1.place.found.map look = y.found.map look ∧ z.1.place.raised = y.raised := by
  obtain ⟨n, inTime, z, ranZ, stoppedZ, shown⟩ := (evaluated_among_any_goals (learn := learn) sees
    agree same written nests positive holds enough right start n₀ b).ends_within
      ((Machine.watch_run ..).trans ran) stopped
  exact ⟨n, inTime, z, ranZ, stoppedZ, (Prod.mk.inj shown).1, (Prod.mk.inj shown).2⟩

/-- **Everything is shown in time**, whether the search ever ends or not: what the search alone has
shown after `m` steps has been shown after at most `b + (pace + share + step) * m` units of time. -/
theorem evaluated_among_any_goals_shows (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) (positive : 0 < T.step)
    (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    (right : ∀ {n y t}, StackInOrder V query terms uses y → plan n y = some t →
      EvaluationAmong (S := S) V now rate bound y t)
    (start : BranchInOrder V query terms b₀) (n₀ : N) (b : ℕ) {m : ℕ}
    {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
    (ran : (onStack S now others shows).run m (fromBottom b₀) = some y) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (stackEvaluating S now others shows look T allowed plan learn).run n
          (⟨fromBottom b₀, 0, 0, b⟩, n₀) = some z ∧
        y.found.map look <+: z.1.place.found.map look :=
  (evaluated_among_any_goals (learn := learn) sees agree same written nests positive holds enough right
    start n₀ b).sees_within ((Nat.zero_le _).trans_lt (enough.trans_le T.pace_le))
      (asking_answers_last_map look (y.found.map look)) ((Machine.watch_run ..).trans ran)
        List.prefix_rfl

end Whole

/-! ## The evaluator beside the search -/

section Trials

variable {Term Store Rel Op ε ω : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {O : Type → Type} [Scoped O] {terms : ∀ T : Type, O T → List Term}
  {uses : ∀ T : Type, O T → List (Use T)} {now : Present L Store Rel Op ε ω}

/-- **What is asked of a call** with `j` places below it: its first answer, if a commitment to a scope
that holds it comes next; otherwise its only answer. -/
def askedOn (j : ℕ) : List (EitherForm (Pending (Atom Rel Op Term)) O Height) → Demand
  | .inl (.commit s) :: _ => if heights.covers s j then .first else .only
  | _ => .only

/-- **Where the search is after the call**, if `σ'` is the store then, and `waits` says whether it would
have left something. If only the first answer was asked for, the commitment has been made. -/
def afterCallOn (found : List ω) (j : ℕ) (waits : Bool) (σ σ' : Store)
    (rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height)))
    (raised : Option ε) : List (EitherForm (Pending (Atom Rel Op Term)) O Height) →
      Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε
  | .inl (.commit s) :: K =>
      if heights.covers s j then
        ⟨found, (heights.kept j s, .inr ⟨K, σ'⟩) :: rest.filter fun e => !heights.covers s e.1,
          raised⟩
      else ⟨found, answerOn j waits ⟨.inl (.commit s) :: K, σ'⟩
        ⟨.inl .fail :: .inl (.commit s) :: K, σ⟩ ++ rest, raised⟩
  | K => ⟨found, answerOn j waits ⟨K, σ'⟩ ⟨.inl .fail :: K, σ⟩ ++ rest, raised⟩

variable (S) (I : List ω → (k : ℕ) → Insight L Rel Op k)
  (index : List ω → (k : ℕ) → ClauseIndex L Rel Op k) (rate : ℕ)

omit [Scoped O] in
/-- **Try the next goal**, if it is the call of a procedure that exists, `trial` has a proposal, and the
index gives clauses for it. One unit of work of the evaluator takes `rate` units of time. -/
def tryOnStack
    (trial : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε →
      Option (Trial L))
    (y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε) :
    Option (Attempt (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store
      Height) ε)) :=
  match y with
  | ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩ =>
      (trial ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩).bind
        fun t =>
          if (I found t.size).known rel = true then
            ((index found t.size).now rel t.places).map fun rules =>
              match (evaluator (I found t.size) .careful (index found t.size) t.depth).clauses true
                  (askedOn j K) rules t.places with
              | .found m n (waits, some outs) => timed t.before (rate * m) t.after
                  ((unifyAll S (outputsOf t.places args) (resultTerms t.places outs t.parts) σ).map
                    fun σ' => (afterCallOn found j waits σ σ' rest raised K, min t.claimed (n + 1)))
              | .found m n (_, none) => timed t.before (rate * m) 0
                  (some (⟨found, rest, raised⟩, min t.claimed (n + 1)))
              | .declined m _ => timed t.before (rate * m) 0 none
              | .interrupted m _ => timed t.before (rate * m) 0 none
          else none
  | _ => none

variable {S I index rate} {bound : ℕ}
  {trial : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε →
    Option (Trial L)}

variable (V now I index bound) in
/-- **The index agrees with the search**: for every call it gives just the clauses that the look of the
search lets through, or none at all, and then such calls are not evaluated. For a call that is
inspected in a refutation it gives clauses that stay as they are (`Looked`). What it gives costs at most
`bound`, with the calls that are inspected. -/
structure IndexAgrees : Prop where
  looked : ∀ (found : List ω) (k : ℕ) (parts : Fin k → Term),
    now.Looked V Set.univ (fun v i => V.value v (parts i)) ((index found k).tries V) found
  within : ∀ (found : List ω) (k : ℕ), ((index found k).tries V).Within bound

/-- **Whatever is proposed, what comes of it is right**, if the call is read in the right way, the index
agrees with the search, and errors stay the same. -/
theorem tryOnStack_right (right : ∀ found k, (I found k).Right V (now.errors found))
    (any : ∀ n, Fin n → V.Value)
    (steady : ∀ found found', found <+: found' →
      (now.errors found').prim = (now.errors found).prim ∧
        (now.errors found').test = (now.errors found).test)
    (agrees : IndexAgrees V now index bound)
    (read : ∀ {found : List ω} {j : ℕ} {rel : Rel} {args : List Term}
      {K : List (EitherForm (Pending (Atom Rel Op Term)) O Height)} {σ : Store}
      {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
      {raised : Option ε} {t : Trial L}, StackInOrder V query terms uses
          ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩ →
        trial ⟨found, (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩ = some t →
          ReadAs V σ args t.parts t.places)
    {y : Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε}
    {a : Attempt (Progress ℕ ω (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε)}
    (inOrder : StackInOrder V query terms uses y)
    (tried : tryOnStack S I index rate trial y = some a) :
    EvaluationAmong (S := S) V now rate bound y a := by
  unfold tryOnStack at tried
  split at tried
  · next found j rel args K σ rest raised =>
      obtain ⟨t, chosen, tried⟩ := Option.bind_eq_some_iff.mp tried
      split at tried
      · next known =>
          obtain ⟨rules, given, rfl⟩ := Option.map_eq_some_iff.mp tried
          have reads := read inOrder chosen
          have here : EvaluableAmong V now bound ((index found t.size).tries V) found rel args σ
              t.parts t.places rules :=
            ⟨reads, (right found t.size).known known, steady found, agrees.looked found t.size _,
              ⟨_, rfl, given⟩, agrees.within found t.size⟩
          have report := (evaluator_right (tries := (index found t.size).tries V)
            (right found t.size) any (index found t.size).gives t.depth).clauses true
              (askedOn j K) rules t.places
          generalize (evaluator (I found t.size) .careful (index found t.size) t.depth).clauses true
            (askedOn j K) rules t.places = r at report ⊢
          cases r with
          | found m n result =>
              have earned : min t.claimed (n + 1) ≤ n + 1 := Nat.min_le_right ..
              obtain ⟨waits, result⟩ := result
              cases result with
              | none => exact .none here report earned fun i le => timed_inTime le
              | some outs =>
                  obtain ⟨σ', unified, -⟩ := Evaluates.binds reads report
                  simp only [unified, Option.map_some]
                  rcases K with _ | ⟨p | o, K⟩
                  · exact .only here report unified earned fun i le => timed_inTime le
                  · cases p with
                    | commit s =>
                        by_cases within : heights.covers s j = true
                        · simp only [askedOn, ite_eq_left within] at report
                          simp only [afterCallOn, ite_eq_left within]
                          exact .first here within report unified earned fun i le => timed_inTime le
                        · simp only [askedOn, ite_eq_right within] at report
                          simp only [afterCallOn, ite_eq_right within]
                          exact .only here report unified earned fun i le => timed_inTime le
                    | _ => exact .only here report unified earned fun i le => timed_inTime le
                  · exact .only here report unified earned fun i le => timed_inTime le
          | declined m n =>
              exact .unfinished here fun i less => ⟨true, m, n, report, timed_inTime less.le⟩
          | interrupted m n =>
              exact .unfinished here fun i less => ⟨true, m, n, report, timed_inTime less.le⟩
      · cases tried
  · cases tried

end Trials

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.stack_keeps
#print axioms ISOProlog.ClausesWithControl.Evaluates.only_on_a_stack
#print axioms ISOProlog.ClausesWithControl.Evaluates.first_on_a_stack
#print axioms ISOProlog.ClausesWithControl.Evaluates.none_on_a_stack
#print axioms ISOProlog.ClausesWithControl.Begun.still_on_a_stack
#print axioms ISOProlog.ClausesWithControl.evaluations_among_any_goals
#print axioms ISOProlog.ClausesWithControl.evaluated_among_any_goals
#print axioms ISOProlog.ClausesWithControl.evaluated_among_any_goals_ends
#print axioms ISOProlog.ClausesWithControl.evaluated_among_any_goals_shows
#print axioms ISOProlog.ClausesWithControl.tryOnStack_right

end Axioms
