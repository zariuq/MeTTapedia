module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsInPieces
public import Mettapedia.GSLT.LanguageDef.FirstOrderValues

/-!
# What an evaluation in pieces holds

An evaluation that puts its results together, as in `[x|ys]`, does not know whether anybody will read
them. If it runs to its end, it has to hold all of them. If it runs in pieces (`EvaluationsInPieces`), it
holds one piece; the rest belongs to the search, and the search knows who may still read it.

## What is proved

* `LoopsInPlace.written_le`: a loop has written at most `c` cells for each step of the search that it has
  got through, if a turn writes at most `c`. So whoever copies them pays with these steps. And it never
  holds as many as `N + c` cells, if it hands over as soon as it holds `N`
  (`StructuresWithPlaces.Run.Stops.written_lt`).
* **`HandedOn.unread`**: if the outputs of the first call occur in nothing that is still of use
  (`Unread`), then the store that was handed over is as good as one that says nothing of these outputs,
  only that the next call can be made. In that store nothing of what was made can be found. So all of it
  may be dropped, after every piece. `fresh_onlyCalls`: the store at the first call, with a few new
  variables, is such a store.
* **`HandedOn.drops_on_a_stack`**: the search goes on from the smaller store in the same way, whatever the
  other goals are.
* `cells_unread`: for terms of first order, the number of cells that are needed after a piece is that of
  the smaller store. How much was made cannot be seen from it.
* `cells_as_in_the_search`, **`Loops.needs_no_more`**: whether the outputs are read or not, as many cells are
  needed as the search itself needs when it comes by at the same call.

## What is not covered

Cells are counted as if each term were written in full, so terms that share their parts are counted more
than once. What a run holds for calls that wait for others inside it is not counted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing
  (ExactStore TermValues substitutionExact substitutionValues)
open Mettapedia.Machines.CreditSimulation (Machine GoesOnFor)
open Mettapedia.Machines.StructuresWithPlaces (Making Run allCells)
open Search.Commitment

/-! ## What the loop writes -/

section Written

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} {V : TermValues L X} {D : Set Ω} {R : Errors Term Store Rel Op ε}
  {tries : ClausesTried Rel Ω V} {M : Making.{0, 0} V.Value} {d : Demand}
  {rules₀ rules : List (Rule L (Text L Rel Op))} {as₀ as : Pattern Ω V.Value} {ω : Ω} {p₀ p m n : ℕ}
  {b : Bool} {K : Ω → List V.Value → List V.Value} {run : Run M p₀ p}

/-- Each jump is a step of the search, the call to which it comes. -/
theorem LoopsInPlace.jumps_le
    (loops : LoopsInPlace V D R tries M d rules₀ as₀ ω m n b rules as K run) : run.jumps ≤ n := by
  induction loops with
  | start => exact le_rfl
  | turn _ _ _ _ _ _ ih =>
      rw [Run.jumps]
      omega

/-- **What a loop has written is paid for by the steps that it has got through**, `c` cells for each. -/
theorem LoopsInPlace.written_le
    (loops : LoopsInPlace V D R tries M d rules₀ as₀ ω m n b rules as K run) {c N : ℕ}
    (stops : run.Stops c N) : run.site.written.length ≤ c * n :=
  stops.written_le.trans (Nat.mul_le_mul_left c loops.jumps_le)

end Written

/-! ## What nobody reads -/

section Stores

variable {Term Store Rel Op ε Ω : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) {D : Set Ω} (world : X.Valuation → Ω)

/-- **A store in which the next call can be made, and that says nothing else.** Seen from the store `σ`, the
arguments `args'` may have exactly the values with which this call can be made (`as'`). It is what a call
without arguments would hand over. -/
abbrev OnlyCalls (σ : Store) (as' : Pattern Ω V.Value) (args' : List Term) (σ' : Store) : Prop :=
  HandedOn V world σ [] as' (fun _ _ => []) args' σ'

/-- **Nobody reads the outputs of a call** but the call itself: whatever values the terms `others` have, and
the inputs of the call and its unknown parts, the outputs may have any values. -/
def Unread (σ : Store) (args : List Term) (as : Pattern Ω V.Value) (others : Set Term) : Prop :=
  ∀ v ∈ X.solutions σ, ∀ l, Meets as (world v) l → ∃ v' ∈ X.solutions σ,
    world v' = world v ∧ (∀ t ∈ others, V.value v' t = V.value v t) ∧ args.map (V.value v') = l

variable {V world} {σ σ' σ₀ : Store} {args args' args₀ : List Term} {as as' : Pattern Ω V.Value}
  {K : Ω → List V.Value → List V.Value} {others : Set Term}

/-- **The store at the first call is such a store**, with a new variable for each output of the next
call. -/
theorem fresh_onlyCalls {p : ℕ} (good : V.Good σ) (stable : ∀ v v', V.Alike σ v v' → world v = world v')
    (knownArgs : ∀ t ∈ args', V.Knows (S.fresh σ p).2 t)
    (inputs : ∀ v ∈ X.solutions σ, Meets as' (world v) (args'.map (V.value v)))
    (outputs : outputsOf as' args' = List.ofFn (S.fresh σ p).1) :
    OnlyCalls V world σ as' args' (S.fresh σ p).2 := by
  have called : Called V Set.univ world σ [] [] :=
    { good := good
      known := fun _ member => (List.not_mem_nil member).elim
      inside := fun v _ => ⟨Set.mem_univ _, .nil⟩
      free := fun v member l meets => ⟨v, member, rfl, by cases meets; rfl⟩
      stable := stable }
  obtain ⟨σ', unified, handed⟩ := hands_over (K := fun _ _ => []) (results := []) called
    (fun _ member => (List.not_mem_nil member).elim) knownArgs inputs outputs (fun _ _ => rfl)
      fun _ _ _ _ => .nil
  obtain rfl := Option.some.inj unified
  exact handed

/-- **What nobody reads may be dropped.** All that was made of the outputs of the first call is in the store
`σ'` that was handed over. The store `σ₀` says nothing of these outputs. If nobody reads them, everybody
who knows only the terms `others` and the arguments of the next call finds the same in both stores. -/
theorem HandedOn.unread (handed : HandedOn V world σ args as' K args' σ')
    (only_ : OnlyCalls V world σ as' args₀ σ₀) (called : Called V D world σ args as)
    (fits : ∀ ω ∈ D, ∀ l, Meets as' ω l → Meets as ω (K ω l)) (known : ∀ t ∈ others, V.Knows σ t)
    (unread : Unread V world σ args as others) :
    V.SameValues σ' σ₀ fun t t' => (t = t' ∧ t ∈ others) ∨ (t, t') ∈ args'.zip args₀ := by
  refine ⟨handed.good, only_.good, ?_, ?_, fun v member => ?_, fun v₀ member => ?_⟩
  · rintro t t' (⟨rfl, inside⟩ | paired)
    · exact handed.keeps t (known t inside)
    · obtain ⟨i, rfl⟩ := List.get_of_mem (List.of_mem_zip paired).1
      exact handed.knows i
  · rintro t t' (⟨rfl, inside⟩ | paired)
    · exact only_.keeps t (known t inside)
    · obtain ⟨i, rfl⟩ := List.get_of_mem (List.of_mem_zip paired).2
      exact only_.knows i
  · obtain ⟨start, meets, -⟩ := handed.sound v member
    rw [values_get] at meets
    obtain ⟨v', inside, alike, values⟩ := only_.reach start meets rfl
    refine ⟨v', inside, ?_⟩
    rintro t t' (⟨rfl, other⟩ | paired)
    · exact (alike t (known t other)).symm
    · exact zip_values values.symm paired
  · obtain ⟨start, meets, -⟩ := only_.sound v₀ member
    rw [values_get] at meets
    obtain ⟨v₁, inside₁, sameWorld, same, values₁⟩ :=
      unread v₀ start _ (fits _ (called.inside v₀ start).1 _ meets)
    obtain ⟨v, inside, alike, values⟩ :=
      handed.reach inside₁ (sameWorld ▸ meets) (values₁.trans (by rw [sameWorld]))
    refine ⟨v, inside, ?_⟩
    rintro t t' (⟨rfl, other⟩ | paired)
    · exact (alike t (known t other)).trans (same t other)
    · exact zip_values values paired

/-- **When a call is read from its arguments**, nobody else reads its outputs if they are free beside the
other terms, too. For terms of first order: if they are unbound variables that occur nowhere else. -/
theorem ReadAs.unread {k : ℕ} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
    (read : ReadAs V σ args parts places)
    (free : V.Free σ (outputsOf places args) {t | (∃ i, t = parts i) ∨ t ∈ others}) :
    Unread V (fun v i => V.value v (parts i)) σ args (patternOf V places) others := by
  intro v member l meets
  have lengths : l.length = args.length := by
    have first := meets.length_eq
    have second := read.inputs.length_eq
    rw [patternOf, List.length_map] at first
    exact first.symm.trans second
  obtain ⟨v', inside, same, values⟩ :=
    free v member (outputsOf places l) (outputsOf_length places lengths)
  have sameWorld : (fun i => V.value v' (parts i)) = fun i => V.value v (parts i) :=
    funext fun i => same _ (.inl ⟨i, rfl⟩)
  refine ⟨v', inside, sameWorld, fun t other => same t (.inr other), ?_⟩
  have meets' := read.meets inside
  rw [sameWorld] at meets'
  refine (meets'.eq_iff meets).mpr ?_
  rw [patternOf, outputsOf_map_left, outputsOf_map_left, outputsOf_map, values]

end Stores

/-! ## The search goes on without it -/

section Among

variable {Term Store Rel Op ε ω ω' Ω : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {query : List Term}
  {now : Present L Store Rel Op ε ω} {O : Type → Type} [Scoped O]
  {others : OtherGoals (Pending (Atom Rel Op Term)) O Store ω ε} {shows : Store → ω}
  {A : ω → ω → Prop} {Same : (Term → Term → Prop) → ∀ T : Type, O T → O T → Prop}
  {terms : ∀ T : Type, O T → List Term} {uses : ∀ T : Type, O T → List (Use T)} {look : ω → ω'}
  {rel : Rel} {found : List ω} {j : ℕ} {goals : List (EitherForm (Pending (Atom Rel Op Term)) O Height)}
  {rest : List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))}
  {raised : Option ε}

/-- **Two stores that say the same are as good as each other** for a search on a stack, if all that is
still written in the goals and in the query is among the terms of which they say the same. -/
theorem goes_on_in_another_store (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses) {pairs : Term → Term → Prop} {σ₁ σ₂ : Store}
    {args₁ args₂ : List Term} (stores : V.SameValues σ₁ σ₂ pairs) (asked : ∀ q ∈ query, pairs q q)
    (first : List.Forall₂ pairs args₁ args₂)
    (after : ∀ a ∈ goals, ∀ t ∈ termsAmong terms Height a, pairs t t)
    (waiting : ∀ v b, (v, .inr b) ∈ rest → BranchInOrder V query terms b)
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses Height)))
        ((j, .inr ⟨.inl (.atom (.call rel args₁)) :: goals, σ₁⟩) :: rest)) :
    GoesOnFor ((onStack S now others shows).watch (shownAs look))
      ((onStack S now others shows).watch (shownAs look)) 1 0
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args₁)) :: goals, σ₁⟩) :: rest, raised⟩
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel args₂)) :: goals, σ₂⟩) :: rest, raised⟩ := by
  have natural := prologAmong_natural S now others shows
  have nested : (prologAmong S now others shows).Nests
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses) :=
    nests.language fun _ => prologLanguage_nests _
  have related := prologAmong_related (S := S) sees
  have questions : others.questions.Related (SameStores V query)
      (SameGoals (Rel := Rel) (Op := Op) Same) := prologAmong_questions sees
  obtain ⟨below, inside, later⟩ := stacked_cons.mp stacked
  have scopes := inside _ rfl
  let Good := fun c : Progress ℕ ω
      (Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height) ε =>
    Stacked (fun j b => Nested j (b.goals.flatMap
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses Height))) c.pending
  have stacked₂ : Good
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel args₂)) :: goals, σ₂⟩) :: rest, raised⟩ :=
    stacked_cons.mpr ⟨below, by
      rintro _ ⟨rfl⟩
      exact scopes, later⟩
  have keeps : ∀ c, Good c → Good (askingStep heights (others.questions.agenda Store)
      (prologAmong S now others shows).rules c) := fun _ stacked =>
    askingStep_stacked nested.rules_nesting
      (fun inside asked => GoalQuestions.Nests.agenda nests.questions inside asked) stacked
  refine (related.rules.asked (Good := Good) (Good' := Good) questions.agenda agree natural.rules
    natural.rules heights_lawful heights_lawful (heights_keep nested.rules_nesting)
      (heights_keep nested.rules_nesting) keeps keeps).goesOnFor
        ⟨stacked, stacked₂, List.forall₂_same.mpr fun o _ => same o, ?_, rfl⟩
  have branches : Agenda.Related (SameStores V query) (SameGoals (Rel := Rel) (Op := Op) Same) Height
      ⟨.inl (.atom (.call rel args₁)) :: goals, σ₁⟩ ⟨.inl (.atom (.call rel args₂)) :: goals, σ₂⟩ :=
    ⟨pairs, ⟨stores, asked⟩, .cons (.atom (.call first)) (List.forall₂_same.mpr fun a member =>
      written.goal_iff.mpr (after a member))⟩
  have each : List.Forall₂ (fun e e' : ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O)
      Store Height) => e.1 = e'.1 ∧ Sum.LiftRel A (Agenda.Related (SameStores V query)
        (SameGoals Same) Height) e.2 e'.2)
      ((j, .inr ⟨.inl (.atom (.call rel args₁)) :: goals, σ₁⟩) :: rest)
      ((j, .inr ⟨.inl (.atom (.call rel args₂)) :: goals, σ₂⟩) :: rest) := by
    refine .cons ⟨rfl, .inr branches⟩ (List.forall₂_same.mpr fun e member => ⟨rfl, ?_⟩)
    obtain ⟨v, o | b⟩ := e
    · exact .inl (same o)
    · exact .inr (written.related_iff.mpr (waiting v b member))
  exact (viewPending_related related.rules.renamed heights each).2

variable {D : Set Ω} {world : X.Valuation → Ω} {as as' : Pattern Ω V.Value}
  {K : Ω → List V.Value → List V.Value} {rel₀ : Rel} {args args' args₀ : List Term} {σ σ' σ₀ : Store}

/-- **After a piece, all that nobody reads may be dropped, and the search goes on in the same way.** `σ'`
and `args'` are what the piece hands over, `σ₀` and `args₀` a store without anything that was made
(`OnlyCalls`). If the outputs of the first call occur neither in the goals after it nor in the query
(`unread`), then the search shows the same in both stores, in the same order and number, step by step, and
has the same end. So a search that drops what nobody reads holds nothing of a piece that nobody reads. -/
theorem HandedOn.drops_on_a_stack (sees : SeesValuesAmong now others shows V query A Same)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o) (written : TermsWritten Same terms)
    (nests : others.Nests (fun _ => Pending.uses) uses)
    (handed : HandedOn V world σ args as' K args' σ') (only_ : OnlyCalls V world σ as' args₀ σ₀)
    (called : Called V D world σ args as) (fits : ∀ ω ∈ D, ∀ l, Meets as' ω l → Meets as ω (K ω l))
    (unread : Unread V world σ args as
      {t | t ∈ query ∨ ∃ a ∈ goals, t ∈ termsAmong terms Height a})
    (inOrder : StackInOrder V query terms uses
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩) :
    GoesOnFor ((onStack S now others shows).watch (shownAs look))
        ((onStack S now others shows).watch (shownAs look)) 1 0
          ⟨found, (j, .inr ⟨.inl (.atom (.call rel args₀)) :: goals, σ₀⟩) :: rest, raised⟩
          ⟨found, (j, .inr ⟨.inl (.atom (.call rel args')) :: goals, σ'⟩) :: rest, raised⟩ ∧
      GoesOnFor ((onStack S now others shows).watch (shownAs look))
        ((onStack S now others shows).watch (shownAs look)) 1 0
          ⟨found, (j, .inr ⟨.inl (.atom (.call rel args')) :: goals, σ'⟩) :: rest, raised⟩
          ⟨found, (j, .inr ⟨.inl (.atom (.call rel args₀)) :: goals, σ₀⟩) :: rest, raised⟩ := by
  obtain ⟨stacked, here, -⟩ := inOrder
  have first := here j _ (List.mem_cons_self ..)
  have waiting : ∀ v b, (v, .inr b) ∈ rest → BranchInOrder V query terms b := fun v b member =>
    here v b (List.mem_cons_of_mem _ member)
  obtain ⟨below, inside, later⟩ := stacked_cons.mp stacked
  have scopes := inside _ rfl
  have stacked' : ∀ (args : List Term) (τ : Store), Stacked (fun j b => Nested j (b.goals.flatMap
      (OtherGoals.usesOfBoth (fun _ => Pending.uses) uses Height)))
        ((j, .inr ⟨.inl (.atom (.call rel args)) :: goals, τ⟩) :: rest :
          List (ℕ × (ω ⊕ Agenda (EitherForm (Pending (Atom Rel Op Term)) O) Store Height))) :=
    fun _ _ => stacked_cons.mpr ⟨below, by
      rintro _ ⟨rfl⟩
      exact scopes, later⟩
  have both := handed.unread only_ called fits (by
    rintro t (asked | ⟨a, member, inside⟩)
    · exact first.asked t asked
    · exact first.knows a (List.mem_cons_of_mem _ member) t inside) unread
  have length : args'.length = args₀.length := handed.length.trans only_.length.symm
  have paired : ∀ {l l' : List Term}, l.length = l'.length → List.Forall₂ (fun t t' => (t, t') ∈ l.zip l') l l' :=
    fun {l l'} same => List.forall₂_iff_zip.mpr ⟨same, fun member => member⟩
  constructor
  · exact goes_on_in_another_store sees agree same written nests both.symm
      (fun q member => .inl ⟨rfl, .inl member⟩) ((paired length).flip.imp fun _ _ => .inr)
        (fun a member t inside => .inl ⟨rfl, .inr ⟨a, member, inside⟩⟩) waiting (stacked' _ _)
  · exact goes_on_in_another_store sees agree same written nests both
      (fun q member => .inl ⟨rfl, .inl member⟩) ((paired length).imp fun _ _ => .inr)
        (fun a member t inside => .inl ⟨rfl, .inr ⟨a, member, inside⟩⟩) waiting (stacked' _ _)

end Among

/-! ## How many cells are needed -/

section Cells

open Mettapedia.Logic.LP hiding Atom
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open UnificationRenaming (rename)
open VariantMatching (VariantBatch)

universe r

variable {sg : LPSignature.{0, 0, r, 0}}

/-- **How many cells some terms need**, if each is written in full. -/
def cellsOf (ts : List (Term sg)) : ℕ := (ts.map Term.size).sum

theorem cellsOf_cons (t : Term sg) (ts : List (Term sg)) : cellsOf (t :: ts) = t.size + cellsOf ts :=
  List.sum_cons ..

theorem size_renamed (names : sg.vars → sg.vars) (t : Term sg) : (rename names t).size = t.size := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app f ts ih => exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => ih i)

variable [DecidableEq sg.vars] [DecidableEq sg.constants] [DecidableEq sg.functionSymbols]

omit [DecidableEq sg.constants] [DecidableEq sg.functionSymbols] in
/-- The names of the variables don't matter. -/
theorem cellsOf_blind (ps qs : List (Term sg)) (same : VariantBatch ps qs) : cellsOf ps = cellsOf qs := by
  obtain ⟨names, -, rfl⟩ := same
  rw [cellsOf, cellsOf, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => (size_renamed names t).symm)

variable {Rel Op ε Ω : Type} {name : ℕ → sg.vars} {injective : Function.Injective name}
  {prim : Op → List (Term sg) → Subst sg × ℕ → Option (Term sg)}
  {test : Op → List (Term sg) → Subst sg × ℕ → Option Bool}
  {world : (substitutionExact name prim test).Valuation → Ω} {σ σ' σ₀ σ₁ : Subst sg × ℕ}
  {args args' args₀ args₁ ts : List (Term sg)} {as as' : Pattern Ω (Term sg)} {D : Set Ω}
  {K : Ω → List (Term sg) → List (Term sg)}

/-- **What is needed after a piece does not depend on what was made**, if nobody reads it. `ts` are the
terms that are still of use, beside the arguments `args'` of the next call. They need as many cells as in
the store `σ₀`, in which nothing of what was made can be found. -/
theorem cells_unread (handed : HandedOn (substitutionValues prim test injective) world σ args as' K args' σ')
    (only_ : OnlyCalls (substitutionValues prim test injective) world σ as' args₀ σ₀)
    (called : Called (substitutionValues prim test injective) D world σ args as)
    (fits : ∀ ω ∈ D, ∀ l, Meets as' ω l → Meets as ω (K ω l))
    (known : ∀ t ∈ ts, (substitutionValues prim test injective).Knows σ t)
    (unread : Unread (substitutionValues prim test injective) world σ args as {t | t ∈ ts}) :
    cellsOf ((args' ++ ts).map σ'.1.applyTerm) = cellsOf ((args₀ ++ ts).map σ₀.1.applyTerm) :=
  (handed.unread only_ called fits known unread).read_eq cellsOf_blind
    (List.rel_append ((List.forall₂_iff_zip.mpr ⟨handed.length.trans only_.length.symm,
      fun member => member⟩).imp fun _ _ => .inr) (List.forall₂_same.mpr fun _ member => .inl ⟨rfl, member⟩))

/-- **As many cells are needed after a piece as in the search**, whether the outputs are read or not: `σ₁` and
`args₁` are what the search itself has when it comes by at the same call (`Loops.comes_by`). -/
theorem cells_as_in_the_search
    (one : HandedOn (substitutionValues prim test injective) world σ args as' K args₁ σ₁)
    (handed : HandedOn (substitutionValues prim test injective) world σ args as' K args' σ')
    (known : ∀ t ∈ ts, (substitutionValues prim test injective).Knows σ t) :
    cellsOf ((args' ++ ts).map σ'.1.applyTerm) = cellsOf ((args₁ ++ ts).map σ₁.1.applyTerm) :=
  (one.sameValues handed).read_eq cellsOf_blind
    (List.rel_append (counterparts_args (handed.length.trans one.length.symm))
      (List.forall₂_same.mpr fun t member => .inl ⟨rfl, known t member⟩))

/-- **Whoever goes on in pieces needs no more than the search.** A loop has come from the call of `rel₀` to
the call of `rel`, and hands over `args'` in the store `σ'`. The search itself comes to a moment, after at
least as many steps as the loop has got through, at which it stands before the same call; and there it needs
as many cells for this call and for the terms `ts` that it knew before, whatever they are. -/
theorem Loops.needs_no_more {ι : Type*} {moments : ι → Atomic (Atom Rel Op (Term sg)) (Subst sg × ℕ) ε}
    {i₀ : ι} {precise : Prop} {R : Errors (Term sg) (Subst sg × ℕ) Rel Op ε}
    {tries : ClausesTried Rel Ω (substitutionValues prim test injective)} {d : Demand}
    {rules₀ rules : List (Rule (headTemplates sg) (Text (headTemplates sg) Rel Op))}
    {as₀ : Pattern Ω (Term sg)} {m m' n n' : ℕ} {b b' : Bool} {rel rel₀ : Rel}
    {K' : Ω → List (Term sg) → List (Term sg)} (any : ∀ k, Fin k → Term sg)
    (does : Does (substitutionValues prim test injective) D world R tries moments i₀ precise)
    (loops : Loops (substitutionValues prim test injective) D R tries d rules₀ as₀ m n b rules as K)
    (turn : Turns (substitutionValues prim test injective) D R tries d rel as' m' n' b' rules as K')
    (known : R.unknown rel₀ = none) (tried : tries.now rel₀ as₀ rules₀)
    (called : Called (substitutionValues prim test injective) D world σ args as₀)
    (handed : HandedOn (substitutionValues prim test injective) world σ args as'
      (fun ω l => K ω (K' ω l)) args' σ') (u : List ℕ)
    (terms : ∀ t ∈ ts, (substitutionValues prim test injective).Knows σ t) :
    ∃ args₁ σ₁ w left, ComesBy moments i₀ precise u (n + n' + 1) (b || b')
        [(u, .inr ⟨[.atom (.call rel₀ args)], σ⟩)] rel args₁ σ₁ w left ∧
      cellsOf ((args' ++ ts).map σ'.1.applyTerm) = cellsOf ((args₁ ++ ts).map σ₁.1.applyTerm) := by
  obtain ⟨args₁, σ₁, w, left, one, comes⟩ := loops.comes_by_call any does turn known tried called u
  exact ⟨args₁, σ₁, w, left, comes, cells_as_in_the_search one handed terms⟩

end Cells

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.LoopsInPlace.written_le
#print axioms ISOProlog.ClausesWithControl.fresh_onlyCalls
#print axioms ISOProlog.ClausesWithControl.HandedOn.unread
#print axioms ISOProlog.ClausesWithControl.ReadAs.unread
#print axioms ISOProlog.ClausesWithControl.goes_on_in_another_store
#print axioms ISOProlog.ClausesWithControl.HandedOn.drops_on_a_stack
#print axioms ISOProlog.ClausesWithControl.cells_unread
#print axioms ISOProlog.ClausesWithControl.cells_as_in_the_search
#print axioms ISOProlog.ClausesWithControl.Loops.needs_no_more

end Axioms
