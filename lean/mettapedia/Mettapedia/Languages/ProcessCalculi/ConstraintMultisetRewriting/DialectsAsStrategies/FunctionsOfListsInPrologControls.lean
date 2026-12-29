module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CollectionsInPrologControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.FunctionsOfListsInProlog

/-!
# Controls for a list and then a function of it

`findall(X, G, L), sum_list(L, S)` over terms of first order: as two goals, where `sum_list/2` reads the
list out of the store, and as one collection that comes to the sum. `r(L, S)` is the call
`sum_list(L, S)`, and collections are asked for as in `CollectionsInPrologControls`.

## Inside

* **`sum_of_a_list`**: nothing is left to be assumed but what a compiler can see. For every program, every
  `X` and `G`, whatever comes after and whatever else waits: if nobody else knows `L`, the two goals may
  be replaced by the one collection, and nobody can tell. `sum_in_a_query`: for the first goals of a
  query this is so if `L` occurs nowhere else.
* **`sum_without_the_list`**: a machine that does so needs no more than a number for each such collection.
* `the_same_sum`, `the_same_error`: the kernel runs both on a list of numbers, and on one in which an
  answer is no number.

## Just outside

* `list_is_read`: if `L` is read afterwards, it is unbound after the one collection.
* `list_is_known`: if `L` is known beforehand, the two goals fail when the answers are others, and the one
  collection does not.
* For the error at the answer, and not at the end, see `CollectionsInPrologControls.error_now`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl.ListControls

open FunctionControls CollectionControls
open Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies (Tm Tp Op)
open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (StoreAlgebra)
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open Mettapedia.GSLT.LanguageDef.DestinationPassing (substitution_free_iff)
open Mettapedia.Algebra.Collections (Collector)
open Mettapedia.Machines.CreditSimulation (GoesOnFor)
open Mettapedia.Logic.LP hiding Atom
open Search.Commitment

/-! ## The goal that reads the list -/

/-- `sum_list(L, S)`. -/
structure Adding where
  list : Term terms
  sum : Term terms

/-- The sum of the numbers in a list, from the left, beginning with `z`. What is no list, or has an
element that is no number, raises an error. -/
def sumFrom : Tm → ℤ → Except Err ℤ
  | .pair a b, z => numberIn a >>= fun n => sumFrom b (z + n)
  | .atom s, z => if s = "[]" then .ok z else .error .notNumber
  | .var _, _ => .error .unbound
  | .num _, _ => .error .notNumber

/-- It reads the list out of the store, and puts the sum in its place. -/
def addsUp (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (b : Adding)
    (τ : Subst terms × ℕ) : Except Err (Option (Subst terms × ℕ)) :=
  (sumFrom (tree (τ.1.applyTerm b.list)) 0).map fun z => putIn S b.sum (.num z) τ

/-- The call `r(L, S)` is `sum_list(L, S)`. -/
def namesSum {S : Type} : Pending (Atom Name Op (Term terms)) S → Option Adding
  | .atom (.call .r [l, s]) => some ⟨l, s⟩
  | _ => none

/-- The goals beside Prolog's. -/
abbrev adders (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) :
    OtherGoals (Pending (Atom Name Op (Term terms))) (Builtin Adding) (Subst terms × ℕ)
      (Subst terms × ℕ) Err :=
  builtins (addsUp S) (fun _ => namesSum) fun g a => by
    cases a with
    | atom a =>
        cases a with
        | op _ => rfl
        | call rel args =>
            cases rel with
            | r => rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
            | _ => rfl
    | _ => rfl

/-- A program that does not change. -/
abbrev still (P : Clauses) :
    Present (headTemplates terms) (Subst terms × ℕ) Name Op Err (Subst terms × ℕ) where
  program _ := P
  errors _ := termErrors arithmetic (unknown P [])
  look _ _ _ _ _ := true

/-- Goals of all kinds. -/
abbrev Summed : Type → Type :=
  EitherForm (Pending (Atom Name Op (Term terms))) (Collecting Request (Builtin Adding))

/-- **Prolog with collections and `sum_list/2`.** -/
abbrev summing_ (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (P : Clauses) :
    GoalLanguage Summed (Subst terms × ℕ) ((Subst terms × ℕ) ⊕ Note Kind Tm) Err :=
  prologCollecting S (still P) (adders S) id (gatherings S)

/-! ## Examples -/

/-- What is seen of a query after `n` steps: for each answer the values of its `k` variables; whether the
search has ended; and its error. -/
def shown (P : Clauses) (n k : ℕ) (g : G k) : List (List Tm) × Bool × Option Err :=
  let start : Agenda Summed (Subst terms × ℕ) Unit :=
    ⟨(((g.body.map (Atom.map ofTree)).map
      (instAtom (headTemplates terms) fun i => .var i.val)).goals ()).map .inl, (Subst.id terms, k)⟩
  let x := (step addresses (summing_ kernelStore P).rules)^[n] (fromRoot start)
  ((plainly x.found).map fun s => (List.range k).map fun v => tree (s.1.applyTerm (.var v)),
    x.pending.isEmpty, x.raised)

/-- `findall(X, p(X), L), sum_list(L, S)`; the variables are `X`, `L`, `S`. -/
def twoGoals : G 3 :=
  .conj (collect "list" (.slot 0) (goal "p" [.slot 0]) (.slot 1)) (call .r [.slot 1, .slot 2])

/-- The same as one collection. -/
def oneGoal : G 3 := collect "total" (.slot 0) (goal "p" [.slot 0]) (.slot 2)

/-- Both come to 6. Who looks at `L` sees a difference, and nobody else does. -/
theorem the_same_sum :
    shown facts 40 3 twoGoals =
        ([[.var 0, .pair (.num 2) (.pair (.num 3) (.pair (.num 1) (.atom "[]"))), .num 6]], true,
          none) ∧
      shown facts 40 3 oneGoal = ([[.var 0, .var 1, .num 6]], true, none) := by
  decide +kernel

/-- Both raise the same error. -/
theorem the_same_error :
    shown odd 40 3 twoGoals = ([], true, some .notNumber) ∧
      shown odd 40 3 oneGoal = ([], true, some .notNumber) := by
  decide +kernel

/-- **If the list is read afterwards, it must be made**: `sum_list(L, S)` once more after the two goals, or
after the one, where `L` is unbound. -/
theorem list_is_read :
    (shown facts 60 3 (.conj twoGoals (call .r [.slot 1, .slot 2]))).2 = (true, none) ∧
      (shown facts 60 3 (.conj oneGoal (call .r [.slot 1, .slot 2]))).2 = (true, some .unbound) := by
  decide +kernel

/-- **If the place of the list is known beforehand, the answers have to fit**: with `L = []` the two goals
fail, and the one collection still has its sum. -/
theorem list_is_known :
    shown facts 60 3 (.conj (same (.slot 1) nil) twoGoals) = ([], true, none) ∧
      shown facts 60 3 (.conj (same (.slot 1) nil) oneGoal) =
        ([[.var 0, .atom "[]", .num 6]], true, none) := by
  decide +kernel

/-! ## What stands in the store -/

theorem numberIn_renumber (f : ℕ → ℕ) (u : Tm) : numberIn (renumber f u) = numberIn u := by
  cases u <;> rfl

theorem sumFrom_renumber (f : ℕ → ℕ) (u : Tm) (z : ℤ) : sumFrom (renumber f u) z = sumFrom u z := by
  induction u generalizing z with
  | pair a b _ ih =>
      change (numberIn (renumber f a) >>= fun n => sumFrom (renumber f b) (z + n)) = _
      rw [numberIn_renumber]
      exact congrArg (numberIn a >>= ·) (funext fun n => ih (z + n))
  | _ => rfl

/-- The sum of a list of copies is that of the collector. -/
theorem sumFrom_listOf (us : List Tm) (n : ℕ) (z : ℤ) : sumFrom (listOf n us) z =
    us.foldlM (Collector.summed numberIn (fun a b => .ok (a + b)) 0).step z := by
  induction us generalizing n z with
  | nil => rfl
  | cons u us ih =>
      rw [List.foldlM_cons]
      change (numberIn (renumber (n + ·) u) >>= fun m => sumFrom (listOf _ us) (z + m)) = _
      rw [numberIn_renumber]
      change _ = (numberIn u >>= fun m => .ok (z + m)) >>= _
      cases numberIn u with
      | error e => rfl
      | ok m => exact ih _ (z + m)

variable {k : ℕ}

theorem tree_filled {names : Fin k → ℕ} {u : Tm} (small : bound u ≤ k) :
    ∃ f : ℕ → ℕ, tree (instantiate (fun i => (.var (names i) : Term terms)) (ofTree (asText k u))) =
      renumber f u := by
  refine ⟨fun x => if inside : x < k then names ⟨x, inside⟩ else 0, ?_⟩
  induction u with
  | var x =>
      have inside : x < k := small
      change tree (instantiate _ (ofTree (if inside : x < k then .slot ⟨x, inside⟩ else .atom "?"))) =
        Tm.var (if inside : x < k then names ⟨x, inside⟩ else 0)
      rw [dite_eq_left inside, dite_eq_left inside]
      rfl
  | atom s => rfl
  | num z => rfl
  | pair a b iha ihb =>
      exact congrArg₂ Tm.pair (iha ((Nat.le_max_left ..).trans small))
        (ihb ((Nat.le_max_right ..).trans small))

/-- **What stands in a place that was free is what was put there**, but for the names of the new
variables. -/
theorem stands_there {σ : Subst terms × ℕ} {l : Term terms} (free : values.Free σ [l] ∅)
    (w : Tm) {σ' : Subst terms × ℕ}
    (told : values.Says σ ((termStore id arithmetic).fresh σ (bound w)).1
      (fun v f => [ofTree (asText (bound w) w)].map (fun p => values.inst p f) =
        [l].map (values.value v)) σ') :
    ∃ f : ℕ → ℕ, tree (σ'.1.applyTerm l) = renumber f w := by
  -- the new variables may still have any values
  have new : values.Free σ' (List.ofFn ((termStore id arithmetic).fresh σ (bound w)).1) ∅ := by
    intro v member r length
    obtain ⟨before, -⟩ := told.sound v member
    rw [List.length_ofFn] at length
    let f : Fin (bound w) → Term terms := fun i => r.get (i.cast length.symm)
    obtain ⟨v₁, inside, -, values₁⟩ := free v before [values.inst (ofTree (asText (bound w) w)) f] rfl
    obtain ⟨v₂, there, -, same⟩ := told.complete v₁ inside f values₁.symm
    refine ⟨v₂, there, fun _ none_ => none_.elim, ?_⟩
    rw [List.map_ofFn, show values.value v₂ ∘ _ = f from funext same]
    refine List.ext_getElem (by rw [List.length_ofFn, length]) fun i _ _ => ?_
    rw [List.getElem_ofFn]
    rfl
  obtain ⟨xs, are, -, -⟩ := (substitution_free_iff told.good.1).mp new
  have each : ∀ i, ∃ x : ℕ,
      σ'.1.applyTerm (((termStore id arithmetic).fresh σ (bound w)).1 i) = .var x := by
    intro i
    have member : σ'.1.applyTerm (((termStore id arithmetic).fresh σ (bound w)).1 i) ∈
        (List.ofFn ((termStore id arithmetic).fresh σ (bound w)).1).map σ'.1.applyTerm :=
      List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [are] at member
    obtain ⟨x, -, shape⟩ := List.mem_map.mp member
    exact ⟨x, shape.symm⟩
  choose names are using each
  have here : instantiate (fun i => σ'.1.applyTerm
      (((termStore id arithmetic).fresh σ (bound w)).1 i)) (ofTree (asText (bound w) w)) =
        σ'.1.applyTerm l :=
    (List.cons.inj (told.sound σ'.1 told.good.1).2).1
  rw [← here, funext are]
  exact tree_filled le_rfl

/-! ## The rule, for every program -/

/-- The terms of the goals beside Prolog's. -/
def addingTerms (T : Type) (b : Builtin Adding T) : List (Term terms) := [b.goal.list, b.goal.sum]

/-- Two such goals on paired terms. -/
def Adding.Same (pairs : Term terms → Term terms → Prop) (b b' : Adding) : Prop :=
  pairs b.list b'.list ∧ pairs b.sum b'.sum

theorem adders_written :
    TermsWritten (fun pairs _ b b' => Adding.Same pairs b.goal b'.goal) addingTerms where
  renamed _ _ := rfl
  same_iff := by
    intro pairs T b
    constructor
    · rintro ⟨list, sum⟩ t member
      simp only [addingTerms, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact list
      · exact sum
    · intro all
      exact ⟨all _ (by simp [addingTerms]), all _ (by simp [addingTerms])⟩

/-- **`sum_list/2` sees only the values of terms**, for every program and every query. -/
theorem adders_see (P : Clauses) (query : List (Term terms)) :
    SeesValuesAmong (S := termStore id arithmetic) (still P) (adders (termStore id arithmetic)) id
      values query (fun σ σ' => values.seen query σ = values.seen query σ')
        fun pairs _ b b' => Adding.Same pairs b.goal b'.goal := by
  refine builtins_see_values (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ => seesValues_termWorld (P := P) (unknown := unknown P []) arithmetic_blind)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl)
        (fun stores => stores.values.seen (List.forall₂_same.mpr stores.asked))
          (fun more _ _ same => ⟨more _ _ same.1, more _ _ same.2⟩) ?_ ?_
  · intro pairs σ σ' b b' stores same
    have read : sumFrom (tree (σ.1.applyTerm b.list)) 0 =
        sumFrom (tree (σ'.1.applyTerm b'.list)) 0 := by
      have copies := congrArg (sumFrom · 0) (copy_same stores.values same.1)
      simpa only [copyOf, sumFrom_renumber] using copies
    unfold addsUp
    rw [read]
    cases sumFrom (tree (σ'.1.applyTerm b'.list)) 0 with
    | error e => exact .error e
    | ok z => exact putIn_same stores same.2 (.num z)
  · intro pairs T p p' same
    cases same with
    | @atom a a' same =>
        cases same with
        | op _ => exact .none
        | @call rel args args' same =>
            cases rel with
            | r =>
                rcases same with _ | ⟨list, _ | ⟨sum, _ | _⟩⟩ <;>
                  first | exact .none | exact .some ⟨list, sum⟩
            | _ => exact .none
    | _ => exact .none

/-- Kinds with which the same is done. -/
abbrev Alike (t t' : Kind) : Prop := t.collector = t'.collector

/-- What somebody sees who does not see the kinds of collections. -/
def seesNoKind (query : List (Term terms)) :
    (Subst terms × ℕ) ⊕ Note Kind Tm → Set (List values.Value) ⊕ Option (ℕ × Tm)
  | .inl σ => .inl (values.seen query σ)
  | .inr (.opened _) => .inr none
  | .inr (.answered n v) => .inr (some (n, v))

/-- The search of `P`. -/
abbrev searchOfSums (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (P : Clauses) :=
  (summing_ S P).search ((adders S).collecting (gatherings S)).questions

/-- The search of `P`, for somebody who sees no kinds. -/
abbrev searched (P : Clauses) (query : List (Term terms)) :=
  (searchOfSums (termStore id arithmetic) P).watch (shownAs (seesNoKind query))

/-- **`findall(X, G, L), sum_list(L, S)` may be replaced by one collection that comes to the sum**, in
every program `P`, for every `X`, `G` and `S`, whatever goals `K` come after, whatever `rest` waits, and
whatever has been shown.

`free`: nobody else knows `L`; it may still have any value beside all that is `known`. What is `known`
are `X`, `G`, `S`, the query, and the terms of the goals that come after. `waiting`: other branches have
their own stores, and need not be looked at. -/
theorem sum_of_a_list (P : Clauses) {query : List (Term terms)}
    {found : List ((Subst terms × ℕ) ⊕ Note Kind Tm)} {σ : Subst terms × ℕ} {x g l s : Term terms}
    {u : List ℕ} {K : List (Summed (List ℕ))}
    {rest : Waiting (Agenda Summed (Subst terms × ℕ)) ((Subst terms × ℕ) ⊕ Note Kind Tm)}
    (good : values.Good σ) {known : Set (Term terms)} (knows : ∀ t ∈ known, values.Knows σ t)
    (place : values.Knows σ l) (free : values.Free σ [l] known) (asked : ∀ t ∈ query, t ∈ known)
    (inputs : x ∈ known ∧ g ∈ known ∧ s ∈ known)
    (later : ∀ a ∈ K, ∀ t ∈ termsAmong (termsCollecting addingTerms Request.terms) (List ℕ) a,
      t ∈ known)
    (apart : Apart ((u, .inr ⟨.inr (.collect ⟨.list, x, g, l, false⟩) :: K, σ⟩) :: rest))
    (waiting : ∀ v b, (v, .inr b) ∈ rest →
      BranchInOrder values query (termsCollecting addingTerms Request.terms) b)
    (raised : Option Err) :
    GoesOnFor (searched P query) (searched P query) 1 0
      ⟨found, (u, .inr ⟨.inr (.collect ⟨.summed, x, g, s, true⟩) :: K, σ⟩) :: rest, raised⟩
      ⟨found, (u, .inr ⟨.inr (.collect ⟨.list, x, g, l, false⟩) ::
        .inr (.other ⟨⟨l, s⟩⟩) :: K, σ⟩) :: rest, raised⟩ := by
  have sees := adders_see P query
  have collects := gatherings_see query
    (fun pairs T (b b' : Builtin Adding T) => Adding.Same pairs b.goal b'.goal)
      (Kinds := Alike) (fun same => same) fun _ => rfl
  have written := collections_write_terms adders_written
    (fun {pairs} {q} => requests_written (pairs := pairs) (Kinds := Alike) (fun _ => rfl) (q := q))
  have agree : ∀ o o', SameShown (fun σ σ' => values.seen query σ = values.seen query σ') Alike o o' →
      seesNoKind query o = seesNoKind query o' := by
    rintro (o | (t | ⟨n, v⟩)) (o' | (t' | ⟨n', v'⟩)) related <;> try exact related.elim
    · exact congrArg Sum.inl related
    · rfl
    · obtain ⟨rfl, rfl⟩ := related
      rfl
  have others : ∀ v b, (v, .inr b) ∈ rest → Agenda.Related (SameStores values query)
      (SameGoals (SameCollecting (fun pairs T (b b' : Builtin Adding T) =>
        Adding.Same pairs b.goal b'.goal) (Request.Same Alike))) (List ℕ) b b :=
    fun v b member => written.related_iff.mpr (waiting v b member)
  have moved : ∀ {b b' : Summed (List ℕ)}, (∀ c, Mentions b' c → False) →
      Apart ((u, .inr ⟨b :: K, σ⟩) :: rest) → Apart ((u, .inr ⟨b' :: K, σ⟩) :: rest) :=
    fun plain apart => apart.below List.prefix_rfl (by
      rintro c ⟨a, member, named⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact (plain c named).elim
      · exact ⟨a, List.mem_cons_of_mem _ member, named⟩)
  -- nothing here catches an error
  have calm : ∀ (e : Err) (K : List (Summed (List ℕ))),
      (summing_ (termStore id arithmetic) P).unwind e K = none := by
    intro e K
    induction K with
    | nil => rfl
    | cons a K ih =>
        have here : (summing_ (termStore id arithmetic) P).catches (List ℕ) e a = none := by
          rcases a with a | (a | q | ⟨n, q⟩ | ⟨n, q⟩ | ⟨n, q⟩) <;> rfl
        simp only [GoalLanguage.unwind, here, ih]
  -- the store in which the list has been put in its place
  have put : ∀ xs : List Tm, ∃ σ', putIn (termStore id arithmetic) l (listOf 0 xs) σ = some σ' ∧
      SameStores values query (fun t t' => t = t' ∧ t ∈ known) σ σ' ∧
        ∀ z, sumFrom (tree (σ'.1.applyTerm l)) z = sumFrom (listOf 0 xs) z := by
    intro xs
    obtain ⟨a, entered, told, same⟩ := free_place (B := Text (headTemplates terms) Name Op) free good
      place knows (ofTree (asText (bound (listOf 0 xs)) (listOf 0 xs))) .nil
    refine ⟨a.store, congrArg (Option.map _) entered, ⟨same, fun t member => ⟨rfl, asked t member⟩⟩,
      fun z => ?_⟩
    obtain ⟨f, shape⟩ := stands_there (free.mono fun _ none_ => none_.elim) (listOf 0 xs) told
    rw [shape, sumFrom_renumber]
  choose after fits hidden reads using put
  -- first the kind says that only the sum is wanted, and then the two goals become one
  refine GoesOnFor.trans (s := 1) (k := 0) (s' := 1) (k' := 0) (list_then_function
    (q := ⟨.summed, x, g, l, false⟩) (q' := ⟨.summed, x, g, s, true⟩)
    (b := .inr (.other ⟨⟨l, s⟩⟩)) sees collects agree (fun _ => rfl) (fun _ => rfl) rfl rfl rfl (fun xs => ?_)
      (moved (fun _ named => named.elim) apart) (fun _ => rfl) rfl
        (fun e c b' caught => by rw [calm] at caught; cases caught)
          (known := fun t => t ∈ known) (after := after) (fun xs => ?_) hidden (fun found' xs => ?_)
            ⟨rfl, rfl, ⟨rfl, inputs.1⟩, ⟨rfl, inputs.2.1⟩, ⟨rfl, inputs.2.2⟩⟩
              (fun a member => written.goal_iff.mpr fun t inside => ⟨rfl, later a member t inside⟩)
                others raised) ?_
  · change Collector.errorOf ((Collector.listed (ε := Err)).after xs) = none
    rw [Collector.after_listed]
    rfl
  · change putResult (resultOf (termStore id arithmetic) ⟨.summed, x, g, l, false⟩)
      ((Collector.listed.andThen fun us => .ok (some (Gathered.all us))).result xs) σ = _
    rw [Collector.result_listed_andThen]
    exact congrArg Except.ok (fits xs)
  · -- the goal reads the sum of the list that stands there
    have sum : addsUp (termStore id arithmetic) ⟨l, s⟩ (after xs) =
        ((gatherings (O := Builtin Adding) (termStore id arithmetic)).collections
          (Subst terms × ℕ)).comesTo ⟨.summed, x, g, s, true⟩ xs (after xs) := by
      change (sumFrom (tree ((after xs).1.applyTerm l)) 0).map
          (fun z => putIn (termStore id arithmetic) s (.num z) (after xs)) =
        putResult (resultOf (termStore id arithmetic) ⟨.summed, x, g, s, true⟩)
          ((Collector.listed.andThen fun us => .ok (some (Gathered.all us))).result xs) (after xs)
      rw [reads, sumFrom_listOf, Collector.result_listed_andThen]
      change _ = if true = true then
        putResult (fun w τ => .ok (putIn (termStore id arithmetic) s w τ))
          (xs.foldlM (Collector.summed numberIn (fun a b => .ok (a + b)) 0).step 0 >>= summing.finish)
            (after xs) else .ok (putIn (termStore id arithmetic) s (listOf 0 xs) (after xs))
      rw [ite_eq_left rfl]
      cases xs.foldlM (Collector.summed numberIn (fun a b => .ok (a + b)) 0).step 0 <;> rfl
    rw [← sum]
    have move : ∀ o : Except Err (Option (Subst terms × ℕ)), Collections.AtOnce
        ((atOnce o : Move (Agenda (EitherForm (Pending (Atom Name Op (Term terms))) (Builtin Adding))
          (Subst terms × ℕ)) (Subst terms × ℕ) Err (List ℕ)).map
            ((besides (Q := Request)).agenda _) (Sum.inl (β := Note Kind Tm))) o := by
      rintro (e | _ | τ)
      · exact .raises e
      · exact .fails
      · exact .next τ
    exact move _
  · refine another_kind (q := ⟨.summed, x, g, l, false⟩) (q' := ⟨.list, x, g, l, false⟩) sees collects
      agree (fun _ => rfl) (fun _ => rfl) ?_ (pairs := fun t t' => t = t' ∧ values.Knows σ t)
        ⟨.refl good, fun t member => ⟨rfl, knows t (asked t member)⟩⟩
          ⟨rfl, rfl, ⟨rfl, knows _ inputs.1⟩, ⟨rfl, knows _ inputs.2.1⟩, ⟨rfl, place⟩⟩
            (fun a member => ?_) others raised
    · exact apart.below List.prefix_rfl (by
        rintro c ⟨a, member, named⟩
        rcases List.mem_cons.mp member with rfl | member
        · exact named.elim
        rcases List.mem_cons.mp member with rfl | member
        · exact named.elim
        · exact ⟨a, List.mem_cons_of_mem _ member, named⟩)
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨⟨rfl, place⟩, rfl, knows _ inputs.2.2⟩
      · exact written.goal_iff.mpr fun t inside => ⟨rfl, knows t (later a member t inside)⟩

/-- A variable of a query is free beside all terms in which it does not occur. -/
theorem free_in_a_query (k i : ℕ) : values.Free (Subst.id terms, k) [.var i]
    {t | values.Knows (Subst.id terms, k) t ∧ i ∉ t.freeVars} :=
  (substitution_free_iff
    (empty_good (name := id) (injective := Function.injective_id) arithmetic k).1).mpr
    ⟨[i], rfl, List.nodup_singleton i, fun t other x member => by
      obtain rfl := List.mem_singleton.mp member
      rw [Subst.applyTerm_id]
      exact other.2⟩

/-- **So a query may begin with the two goals or with the one**, if the variable `L` occurs nowhere else:
not in `X`, `G` and `S`, not in the goals `K` that come after, and nobody asks for its value. This is all
that is assumed: `k` is the number of the variables of the query, and the only scope is the whole
search (`names`). -/
theorem sum_in_a_query (P : Clauses) {k i : ℕ} (inside : i < k) {query : List (Term terms)}
    {x g s : Term terms} {K : List (Summed (List ℕ))}
    (elsewhere : ∀ t ∈ x :: g :: s :: (query ++
      K.flatMap (termsAmong (termsCollecting addingTerms Request.terms) (List ℕ))),
        values.Knows (Subst.id terms, k) t ∧ i ∉ t.freeVars)
    (names : ∀ a ∈ K, ∀ c, Mentions a c → c = []) :
    GoesOnFor (searched P query) (searched P query) 1 0
      ⟨[], [([], .inr ⟨.inr (.collect ⟨.summed, x, g, s, true⟩) :: K, (Subst.id terms, k)⟩)], none⟩
      ⟨[], [([], .inr ⟨.inr (.collect ⟨.list, x, g, .var i, false⟩) ::
        .inr (.other ⟨⟨.var i, s⟩⟩) :: K, (Subst.id terms, k)⟩)], none⟩ := by
  refine sum_of_a_list P (empty_good arithmetic k)
    (known := {t | values.Knows (Subst.id terms, k) t ∧ i ∉ t.freeVars}) (fun t other => other.1)
    (knows_earlier (name := id) arithmetic inside _) (free_in_a_query k i)
      (fun t member => elsewhere t ?_)
        ⟨elsewhere x (by simp), elsewhere g (by simp), elsewhere s (by simp)⟩
          (fun a member t written => elsewhere t ?_) ?_ (fun v b none_ => by cases none_) none
  · simp [member]
  · have there := List.mem_flatMap.mpr ⟨a, member, written⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ there)))
  · refine apart_cons.mpr ⟨fun e none_ => (by cases none_), ?_, ⟨.nil, fun w b none_ => by
      cases none_⟩⟩
    rintro _ ⟨rfl⟩ c ⟨a, member, named⟩ -
    rcases List.mem_cons.mp member with rfl | member
    · exact named.elim
    · exact names a member c named

/-- What a machine keeps that runs `withoutLists`: the answers, and the state of a collector for each
collection. For one that was opened as `summed` this is a number, or an error. -/
abbrev kept (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) :=
  serviceDigest (withoutLists (O := Builtin Adding) (ω := Subst terms × ℕ) S)

/-- The machine that keeps no more. -/
abbrev addingUp (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (P : Clauses) :=
  digestedMachine (S := List ℕ) addresses (((adders S).collecting (gatherings S)).questions.agenda _)
    (kept S) (keptRules (adders S) (fun found => moment ((still P).atomics S found)) id id
      (withoutLists S))

/-- It goes on for the search with the whole history. -/
theorem adding_up_goes_on (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (P : Clauses)
    {x : Progress (List ℕ) ((Subst terms × ℕ) ⊕ Note Kind Tm)
      (Agenda Summed (Subst terms × ℕ) (List ℕ)) Err}
    (touch : InTouch (withoutLists S) x) :
    GoesOnFor (addingUp S P) ((searchOfSums S P).watch (kept S).sees) 1 0
      ((kept S).read x) x :=
  collecting_running (adders S) (fun found => moment ((still P).atomics S found)) id id
    (withoutLists S) (fun {S₁ p τ q} asked => by
      cases p with
      | atom a => exact calls_served asked
      | _ => cases asked) addresses touch

/-- The answers, for somebody who sees the values of the query, whether the search has ended, and its
error. Nothing is seen of collections. -/
abbrev answersOnly (query : List (Term terms))
    (seen : List ((Subst terms × ℕ) ⊕ Note Kind Tm) × Option Err) :
    List (Set (List values.Value)) × Option Err :=
  ((plainly seen.1).map (values.seen query), seen.2)

/-- **What goes on for a state of the search, goes on for it also if no list is kept.** `x` is a state to
which a run comes, so that every goal knows its collection (`InTouch`). -/
theorem without_lists_too (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (P : Clauses)
    (query : List (Term terms)) {x y : Progress (List ℕ) ((Subst terms × ℕ) ⊕ Note Kind Tm)
      (Agenda Summed (Subst terms × ℕ) (List ℕ)) Err}
    (touch : InTouch (withoutLists (O := Builtin Adding) (ω := Subst terms × ℕ) S) x)
    (goes : GoesOnFor
      ((searchOfSums S P).watch (shownAs (seesNoKind query)))
      ((searchOfSums S P).watch (shownAs (seesNoKind query))) 1 0 x y) :
    GoesOnFor ((addingUp S P).watch (shownAs (values.seen query)))
      ((searchOfSums S P).watch (answersOnly query)) 1 0 ((kept S).read x) y := by
  have first := (adding_up_goes_on S P touch).watch (shownAs (values.seen query))
  have second := goes.watch fun seen => (seen.1.filterMap Sum.getLeft?, seen.2)
  have looks : ∀ found : List ((Subst terms × ℕ) ⊕ Note Kind Tm),
      (found.map (seesNoKind query)).filterMap Sum.getLeft? =
        (plainly found).map (values.seen query) := by
    intro found
    induction found with
    | nil => rfl
    | cons o found ih =>
        rcases o with o | (t | ⟨n, v⟩)
        · exact congrArg (List.cons _) ih
        · exact ih
        · exact ih
  have same : ((searchOfSums S P).watch (shownAs (seesNoKind query))).watch
      (fun seen => (seen.1.filterMap Sum.getLeft?, seen.2)) =
        (searchOfSums S P).watch (answersOnly query) := by
    have views : (fun seen : List ((Subst terms × ℕ) ⊕ Note Kind Tm) × Option Err =>
        ((seen.1.map (seesNoKind query)).filterMap Sum.getLeft?, seen.2)) = answersOnly query :=
      funext fun seen => Prod.ext (looks seen.1) rfl
    change (searchOfSums S P).watch
      (fun seen => ((seen.1.map (seesNoKind query)).filterMap Sum.getLeft?, seen.2)) = _
    rw [views]
  rw [same] at second
  exact GoesOnFor.trans (s := 1) (k := 0) (s' := 1) (k' := 0) first second

/-- **And so no list is ever made.** The query begins with `findall(X, G, L), sum_list(L, S)`, and `L`
occurs nowhere else. The machine asks for the one collection, and keeps a number for it, or an error.
It goes on for the search that makes the list and adds up its numbers: the same answers, in the same
order and number, the same end and the same error. `plain`: the goals after the two do not belong to a
collection that was opened before. -/
theorem sum_without_the_list (P : Clauses) {k i : ℕ} (inside : i < k) {query : List (Term terms)}
    {x g s : Term terms} {K : List (Summed (List ℕ))}
    (elsewhere : ∀ t ∈ x :: g :: s :: (query ++
      K.flatMap (termsAmong (termsCollecting addingTerms Request.terms) (List ℕ))),
        values.Knows (Subst.id terms, k) t ∧ i ∉ t.freeVars)
    (names : ∀ a ∈ K, ∀ c, Mentions a c → c = [])
    (plain : ∀ a ∈ K, Attached (withoutLists (O := Builtin Adding) (ω := Subst terms × ℕ)
      (termStore id arithmetic)) [] a) :
    GoesOnFor ((addingUp (termStore id arithmetic) P).watch (shownAs (values.seen query)))
      ((searchOfSums (termStore id arithmetic) P).watch (answersOnly query)) 1 0
      ((kept (termStore id arithmetic)).read
        ⟨[], [([], .inr ⟨.inr (.collect ⟨.summed, x, g, s, true⟩) :: K, (Subst.id terms, k)⟩)], none⟩)
      ⟨[], [([], .inr ⟨.inr (.collect ⟨.list, x, g, .var i, false⟩) ::
        .inr (.other ⟨⟨.var i, s⟩⟩) :: K, (Subst.id terms, k)⟩)], none⟩ := by
  refine without_lists_too _ P query (.start fun a member => ?_)
    (sum_in_a_query P inside elsewhere names)
  rcases List.mem_cons.mp member with rfl | member
  · exact fun _ => rfl
  · exact plain a member

end ISOProlog.ClausesWithControl.ListControls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.ListControls.the_same_sum
#print axioms ISOProlog.ClausesWithControl.ListControls.the_same_error
#print axioms ISOProlog.ClausesWithControl.ListControls.list_is_read
#print axioms ISOProlog.ClausesWithControl.ListControls.list_is_known
#print axioms ISOProlog.ClausesWithControl.ListControls.stands_there
#print axioms ISOProlog.ClausesWithControl.ListControls.adders_see
#print axioms ISOProlog.ClausesWithControl.ListControls.sum_of_a_list
#print axioms ISOProlog.ClausesWithControl.ListControls.sum_in_a_query
#print axioms ISOProlog.ClausesWithControl.ListControls.sum_without_the_list

end Axioms
