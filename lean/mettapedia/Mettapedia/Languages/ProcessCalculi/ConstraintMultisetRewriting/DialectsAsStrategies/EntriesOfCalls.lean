module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.MeaningOfStores
public import Mettapedia.GSLT.LanguageDef.FirstOrderValues

/-!
# The entry of a call, and the way back

A call can be evaluated as a function if somebody says how it is meant: which arguments are its
inputs, how far these are looked into, and which arguments are places for the results. This module
says when this is right. It is a test on the store at the call. Then it puts the pieces together:
the test, the evaluation, and the results that are bound to the places.

## The idea

The inputs are read as far as the evaluation looks. What is below is a *part*, about which nothing
is asked, and nothing is assumed: it may be anything, an unbound variable, too. So the evaluation
has to be right for all values of the parts (`Set.univ`), and it gets the inputs as templates over
the parts. The results come back as templates over the same parts, and are bound to the places.

This is right if the places are free beside the parts (`TermValues.Free`). For terms of first order
that means what one expects: they are unbound, no two the same, and none occurs in an input.

## What is proved

* `ReadAs.called`: a call that is read in this way is made as its pattern says.
* `Evaluates.binds`: the results are bound to the places, which never fails.
* **`Evaluates.replaces_call`**: a call that was evaluated for its only answer may be replaced, at
  any moment of a search, by binding its results. The search shows the same answers in the same
  order and number and has the same end; the state is in order again, and `n + 1` steps are saved.
* `Evaluates.replaces_failure`, `Evaluates.replaces_first`: the same for a call without an answer,
  and for a call of which only the first answer counts, because a commitment comes next.
* `readAs_iff_firstOrder`, `readAs_of_test`: the test at the entry for terms of first order. Whether
  an output occurs in an input can be asked at the entry, before it is known how far the inputs will
  be looked into.
* `seesValues_firstOrder`: for terms of first order, primitives, tests and errors see only values if
  they read their arguments through the store, and do not depend on the names of variables.

## What is not covered

Goals that wait for one of the places. The search has none, and where there are some, a place on
which a goal waits is not free: this goal may say what values it can have.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing
open Search.Commitment

/-! ## How a call is read -/

section Reading

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S} (V : TermValues L X) {k : ℕ}

/-- **How a call is read.** `places` has a template for each input of the call, and nothing for each
output. The inputs look like their templates over the terms `parts`, and the outputs are free beside
these. Nothing is said of the parts. -/
structure ReadAs (σ : Store) (args : List Term) (parts : Fin k → Term)
    (places : List (Option (L.Tmpl k))) : Prop where
  good : V.Good σ
  knownArgs : ∀ a ∈ args, V.Knows σ a
  knownParts : ∀ i, V.Knows σ (parts i)
  inputs : List.Forall₂ (fun place a => ∀ p, place = some p → ∀ v ∈ X.solutions σ,
    V.value v a = V.inst p fun i => V.value v (parts i)) places args
  outputs : V.Free σ (outputsOf places args) {t | ∃ i, t = parts i}

/-- The values of some templates, as functions of the values of the parts. -/
def overParts (ts : List (L.Tmpl k)) : List ((Fin k → V.Value) → V.Value) :=
  ts.map fun t f => V.inst t f

/-- **The call as the evaluation sees it.** -/
def patternOf (places : List (Option (L.Tmpl k))) : Pattern (Fin k → V.Value) V.Value :=
  places.map (Option.map fun p f => V.inst p f)

/-- The terms that are bound to the outputs, if the results are `outs`. -/
def resultTerms (places : List (Option (L.Tmpl k))) (outs : List (L.Tmpl k)) (parts : Fin k → Term) :
    List Term :=
  instArgs L (outputsOf places outs) parts

variable {V} {σ : Store} {args : List Term} {parts : Fin k → Term}
  {places : List (Option (L.Tmpl k))} {outs : List (L.Tmpl k)}

theorem outputsOf_length {α T T' : Type} (as : List (Option α)) {l : List T} {l' : List T'}
    (same : l.length = l'.length) : (outputsOf as l).length = (outputsOf as l').length := by
  induction as generalizing l l' with
  | nil => rfl
  | cons a as ih =>
      cases l with
      | nil =>
          obtain rfl := List.length_eq_zero_iff.mp same.symm
          cases a <;> rfl
      | cons x l =>
          cases l' with
          | nil => cases same
          | cons x' l' =>
              cases a with
              | none => exact congrArg Nat.succ (ih (Nat.succ.inj same))
              | some a => exact ih (Nat.succ.inj same)

theorem ReadAs.meets (read : ReadAs V σ args parts places) {v : X.Valuation}
    (member : v ∈ X.solutions σ) :
    Meets (patternOf V places) (fun i => V.value v (parts i)) (args.map (V.value v)) := by
  refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (read.inputs.imp ?_))
  intro place a reads x same
  obtain ⟨p, rfl, rfl⟩ := Option.map_eq_some_iff.mp same
  exact reads p rfl v member

/-- **A call that is read in this way is made as its pattern says**, whatever the parts are. -/
theorem ReadAs.called (read : ReadAs V σ args parts places) :
    Called V Set.univ (fun v i => V.value v (parts i)) σ args (patternOf V places) where
  good := read.good
  known := read.knownArgs
  inside _ member := ⟨Set.mem_univ _, read.meets member⟩
  free v member l meets := by
    have lengths : l.length = args.length := by
      have first := meets.length_eq
      have second := read.inputs.length_eq
      rw [patternOf, List.length_map] at first
      exact first.symm.trans second
    obtain ⟨v', inside, same, values⟩ :=
      read.outputs v member (outputsOf places l) (outputsOf_length places lengths)
    have world : (fun i => V.value v' (parts i)) = fun i => V.value v (parts i) :=
      funext fun i => same _ ⟨i, rfl⟩
    refine ⟨v', inside, world, ?_⟩
    have meets' := read.meets inside
    rw [world] at meets'
    refine (meets'.eq_iff meets).mpr ?_
    rw [patternOf, outputsOf_map_left, outputsOf_map_left, outputsOf_map, values]
  stable _ _ alike := funext fun i => alike _ (read.knownParts i)

variable {R : Errors Term Store Rel Op ε} {tries : ClausesTried Rel (Fin k → V.Value) V}
  {rules : List (Rule L (Text L Rel Op))} {c b : Bool} {m n : ℕ} {d : Demand}

/-- **The results are bound to the outputs.** They are templates over the parts, so nothing has to
be copied of what was not looked at. The unification never fails, and the store then says of the
arguments that they have the values that were found, and nothing else. -/
theorem Evaluates.binds (read : ReadAs V σ args parts places)
    (eval : Evaluates V Set.univ R tries c m n b
      (.clauses d rules (patternOf V places) (some (overParts V outs)))) :
    ∃ σ', unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' ∧
      Returned V (fun v i => V.value v (parts i)) σ args (overParts V outs) σ' := by
  have bound := eval.bind read.called (results := resultTerms places outs parts)
    (V.knows_instArgs _ read.knownParts) fun v _ => by
      rw [resultTerms, V.values_inst, patternOf, outputsOf_map_left, overParts, outputsOf_map,
        List.map_map]
      rfl
  rwa [patternOf, outputsOf_map_left] at bound

end Reading

/-! ## The whole rule -/

section Rule

variable {Term Store Rel Op ε : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {k : ℕ}
  {query : List Term} {W : World L Store Rel Op ε (Text L Rel Op)}
  {tries : ClausesTried Rel (Fin k → V.Value) V} {rules : List (Rule L (Text L Rel Op))}
  {found : List Store} {c b : Bool} {m n : ℕ} {d : Demand} {rel : Rel} {σ : Store}
  {args : List Term} {parts : Fin k → Term} {places : List (Option (L.Tmpl k))}
  {outs : List (L.Tmpl k)} {u : List ℕ} {K : List (Pending (Atom Rel Op Term) (List ℕ))}
  {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {raised : Option ε}

/-- **A call may be evaluated for its only answer**, at any moment of a search. Read the call, evaluate
it, bind the results: this never fails, and leaves the search in order. It then shows the same
answers in the same order and number, and has the same end, as if it had run the call, and `n + 1`
of its steps are saved. -/
theorem Evaluates.replaces_call (sees : SeesValues V query W) (steady : Steady W found)
    (sifts : Sifts V Set.univ tries W found) (read : ReadAs V σ args parts places)
    (known : (W.errors found).unknown rel = none) (tried : tries rel (patternOf V places) rules)
    (eval : Evaluates V Set.univ (W.errors found) tries c m n b
      (.clauses .only rules (patternOf V places) (some (overParts V outs))))
    (orderly : Orderly V query
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩) :
    ∃ σ', unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' ∧
      Orderly V query ⟨found, (u, .inr ⟨K, σ'⟩) :: rest, raised⟩ ∧
      ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query))).Saves (n + 1)
        ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
        ⟨found, (u, .inr ⟨K, σ'⟩) :: rest, raised⟩ := by
  obtain ⟨σ', unified, returned⟩ := eval.binds read
  exact ⟨σ', unified, orderly.later returned.good returned.keeps,
    eval.only_answer_bound sees steady sifts tried known read.called orderly returned⟩

/-- **A call that was evaluated and has no answer** may be left, and what else waits comes next. -/
theorem Evaluates.replaces_failure (steady : Steady W found)
    (sifts : Sifts V Set.univ tries W found) (read : ReadAs V σ args parts places)
    (known : (W.errors found).unknown rel = none) (tried : tries rel (patternOf V places) rules)
    (eval : Evaluates V Set.univ (W.errors found) tries c m n b
      (.clauses d rules (patternOf V places) none))
    (orderly : Orderly V query
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩) :
    Orderly V query ⟨found, rest, raised⟩ ∧
      ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query))).Saves (n + 1)
        ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩
        ⟨found, rest, raised⟩ :=
  ⟨⟨(apart_cons.mp orderly.apart).2.2,
      fun w b member => orderly.inOrder w b (List.mem_cons_of_mem _ member)⟩,
    eval.no_answer_seen steady sifts tried known read.called orderly⟩

/-- **A call of which only the first answer counts**: a commitment comes next, to a scope in which the
call is. The commitment is made at once. -/
theorem Evaluates.replaces_first {s : List ℕ} (within : s <+: u) (sees : SeesValues V query W)
    (steady : Steady W found) (sifts : Sifts V Set.univ tries W found)
    (read : ReadAs V σ args parts places) (known : (W.errors found).unknown rel = none)
    (tried : tries rel (patternOf V places) rules)
    (eval : Evaluates V Set.univ (W.errors found) tries c m n b
      (.clauses .first rules (patternOf V places) (some (overParts V outs))))
    (orderly : Orderly V query
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: .commit s :: K, σ⟩) :: rest, raised⟩) :
    ∃ σ', unifyAll S (outputsOf places args) (resultTerms places outs parts) σ = some σ' ∧
      Orderly V query
        ⟨found, (u, .inr ⟨K, σ'⟩) :: rest.filter (fun e => !addresses.covers s e.1), raised⟩ ∧
      ((treeMachine (prologRules L S W)).watch (shownAs (V.seen query))).Saves (n + 2)
        ⟨found, (u, .inr ⟨.atom (.call rel args) :: .commit s :: K, σ⟩) :: rest, raised⟩
        ⟨found, (u, .inr ⟨K, σ'⟩) :: rest.filter (fun e => !addresses.covers s e.1),
          raised⟩ := by
  obtain ⟨σ', unified, returned⟩ := eval.binds read
  exact ⟨σ', unified, ((orderly.later returned.good returned.keeps).later returned.good
    fun _ known => known).fewer _,
    eval.first_answer_bound within sees steady sifts tried known read.called orderly returned⟩

end Rule

/-! ## Terms of first order -/

section FirstOrder

open Mettapedia.Logic.LP
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open UnificationRenaming (rename)
open VariantMatching (Occurs VariantBatch)

universe r

variable {σ : LPSignature.{0, 0, r, 0}} [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols] {name : ℕ → σ.vars} {Rel Op ε : Type} {k : ℕ}
  {injective : Function.Injective name}

section Entry

variable {prim : Op → List (Term σ) → Subst σ × ℕ → Option (Term σ)}
  {test : Op → List (Term σ) → Subst σ × ℕ → Option Bool} {store : Subst σ × ℕ}
  {args : List (Term σ)} {parts : Fin k → Term σ} {places : List (Option (HeadPattern σ (Fin k)))}

/-- **The test at the entry, no weaker and no stricter than it has to be.** A call is read in the
right way if and only if, seen through the store, the inputs look like their templates over the
parts, and the outputs are unbound variables, no two the same, that occur in none of the parts. -/
theorem readAs_iff_firstOrder (good : (substitutionValues prim test injective).Good store)
    (knownArgs : ∀ a ∈ args, (substitutionValues prim test injective).Knows store a)
    (knownParts : ∀ i, (substitutionValues prim test injective).Knows store (parts i)) :
    ReadAs (substitutionValues prim test injective) store args parts places ↔
      List.Forall₂ (fun place a => ∀ p, place = some p →
        store.1.applyTerm a = store.1.applyTerm (instantiate parts p)) places args ∧
      ∃ xs : List σ.vars, (outputsOf places args).map store.1.applyTerm = xs.map Term.var ∧
        xs.Nodup ∧ ∀ i, ∀ x ∈ xs, x ∉ (store.1.applyTerm (parts i)).freeVars := by
  constructor
  · intro read
    refine ⟨read.inputs.imp fun place a reads p same =>
      (substitution_reads_iff good.1).mp (reads p same), ?_⟩
    obtain ⟨xs, shape, distinct, apart⟩ := (substitution_free_iff good.1).mp read.outputs
    exact ⟨xs, shape, distinct, fun i => apart _ ⟨i, rfl⟩⟩
  · rintro ⟨inputs, xs, shape, distinct, apart⟩
    refine ⟨good, knownArgs, knownParts, inputs.imp fun place a reads p same =>
      (substitution_reads_iff good.1).mpr (reads p same),
      (substitution_free_iff good.1).mpr ⟨xs, shape, distinct, ?_⟩⟩
    rintro _ ⟨i, rfl⟩
    exact apart i

/-- **The test may be made at the entry on the inputs as they are**, before anybody looks into them:
no output occurs in an input. Then it is right for every reading that uses all its parts. -/
theorem readAs_of_test (good : (substitutionValues prim test injective).Good store)
    (knownArgs : ∀ a ∈ args, (substitutionValues prim test injective).Knows store a)
    (knownParts : ∀ i, (substitutionValues prim test injective).Knows store (parts i))
    {xs : List σ.vars} (unbound : (outputsOf places args).map store.1.applyTerm = xs.map Term.var)
    (distinct : xs.Nodup)
    (apart : List.Forall₂ (fun place a => place.isSome →
      ∀ x ∈ xs, x ∉ (store.1.applyTerm a).freeVars) places args)
    (reads : List.Forall₂ (fun place a => ∀ p, place = some p →
      store.1.applyTerm a = store.1.applyTerm (instantiate parts p)) places args)
    (used : ∀ i, ∃ p, some p ∈ places ∧ i ∈ p.freeVars) :
    ReadAs (substitutionValues prim test injective) store args parts places := by
  refine (readAs_iff_firstOrder good knownArgs knownParts).mpr
    ⟨reads, xs, unbound, distinct, fun i x member occurs => ?_⟩
  obtain ⟨p, there, inside⟩ := used i
  have both : ∃ a, (∀ x ∈ xs, x ∉ (store.1.applyTerm a).freeVars) ∧
      store.1.applyTerm a = store.1.applyTerm (instantiate parts p) := by
    clear unbound used
    induction reads with
    | nil => cases there
    | @cons place a places args first _ ih =>
        cases apart with
        | cons away others =>
            rcases List.mem_cons.mp there with rfl | there
            · exact ⟨a, away rfl, first p rfl⟩
            · exact ih (fun b member => knownArgs b (List.mem_cons_of_mem _ member)) others there
  obtain ⟨a, away, looks⟩ := both
  refine away x member ?_
  rw [looks, applyTerm_instantiate]
  exact mem_freeVars_instantiate_iff.mpr ⟨i, inside, occurs⟩

end Entry

section Blind

variable {value : Op → List (Term σ) → Option (Term σ)} {holds : Op → List (Term σ) → Option Bool}
  {query : List (Term σ)}
  {W : World (headTemplates σ) (Subst σ × ℕ) Rel Op ε (Text (headTemplates σ) Rel Op)}
  {primRaises testRaises : List (Subst σ × ℕ) → Op → List (Term σ) → Option ε}

/-- **Which primitives and tests see only values, for terms of first order.** They read their
arguments through the store, and do not depend on the names of the variables that they find there.
A primitive makes no new variable. This holds for arithmetic, for comparing numbers, for the type of
a term, its arguments and its functor, and for asking whether two terms are the same. It does not
hold for the order of unbound variables. -/
theorem seesValues_firstOrder
    (program : ∀ {found found' : List (Subst σ × ℕ)},
      found.map ((substitutionValues (fun op args store => value op (args.map store.1.applyTerm))
        (fun op args store => holds op (args.map store.1.applyTerm)) injective).seen query) =
      found'.map ((substitutionValues (fun op args store => value op (args.map store.1.applyTerm))
        (fun op args store => holds op (args.map store.1.applyTerm)) injective).seen query) →
      W.program found = W.program found' ∧
        (W.errors found).unknown = (W.errors found').unknown ∧
        primRaises found = primRaises found' ∧ testRaises found = testRaises found')
    (primReads : ∀ found op args store,
      (W.errors found).prim op args store = primRaises found op (args.map store.1.applyTerm))
    (testReads : ∀ found op args store,
      (W.errors found).test op args store = testRaises found op (args.map store.1.applyTerm))
    (primBlind : ∀ found op ps qs, VariantBatch ps qs →
      primRaises found op ps = primRaises found op qs)
    (testBlind : ∀ found op ps qs, VariantBatch ps qs →
      testRaises found op ps = testRaises found op qs)
    (holdsBlind : ∀ op ps qs, VariantBatch ps qs → holds op ps = holds op qs)
    (valueBlind : ∀ op ps (names : σ.vars → σ.vars), Set.InjOn names {x | Occurs ps x} →
      value op (ps.map (rename names)) = (value op ps).map (rename names))
    (valueOld : ∀ op ps t, value op ps = some t → ∀ x ∈ t.freeVars, Occurs ps x) :
    SeesValues (substitutionValues (fun op args store => value op (args.map store.1.applyTerm))
      (fun op args store => holds op (args.map store.1.applyTerm)) injective) query W where
  program shown := (program shown).1
  unknown shown := (program shown).2.1
  primError {found found'} shown pairs τ τ' same op args args' paired := by
    rw [primReads, primReads, (program shown).2.2.1]
    exact same.read_eq (primBlind found' op) paired
  testError {found found'} shown pairs τ τ' same op args args' paired := by
    rw [testReads, testReads, (program shown).2.2.2]
    exact same.read_eq (testBlind found' op) paired
  prim same op args args' paired := same.reads_value (valueBlind op) (valueOld op) paired
  test same op args args' paired := by
    have equal := same.read_eq (holdsBlind op) paired
    exact ⟨fun yes => equal.symm.trans yes, fun yes => equal.trans yes⟩

end Blind

end FirstOrder

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.ReadAs.called
#print axioms ISOProlog.ClausesWithControl.Evaluates.binds
#print axioms ISOProlog.ClausesWithControl.Evaluates.replaces_call
#print axioms ISOProlog.ClausesWithControl.Evaluates.replaces_failure
#print axioms ISOProlog.ClausesWithControl.Evaluates.replaces_first
#print axioms ISOProlog.ClausesWithControl.readAs_iff_firstOrder
#print axioms ISOProlog.ClausesWithControl.readAs_of_test
#print axioms ISOProlog.ClausesWithControl.seesValues_firstOrder

end Axioms
