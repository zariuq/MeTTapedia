module

public import Mettapedia.Algebra.Collections.FoldsOverJoins
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CollectionsInProlog

/-!
# Calls of facts as joins of tables

`CollectionsInProlog` says that calls of facts, one after the other, give the answers of a nested loop
over the facts, as stores of the search. This module says it in terms of values. A table is a list of
facts, and each fact a list of values. The answers of the calls are, in order, the choices of one fact
from the table of each call that fit together (`fitting`), and the store of an answer says of the
variables of the goal just that the calls have the values of these facts (`nested_says`).

For `r(X, Y), s(Y, Z)` with new variables this is the join of the two tables (`nested_join`). So what all
answers come to is what `Algebra.Collections.FoldsOverJoins` computes from the two tables:

* **`sum_over_join`**: a sum in a commutative monoid, where the value of an answer is put together from a
  value of each of its two facts, needs one pass over each table, whatever the number of answers is.
* **`count_over_join`, `greatest_over_join`**: and so do the number of answers and the greatest value.

With `In.folds` the program may go on at once with this result.

## What is assumed

The facts have no variables. Nothing is known of `X`, `Y` and `Z` when the goal begins (`free`); so it is
with new variables (`says_new`). What is read of an answer depends only on the values of `X`, `Y` and
`Z` (`reads`). Each answer of the join has a value (`fine`): a fact without a partner is not asked.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.GSLT.Dynamics.JoinAggregation (join)
open Mettapedia.Algebra.Collections (Collector)
open Mettapedia.Algebra.Collections.FoldsOverJoins
open Search.Commitment

section Facts

variable {Term Store Rel Op : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X}
  {P : Program L Rel (Text L Rel Op)} {n : ℕ}

variable (V) in
/-- The value of a template without variables. -/
def closedValue (t : L.Tmpl 0) : V.Value := V.inst t Fin.elim0

/-- A fact without variables. -/
def closedFact (fact : List (L.Tmpl 0)) : Rule L (Text L Rel Op) := ⟨0, fact, .nil⟩

variable (P) in
/-- **The procedure `rel` is a table** of facts without variables, with these facts. -/
def IsTable (rel : Rel) (facts : List (List (L.Tmpl 0))) : Prop :=
  rulesOf P rel = facts.map closedFact

open Classical in
variable (V) in
/-- **The choices of one fact for each call that fit together**, in the order of nested loops. `E` is what
is known of the values of the goal's variables, and each choice adds that the call has the values of
the fact. A call is written with templates over these variables. -/
noncomputable def fitting (tables : Rel → List (List (L.Tmpl 0))) :
    List (Rel × List (L.Tmpl n)) → ((Fin n → V.Value) → Prop) → List ((Fin n → V.Value) → Prop)
  | [], E => [E]
  | c :: calls, E =>
      ((tables c.1).filter fun fact => ∃ f, E f ∧
        c.2.map (V.inst · f) = fact.map (closedValue V)).flatMap fun fact =>
          fitting tables calls fun f => E f ∧ c.2.map (V.inst · f) = fact.map (closedValue V)

/-- The calls of a goal, in the terms of a store: `xs` are its variables. -/
def callsOf (xs : Fin n → Term) (calls : List (Rel × List (L.Tmpl n))) : List (Rel × List Term) :=
  calls.map fun c => (c.1, instArgs L c.2 xs)

variable {σ₀ σ : Store} {xs : Fin n → Term} {E : (Fin n → V.Value) → Prop}

omit [DecidableEq Rel] in
/-- **New variables may have any values**, seen from the store before them. -/
theorem says_new (good : V.Good σ) (k : ℕ) :
    V.Says σ (S.fresh σ k).1 (fun _ _ => True) (S.fresh σ k).2 := by
  obtain ⟨good', new, keeps⟩ := V.fresh_good k good
  refine ⟨good', keeps, new, fun v member => ⟨?_, trivial⟩, fun v₀ member f _ => ?_⟩
  · rwa [X.fresh_solutions] at member
  · obtain ⟨v, inside, alike, same⟩ := V.fresh_free k good member f
    exact ⟨v, by rwa [X.fresh_solutions], alike, same⟩

omit [DecidableEq Rel] in
/-- **A call that meets a fact**: it enters it exactly if some values of the variables fit with what is
known and with the fact, and then this is all that is known. -/
theorem enter_fact (told : V.Says σ₀ xs (fun _ => E) σ) (ts : List (L.Tmpl n))
    (fact : List (L.Tmpl 0)) :
    (∀ a, enterOne S (instArgs L ts xs) σ (closedFact (Rel := Rel) (Op := Op) fact) = some a →
      (∃ f, E f ∧ ts.map (V.inst · f) = fact.map (closedValue V)) ∧
        V.Says σ₀ xs (fun _ f => E f ∧ ts.map (V.inst · f) = fact.map (closedValue V)) a.store) ∧
    (enterOne S (instArgs L ts xs) σ (closedFact (Rel := Rel) (Op := Op) fact) = none →
      ¬ ∃ f, E f ∧ ts.map (V.inst · f) = fact.map (closedValue V)) := by
  have known : ∀ a ∈ instArgs L ts xs, V.Knows σ a := V.knows_instArgs ts told.knows
  obtain ⟨accept, reject⟩ := V.says_enter told.good known fact
  have closed : ∀ f : Fin 0 → V.Value, fact.map (fun p => V.inst p f) = fact.map (closedValue V) := by
    intro f
    rw [show f = Fin.elim0 from funext fun i => i.elim0]
    rfl
  have values : ∀ v : X.Valuation, (instArgs L ts xs).map (V.value v) =
      ts.map (V.inst · fun i => V.value v (xs i)) := fun v => V.values_inst v ts xs
  constructor
  · intro a entered
    unfold enterOne at entered
    obtain ⟨σ', unified, rfl⟩ := Option.map_eq_some_iff.mp entered
    have call := accept σ' unified
    have now : V.Says σ₀ xs
        (fun _ f => E f ∧ ts.map (V.inst · f) = fact.map (closedValue V)) σ' := by
      refine told.within (empty := (S.fresh σ 0).1)
        (C := fun v => fact.map (closedValue V) = (instArgs L ts xs).map (V.value v))
        (call.iff fun v _ f => by rw [closed f]) (fun v member allowed => ?_)
        (fun _ _ _ both => both.1) fun _ _ _ _ => Iff.rfl
      rw [values v]
      exact ⟨fun same => ⟨allowed, same.symm⟩, fun both => both.2.symm⟩
    obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed now.good)
    exact ⟨⟨_, (now.sound v member).2⟩, now⟩
  · rintro entered ⟨f, allowed, same⟩
    have failed : unifyAll S (instArgs L fact (S.fresh σ 0).1) (instArgs L ts xs)
        (S.fresh σ 0).2 = none := by
      unfold enterOne at entered
      exact Option.map_eq_none_iff.mp entered
    obtain ⟨v, member⟩ := X.wellFormed_nonempty (V.wellFormed told.good)
    obtain ⟨start, -⟩ := told.sound v member
    obtain ⟨v', inside, -, fits⟩ := told.complete v start f allowed
    refine reject failed v' inside Fin.elim0 ?_
    rw [closed, values, funext fits]
    exact same.symm

/-- **The answers of calls of facts are the choices of facts that fit together**, in their order, and the
store of each says of the variables just that the calls have the values of the facts. -/
theorem nested_says {tables : Rel → List (List (L.Tmpl 0))}
    (calls : List (Rel × List (L.Tmpl n))) (are : ∀ c ∈ calls, IsTable P c.1 (tables c.1))
    (told : V.Says σ₀ xs (fun _ => E) σ) :
    List.Forall₂ (fun σ' E' => V.Says σ₀ xs (fun _ => E') σ')
      (nested S P (callsOf xs calls) σ) (fitting V tables calls E) := by
  induction calls generalizing σ E with
  | nil => exact .cons told .nil
  | cons c calls ih =>
      have rest := fun {σ' : Store} {E' : (Fin n → V.Value) → Prop} =>
        ih (σ := σ') (E := E') fun c member => are c (List.mem_cons_of_mem _ member)
      change List.Forall₂ _ ((matching S P c.1 (instArgs L c.2 xs) σ).flatMap
        (nested S P (callsOf xs calls))) _
      unfold matching fitting
      rw [are c (List.mem_cons_self ..)]
      generalize tables c.1 = facts
      induction facts with
      | nil => exact .nil
      | cons fact facts ihFacts =>
          obtain ⟨accept, reject⟩ := enter_fact (Rel := Rel) (Op := Op) told c.2 fact
          rw [List.map_cons, List.filterMap_cons]
          cases entered : enterOne S (instArgs L c.2 xs) σ
              (closedFact (Rel := Rel) (Op := Op) fact) with
          | none =>
              rw [List.filter_cons_of_neg (by simpa using reject entered)]
              exact ihFacts
          | some a =>
              obtain ⟨some_, now⟩ := accept a entered
              rw [List.filter_cons_of_pos (by simpa using some_)]
              exact List.rel_append (rest now) ihFacts

end Facts

/-! ## Two tables -/

section Join

variable {Term Store Rel Op : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X}
  {P : Program L Rel (Text L Rel Op)} {r s : Rel}

variable (V) in
/-- The facts of a table with two arguments, as pairs of values. -/
def pairsOf (facts : List (L.Tmpl 0 × L.Tmpl 0)) : List (V.Value × V.Value) :=
  facts.map fun fact => (closedValue V fact.1, closedValue V fact.2)

/-- The same facts, each as the list of its two arguments. -/
def asFacts (facts : List (L.Tmpl 0 × L.Tmpl 0)) : List (List (L.Tmpl 0)) :=
  facts.map fun fact => [fact.1, fact.2]

variable {R T : List (L.Tmpl 0 × L.Tmpl 0)} {xs : Fin 3 → Term} {σ₀ σ : Store}

/-- **The answers to `r(X, Y), s(Y, Z)` are the join of the two tables**, in its order. `x`, `y`, `z` are
templates that stand for the three variables. Nothing is known of these (`free`): seen from an earlier
store `σ₀` they may have any values, as variables that have been made since (`says_new`). Each answer
says just which values they have. -/
theorem nested_join [DecidableEq V.Value] (tableR : IsTable P r (asFacts R))
    (tableS : IsTable P s (asFacts T))
    {x y z : L.Tmpl 3} (isX : ∀ f, V.inst x f = f 0) (isY : ∀ f, V.inst y f = f 1)
    (isZ : ∀ f, V.inst z f = f 2) (free : V.Says σ₀ xs (fun _ _ => True) σ) :
    List.Forall₂ (fun σ' (t : V.Value × V.Value × V.Value) =>
        V.Says σ₀ xs (fun _ f => f 0 = t.1 ∧ f 1 = t.2.1 ∧ f 2 = t.2.2) σ')
      (nested S P (callsOf xs [(r, [x, y]), (s, [y, z])]) σ)
        (join (pairsOf V R) (pairsOf V T)) := by
  -- one pass over the second table, when a fact of the first is chosen
  have second : ∀ {σ₁ : Store} {a b : V.Value} (facts : List (L.Tmpl 0 × L.Tmpl 0)),
      V.Says σ₀ xs (fun _ f => f 0 = a ∧ f 1 = b) σ₁ →
        List.Forall₂ (fun σ' (t : V.Value × V.Value × V.Value) =>
          V.Says σ₀ xs (fun _ f => f 0 = t.1 ∧ f 1 = t.2.1 ∧ f 2 = t.2.2) σ')
            (((asFacts facts).map (closedFact (Rel := Rel) (Op := Op))).filterMap fun rule =>
              (enterOne S (instArgs L [y, z] xs) σ₁ rule).map (·.store))
            (((pairsOf V facts).filter fun fact => fact.1 = b).map fun fact => (a, b, fact.2)) := by
    intro σ₁ a b facts told
    induction facts with
    | nil => exact .nil
    | cons fact facts ih =>
        obtain ⟨accept, reject⟩ := enter_fact (Rel := Rel) (Op := Op) told [y, z] [fact.1, fact.2]
        have shape : ∀ f, [y, z].map (V.inst · f) = [fact.1, fact.2].map (closedValue V) ↔
            f 1 = closedValue V fact.1 ∧ f 2 = closedValue V fact.2 := by
          intro f
          simp [isY, isZ]
        change List.Forall₂ _ ((closedFact [fact.1, fact.2] ::
          (asFacts facts).map (closedFact (Rel := Rel) (Op := Op))).filterMap _)
            ((((closedValue V fact.1, closedValue V fact.2) :: pairsOf V facts).filter _).map _)
        rw [List.filterMap_cons]
        cases entered : enterOne S (instArgs L [y, z] xs) σ₁
            (closedFact (Rel := Rel) (Op := Op) [fact.1, fact.2]) with
        | none =>
            have away : ¬ closedValue V fact.1 = b := by
              intro same
              refine reject entered ⟨![a, b, closedValue V fact.2], ⟨rfl, rfl⟩, (shape _).mpr ?_⟩
              exact ⟨same.symm, rfl⟩
            rw [List.filter_cons_of_neg (by simpa using away)]
            exact ih
        | some act =>
            obtain ⟨⟨f, ⟨atX, atY⟩, same⟩, now⟩ := accept act entered
            have key : closedValue V fact.1 = b := ((shape f).mp same).1.symm.trans atY
            rw [List.filter_cons_of_pos (by simpa using key), List.map_cons]
            refine .cons (now.iff fun _ _ f => ?_) ih
            rw [shape f]
            constructor
            · rintro ⟨⟨first, middle⟩, -, last⟩
              exact ⟨first, middle, last⟩
            · rintro ⟨first, middle, last⟩
              exact ⟨⟨first, middle⟩, middle.trans key.symm, last⟩
  change List.Forall₂ _ ((matching S P r (instArgs L [x, y] xs) σ).flatMap fun σ₁ =>
    (matching S P s (instArgs L [y, z] xs) σ₁).flatMap fun σ₂ => [σ₂]) _
  unfold matching join
  rw [tableR, tableS]
  clear tableR
  induction R with
  | nil => exact .nil
  | cons fact facts ih =>
      obtain ⟨accept, reject⟩ := enter_fact (Rel := Rel) (Op := Op) free [x, y] [fact.1, fact.2]
      have shape : ∀ f, [x, y].map (V.inst · f) = [fact.1, fact.2].map (closedValue V) ↔
          f 0 = closedValue V fact.1 ∧ f 1 = closedValue V fact.2 := by
        intro f
        simp [isX, isY]
      change List.Forall₂ _ (((closedFact [fact.1, fact.2] ::
        (asFacts facts).map (closedFact (Rel := Rel) (Op := Op))).filterMap _).flatMap _)
          (((closedValue V fact.1, closedValue V fact.2) :: pairsOf V facts).flatMap _)
      rw [List.filterMap_cons, List.flatMap_cons]
      cases entered : enterOne S (instArgs L [x, y] xs) σ
          (closedFact (Rel := Rel) (Op := Op) [fact.1, fact.2]) with
      | none =>
          exact absurd ⟨![closedValue V fact.1, closedValue V fact.2, closedValue V fact.1], trivial,
            (shape _).mpr ⟨rfl, rfl⟩⟩ (reject entered)
      | some act =>
          obtain ⟨-, now⟩ := accept act entered
          refine List.rel_append ?_ ih
          have told : V.Says σ₀ xs (fun _ f => f 0 = closedValue V fact.1 ∧
              f 1 = closedValue V fact.2) act.store := now.iff fun _ _ f => by
            rw [shape f]
            exact ⟨fun both => both.2, fun both => ⟨trivial, both⟩⟩
          have all := second T told
          have flat : ∀ l : List Store, (l.flatMap fun σ₂ => [σ₂]) = l := fun l => by
            induction l with
            | nil => rfl
            | cons a l ih => exact congrArg (List.cons a) ih
          change List.Forall₂ _ ((((asFacts T).map (closedFact (Rel := Rel) (Op := Op))).filterMap
            fun rule => (enterOne S (instArgs L [y, z] xs) act.store rule).map
              (·.store)).flatMap fun σ₂ => [σ₂]) _
          rw [flat]
          exact all

variable {ε M U : Type} {reading : Store → U} {valueOf : V.Value × V.Value × V.Value → U}

/-- What is read of the answers is read of the triples of the join, if it depends only on the values of
the three variables. -/
theorem read_join (tableR : IsTable P r (asFacts R)) (tableS : IsTable P s (asFacts T))
    {x y z : L.Tmpl 3} (isX : ∀ f, V.inst x f = f 0) (isY : ∀ f, V.inst y f = f 1)
    (isZ : ∀ f, V.inst z f = f 2) (free : V.Says σ₀ xs (fun _ _ => True) σ)
    [DecidableEq V.Value] (reads : ∀ σ' t, V.Says σ₀ xs
      (fun _ f => f 0 = t.1 ∧ f 1 = t.2.1 ∧ f 2 = t.2.2) σ' → reading σ' = valueOf t) :
    (nested S P (callsOf xs [(r, [x, y]), (s, [y, z])]) σ).map reading =
      (join (pairsOf V R) (pairsOf V T)).map valueOf := by
  have all := nested_join tableR tableS isX isY isZ free
  have same : ∀ {l : List Store} {l' : List (V.Value × V.Value × V.Value)},
      List.Forall₂ (fun σ' t =>
        V.Says σ₀ xs (fun _ f => f 0 = t.1 ∧ f 1 = t.2.1 ∧ f 2 = t.2.2) σ') l l' →
          l.map reading = l'.map valueOf := by
    intro l l' both
    induction both with
    | nil => rfl
    | cons here _ ih => rw [List.map_cons, List.map_cons, reads _ _ here, ih]
  exact same all

/-- **What all answers to `r(X, Y), s(Y, Z)` come to in a commutative monoid is computed from the two
tables**, in one pass over each. The value of an answer is put together from a value of each of its
facts. -/
theorem sum_over_join [DecidableEq V.Value] [AddCommMonoid M] {number : U → Except ε M}
    {add : M → M → Except ε M} {u w : V.Value × V.Value → M}
    (tableR : IsTable P r (asFacts R)) (tableS : IsTable P s (asFacts T))
    {x y z : L.Tmpl 3} (isX : ∀ f, V.inst x f = f 0) (isY : ∀ f, V.inst y f = f 1)
    (isZ : ∀ f, V.inst z f = f 2) (free : V.Says σ₀ xs (fun _ _ => True) σ)
    (reads : ∀ σ' t, V.Says σ₀ xs (fun _ f => f 0 = t.1 ∧ f 1 = t.2.1 ∧ f 2 = t.2.2) σ' →
      reading σ' = valueOf t)
    (fine : ∀ t ∈ join (pairsOf V R) (pairsOf V T),
      number (valueOf t) = .ok (u (t.1, t.2.1) + w (t.2.1, t.2.2)))
    (adds : ∀ a b : M, add a b = .ok (a + b)) :
    (Collector.summed number add 0).result
        ((nested S P (callsOf xs [(r, [x, y]), (s, [y, z])]) σ).map reading) =
      .ok (some (foldJoin (pairsOf V R) (pairsOf V T) u w)) := by
  rw [read_join tableR tableS isX isY isZ free reads, ← Collector.result_over]
  exact summed_join fine adds

/-- **And so is the greatest of them**, or that there is none. The value of an answer is the greater one of
what its two facts say; a fact that says nothing has the value `⊥`. -/
theorem greatest_over_join {K : Type} [DecidableEq V.Value] [LinearOrder K]
    {number : U → Except ε K} {value : V.Value × V.Value × V.Value → K}
    {u w : V.Value × V.Value → WithBot K}
    (tableR : IsTable P r (asFacts R)) (tableS : IsTable P s (asFacts T))
    {x y z : L.Tmpl 3} (isX : ∀ f, V.inst x f = f 0) (isY : ∀ f, V.inst y f = f 1)
    (isZ : ∀ f, V.inst z f = f 2) (free : V.Says σ₀ xs (fun _ _ => True) σ)
    (reads : ∀ σ' t, V.Says σ₀ xs (fun _ f => f 0 = t.1 ∧ f 1 = t.2.1 ∧ f 2 = t.2.2) σ' →
      reading σ' = valueOf t)
    (fine : ∀ t ∈ join (pairsOf V R) (pairsOf V T), number (valueOf t) = .ok (value t))
    (facts : ∀ t ∈ join (pairsOf V R) (pairsOf V T),
      (value t : WithBot K) = max (u (t.1, t.2.1)) (w (t.2.1, t.2.2))) :
    (Collector.reduced number fun a b => .ok (max a b)).result
        ((nested S P (callsOf xs [(r, [x, y]), (s, [y, z])]) σ).map reading) =
      .ok (@foldJoin _ _ _ (WithBot K) _ (greaterOf K) (pairsOf V R) (pairsOf V T) u w) := by
  rw [read_join tableR tableS isX isY isZ free reads, ← Collector.result_over]
  exact greatest_join fine facts

/-- **The number of all answers to `r(X, Y), s(Y, Z)` is computed from the two tables.** -/
theorem count_over_join [DecidableEq V.Value] (tableR : IsTable P r (asFacts R))
    (tableS : IsTable P s (asFacts T)) {x y z : L.Tmpl 3} (isX : ∀ f, V.inst x f = f 0)
    (isY : ∀ f, V.inst y f = f 1) (isZ : ∀ f, V.inst z f = f 2)
    (free : V.Says σ₀ xs (fun _ _ => True) σ) :
    (Collector.counted (ε := ε)).result
        ((nested S P (callsOf xs [(r, [x, y]), (s, [y, z])]) σ).map reading) =
      .ok (some (foldJoin (pairsOf V R) (pairsOf V T) (fun _ => 0) fun _ => 1)) := by
  rw [Collector.result_counted, List.length_map,
    (nested_join tableR tableS isX isY isZ free).length_eq, ← Collector.result_counted]
  exact counted_join

end Join

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.says_new
#print axioms ISOProlog.ClausesWithControl.enter_fact
#print axioms ISOProlog.ClausesWithControl.nested_says
#print axioms ISOProlog.ClausesWithControl.nested_join
#print axioms ISOProlog.ClausesWithControl.sum_over_join
#print axioms ISOProlog.ClausesWithControl.greatest_over_join
#print axioms ISOProlog.ClausesWithControl.count_over_join

end Axioms
