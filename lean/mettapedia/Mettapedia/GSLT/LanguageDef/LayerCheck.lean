module

public import Mettapedia.GSLT.LanguageDef.LayeredEquations

/-!
# When a purse can be laid over a language

A module that asks for a layer names a language, the words of a purse, what each rewrite takes from the purse and leaves
in it, and the sort at which the language steps. Before the definition with a purse is built, `accepts` reads these
texts and says whether it may be built. It asks three things.

* **The language steps at one sort** (`stepsAt`), and this sort stands beside a purse in the declaration of the pair
  (`pairs`). The left side of each rewrite begins with a word of this sort, or it is a collection that only this sort
  has. If a term of another sort could step, it could not stand beside a purse (`sort_of_step`, `stands_beside`).
* **The purse can be written into each rewrite** (`fits`). The names for purses are not used yet, what is taken and
  left is built from words and variables of the rewrite, and no condition asks for a step of each element of a
  collection, because such a condition hands nothing on (`forAll_hands_on_nothing`).
* **The words of the purse are new** (`new`). The language does not use them, and its equations keep them: they hold
  without conditions, and each has the same variables on both sides. An equation that says that every term equals `a`
  says it of every purse as well (`Controls.equal_purses`).

**Whenever it says yes, the definition with a purse is the language with a layer**, with the equations in force and
whatever the relations answer (`modulo_iff_of_accepts`). For terms of the language itself `own_modulo_iff_of_accepts`
says what this means: beside a purse a term does what it does in the language, and what has fired takes from the purse
and puts back.

If only the last condition fails, one half is left: each step of the layer is a step of the definition with a purse
(`step_of_layer`). Where each equation is used at its own sort, `LayeredAtSorts` has a check that asks much less of the
equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.LayeredDefinition

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.TotalGSLT
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.RewriteFirings

/-! ## The sort at which a language steps -/

/-- What begins as this pattern does has the sort `sort`, if it has a sort by its declaration. -/
def standsAt (sort : String) (language : LanguageDef.Source) : Pattern → Bool
  | .apply label _ => language.terms.all fun rule => rule.label != label || rule.category == sort
  | .collection kind _ _ => language.terms.all fun rule =>
      match rule.bareParams with
      | [.simple _ (.collection actual _)] => actual != kind || rule.category == sort
      | _ => true
  | _ => false

/-- The language steps at the sort `sort`, also in its conditions. -/
def stepsAt (sort : String) (language : LanguageDef.Source) : Bool :=
  language.rewrites.all fun rewrite => standsAt sort language rewrite.left &&
    rewrite.premises.all fun condition => (LanguageDef.Source.premiseStepTypeExprs condition).all (· == .base sort)

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort : String} {free : FreeTypeContext}
  {bound : List TypeExpr}

/-- What a side has matched has the sort at which the side stands. -/
theorem sort_of_match {pattern term : Pattern} {bindings : Bindings} (matched : MatchRel pattern term bindings)
    (stands : standsAt sort language pattern = true) {other : String}
    (typed : HasType language free bound term (.base other)) : other = sort := by
  cases pattern with
  | apply label arguments =>
    cases matched
    cases typed with
    | constructor listed _ _ =>
      have found := List.all_eq_true.mp stands _ listed
      simpa using found
  | collection kind elements rest =>
    cases matched <;>
    · cases typed with
      | collectionConstructor listed shape _ =>
        have found := List.all_eq_true.mp stands _ listed
        rw [shape] at found
        simpa using found
  | _ => cases stands

/-- **What steps has this sort**, if it has the sort of a declaration at all. -/
theorem sort_of_step (checked : stepsAt sort language = true) {depth : ℕ} {source target : Pattern} {firing : Firing}
    (step : StepFires base language depth source target firing) {other : String}
    (typed : HasType language free bound source (.base other)) : other = sort := by
  cases step with
  | rewrite listed matched _ _ =>
    have stands := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ listed)).1
    exact sort_of_match (matchPattern_sound matched) stands typed

/-! ## The declaration of the pair -/

/-- The pair is declared: a term of the sort `sort` and a purse. -/
def pairs (w : Purse) (sort : String) : Bool :=
  w.terms.any fun rule => rule.label == w.pair && TypeExpr.base rule.category == w.pairSort &&
    match rule.params with
    | [.simple _ first, .simple _ second] => first == .base sort && second == w.purseSort
    | _ => false

/-- **A term of this sort can stand beside a purse.** -/
theorem stands_beside {w : Purse} (paired : pairs w sort = true) {larger : LanguageDef.Source}
    (words : ∀ rule ∈ w.terms, rule ∈ larger.terms) {term purse : Pattern}
    (one : HasType larger free bound term (.base sort)) (other : HasType larger free bound purse w.purseSort) :
    HasType larger free bound (w.beside term purse) w.pairSort := by
  obtain ⟨rule, listed, found⟩ := List.any_eq_true.mp paired
  simp only [Bool.and_eq_true, beq_iff_eq] at found
  obtain ⟨⟨label, category⟩, fields⟩ := found
  split at fields
  · rename_i first firstSort second secondSort shape
    simp only [Bool.and_eq_true, beq_iff_eq] at fields
    obtain ⟨rfl, rfl⟩ := fields
    have typed := HasType.constructor (free := free) (bound := bound) (words rule listed)
      (arguments := [term, purse]) (fun ⟨_, _, _, bare⟩ => by
        simp only [GrammarRule.bareParams, shape] at bare
        split at bare <;> cases bare)
      (by rw [shape]; exact .cons trivial rfl one (.cons trivial rfl other .nil))
    rwa [label, category] at typed
  · cases fields

/-! ## The check -/

/-- **May a purse be laid over the language?** -/
def accepts (w : Purse) (toll : RewriteRule → Toll) (sort : String) (language : LanguageDef.Source) : Bool :=
  stepsAt sort language && pairs w sort && language.rewrites.all (fun rewrite => fits w (toll rewrite) rewrite) &&
    new w language

variable {w : Purse} {toll : RewriteRule → Toll}

theorem accepts_parts (checked : accepts w toll sort language = true) :
    stepsAt sort language = true ∧ pairs w sort = true ∧ FitsAll w toll language ∧ New w language := by
  simp only [accepts, Bool.and_eq_true] at checked
  exact ⟨checked.1.1.1, checked.1.1.2, fitsAll_of_check checked.1.2, new_sound checked.2⟩

/-- **Whenever the check says yes, the definition with a purse is the language with a layer**: up to the equations, the
steps of a term beside a purse are the steps of the layer, neither more nor fewer, whatever the relations answer. -/
theorem modulo_iff_of_accepts (checked : accepts w toll sort language = true) (relations : RelationEnv)
    {term next before after : Pattern} :
    (gsltModuloEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      (purseLayer (engineBasePremises relations) w toll language).language.Step (term, before) (next, after) :=
  have ⟨_, _, fit, fresh⟩ := accepts_parts checked
  modulo_iff (local_engine relations) fit fresh.unconditional fresh.pairsFree

/-- The same for terms of the language itself: beside a purse such a term goes to another one exactly when it does so
in the language, and what has fired takes from the purse and puts back. -/
theorem own_modulo_iff_of_accepts (checked : accepts w toll sort language = true) (relations : RelationEnv)
    {term next before after : Pattern} (own : RestrictionBlocks.avoids w.words term = true)
    (own' : RestrictionBlocks.avoids w.words next = true) :
    (gsltModuloEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      ∃ (source target : Pattern) (depth : ℕ) (firing : Firing),
        EquationEquiv (engineBasePremises relations) language term source ∧
        StepFires (engineBasePremises relations) language depth source target firing ∧
        EquationEquiv (engineBasePremises relations) language target next ∧
        Spends (engineBasePremises relations) w toll language firing before after :=
  have ⟨_, _, fit, fresh⟩ := accepts_parts checked
  fresh.modulo_iff (local_engine relations) fit own own'

/-! ## Examples -/

namespace Controls

abbrev costs (rewrite : RewriteRule) : Toll := .price "coin" (price rewrite)

/-- A purse can be laid over the language in which `a` becomes `b`, also inside `wrap`. -/
theorem wrapping_accepted : accepts gas costs "T" wrapping = true := by decide +kernel

/-- It cannot be laid over the language in which every term equals `a`: the equation does not keep the words. -/
theorem allEqual_refused : accepts gas costs "T" allEqual = false ∧ new gas allEqual = false ∧
    stepsAt "T" allEqual = true := by decide +kernel

/-- Nor over one with a condition that asks for a step of each element of a collection. -/
theorem each_refused : fits gas (costs each) each = false := by decide +kernel

/-- `n` becomes `m`, and both are names. -/
def names : LanguageDef.Source := { wrapping with
  types := ["T", "Name"]
  terms := wrapping.terms ++ [
    { label := "n", category := "Name", params := [], syntaxPattern := [.terminal "n"] },
    { label := "m", category := "Name", params := [], syntaxPattern := [.terminal "m"] }]
  rewrites := wrapping.rewrites ++ [
    { name := "rename", typeContext := [], premises := [], left := .apply "n" [], right := .apply "m" [] }] }

/-- Nor over a language that also steps at another sort: `n` steps, and it cannot stand beside a purse. -/
theorem names_refused : accepts gas costs "T" names = false ∧ stepsAt "T" names = false ∧ stepsAt "Name" names = false ∧
    new gas names = true := by decide +kernel

end Controls

end Mettapedia.GSLT.LanguageDef.LayeredDefinition
