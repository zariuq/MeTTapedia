module

public import Mettapedia.OSLF.MeTTaIL.MatchSpec
public import Mettapedia.OSLF.MeTTaIL.ContextualStep
public import Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution

/-!
# Shared matcher and contextual-rule reflection lemmas for MeTTaIL

Generic `MatchRel` characterizations for common AST shapes (unary, binary, ternary
constructor patterns, unary binder patterns, listener patterns, singleton hash-bag
patterns, and wrapped singleton hash-bag patterns) together with single-congruence
and zero-premise `StepAt`/`Step` reflection helpers.

These factor the structural operational semantics boilerplate shared across
MeTTaIL process-calculus adequacy proofs (cf. Plotkin, *A Structural Approach to
Operational Semantics*, JLP 2004; Meredith & Radestock, *A Reflective
Higher-Order Calculus*, ENTCS 2005).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.MatchReflection

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution

/-! ## Atomic pattern-matcher characterizations -/

/-- A unary constructor over one metavariable matches its own terms. -/
theorem unary_fvar_match_iff (label var : String) (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply label [.fvar var]) target bindings ↔
      ∃ arg, target = .apply label [arg] ∧ bindings = [(var, arg)] := by
  constructor
  · intro matched
    cases matched with
    | apply args _ =>
      cases args with
      | cons argMatch last merged =>
        cases argMatch; cases last
        simp only [mergeBindings] at merged
        cases merged
        exact ⟨_, rfl, rfl⟩
  · rintro ⟨arg, rfl, rfl⟩
    exact .apply (.cons .fvar .nil rfl) rfl

/-- A binary constructor over two distinct metavariables matches its own terms. -/
theorem binary_fvar_match_iff (label first second : String) (distinct : first ≠ second)
    (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply label [.fvar first, .fvar second]) target bindings ↔
      ∃ x y, target = .apply label [x, y] ∧ bindings = [(second, y), (first, x)] := by
  have notSame : (first == second) = false := beq_eq_false_iff_ne.mpr distinct
  constructor
  · intro matched
    cases matched with
    | apply args _ =>
      cases args with
      | cons firstMatch tail merged =>
        cases firstMatch
        cases tail with
        | cons secondMatch last mergedLast =>
          cases secondMatch; cases last
          simp only [mergeBindings, List.foldlM_nil] at mergedLast merged
          cases mergedLast
          simp [List.find?, notSame] at merged
          exact ⟨_, _, rfl, merged.symm⟩
  · rintro ⟨x, y, rfl, rfl⟩
    exact .apply (.cons .fvar (.cons .fvar .nil rfl) (by simp [mergeBindings, List.find?, notSame])) rfl

/-- A ternary constructor over three pairwise distinct metavariables matches its own terms. -/
theorem ternary_fvar_match_iff (label first second third : String)
    (d12 : first ≠ second) (d13 : first ≠ third) (d23 : second ≠ third)
    (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply label [.fvar first, .fvar second, .fvar third]) target bindings ↔
      ∃ x y z, target = .apply label [x, y, z] ∧
        bindings = [(second, y), (third, z), (first, x)] := by
  have h12 : (first == second) = false := beq_eq_false_iff_ne.mpr d12
  have h13 : (first == third) = false := beq_eq_false_iff_ne.mpr d13
  have h23 : (second == third) = false := beq_eq_false_iff_ne.mpr d23
  have h32 : (third == second) = false := beq_eq_false_iff_ne.mpr d23.symm
  constructor
  · intro matched
    cases matched with
    | apply args _ =>
      cases args with
      | cons m1 t1 mg1 =>
        cases m1
        cases t1 with
        | cons m2 t2 mg2 =>
          cases m2
          cases t2 with
          | cons m3 last mg3 =>
            cases m3; cases last
            simp only [mergeBindings, List.foldlM_nil] at mg3 mg2 mg1
            cases mg3
            simp [List.find?, h23] at mg2
            subst mg2
            simp [List.find?, h13, h12, h32] at mg1
            exact ⟨_, _, _, rfl, mg1.symm⟩
  · rintro ⟨x, y, z, rfl, rfl⟩
    exact .apply (.cons .fvar (MatchArgsRel.cons (bs := [(third, z), (second, y)]) .fvar (.cons .fvar .nil rfl)
      (by simp [mergeBindings, List.find?, h23]))
      (by simp [mergeBindings, List.find?, h13, h12, h32])) rfl

/-- A unary constructor over an abstraction matches its own terms. -/
theorem unary_lambda_match_iff (label var : String) (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply label [.lambda none (.fvar var)]) target bindings ↔
      ∃ binder body, target = .apply label [.lambda binder body] ∧ bindings = [(var, body)] := by
  constructor
  · intro matched
    cases matched with
    | apply args _ =>
      cases args with
      | cons bodyMatch last merged =>
        cases bodyMatch with
        | lambda bodyMatch =>
          cases bodyMatch; cases last
          simp only [mergeBindings] at merged
          cases merged
          exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨binder, body, rfl, rfl⟩
    exact .apply (.cons (.lambda .fvar) .nil rfl) rfl

/-- A binary constructor taking a metavariable and a unary abstraction matches its own terms. -/
theorem binary_fvar_lambda_match_iff (label first bodyVar : String) (distinct : first ≠ bodyVar)
    (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply label [.fvar first, .lambda none (.fvar bodyVar)]) target bindings ↔
      ∃ x binder body, target = .apply label [x, .lambda binder body] ∧
        bindings = [(bodyVar, body), (first, x)] := by
  have notSame : (first == bodyVar) = false := beq_eq_false_iff_ne.mpr distinct
  constructor
  · intro matched
    cases matched with
    | apply args _ =>
      cases args with
      | cons firstMatch tail merged =>
        cases firstMatch
        cases tail with
        | cons bodyMatch last mergedBody =>
          cases bodyMatch with
          | lambda bodyMatch =>
            cases bodyMatch; cases last
            simp only [mergeBindings, List.foldlM_nil] at mergedBody merged
            cases mergedBody
            simp [List.find?, notSame] at merged
            exact ⟨_, _, _, rfl, merged.symm⟩
  · rintro ⟨x, binder, body, rfl, rfl⟩
    exact .apply (.cons .fvar (.cons (.lambda .fvar) .nil rfl)
      (by simp [mergeBindings, List.find?, notSame])) rfl

/-- A hash-bag pattern with one metavariable and a distinct rest variable matches by occurrence. -/
theorem hashBag_single_fvar_match_iff (elemVar restVar : String) (distinct : elemVar ≠ restVar)
    (target : Pattern) (bindings : Bindings) :
    MatchRel (.collection .hashBag [.fvar elemVar] (some restVar)) target bindings ↔
      ∃ (elements : List Pattern) (tail : Option String) (i : ℕ) (hi : i < elements.length),
        target = .collection .hashBag elements tail ∧
          bindings = [(restVar, .collection .hashBag (elements.eraseIdx i) none), (elemVar, elements[i])] := by
  have notSame : (elemVar == restVar) = false := beq_eq_false_iff_ne.mpr distinct
  constructor
  · intro matched
    cases matched with
    | collection _ bag =>
      cases bag with
      | cons i hi first remaining merged =>
        cases first; cases remaining
        simp [mergeBindings, List.find?, notSame] at merged
        exact ⟨_, _, i, hi, rfl, merged.symm⟩
  · rintro ⟨elements, tail, i, hi, rfl, rfl⟩
    exact .collection (by decide) (.cons i hi .fvar .nilRest (by simp [mergeBindings, List.find?, notSame]))

/-- A unary wrapper around a single-element hash-bag pattern with a rest variable matches by occurrence. -/
theorem apply_hashBag_single_match_iff (wrapper : String) (pat : Pattern) (restVar : String)
    (target : Pattern) (bindings : Bindings) :
    MatchRel (.apply wrapper [.collection .hashBag [pat] (some restVar)]) target bindings ↔
      ∃ (elems : List Pattern) (tail : Option String) (k : ℕ) (hk : k < elems.length) (hb : Bindings),
        target = .apply wrapper [.collection .hashBag elems tail] ∧
          MatchRel pat elems[k] hb ∧
          mergeBindings hb [(restVar, .collection .hashBag (elems.eraseIdx k) none)] = some bindings := by
  constructor
  · intro matched
    cases matched with
    | apply args _ =>
      cases args with
      | cons sumMatch last merged =>
        cases last
        cases sumMatch with
        | collection _ bag =>
          cases bag with
          | cons k hk first remaining mergedFirst =>
            cases remaining
            simp only [mergeBindings, List.foldlM_nil] at merged
            cases merged
            exact ⟨_, _, k, hk, _, rfl, first, mergedFirst⟩
  · rintro ⟨elems, tail, k, hk, hb, rfl, hfirst, hmerged⟩
    exact .apply (.cons (.collection (by decide) (.cons k hk hfirst .nilRest hmerged)) .nil
      (by simp [mergeBindings])) rfl

/-! ## Single-congruence and zero-premise rule reflection -/

/-- Inversion of a single congruence premise `S ⟶ T` when `T` is fresh in the initial bindings. -/
theorem premisesAt_congruence_ST_inv {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {fuel : ℕ} {initial final : Bindings}
    (hT : initial.find? (fun p => p.1 == "T") = none)
    (premises : PremisesAt base lang fuel initial [.congruence (.fvar "S") (.fvar "T")] final) :
    ∃ candidate, StepAt base lang fuel (applyBindings initial (.fvar "S")) candidate ∧
      final = ("T", candidate) :: initial := by
  cases premises with
  | cons premise last =>
    cases last
    cases premise with
    | @congruence _ _ premiseBindings _ _ _ candidate inner matched merged =>
      have hpb : premiseBindings = [("T", candidate)] := by simpa [matchPattern] using matched
      subst premiseBindings
      exact ⟨candidate, inner, by simpa [mergeBindings, hT] using merged.symm⟩

/-- Fire a zero-premise rewrite rule from a relational match and exact right-hand side evaluation. -/
theorem step_zero_premise_rule {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {rule : RewriteRule} {source target : Pattern} {bindings : Bindings}
    (hmem : rule ∈ lang.rewrites) (hprem : rule.premises = [])
    (hmatch : MatchRel rule.left source bindings)
    (happly : applyBindingsForRule lang rule bindings = target) :
    Step base lang source target :=
  ⟨1, .rule hmem (by rw [matchPatternForRule_eq_syntactic]; exact matchPattern_iff_matchRel.mpr hmatch)
    (by rw [hprem]; exact .nil _) happly⟩

/-- Fire a single-congruence rewrite rule (`S ⟶ T`) from a relational match, recursive step,
and exact right-hand side evaluation. -/
theorem step_single_congruence_rule {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {rule : RewriteRule} {source innerSource innerTarget target : Pattern} {initial : Bindings}
    (hmem : rule ∈ lang.rewrites) (hprem : rule.premises = [.congruence (.fvar "S") (.fvar "T")])
    (hmatch : MatchRel rule.left source initial)
    (hS : applyBindings initial (.fvar "S") = innerSource)
    (hT : initial.find? (fun p => p.1 == "T") = none)
    (hinner : Step base lang innerSource innerTarget)
    (happly : applyBindingsForRule lang rule (("T", innerTarget) :: initial) = target) :
    Step base lang source target := by
  obtain ⟨fuel, inner⟩ := hinner
  refine ⟨fuel + 1, .rule (rule := rule) (initialBindings := initial)
    (finalBindings := ("T", innerTarget) :: initial) hmem ?_ ?_ happly⟩
  · rw [matchPatternForRule_eq_syntactic]
    exact matchPattern_iff_matchRel.mpr hmatch
  · rw [hprem]
    exact .cons (.congruence (premiseBindings := [("T", innerTarget)]) (candidate := innerTarget)
      (hS.symm ▸ inner) (by simp [matchPattern]) (by simp [mergeBindings, hT])) (.nil _)

end Mettapedia.OSLF.MeTTaIL.MatchReflection
