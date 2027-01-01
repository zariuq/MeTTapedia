module

public import Mettapedia.Languages.MeTTa.HE.MinimalMeTTa
public import Mettapedia.Languages.MeTTa.HE.Eval
public import Mettapedia.Languages.MeTTa.HE.Certification
public import Mettapedia.Languages.MeTTa.HE.CoreFragment
public import Mettapedia.Languages.MeTTa.HE.DeclMatchSpec
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Merge
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.SolutionTheory
public import Mettapedia.Languages.MeTTa.HE.LeaTTaBridge
public import Mettapedia.Languages.MeTTa.HE.LeaTTaBindingTransport
public import Mettapedia.Languages.MeTTa.HE.MatchSolutionTheory
public import Mettapedia.Languages.MeTTa.HE.LeaTTaMatcherCongruence
public import Mettapedia.Languages.MeTTa.HE.LeaTTaMergeExistence
public import Mettapedia.Languages.MeTTa.HE.LeaTTaSpecConformance
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.LPBridge
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.StructuralModel
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Completeness
public import Mettapedia.Languages.MeTTa.HE.LeaTTaSpecSoundness
public import Mettapedia.Languages.MeTTa.HE.LeaTTaQueryObservationalAnchor
public import Mettapedia.Languages.MeTTa.HE.LeaTTaSpecSeal
public import Mettapedia.Languages.MeTTa.HE.MatcherMergeCompleteness
public import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Query
public import Mettapedia.OSLF.MeTTaIL.Match
public import MettaHyperonFull.Proofs.BindingLaws
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.OrderInstances
import all Init.Data.String.Legacy
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.Char.Lemmas
import all Init.Data.List.Lex
import all Init.Data.ByteArray.Basic
import all Mettapedia.Languages.MeTTa.HE.Eval
import all Mettapedia.Languages.MeTTa.HE.MinimalMeTTa
import all Mettapedia.Languages.MeTTa.HE.LeaTTaBindingTransport
import all MettaHyperonFull.Minimal.Interpreter

import all Mettapedia.Languages.MeTTa.HE.Space

@[expose] public section

open Mettapedia.Languages.MeTTa.HE.Spec.Match.SolutionTheory
open Mettapedia.Languages.MeTTa.HE.BindingComposition
open Mettapedia.Languages.MeTTa.HE.MatchSizeTheory
open Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.ModelTransport

/-!
# HE MeTTa Conformance

Conformance verification for the HE MeTTa evaluation specification.

## Two kinds of conformance:
1. **Leaf function tests** (sections 2-4): `rfl`-checked against computable
   functions in Matching.lean / TypeCheck.lean. These are exact equality tests.
2. **Derivation witnesses** (sections 1, 5-7): Explicit derivation trees
   witnessing that `EvalAtom`/`MettaCall`/etc. hold for specific inputs.
   These prove that the declarative spec allows the expected derivations.

## Source of Truth
- `https://trueagi-io.github.io/hyperon-experimental/metta/`
- Conformance with `metta` CLI (conda hyperon environment, v0.2.10)
-/

namespace Mettapedia.Languages.MeTTa.HE.Conformance

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.RuntimeCorrectness
open Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.QueryOpBridge

/-! ## Test Infrastructure -/

def emptySpace : Space := Space.empty
def emptyB : Bindings := Bindings.empty
def noDispatch : GroundedDispatch := .none
def fuel : Nat := 50

/-! ## 1. EvalAtom derivation witnesses (spec lines 105-136)

These construct explicit derivation trees showing that specific inputs
have valid derivations in the declarative spec. -/

/-- Empty atom passes through unchanged.
    Spec line 117: `if $atom == Empty ... return [($atom, $bindings)]` -/
theorem eval_empty_passthrough :
    EvalAtom emptySpace noDispatch Atom.empty Atom.undefinedType emptyB
      (Atom.empty, emptyB) :=
  .empty_or_error _ _ _ rfl

/-- Error atom passes through unchanged.
    Spec line 117: `$atom ~ (Error ...)` -/
theorem eval_error_passthrough :
    EvalAtom emptySpace noDispatch
      (Atom.error (.symbol "x") (.symbol "msg")) Atom.undefinedType emptyB
      (Atom.error (.symbol "x") (.symbol "msg"), emptyB) :=
  .empty_or_error _ _ _ rfl

/-- Variable always passes through (metatype is Variable).
    Spec line 119: `$metatype == Variable` -/
theorem eval_variable_passthrough :
    EvalAtom emptySpace noDispatch (.var "x") Atom.undefinedType emptyB
      (.var "x", emptyB) :=
  .type_pass _ _ _ rfl (Or.inr (Or.inr rfl))

/-- When expected type is Atom, return unchanged.
    Spec line 119: `$type == Atom` -/
theorem eval_type_atom :
    EvalAtom emptySpace noDispatch (.symbol "x") Atom.atomType emptyB
      (.symbol "x", emptyB) :=
  .type_pass _ _ _ rfl (Or.inl rfl)

/-- When expected type matches metatype, return unchanged.
    Spec line 119: `$type == $metatype` -/
theorem eval_type_matches_metatype :
    EvalAtom emptySpace noDispatch (.symbol "x") (.symbol "Symbol") emptyB
      (.symbol "x", emptyB) :=
  .type_pass _ _ _ rfl (Or.inr (Or.inl rfl))

/-- Symbol with no type info → typeCast → %Undefined% matches anything.
    Spec line 123: `$metatype == Symbol` → `type_cast` -/
theorem eval_symbol_typecast :
    EvalAtom emptySpace noDispatch (.symbol "x") (.symbol "Foo") emptyB
      (.symbol "x", emptyB) := by
  apply EvalAtom.type_cast (fuel := fuel)
  · rfl
  · decide
  · left; rfl
  · show _ ∈ typeCast _ _ _ _ fuel
    decide

/-- Unit expression → typeCast.
    Spec line 123: `$atom == ()` -/
theorem eval_unit_typecast :
    EvalAtom emptySpace noDispatch Atom.unit Atom.undefinedType emptyB
      (Atom.unit, emptyB) := by
  apply EvalAtom.type_cast (fuel := fuel)
  · rfl
  · decide
  · right; right; rfl
  · show _ ∈ typeCast _ _ _ _ fuel
    decide

/-- Grounded atom → typeCast with matching type.
    Spec line 123: `$metatype == Grounded`.
    Grounded int has intrinsic type `Number` (from `Grounded::type_()`). -/
theorem eval_grounded_typecast :
    EvalAtom emptySpace noDispatch (.grounded (.int 42)) (.symbol "Number") emptyB
      (.grounded (.int 42), emptyB) := by
  apply EvalAtom.type_cast (fuel := fuel)
  · rfl
  · decide
  · right; left; rfl
  · show _ ∈ typeCast _ _ _ _ fuel
    decide

/-! ## 2. typeCast cases (metta.md lines 275-296) — computable `rfl` tests -/

/-- Atom with matching type annotation. -/
theorem typeCast_matching_type :
    let space := Space.ofList [.expression [.symbol ":", .symbol "x", .symbol "Int"]]
    typeCast (.symbol "x") (.symbol "Int") space emptyB fuel =
    [(.symbol "x", emptyB)] := rfl

/-- Atom with non-matching type: error. -/
theorem typeCast_mismatch :
    let space := Space.ofList [.expression [.symbol ":", .symbol "x", .symbol "Int"]]
    typeCast (.symbol "x") (.symbol "Bool") space emptyB fuel =
    [(mkError (.symbol "x") (.badType (.symbol "Bool") (.symbol "Int")), emptyB)] := rfl

/-- Atom with no type annotation: gets %Undefined%, which matches anything. -/
theorem typeCast_no_annotation :
    typeCast (.symbol "x") (.symbol "Foo") emptySpace emptyB fuel =
    [(.symbol "x", emptyB)] := rfl

/-- %Undefined% always matches as expected type. -/
theorem typeCast_undefined_type :
    let space := Space.ofList [.expression [.symbol ":", .symbol "x", .symbol "Int"]]
    typeCast (.symbol "x") Atom.undefinedType space emptyB fuel =
    [(.symbol "x", emptyB)] := rfl

/-! ## 3. matchTypes cases (metta.md lines 298-314) -/

theorem matchTypes_undef_left :
    matchTypes Atom.undefinedType (.symbol "Anything") emptyB =
    [emptyB] := rfl

theorem matchTypes_atom_right :
    matchTypes (.symbol "Anything") Atom.atomType emptyB =
    [emptyB] := rfl

theorem matchTypes_same :
    matchTypes (.symbol "Int") (.symbol "Int") emptyB = [emptyB] := rfl

theorem matchTypes_different :
    matchTypes (.symbol "Int") (.symbol "Bool") emptyB = [] := rfl

/-! ## 4. matchAtoms cases (metta.md lines 577-617) -/

theorem matchAtoms_same_symbol :
    matchAtoms (.symbol "a") (.symbol "a") fuel = [emptyB] := rfl

theorem matchAtoms_diff_symbol :
    matchAtoms (.symbol "a") (.symbol "b") fuel = [] := rfl

theorem matchAtoms_two_vars :
    matchAtoms (.var "x") (.var "y") fuel =
    [emptyB.addEquality "x" "y"] := rfl

/-- HE var/var matching is first-class equality, not an oriented assignment. -/
theorem matchAtoms_two_vars_not_oriented_assignment :
    matchAtoms (.var "x") (.var "y") fuel ≠
    [emptyB.assign "x" (.var "y")] := by
  decide

/-- OSLF's native matcher has the assignment shape that is correct for
MeTTaIL rewriting but too weak to replace HE's equality-bearing bindings. -/
theorem oslf_matchPattern_fvar_fvar_assignment_shape :
    Mettapedia.OSLF.MeTTaIL.Match.matchPattern
      (Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.fvar "x")
      (Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.fvar "y") =
    [[("x", Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.fvar "y")]] := by
  simp [Mettapedia.OSLF.MeTTaIL.Match.matchPattern]

/-- Conformance-facing audit hook for the retired one-sided query path:
`DeclMatchSpec` owns the semantic counterexample, and the conformance suite
exposes it so the old `simpleMatch` query interface cannot be mistaken for the
faithful HE matcher again. -/
theorem retiredSimpleMatch_query_path_fails_HE_faithfulness :
    ¬ DeclMatchSpec.RetiredSimpleMatchQueryPathFaithfulOn
        (.var "y") (.var "x") (.symbol "rhs") 10 :=
  DeclMatchSpec.retiredSimpleMatch_varVar_query_path_fails_faithfulness

/-- Public query-path faithfulness hook: every active `queryEquations` hit is
backed by the dedicated HE declarative match relation on the freshened equation
left-hand side.  This is the positive counterpart to
`retiredSimpleMatch_query_path_fails_HE_faithfulness`. -/
theorem queryEquations_hits_are_declarative_matches
    {space : Space} {atom : Atom} {fuel : Nat} {rhs : Atom} {qb : Bindings}
    (h : (rhs, qb) ∈ queryEquations space atom fuel) :
    ∃ lhs rhs0 idx,
      (.expression [.symbol "=", lhs, rhs0], idx) ∈ space.atoms.zipIdx ∧
      rhs = (freshenEquation idx lhs rhs0 fuel).2 ∧
      DeclMatchSpec.MatchRel atom (freshenEquation idx lhs rhs0 fuel).1 qb := by
  rcases queryEquations_matchAtoms_witness h with
    ⟨lhs, rhs0, idx, hmem, hrhs, hmatch⟩
  exact
    ⟨lhs, rhs0, idx, hmem, hrhs, DeclMatchSpec.matchAtoms_sound hmatch⟩

/-- Scoped query faithfulness hook: every hit of the hygienic equation query
consumed by `MettaCall.equation_match` is backed by the dedicated HE declarative
match relation on the renamed equation left-hand side. -/
theorem queryEquationsAvoiding_hits_are_declarative_matches
    {avoid : List String} {space : Space} {atom : Atom} {fuel : Nat} {rhs : Atom}
    {qb : Bindings}
    (h : (rhs, qb) ∈ queryEquationsAvoiding avoid space atom fuel) :
    ∃ lhs rhs0 idx,
      (.expression [.symbol "=", lhs, rhs0], idx) ∈ space.atoms.zipIdx ∧
      rhs = (freshenEquationAvoiding avoid idx lhs rhs0).2 ∧
      DeclMatchSpec.MatchRel atom (freshenEquationAvoiding avoid idx lhs rhs0).1 qb := by
  rcases queryEquationsAvoiding_matchAtoms_witness h with
    ⟨lhs, rhs0, idx, hmem, hrhs, hmatch, _⟩
  exact
    ⟨lhs, rhs0, idx, hmem, hrhs, DeclMatchSpec.matchAtoms_sound hmatch⟩

/-- Visible-avoid query faithfulness hook: the repaired query interface used by
the LeaTTa visible-observation bridge is also backed by the dedicated HE
declarative match relation. -/
theorem queryEquationsAgainstVisible_hits_are_declarative_matches
    {space : Space} {atom : Atom} {fuel : Nat} {rhs : Atom} {qb : Bindings}
    (h : (rhs, qb) ∈ queryEquationsAgainstVisible space atom fuel) :
    ∃ lhs rhs0 idx,
      (.expression [.symbol "=", lhs, rhs0], idx) ∈ space.atoms.zipIdx ∧
      rhs =
        (freshenEquationAgainst (collectVars atom fuel).eraseDups idx lhs rhs0 fuel).2 ∧
      DeclMatchSpec.MatchRel atom
        (freshenEquationAgainst (collectVars atom fuel).eraseDups idx lhs rhs0 fuel).1 qb := by
  rcases queryEquationsAgainstVisible_matchAtoms_witness h with
    ⟨lhs, rhs0, idx, hmem, hrhs, hmatch⟩
  exact
    ⟨lhs, rhs0, idx, hmem, hrhs, DeclMatchSpec.matchAtoms_sound hmatch⟩

theorem matchAtoms_var_left :
    matchAtoms (.var "x") (.symbol "a") fuel =
    [emptyB.assign "x" (.symbol "a")] := rfl

theorem matchAtoms_var_right :
    matchAtoms (.symbol "a") (.var "x") fuel =
    [emptyB.assign "x" (.symbol "a")] := rfl

theorem matchAtoms_expr_match :
    matchAtoms (.expression [.symbol "a", .var "x"])
               (.expression [.symbol "a", .symbol "b"]) fuel =
    [emptyB.assign "x" (.symbol "b")] := rfl

theorem matchAtoms_expr_length_mismatch :
    matchAtoms (.expression [.symbol "a"])
               (.expression [.symbol "a", .symbol "b"]) fuel = [] := rfl

theorem matchAtoms_grounded_same :
    matchAtoms (.grounded (.int 42)) (.grounded (.int 42)) fuel = [emptyB] := rfl

theorem matchAtoms_grounded_diff :
    matchAtoms (.grounded (.int 42)) (.grounded (.int 43)) fuel = [] := rfl

theorem matchAtoms_sym_expr :
    matchAtoms (.symbol "a") (.expression [.symbol "a"]) fuel = [] := rfl

/-! ## 5. MettaCall derivation witnesses (spec lines 348-389) -/

/-- Error atom passes through mettaCall.
    Spec line 359: `if $atom ~ (Error ...)` -/
theorem mettaCall_error_passthrough :
    MettaCall emptySpace noDispatch
      (Atom.error (.symbol "x") (.symbol "e")) Atom.undefinedType emptyB
      (Atom.error (.symbol "x") (.symbol "e"), emptyB) :=
  .error_passthrough _ _ _ rfl

/-- Native error fixture shared with downstream call-conformance controls. -/
def leattaErrorPassthroughAtom : Metta.Atom :=
  Metta.Atom.expr
    [Metta.Atom.sym "Error", Metta.Atom.sym "x", Metta.Atom.sym "e"]

theorem leatta_error_passthrough_atom_is_HE_error_translation :
    Spec.Match.SolutionTheory.encodeModelAtom (Atom.error (.symbol "x") (.symbol "e")) =
      leattaErrorPassthroughAtom := rfl

private theorem empty_minimal_symbol_candidates (s : String) :
    Metta.Minimal.candidatesW (Metta.Minimal.MinEnv.ofAtomsGT [] [])
      Metta.Minimal.St.init.world (Metta.Atom.sym s) = [] := by
  simp [Metta.Minimal.candidatesW, Metta.Minimal.MinEnv.candidates,
    Metta.Minimal.MinEnv.ofAtomsGT, Metta.Minimal.extractRules,
    Metta.Minimal.headKey, Metta.Minimal.St.init, Metta.Minimal.World.empty]

private theorem empty_minimal_error_passthrough_candidates :
    Metta.Minimal.candidatesW (Metta.Minimal.MinEnv.ofAtomsGT [] [])
      Metta.Minimal.St.init.world leattaErrorPassthroughAtom = [] := by
  simp [leattaErrorPassthroughAtom, Metta.Minimal.candidatesW,
    Metta.Minimal.MinEnv.candidates, Metta.Minimal.MinEnv.ofAtomsGT,
    Metta.Minimal.extractRules, Metta.Minimal.headKey,
    Metta.Minimal.St.init, Metta.Minimal.World.empty]

theorem leatta_minimal_error_passthrough_mettaEval :
    Metta.Minimal.mettaEval (Metta.Minimal.MinEnv.ofAtomsGT [] []) 4
    Metta.Minimal.St.init [] leattaErrorPassthroughAtom =
    ([(leattaErrorPassthroughAtom, [])], Metta.Minimal.St.init) := by
  have hsource : Metta.instantiate [] leattaErrorPassthroughAtom =
      leattaErrorPassthroughAtom := by
    simp [Metta.instantiate, leattaErrorPassthroughAtom]
  have herror : leattaErrorPassthroughAtom.isError = true := rfl
  rw [Metta.Minimal.mettaEval]
  simp only [hsource, herror, Bool.or_true, if_true]

theorem leatta_minimal_error_passthrough_matches_HE_mettaCall_interface :
    Spec.Match.SolutionTheory.encodeModelAtom (Atom.error (.symbol "x") (.symbol "e")) =
        leattaErrorPassthroughAtom ∧
      Metta.Minimal.mettaEval (Metta.Minimal.MinEnv.ofAtomsGT [] []) 4
        Metta.Minimal.St.init [] leattaErrorPassthroughAtom =
        ([(leattaErrorPassthroughAtom, [])], Metta.Minimal.St.init) ∧
      MettaCall emptySpace noDispatch
        (Atom.error (.symbol "x") (.symbol "e")) Atom.undefinedType emptyB
        (Atom.error (.symbol "x") (.symbol "e"), emptyB) := by
  exact ⟨leatta_error_passthrough_atom_is_HE_error_translation,
    leatta_minimal_error_passthrough_mettaEval, mettaCall_error_passthrough⟩

/-- Equation match: `(= (f a) result)` in space, calling `(f a)`.
    Spec lines 376-382: query equations, merge bindings, recurse.
    Note: RHS is ground (`.symbol "result"`), so `merged.applyFull rhs fuel = rhs`. -/
theorem mettaCall_equation_match :
    let space := Space.ofList [
      .expression [.symbol "=", .expression [.symbol "f", .symbol "a"], .symbol "result"]]
    MettaCall space noDispatch
      (.expression [.symbol "f", .symbol "a"]) Atom.undefinedType emptyB
      (.symbol "result", emptyB) := by
  apply MettaCall.equation_match (fuel := fuel) (rhs := .symbol "result")
    (queryBindings := emptyB) (merged := emptyB) (avoid := [])
  case h_not_error => rfl
  case h_not_grounded => trivial
  case h_cover =>
    intro name h
    simp [equationScope, atomVariables, atomListVariables, Bindings.names, emptyB, Bindings.empty, Atom.undefinedType] at h
  case h_query => decide
  case h_merge => decide
  case h_no_loop => rfl
  case h_recurse =>
    -- merged.apply (.symbol "result") fuel = .symbol "result" (ground, no vars)
    refine OrdinaryCallReturnRel.of_eval (by decide) ?_
    apply EvalAtom.type_cast (fuel := fuel)
    · rfl
    · decide
    · left; rfl
    · show _ ∈ typeCast _ _ _ _ fuel; decide

/-- No equations match → return atom unchanged.
    Spec lines 383-384. -/
theorem mettaCall_no_match :
    MettaCall emptySpace noDispatch
      (.expression [.symbol "f", .symbol "a"]) Atom.undefinedType emptyB
      (.expression [.symbol "f", .symbol "a"], emptyB) := by
  apply MettaCall.no_match (fuel := fuel) (avoid := [])
  case h_not_error => rfl
  case h_not_grounded => trivial
  case h_cover =>
    intro name h
    simp [equationScope, atomVariables, atomListVariables, Bindings.names, emptyB, Bindings.empty, Atom.undefinedType] at h
  case h_no_eqs => rfl

/-- Equation match with symbol RHS: `(= (g b) answer)`.
    `(g b)` → equation match → `answer` (symbol, type_cast succeeds). -/
theorem mettaCall_symbol_rhs :
    let space := Space.ofList [
      .expression [.symbol "=",
        .expression [.symbol "g", .symbol "b"],
        .symbol "answer"]]
    MettaCall space noDispatch
      (.expression [.symbol "g", .symbol "b"]) Atom.undefinedType emptyB
      (.symbol "answer", emptyB) := by
  apply MettaCall.equation_match (fuel := fuel)
    (rhs := .symbol "answer")
    (queryBindings := emptyB) (merged := emptyB) (avoid := [])
  case h_not_error => rfl
  case h_not_grounded => trivial
  case h_cover =>
    intro name h
    simp [equationScope, atomVariables, atomListVariables, Bindings.names, emptyB, Bindings.empty, Atom.undefinedType] at h
  case h_query => decide
  case h_merge => decide
  case h_no_loop => rfl
  case h_recurse =>
    refine OrdinaryCallReturnRel.of_eval (by decide) ?_
    apply EvalAtom.type_cast (fuel := fuel)
    · rfl
    · decide
    · left; rfl
    · show _ ∈ typeCast _ _ _ _ fuel; decide

/-! ## 6. Equation RHS Substitution Regression (Bug 1 fix)

The equation `(= (id $x) $x)` with input `(id hello)` must produce `hello`,
not the raw freshened variable `$x#0`. This is the key regression test for
the `merged.applyFull rhs fuel` fix in `MettaCall.equation_match`. -/

/-- Verify queryEquations returns freshened variable as RHS. -/
theorem queryEquations_id_pattern :
    let space := Space.ofList [
      .expression [.symbol "=", .expression [.symbol "id", .var "x"], .var "x"]]
    queryEquations space (.expression [.symbol "id", .symbol "hello"]) =
    [(.var "x#0", emptyB.assign "x#0" (.symbol "hello"))] := by rfl

/-- Equation `(= (id $x) $x)` with input `(id hello)` produces `hello`.
    After merging, `merged = { x#0 → hello }`, so `merged.apply (.var "x#0") fuel = hello`.
    This would FAIL without the `merged.applyFull rhs fuel` fix. -/
theorem mettaCall_equation_rhs_substitution :
    let space := Space.ofList [
      .expression [.symbol "=", .expression [.symbol "id", .var "x"], .var "x"]]
    MettaCall space noDispatch
      (.expression [.symbol "id", .symbol "hello"]) Atom.undefinedType emptyB
      (.symbol "hello", emptyB.assign "x#0" (.symbol "hello")) := by
  apply MettaCall.equation_match (fuel := fuel)
    (rhs := .var "x#0")
    (queryBindings := emptyB.assign "x#0" (.symbol "hello"))
    (merged := emptyB.assign "x#0" (.symbol "hello")) (avoid := [])
  case h_not_error => rfl
  case h_not_grounded => trivial
  case h_cover =>
    intro name h
    simp [equationScope, atomVariables, atomListVariables, Bindings.names, emptyB, Bindings.empty, Atom.undefinedType] at h
  case h_query => decide
  case h_merge => decide
  case h_no_loop => rfl
  case h_recurse =>
    -- merged.apply (.var "x#0") fuel = .symbol "hello" by kernel reduction
    refine OrdinaryCallReturnRel.of_eval (by decide) ?_
    change EvalAtom _ _ (.symbol "hello") _ _ _
    apply EvalAtom.type_cast (fuel := fuel)
    · rfl
    · decide
    · left; rfl
    · show _ ∈ typeCast _ _ _ _ fuel; decide

/-! ## 6b. Equation RHS Fuel Drift Regression

The coarse declarative `MettaCall.equation_match` constructor can recurse on a
low-fuel `merged.applyFull rhs fuel` result that has not stabilized yet. The
executable evaluator never returns that unresolved right-hand side, so the
coarse derivation is neither certified nor stably reached.

The rule `(= (q $z) $z)` is called on `(q $w)` under a chain of incoming
assignments `w ↦ y1 ↦ … ↦ y4 ↦ a`. Matching equates the rule instance `z#0`
with `w`; resolving `z#0` needs more fuel than the query itself.
-/

def unstableChainSpace : Space := Space.ofList [
  .expression [.symbol "=", .expression [.symbol "q", .var "z"], .var "z"]]

def unstableTopAtom : Atom := .expression [.symbol "q", .var "w"]

/-- The incoming assignment chain. -/
def unstableTopB : Bindings :=
  ((((emptyB.assign "w" (.var "y1")).assign "y1" (.var "y2")).assign "y2" (.var "y3")).assign
    "y3" (.var "y4")).assign "y4" (.symbol "a")

private def unstableQueryB : Bindings := { assignments := [], equalities := [("w", "z#0")] }

/-- The incoming chain merged with the rule instance's equality. -/
def unstableChainB : Bindings :=
  { assignments := [("w", .var "y1"), ("y1", .var "y2"), ("y2", .var "y3"),
      ("y3", .var "y4"), ("y4", .symbol "a")],
    equalities := [("w", "z#0")] }

private theorem unstableTop_query (n : Nat) :
    queryEquationsAvoiding (equationScope [] unstableTopAtom Atom.undefinedType unstableTopB)
      unstableChainSpace unstableTopAtom (n + 5) = [(.var "z#0", unstableQueryB)] := by rfl

private theorem unstableTop_merge (n : Nat) :
    mergeBindings unstableQueryB unstableTopB (n + 5) = [unstableChainB] := by rfl

/-- Low fuel leaves the equation RHS unresolved. -/
theorem equation_rhs_apply_fuel5_unstable :
    unstableChainB.applyFull (.var "z#0") 5 = .var "z#0" := by decide

/-- Larger fuel resolves the same RHS all the way to the final symbol. -/
theorem equation_rhs_apply_fuel6_stabilized (n : Nat) :
    unstableChainB.applyFull (.var "z#0") (n + 6) = .symbol "a" := by rfl

/-- The coarse public spec admits an equation-match derivation through the
    unstable low-fuel RHS. This is a real derivation, not a hypothetical one. -/
theorem mettaCall_equation_rhs_unstable_low_fuel :
    MettaCall unstableChainSpace noDispatch
      unstableTopAtom Atom.undefinedType unstableTopB
      (.var "z#0", unstableChainB) := by
  apply MettaCall.equation_match (fuel := 5)
    (rhs := .var "z#0") (queryBindings := unstableQueryB) (merged := unstableChainB)
    (avoid := equationScope [] unstableTopAtom Atom.undefinedType unstableTopB)
  case h_not_error => rfl
  case h_not_grounded => exact ⟨rfl, by decide, by decide⟩
  case h_cover => exact equationScope_coversEvaluation _ _ _ _
  case h_query => rw [unstableTop_query 0]; simp
  case h_merge => rw [unstableTop_merge 0]; simp
  case h_no_loop => rfl
  case h_recurse =>
    rw [equation_rhs_apply_fuel5_unstable]
    refine OrdinaryCallReturnRel.of_eval (by decide) ?_
    apply EvalAtom.type_pass
    · rfl
    · exact Or.inr (Or.inr rfl)

/-- The executable evaluator's merged frame: the incoming chain enters as
alias constraints before the rule instance's equality is merged. -/
def unstableResultB : Bindings :=
  { assignments := [("y4", .symbol "a")],
    equalities := [("w", "z#0"), ("w", "y1"), ("y1", "y2"), ("y2", "y3"), ("y3", "y4")] }

private theorem unstableTop_tuple (n : Nat) :
    interpretTuple unstableChainSpace GroundedDispatch.none unstableTopAtom unstableTopB
      (n + 6) [Atom.undefinedType] = [(unstableTopAtom, unstableTopB)] := by rfl

set_option maxRecDepth 8192 in
private theorem unstableTop_alias_merge (n : Nat) :
    mergeBindings unstableQueryB
      (Spec.Type.Presentation.BindingTheory.aliasConstraints unstableTopB) (n + 5) =
      [unstableResultB] := by rfl

set_option maxRecDepth 8192 in
private theorem unstableResult_apply (n : Nat) :
    unstableResultB.applyFull (.var "z#0") (n + 5) = .symbol "a" := by rfl

set_option maxRecDepth 8192 in
private theorem unstableResult_loop : unstableResultB.hasLoop = false := by rfl

private theorem unstableTop_aeval (n : Nat) :
    evalAtom unstableChainSpace GroundedDispatch.none (.symbol "a") Atom.undefinedType
      unstableResultB (n + 5) [] = [(.symbol "a", unstableResultB)] := by rfl

private theorem unstableTop_raw (n : Nat) :
    rawQueryResults unstableChainSpace unstableTopAtom Atom.undefinedType unstableTopB (n + 5) [] =
      [(.symbol "a", unstableResultB)] := by
  simp only [rawQueryResults, unstableTop_query, unstableTop_alias_merge, List.flatMap_cons,
    List.flatMap_nil, List.filterMap_cons, List.filterMap_nil, unstableResult_loop,
    unstableResult_apply]
  rfl

private theorem unstableTop_invoke (n : Nat) :
    invoke unstableChainSpace GroundedDispatch.none (.ordinary Atom.undefinedType) unstableTopAtom
      unstableTopB (n + 6) [] = [(.symbol "a", unstableResultB)] := by
  have hx : GroundedDispatch.none.isExecutable (.symbol "q") = false := rfl
  have hinv : invocationResult unstableChainSpace GroundedDispatch.none (.symbol "a") unstableResultB
      (n + 5) [Atom.undefinedType] (some unstableTopAtom) = [(.symbol "a", unstableResultB)] := by
    simp [invocationResult]
  have hret : ordinaryCallReturn unstableTopAtom (.symbol "a") unstableResultB
      (fun value bindings =>
        evalAtom unstableChainSpace GroundedDispatch.none value Atom.undefinedType bindings (n + 5)) =
        [(.symbol "a", unstableResultB)] := by
    rw [ordinaryCallReturn_evaluate _ _ _ _ (by decide) rfl]
    exact unstableTop_aeval n
  have hraw := unstableTop_raw n
  have herr : isErrorAtom (.expression [.symbol "q", .var "w"]) = false := rfl
  simp only [invoke, InvocationMode.errorPassthrough, InvocationMode.expected,
    InvocationMode.pendingScope]
  simp [unstableTopAtom, hx, minimalInstruction] at hinv hret hraw ⊢
  simp [hraw, hinv, hret, herr]

private theorem unstableTop_expression (n : Nat) :
    interpretExpression unstableChainSpace GroundedDispatch.none unstableTopAtom
      Atom.undefinedType unstableTopB (n + 7) [] = [(.symbol "a", unstableResultB)] := by
  have ht := unstableTop_tuple n
  have hc := unstableTop_invoke n
  have hty : getAtomTypes unstableChainSpace (.symbol "q") = [Atom.undefinedType] := rfl
  have hf : isFunctionType Atom.undefinedType = false := rfl
  unfold interpretExpression
  simp [unstableTopAtom, hty, hf] at ht hc ⊢
  simp [ht, hc]

/-- From fuel 8 onward, the executable evaluator returns only the fully
    resolved symbol, under its own merged frame. -/
theorem evalAtom_unstable_top_level_stabilized_from_fuel8 (n : Nat) :
    evalAtom unstableChainSpace noDispatch
      unstableTopAtom Atom.undefinedType unstableTopB (n + 8) =
      [(.symbol "a", unstableResultB)] := by
  have hx := unstableTop_expression n
  have hne : Atom.expression [Atom.symbol "q", Atom.var "w"] ≠ Atom.empty := by decide
  unfold noDispatch evalAtom
  simp only [unstableTopAtom] at hx ⊢
  simp only [hx]
  simp [hne, isEmptyOrError, isErrorAtom, isEmptyAtom, getMetaType, Atom.atomType,
    Atom.undefinedType, Atom.variableType, Atom.symbolType, Atom.groundedType,
    Atom.expressionType, Atom.unit]

/-- The executable evaluator never returns the unresolved right-hand side,
    at any fuel. -/
theorem evalAtom_unstable_rhs_not_returned (fuel : Nat) :
    (.var "z#0", unstableChainB) ∉
      evalAtom unstableChainSpace noDispatch
        unstableTopAtom Atom.undefinedType unstableTopB fuel := by
  match fuel with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +kernel
  | n + 8 =>
    rw [evalAtom_unstable_top_level_stabilized_from_fuel8 n]
    simp

/-- The coarse public `EvalAtom` spec admits the unstable low-fuel top-level
    result. This is exactly the kind of derivation that should NOT be forced
    into the exported certification boundary. -/
theorem evalAtom_unstable_top_level_derivation :
    EvalAtom unstableChainSpace noDispatch
      unstableTopAtom Atom.undefinedType unstableTopB
      (.var "z#0", unstableChainB) := by
  have head : EvalAtom unstableChainSpace noDispatch (live := [.expression [.var "w"],
      Atom.undefinedType]) (.symbol "q") Atom.undefinedType unstableTopB
      (.symbol "q", unstableTopB) :=
    .type_cast _ _ _ _ fuel rfl (by decide) (Or.inl rfl) (by decide)
  have tail : InterpretTuple unstableChainSpace noDispatch (live := [.symbol "q",
      Atom.undefinedType]) (.expression [.var "w"]) unstableTopB
      (.expression [.var "w"], unstableTopB) :=
    .singleton _ _ (.var "w", unstableTopB)
      (.type_pass _ _ _ rfl (Or.inr (Or.inr rfl))) rfl
  have tuple : InterpretTuple unstableChainSpace noDispatch (live := [Atom.undefinedType])
      unstableTopAtom unstableTopB (unstableTopAtom, unstableTopB) :=
    .success (.symbol "q") [.var "w"] unstableTopB _ _ (by decide) head rfl tail rfl
  exact .interpret_success _ _ _ _ rfl (by decide) rfl (by decide)
    (.tuple_path _ _ _ _ _ ⟨Atom.undefinedType, by decide, Or.inr rfl⟩ tuple
      mettaCall_equation_rhs_unstable_low_fuel (by decide)) rfl

/-- The unstable low-fuel top-level derivation is NOT certified: certification
    requires stable eventual reachability, but the evaluator never returns
    that result. -/
theorem evalAtom_unstable_top_level_not_certified :
    ¬ EvalAtomCertified unstableChainSpace noDispatch
      unstableTopAtom Atom.undefinedType unstableTopB
      (.var "z#0", unstableChainB) := by
  intro h_cert
  obtain ⟨fuel0, h_eventual⟩ := evalAtomCertified_to_stably_reaches
    unstableChainSpace noDispatch unstableTopAtom Atom.undefinedType unstableTopB
    (.var "z#0", unstableChainB) [] h_cert
  exact evalAtom_unstable_rhs_not_returned fuel0 (h_eventual fuel0 le_rfl)

/-- The same unstable top-level result still has an honest fuel-indexed
    filtered witness. This shows that even filtered-at-fuel evidence is weaker
    than certification. -/
theorem evalAtom_unstable_top_level_filtered_witness :
    ∃ n, EvalAtomFilteredAtFuel unstableChainSpace noDispatch
      unstableTopAtom Atom.undefinedType unstableTopB n
      (.var "z#0", unstableChainB) :=
  ⟨0, evalAtom_unstable_top_level_derivation, fun unresolved => nomatch unresolved⟩

/-- So the global implication `EvalAtom -> EvalAtomStablyReaches` is false.
    This blocks the tempting but wrong plan to prove certification for every
    coarse public `EvalAtom` derivation without strengthening the theorem
    boundary. -/
theorem evalAtom_to_stably_reaches_not_valid :
    ¬ (∀ (space : Space) (dispatch : GroundedDispatch)
        (atom type_ : Atom) (b : Bindings) (r : ResultPair),
        EvalAtom space dispatch atom type_ b r →
          EvalAtomStablyReaches space dispatch atom type_ b r) := by
  intro h
  exact evalAtom_unstable_top_level_not_certified
    ⟨evalAtom_unstable_top_level_derivation,
      h unstableChainSpace noDispatch
        unstableTopAtom Atom.undefinedType unstableTopB
        (.var "z#0", unstableChainB)
        evalAtom_unstable_top_level_derivation⟩

/-- So the global implication `EvalAtom -> EvalAtomCertified` is false.
    This blocks the tempting but wrong plan to prove certification for every
    coarse public `EvalAtom` derivation without strengthening the theorem
    boundary. -/
theorem evalAtom_to_certified_not_valid :
    ¬ (∀ (space : Space) (dispatch : GroundedDispatch)
        (atom type_ : Atom) (b : Bindings) (r : ResultPair),
        EvalAtom space dispatch atom type_ b r →
          EvalAtomCertified space dispatch atom type_ b r) := by
  intro h
  exact evalAtom_unstable_top_level_not_certified <|
    h unstableChainSpace noDispatch
      unstableTopAtom Atom.undefinedType unstableTopB
      (.var "z#0", unstableChainB)
      evalAtom_unstable_top_level_derivation

/-- Even the honest fuel-indexed filtered witness is still not strong enough
    to imply stable reachability. This rules out the next tempting-but-false
    theorem target above the public certification boundary. -/
theorem filtered_witness_to_stably_reaches_not_valid :
    ¬ (∀ (space : Space) (dispatch : GroundedDispatch)
        (atom type_ : Atom) (b : Bindings) (r : ResultPair),
        (∃ n, EvalAtomFilteredAtFuel space dispatch atom type_ b n r) →
          EvalAtomStablyReaches space dispatch atom type_ b r) := by
  intro h
  exact evalAtom_unstable_top_level_not_certified
    ⟨evalAtom_unstable_top_level_derivation,
      h unstableChainSpace noDispatch
        unstableTopAtom Atom.undefinedType unstableTopB
        (.var "z#0", unstableChainB)
        evalAtom_unstable_top_level_filtered_witness⟩

/-- Even the honest fuel-indexed filtered witness is still not strong enough
    to imply certification. This rules out the next tempting-but-false theorem
    target above the public certification boundary. -/
theorem filtered_witness_to_certified_not_valid :
    ¬ (∀ (space : Space) (dispatch : GroundedDispatch)
        (atom type_ : Atom) (b : Bindings) (r : ResultPair),
        (∃ n, EvalAtomFilteredAtFuel space dispatch atom type_ b n r) →
          EvalAtomCertified space dispatch atom type_ b r) := by
  intro h
  exact evalAtom_unstable_top_level_not_certified <|
    h unstableChainSpace noDispatch
      unstableTopAtom Atom.undefinedType unstableTopB
      (.var "z#0", unstableChainB)
      evalAtom_unstable_top_level_filtered_witness

/-! ## 7. MinimalStep derivation witnesses -/

/-- cons-atom builds an expression. -/
theorem minimal_cons_atom :
    MinimalStep noDispatch emptySpace
      (.expression [.symbol "cons-atom", .symbol "a", .expression [.symbol "b"]]) emptyB
      emptySpace
      (.expression [.symbol "a", .symbol "b"], emptyB) :=
  .cons_atom _ _ _ _

/-- decons-atom splits an expression. -/
theorem minimal_decons_atom :
    MinimalStep noDispatch emptySpace
      (.expression [.symbol "decons-atom", .expression [.symbol "a", .symbol "b"]]) emptyB
      emptySpace
      (.expression [.symbol "a", .expression [.symbol "b"]], emptyB) :=
  .decons_atom _ _ _ _

/-! ## 8. queryEquations `rfl` tests (Space.lean) -/

/-- Simple ground equation query. -/
theorem queryEquations_simple :
    let space := Space.ofList [
      .expression [.symbol "=", .symbol "foo", .grounded (.int 42)]]
    queryEquations space (.symbol "foo") =
    [(.grounded (.int 42), emptyB)] := by rfl

/-- Pattern variable equation query with freshening. -/
theorem queryEquations_pattern :
    let space := Space.ofList [
      .expression [.symbol "=", .expression [.var "x"], .var "x"]]
    queryEquations space (.expression [.symbol "hello"]) =
    [(.var "x#0", emptyB.assign "x#0" (.symbol "hello"))] := by rfl

/-! ## 9. Engine-parametric conformance boundary

OSLF supplies the reduction skeleton, while HE keeps its dedicated two-sided
binding relation.  The theorem below is parametric in the executable engine:
each engine contributes observable run relations and proof-bearing bridge
obligations, and the shared theorem packages those obligations as HE
declarative-spec conformance.  Concrete evaluators, the metacircular
interpreter, and future runtimes should instantiate this boundary rather than
rebuilding the refinement statement.
-/

abbrev ILPattern := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern
abbrev ILRelEnv := Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv

/-- Observable evaluation interfaces of an executable HE engine.  The record
carries exactly the interfaces every engine under grading exposes; OSLF
LanguageDef.Source-rule steps are carried once by the standalone
`he_premise_core_step_models_oslf_language_step` theorem below, not by a
per-engine field, because that leg is not derived from the engine under
grading. -/
structure HEOperationalEngine where
  evalAtomStep :
    Space → GroundedDispatch → Atom → Atom → Bindings → Nat → ResultPair → Prop
  mettaCallStep :
    Space → GroundedDispatch → Atom → Atom → Bindings → Nat → ResultPair → Prop

/-- Stable top-level reachability through an engine's own `evalAtomStep` interface. -/
def StableEvalAtomStep (engine : HEOperationalEngine)
    (space : Space) (dispatch : GroundedDispatch)
    (atom type_ : Atom) (b : Bindings) (r : ResultPair) : Prop :=
  ∃ fuel0, ∀ fuel, fuel ≥ fuel0 →
    engine.evalAtomStep space dispatch atom type_ b fuel r

/-- Stable `mettaCall` reachability through an engine's own call-step interface. -/
def StableMettaCallStep (engine : HEOperationalEngine)
    (space : Space) (dispatch : GroundedDispatch)
    (atom type_ : Atom) (b : Bindings) (r : ResultPair) : Prop :=
  ∃ fuel0, ∀ fuel, fuel ≥ fuel0 →
    engine.mettaCallStep space dispatch atom type_ b fuel r

/-- Local proof obligations needed to refine an engine to the HE declarative spec. -/
structure HEEngineBridge (engine : HEOperationalEngine) : Prop where
  evalAtom_sound :
    ∀ (space : Space) (dispatch : GroundedDispatch)
      (atom type_ : Atom) (b : Bindings) (fuel : Nat) (r : ResultPair),
      engine.evalAtomStep space dispatch atom type_ b fuel r →
        EvalAtom space dispatch atom type_ b r
  mettaCall_sound :
    ∀ (space : Space) (dispatch : GroundedDispatch)
      (atom type_ : Atom) (b : Bindings) (fuel : Nat) (r : ResultPair),
      engine.mettaCallStep space dispatch atom type_ b fuel r →
        MettaCall space dispatch atom type_ b r

/-- Engine-parametric HE conformance, stated against the declarative spec. -/
structure HEEngineModelsDeclarativeSpec (engine : HEOperationalEngine) : Prop where
  evalAtom_models :
    ∀ (space : Space) (dispatch : GroundedDispatch)
      (atom type_ : Atom) (b : Bindings) (fuel : Nat) (r : ResultPair),
      engine.evalAtomStep space dispatch atom type_ b fuel r →
        EvalAtom space dispatch atom type_ b r
  stableEvalAtom_models :
    ∀ (space : Space) (dispatch : GroundedDispatch)
      (atom type_ : Atom) (b : Bindings) (r : ResultPair),
      StableEvalAtomStep engine space dispatch atom type_ b r →
        EvalAtom space dispatch atom type_ b r
  mettaCall_models :
    ∀ (space : Space) (dispatch : GroundedDispatch)
      (atom type_ : Atom) (b : Bindings) (fuel : Nat) (r : ResultPair),
      engine.mettaCallStep space dispatch atom type_ b fuel r →
        MettaCall space dispatch atom type_ b r
  stableMettaCall_models :
    ∀ (space : Space) (dispatch : GroundedDispatch)
      (atom type_ : Atom) (b : Bindings) (r : ResultPair),
      StableMettaCallStep engine space dispatch atom type_ b r →
        MettaCall space dispatch atom type_ b r

theorem engine_parametric_he_refinement
    (engine : HEOperationalEngine) (bridge : HEEngineBridge engine) :
    HEEngineModelsDeclarativeSpec engine where
  evalAtom_models := bridge.evalAtom_sound
  stableEvalAtom_models := by
    intro space dispatch atom type_ b r hstable
    rcases hstable with ⟨fuel0, hstep⟩
    exact bridge.evalAtom_sound space dispatch atom type_ b fuel0 r
      (hstep fuel0 le_rfl)
  mettaCall_models := bridge.mettaCall_sound
  stableMettaCall_models := by
    intro space dispatch atom type_ b r hstable
    rcases hstable with ⟨fuel0, hstep⟩
    exact bridge.mettaCall_sound space dispatch atom type_ b fuel0 r
      (hstep fuel0 le_rfl)

def heFuelEvaluatorEngine : HEOperationalEngine where
  evalAtomStep := fun space dispatch atom type_ b fuel r =>
    r ∈ evalAtom space dispatch atom type_ b fuel
  mettaCallStep := fun space dispatch atom type_ b fuel r =>
    r ∈ mettaCall space dispatch atom type_ b fuel
/-- HE premise-core steps embed in the least relation generated by the rules
    authored in the HE `LanguageDef.Source`.  The HE matcher itself stays the
    dedicated `matchAtoms`/`Bindings` relation; OSLF supplies only the rule and
    explicitly authored contextual-premise layer. -/
theorem he_premise_core_step_models_oslf_language_step
    {relEnv : ILRelEnv} {p q : ILPattern}
    (h : Mettapedia.Languages.MeTTa.HE.CoreFragment.HEPremiseCoreStep relEnv p q) :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step
      (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises relEnv)
      Mettapedia.Languages.MeTTa.HE.LanguageDef.mettaHE p q := by
  exact Mettapedia.Languages.MeTTa.HE.CoreFragment.premiseCoreToLanguageStep h

/-! ### Malformed `unify` interface

LeaTTa's minimal evaluator and the HE call rule give the same bad-arity error
for a three-argument `unify`. -/

/-- Malformed three-argument HE `unify` fixture. -/
def heBadUnifyThreeArgs : Atom :=
  .expression [.symbol "unify", .symbol "a", .symbol "p", .symbol "t"]

/-- Independent native presentation of the malformed `unify` fixture. -/
def leattaBadUnifyThreeArgs : Metta.Atom :=
  Metta.Atom.expr
    [Metta.Atom.sym "unify", Metta.Atom.sym "a",
      Metta.Atom.sym "p", Metta.Atom.sym "t"]

theorem leatta_bad_unify_three_args_is_HE_translation :
    Spec.Match.SolutionTheory.encodeModelAtom heBadUnifyThreeArgs =
      leattaBadUnifyThreeArgs := rfl

def leattaBadUnifyThreeArgsError : Metta.Atom :=
  Metta.Minimal.errAtom leattaBadUnifyThreeArgs
    (Metta.Minimal.unifyBadArityMessage leattaBadUnifyThreeArgs)

/-- LeaTTa's minimal interpreter reports malformed primitive `unify` with the
same descriptive bad-arity message as the HE reference. -/
theorem leatta_minimal_unify_bad_arity_eval_message :
    Metta.Minimal.evalAtomMin
      (Metta.Minimal.MinEnv.ofAtomsGT [] []) 4
      leattaBadUnifyThreeArgs =
    [leattaBadUnifyThreeArgsError] := by
  simp [Metta.Minimal.evalAtomMin, Metta.Minimal.interpretAtom,
    Metta.Minimal.interpretFuel, Metta.Minimal.interpretStack1,
    Metta.Minimal.evalOp, Metta.Minimal.atomToStack, Metta.Minimal.isEmbeddedOp,
    Metta.Minimal.isFinal,
    Metta.Minimal.MinEnv.ofAtomsGT, Metta.Minimal.extractRules,
    Metta.callGrounded, Metta.GroundingTable.lookup,
    Metta.instantiate, Metta.Minimal.errAtom,
    Metta.Minimal.St.init, Metta.Minimal.World.empty,
    leattaBadUnifyThreeArgs, leattaBadUnifyThreeArgsError]
  refine ⟨[], ?_⟩
  dsimp only [List.filter, List.map, Metta.Minimal.isFinal, Metta.Minimal.finalPair]
  simp [Metta.instantiate, Metta.Minimal.emptyA]
  rfl

/-- The malformed-`unify` minimal-interpreter message is not the HE reserved
arity-error symbol. -/
theorem leatta_minimal_unify_bad_arity_message_not_HE_reserved_symbol :
    leattaBadUnifyThreeArgsError ≠
      Metta.Minimal.errAtom leattaBadUnifyThreeArgs
        "IncorrectNumberOfArguments" := by
  intro equality
  have messageEquality := congrArg (fun atom => match atom with
    | .expr [_, _, .sym message] => message
    | _ => "") equality
  change Metta.Minimal.unifyBadArityMessage leattaBadUnifyThreeArgs = "IncorrectNumberOfArguments" at messageEquality
  have distinct : Metta.Minimal.unifyBadArityMessage leattaBadUnifyThreeArgs ≠ "IncorrectNumberOfArguments" := by decide +kernel
  exact distinct messageEquality

theorem HE_unify_bad_arity_three_args_mettaCall :
    MettaCall Space.empty GroundedDispatch.none
      heBadUnifyThreeArgs Atom.undefinedType Bindings.empty
      (mkUnifyBadArityError heBadUnifyThreeArgs, Bindings.empty) := by
  exact MettaCall.unify_bad_arity
    heBadUnifyThreeArgs Atom.undefinedType Bindings.empty
    [.symbol "a", .symbol "p", .symbol "t"]
    rfl (by decide) rfl

theorem leatta_minimal_unify_bad_arity_error_is_HE_bad_arity_translation :
    leattaBadUnifyThreeArgsError =
      Spec.Match.SolutionTheory.encodeModelAtom
        (mkUnifyBadArityError heBadUnifyThreeArgs) := by
  rfl

/-- Exact malformed-`unify` branch agreement: LeaTTa's minimal executable
readout and the HE declarative reference interface the same bad-arity error for a
three-argument primitive `unify`. -/
theorem leatta_minimal_unify_bad_arity_matches_HE_bad_arity_interface :
    Metta.Minimal.evalAtomMin
        (Metta.Minimal.MinEnv.ofAtomsGT [] []) 4
        leattaBadUnifyThreeArgs =
      [Spec.Match.SolutionTheory.encodeModelAtom
        (mkUnifyBadArityError heBadUnifyThreeArgs)] ∧
    MettaCall Space.empty GroundedDispatch.none
      heBadUnifyThreeArgs Atom.undefinedType Bindings.empty
      (mkUnifyBadArityError heBadUnifyThreeArgs, Bindings.empty) := by
  constructor
  · rw [← leatta_minimal_unify_bad_arity_error_is_HE_bad_arity_translation]
    exact leatta_minimal_unify_bad_arity_eval_message
  · exact HE_unify_bad_arity_three_args_mettaCall

/-- LeaTTa-backed executable observation for malformed primitive `unify`.
The executable readout is recorded as evidence, while soundness below is
discharged against the HE `MettaCall.unify_bad_arity` reference constructor. -/
def LeaTTaUnifyBadArityMettaCallStep
    (_space : Space) (_d : GroundedDispatch) (fuel : Nat)
    (atom _type_ : Atom) (inputBindings : Bindings)
    (result : ResultPair) : Prop :=
  ∃ tail,
    atom = .expression (.symbol "unify" :: tail) ∧
    tail.length ≠ 4 ∧
    isErrorAtom atom = false ∧
    result = (mkUnifyBadArityError atom, inputBindings) ∧
    Metta.Minimal.evalAtomMin
        (Metta.Minimal.MinEnv.ofAtomsGT [] []) fuel
        (Spec.Match.SolutionTheory.encodeModelAtom atom) =
      [Spec.Match.SolutionTheory.encodeModelAtom (mkUnifyBadArityError atom)]

theorem leattaUnifyBadArityMettaCallStep_sound
    {space : Space} {d : GroundedDispatch} {fuel : Nat}
    {atom type_ : Atom} {inputBindings : Bindings}
    {result : ResultPair}
    (hstep :
      LeaTTaUnifyBadArityMettaCallStep
        space d fuel atom type_ inputBindings result) :
    MettaCall space d atom type_ inputBindings result := by
  rcases hstep with
    ⟨tail, h_shape, h_arity, h_not_error, h_result, _h_exec⟩
  subst result
  exact MettaCall.unify_bad_arity
    atom type_ inputBindings tail h_shape h_arity h_not_error

theorem leattaBadUnifyThreeArgs_unifyBadArityMettaCallStep_counter4 :
    LeaTTaUnifyBadArityMettaCallStep
      Space.empty GroundedDispatch.none 4
      heBadUnifyThreeArgs Atom.undefinedType Bindings.empty
      (mkUnifyBadArityError heBadUnifyThreeArgs, Bindings.empty) := by
  refine ⟨[.symbol "a", .symbol "p", .symbol "t"], rfl, by decide, rfl, rfl, ?_⟩
  exact leatta_minimal_unify_bad_arity_matches_HE_bad_arity_interface.1

/-! ### Visible equation-query evidence

An engine-independent evidence package for one visible equation-query step,
with its LeaTTa-facing companion. -/

/-- Pure HE evidence package for one visible equation-query step.
It records the public query premise consumed by `MettaCall.equation_match`, the
visible-avoid query premise used by the LeaTTa bridge, and the declarative
`MatchRel` witnesses for both query interfaces.  The package is deliberately
engine-independent: executable engines prove that their observations carry this
evidence, and the theorem below turns the evidence into the official HE
`MettaCall`. -/
structure HEVisibleEquationQueryEvidence
    (space : Space) (d : GroundedDispatch) (fuel : Nat)
    (es : List Atom) (type_ : Atom) (inputBindings : Bindings)
    (finalResult : ResultPair) where
  rhs : Atom
  qb : Bindings
  merged : Bindings
  not_error : isErrorAtom (.expression es) = false
  not_grounded : HeadNotExecutable d (.expression es)
  query_visible : (rhs, qb) ∈
    queryEquationsAgainstVisible space (.expression es) fuel
  avoid : List String
  cover : CoversEvaluation avoid [] (.expression es) type_ inputBindings
  query_public : (rhs, qb) ∈
    queryEquationsAvoiding avoid space (.expression es) fuel
  public_match :
    ∃ lhs rhs0 idx,
      (.expression [.symbol "=", lhs, rhs0], idx) ∈ space.atoms.zipIdx ∧
      rhs = (freshenEquationAvoiding avoid idx lhs rhs0).2 ∧
      DeclMatchSpec.MatchRel
        (.expression es) (freshenEquationAvoiding avoid idx lhs rhs0).1 qb
  visible_match :
    ∃ lhs rhs0 idx,
      (.expression [.symbol "=", lhs, rhs0], idx) ∈ space.atoms.zipIdx ∧
      rhs =
        (freshenEquationAgainst
          (collectVars (.expression es) fuel).eraseDups idx lhs rhs0 fuel).2 ∧
      DeclMatchSpec.MatchRel
        (.expression es)
        (freshenEquationAgainst
          (collectVars (.expression es) fuel).eraseDups idx lhs rhs0 fuel).1
        qb
  merge : merged ∈ mergeBindings qb inputBindings fuel
  no_loop : merged.hasLoop = false
  recurse :
    OrdinaryCallReturnRel space d (.expression es) (merged.applyFull rhs fuel) type_ merged
      finalResult

def visibleEquationQueryEvidence_of_repaired_query_premises
    {space : Space} {d : GroundedDispatch} {fuel : Nat}
    {es : List Atom} {rhs type_ : Atom}
    {qb inputBindings merged : Bindings} {finalResult : ResultPair}
    (h_not_error : isErrorAtom (.expression es) = false)
    (h_not_grounded : HeadNotExecutable d (.expression es))
    (h_query_visible : (rhs, qb) ∈
      queryEquationsAgainstVisible space (.expression es) fuel)
    {avoid : List String}
    (h_cover : CoversEvaluation avoid [] (.expression es) type_ inputBindings)
    (h_query_public : (rhs, qb) ∈
      queryEquationsAvoiding avoid space (.expression es) fuel)
    (h_merge : merged ∈ mergeBindings qb inputBindings fuel)
    (h_no_loop : merged.hasLoop = false)
    (h_recurse :
      OrdinaryCallReturnRel space d (.expression es) (merged.applyFull rhs fuel) type_ merged
        finalResult) :
    HEVisibleEquationQueryEvidence
      space d fuel es type_ inputBindings finalResult where
  rhs := rhs
  qb := qb
  merged := merged
  not_error := h_not_error
  not_grounded := h_not_grounded
  query_visible := h_query_visible
  avoid := avoid
  cover := h_cover
  query_public := h_query_public
  public_match := queryEquationsAvoiding_hits_are_declarative_matches h_query_public
  visible_match :=
    queryEquationsAgainstVisible_hits_are_declarative_matches h_query_visible
  merge := h_merge
  no_loop := h_no_loop
  recurse := h_recurse

/-- LeaTTa-facing evidence for the repaired visible equation-query path.
It keeps the concrete `queryOp` observation together with the pure HE evidence
consumed by the engine-parametric declarative soundness theorem. -/
structure LeaTTaVisibleEquationQueryEvidence
    (space : Space) (d : GroundedDispatch) (fuel : Nat)
    (es : List Atom) (type_ : Atom) (inputBindings : Bindings)
    (finalResult : ResultPair)
    (gt : Metta.GroundingTable) (prev : Metta.Minimal.Stack)
    (counter : Nat) where
  he : HEVisibleEquationQueryEvidence
    space d fuel es type_ inputBindings finalResult
  hit : LeaTTaBridge.LeaTTaEquationQueryOpHit
    space fuel (.expression es) (he.qb.applyFull he.rhs fuel) gt prev counter

def leattaVisibleEquationQueryEvidence_of_queryOp_hit
    {space : Space} {d : GroundedDispatch} {fuel : Nat}
    {es : List Atom} {rhs type_ : Atom}
    {qb inputBindings merged : Bindings}
    {gt : Metta.GroundingTable} {prev : Metta.Minimal.Stack}
    {counter : Nat} {finalResult : ResultPair}
    (h_not_error : isErrorAtom (.expression es) = false)
    (h_not_grounded : HeadNotExecutable d (.expression es))
    (h_query_visible : (rhs, qb) ∈
      queryEquationsAgainstVisible space (.expression es) fuel)
    {avoid : List String}
    (h_cover : CoversEvaluation avoid [] (.expression es) type_ inputBindings)
    (h_query_public : (rhs, qb) ∈
      queryEquationsAvoiding avoid space (.expression es) fuel)
    (hhit :
      LeaTTaBridge.LeaTTaEquationQueryOpHit
        space fuel (.expression es) (qb.applyFull rhs fuel) gt prev counter)
    (h_merge : merged ∈ mergeBindings qb inputBindings fuel)
    (h_no_loop : merged.hasLoop = false)
    (h_recurse :
      OrdinaryCallReturnRel space d (.expression es) (merged.applyFull rhs fuel) type_ merged
        finalResult) :
    LeaTTaVisibleEquationQueryEvidence
      space d fuel es type_ inputBindings finalResult gt prev counter where
  he :=
    visibleEquationQueryEvidence_of_repaired_query_premises
      h_not_error h_not_grounded h_query_visible h_cover h_query_public
      h_merge h_no_loop h_recurse
  hit := hhit

/-- Any engine observation carrying `HEVisibleEquationQueryEvidence` satisfies
the declarative HE equation-call rule.  This is the engine-parametric interface
for the repaired equation-query path; LeaTTa, the metacircular interpreter, and
future engines should prove evidence-production lemmas against this predicate
instead of reopening `queryEquations`. -/
theorem HEVisibleEquationQueryEvidence.models_mettaCall
    {space : Space} {d : GroundedDispatch} {fuel : Nat}
    {es : List Atom} {type_ : Atom} {inputBindings : Bindings}
    {finalResult : ResultPair}
    (h : HEVisibleEquationQueryEvidence
      space d fuel es type_ inputBindings finalResult) :
    MettaCall space d (.expression es) type_ inputBindings finalResult := by
  rcases h with
    ⟨rhs, qb, merged, h_not_error, h_not_grounded, _h_query_visible,
      avoid, h_cover, h_query_public, _h_public_match, _h_visible_match,
      h_merge, h_no_loop, h_recurse⟩
  exact
    MettaCall.equation_match
      (.expression es) type_ inputBindings rhs qb merged finalResult fuel
      h_not_error
      (by
        cases es with
        | nil =>
            trivial
        | cons op rest =>
            simpa [HeadNotExecutable] using h_not_grounded)
      h_cover h_query_public h_merge h_no_loop h_recurse

/-- A concrete LeaTTa visible-query evidence package models the official
declarative HE `MettaCall` rule by forgetting only the executable observation
and retaining the dedicated HE query evidence. -/
theorem LeaTTaVisibleEquationQueryEvidence.models_mettaCall
    {space : Space} {d : GroundedDispatch} {fuel : Nat}
    {es : List Atom} {type_ : Atom} {inputBindings : Bindings}
    {finalResult : ResultPair}
    {gt : Metta.GroundingTable} {prev : Metta.Minimal.Stack}
    {counter : Nat}
    (h : LeaTTaVisibleEquationQueryEvidence
      space d fuel es type_ inputBindings finalResult gt prev counter) :
    MettaCall space d (.expression es) type_ inputBindings finalResult :=
  HEVisibleEquationQueryEvidence.models_mettaCall h.he

theorem engine_mettaCall_sound_of_visibleEquationQueryEvidence
    (engine : HEOperationalEngine)
    (h_evidence :
      ∀ (space : Space) (dispatch : GroundedDispatch)
        (fuel : Nat) (es : List Atom) (type_ : Atom)
        (b : Bindings) (r : ResultPair),
        engine.mettaCallStep space dispatch (.expression es) type_ b fuel r →
          HEVisibleEquationQueryEvidence
            space dispatch fuel es type_ b r) :
    ∀ (space : Space) (dispatch : GroundedDispatch)
      (fuel : Nat) (es : List Atom) (type_ : Atom)
      (b : Bindings) (r : ResultPair),
      engine.mettaCallStep space dispatch (.expression es) type_ b fuel r →
        MettaCall space dispatch (.expression es) type_ b r := by
  intro space dispatch fuel es type_ b r hstep
  exact HEVisibleEquationQueryEvidence.models_mettaCall
    (h_evidence space dispatch fuel es type_ b r hstep)

theorem engine_mettaCall_sound_of_leattaVisibleEquationQueryEvidence
    (engine : HEOperationalEngine)
    (h_evidence :
      ∀ (space : Space) (dispatch : GroundedDispatch)
        (fuel : Nat) (es : List Atom) (type_ : Atom)
        (b : Bindings) (r : ResultPair),
        engine.mettaCallStep space dispatch (.expression es) type_ b fuel r →
          Sigma fun gt : Metta.GroundingTable =>
          Sigma fun prev : Metta.Minimal.Stack =>
          Sigma fun counter : Nat =>
            LeaTTaVisibleEquationQueryEvidence
              space dispatch fuel es type_ b r gt prev counter) :
    ∀ (space : Space) (dispatch : GroundedDispatch)
      (fuel : Nat) (es : List Atom) (type_ : Atom)
      (b : Bindings) (r : ResultPair),
      engine.mettaCallStep space dispatch (.expression es) type_ b fuel r →
        MettaCall space dispatch (.expression es) type_ b r := by
  intro space dispatch fuel es type_ b r hstep
  rcases h_evidence space dispatch fuel es type_ b r hstep with
    ⟨gt, prev, counter, hev⟩
  exact LeaTTaVisibleEquationQueryEvidence.models_mettaCall hev

/-! ### LeaTTa visible equation-query evidence fragment

Its executable call interface is exactly the repaired visible equation-query
path, with public and visible HE query premises present in the observation. -/

def LeaTTaVisibleEquationQueryOpMettaCallStep
    (space : Space) (d : GroundedDispatch) (fuel : Nat)
    (atom type_ : Atom) (inputBindings : Bindings)
    (finalResult : ResultPair) : Prop :=
  ∃ (es : List Atom) (rhs : Atom) (qb merged : Bindings)
    (gt : Metta.GroundingTable) (prev : Metta.Minimal.Stack)
    (counter : Nat),
    atom = .expression es ∧
    ¬ SpecialFormHead (.expression es) ∧
    isErrorAtom (.expression es) = false ∧
    HeadNotExecutable d (.expression es) ∧
    (rhs, qb) ∈ queryEquationsAgainstVisible space (.expression es) fuel ∧
    (∃ avoid, CoversEvaluation avoid [] (.expression es) type_ inputBindings ∧
      (rhs, qb) ∈ queryEquationsAvoiding avoid space (.expression es) fuel) ∧
    LeaTTaBridge.LeaTTaEquationQueryOpHit
      space fuel (.expression es) (qb.applyFull rhs fuel) gt prev counter ∧
    merged ∈ mergeBindings qb inputBindings fuel ∧
    merged.hasLoop = false ∧
    OrdinaryCallReturnRel space d (.expression es) (merged.applyFull rhs fuel) type_ merged
      finalResult

theorem leattaVisibleEquationQueryOpMettaCallStep_sound
    {space : Space} {d : GroundedDispatch} {fuel : Nat}
    {atom type_ : Atom} {inputBindings : Bindings}
    {finalResult : ResultPair}
    (hstep :
      LeaTTaVisibleEquationQueryOpMettaCallStep
        space d fuel atom type_ inputBindings finalResult) :
    MettaCall space d atom type_ inputBindings finalResult := by
  rcases hstep with
    ⟨es, rhs, qb, merged, gt, prev, counter, h_atom, _h_not_special,
      h_not_error, h_not_grounded, h_query_visible, ⟨avoid, h_cover, h_query_public⟩,
      hhit, h_merge, h_no_loop, h_recurse⟩
  subst atom
  exact
    LeaTTaVisibleEquationQueryEvidence.models_mettaCall
      (leattaVisibleEquationQueryEvidence_of_queryOp_hit
        (space := space)
        (d := d)
        (fuel := fuel)
        (es := es)
        (rhs := rhs)
        (type_ := type_)
        (qb := qb)
        (inputBindings := inputBindings)
        (merged := merged)
        (gt := gt)
        (prev := prev)
        (counter := counter)
        (finalResult := finalResult)
        h_not_error h_not_grounded h_query_visible h_cover h_query_public
        hhit h_merge h_no_loop h_recurse)

def leattaVisibleEquationQueryOpFragmentEngine : HEOperationalEngine where
  evalAtomStep := fun space dispatch atom type_ b _fuel r =>
    EvalAtom space dispatch atom type_ b r
  mettaCallStep := fun space dispatch atom type_ b fuel r =>
    LeaTTaVisibleEquationQueryOpMettaCallStep
      space dispatch fuel atom type_ b r
theorem leattaVisibleEquationQueryOpFragmentEngine_bridge :
    HEEngineBridge leattaVisibleEquationQueryOpFragmentEngine where
  evalAtom_sound := by
    intro space dispatch atom type_ b fuel r hstep
    simpa [leattaVisibleEquationQueryOpFragmentEngine] using hstep
  mettaCall_sound := by
    intro space dispatch atom type_ b fuel r hstep
    exact leattaVisibleEquationQueryOpMettaCallStep_sound hstep
theorem leattaVisibleEquationQueryOpFragmentEngine_models_declarative_he :
    HEEngineModelsDeclarativeSpec leattaVisibleEquationQueryOpFragmentEngine :=
  engine_parametric_he_refinement
    leattaVisibleEquationQueryOpFragmentEngine
    leattaVisibleEquationQueryOpFragmentEngine_bridge

/-! ### `Error` passthrough step

`Error` passthrough is carried by the HE source rule and checked against
LeaTTa's executable translation above. -/

def LeaTTaErrorPassthroughMettaCallStep
    (_space : Space) (_d : GroundedDispatch) (_fuel : Nat)
    (atom : Atom) (_type_ : Atom) (inputBindings : Bindings)
    (result : ResultPair) : Prop :=
  ∃ src msg,
    atom = Atom.error src msg ∧
    result = (Atom.error src msg, inputBindings) ∧
    Spec.Match.SolutionTheory.encodeModelAtom atom =
      Metta.Atom.expr
        [Metta.Atom.sym "Error",
          Spec.Match.SolutionTheory.encodeModelAtom src,
          Spec.Match.SolutionTheory.encodeModelAtom msg]

theorem leattaErrorPassthroughMettaCallStep_sound
    {space : Space} {d : GroundedDispatch} {fuel : Nat}
    {atom type_ : Atom} {inputBindings : Bindings}
    {result : ResultPair}
    (hstep :
      LeaTTaErrorPassthroughMettaCallStep
        space d fuel atom type_ inputBindings result) :
    MettaCall space d atom type_ inputBindings result := by
  rcases hstep with ⟨src, msg, h_atom, h_result, _h_translate⟩
  subst atom
  subst result
  exact MettaCall.error_passthrough _ _ _ rfl

/-! ### Metacircular self-interpreter corpus boundary

The finite self-interpreter corpus is not a whole HE engine instance.  The
bridge below records the reusable evidence it does provide: a fuel-bounded
MeTTaIL normalizer run together with its declarative many-step reduction trace.
-/

/-- A certified MeTTaIL normalizer run packages the executable output equality
with the declarative reduction trace guaranteed by `MeTTaIL.eval_sound`. -/
structure MeTTaILCertifiedRun
    (p : MeTTaIL.Presentation) (fuel : Nat) (input output : MeTTaIL.AST) :
    Prop where
  computes : MeTTaIL.eval p fuel input = output
  reduces : MeTTaIL.RewStepMany p input output

/-- Any concrete `MeTTaIL.eval` equality can be upgraded to a certified run
without treating the normalizer output as an oracle. -/
theorem mettaILCertifiedRun_of_eval_eq
    {p : MeTTaIL.Presentation} {fuel : Nat} {input output : MeTTaIL.AST}
    (h : MeTTaIL.eval p fuel input = output) :
    MeTTaILCertifiedRun p fuel input output where
  computes := h
  reduces := by
    rw [← h]
    exact MeTTaIL.eval_sound p fuel input

def selfInterpMatchQueryInput : MeTTaIL.AST :=
  Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.miRun
    Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.rulesMatchQuery
    Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.miMatchQuery
    (Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.fuel 8)

def selfInterpMatchQueryAnswer : MeTTaIL.AST :=
  Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.N
    (Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.S
      (Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.S
        Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Z))

def selfInterpCorpusOracle : Prop :=
  MeTTaIL.eval
      Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.pMI
      500 selfInterpMatchQueryInput =
    selfInterpMatchQueryAnswer

theorem selfInterp_corpus_oracle : selfInterpCorpusOracle := by
  exact Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.self_match_query_answer

def selfInterpCorpusCertifiedRun : Prop :=
  MeTTaILCertifiedRun
    Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.pMI
    500 selfInterpMatchQueryInput selfInterpMatchQueryAnswer

/-- The metacircular match-query corpus check has a certified MeTTaIL
reduction trace, not just a computed answer equality. -/
theorem selfInterp_corpus_certified_run :
    selfInterpCorpusCertifiedRun := by
  exact
    mettaILCertifiedRun_of_eval_eq
      Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.self_match_query_answer

/-! ## Conformance Summary

| Section | Count | Method |
|---------|-------|--------|
| 1. EvalAtom witnesses | 8 | derivation tree |
| 2. typeCast | 4 | rfl |
| 3. matchTypes | 4 | rfl |
| 4. matchAtoms | 10 | rfl |
| 5. MettaCall witnesses | 4 | derivation tree |
| 6. Equation RHS regression | 2 | derivation tree + rfl |
| 7. MinimalStep witnesses | 2 | derivation tree |
| 8. queryEquations | 2 | rfl |
| **Total** | **36** | |

The derivation witnesses are explicit proof terms showing that the declarative
spec (EvalSpec.lean) allows exactly the expected derivations for each test case.
-/

/-! ## 8. Fuel-Sensitivity Regression Witness

Counterexample showing that `EvalAtomFiltered` (global, non-fuel-indexed) is NOT
provable from soundness alone. The same atom produces an error at low fuel and a
non-error at high fuel, so a low-fuel error does NOT justify "no non-error derivation
exists at any depth."

This witness prevents regression to the false global filtered soundness claim.
The honest fuel-indexed version is `EvalAtomFilteredAtFuel` in Correctness.lean,
where it lives because it talks about the evaluator's computed subfuel results. -/

private def fuelTestSpace := Space.ofList [
  .expression [.symbol ":", .symbol "x", .symbol "Int"],
  .expression [.symbol ":", .symbol "f",
    .expression [.symbol "->", .symbol "Int", .symbol "Int"]]
]

private def fuelTestAtom := Atom.expression [.symbol "f", .symbol "x"]

/-- At low fuel (7), evalAtom returns an error result. -/
example : (evalAtom fuelTestSpace GroundedDispatch.none
    fuelTestAtom Atom.undefinedType Bindings.empty 7).any
    (fun r => isErrorAtom r.1) = true := by decide

/-- At high fuel (11), evalAtom returns a non-error result. -/
example : (evalAtom fuelTestSpace GroundedDispatch.none
    fuelTestAtom Atom.undefinedType Bindings.empty 11).any
    (fun r => !isErrorAtom r.1) = true := by decide

/-! ## 9. Connected Equality-Class Conformance Oracles

The nonlinear three-edge case checks the atom-level observable, while the
smaller two-edge case checks the binding readout directly.  LeaTTa and HE now
preserve the same connected variable classes at both interfaces. -/

def connectedClassLeaPattern : Metta.Atom :=
  .expr [.sym "g", .var "p1", .var "p2", .var "p2"]

def connectedClassLeaQuery : Metta.Atom :=
  .expr [.sym "g", .var "q1", .var "q1", .var "q2"]

def connectedClassLeaRhs : Metta.Atom :=
  .expr [.sym "f", .var "p1", .var "p2"]

def connectedClassHEPattern : Atom :=
  .expression [.symbol "g", .var "p1", .var "p2", .var "p2"]

def connectedClassHEQuery : Atom :=
  .expression [.symbol "g", .var "q1", .var "q1", .var "q2"]

def connectedClassHERhs : Atom :=
  .expression [.symbol "f", .var "p1", .var "p2"]

/-- LeaTTa preserves all three variable equalities in the nonlinear match. -/
theorem leatta_connected_class_match_preserves_equalities :
    Metta.matchAtoms connectedClassLeaPattern connectedClassLeaQuery =
      [[Metta.BindingRel.eq "p2" "q2",
        Metta.BindingRel.eq "p2" "q1",
        Metta.BindingRel.eq "p1" "q1"]] := by
  simpa [connectedClassLeaPattern, connectedClassLeaQuery,
    Metta.connectedClassPattern, Metta.connectedClassQuery,
    Metta.connectedClassBindings] using Metta.connectedClass_match

theorem leatta_connected_class_atom_output :
    (Metta.matchAtoms connectedClassLeaPattern connectedClassLeaQuery).map
        (fun b => Metta.instantiate b connectedClassLeaRhs) =
      [.expr [.sym "f", .var "q1", .var "q1"]] := by
  rw [leatta_connected_class_match_preserves_equalities]
  simp only [List.map_singleton]
  simpa [connectedClassLeaRhs, Metta.connectedClassBindings] using
    Metta.connectedClass_instantiation

set_option maxRecDepth 10000 in
/-- HE retains all three equality edges in one order-free binding class. -/
theorem he_connected_class_match_preserves_equalities :
    matchAtoms connectedClassHEQuery connectedClassHEPattern 20 =
      [⟨[], [("q1", "p1"), ("q1", "p2"), ("q2", "p2")]⟩] := by
  decide

set_option maxRecDepth 10000 in
theorem he_connected_class_atom_output :
    (matchAtoms connectedClassHEQuery connectedClassHEPattern 20).map
        (fun b => b.applyFull connectedClassHERhs 20) =
      [.expression [.symbol "f", .var "q1", .var "q1"]] := by
  decide

/-- The healed three-edge LeaTTa and HE atom outputs coincide modulo alpha. -/
theorem connected_class_atom_outputs_alpha_equivalent :
    Metta.AlphaEq
      (.expr [.sym "f", .var "q1", .var "q1"])
      (.expr [.sym "f", .var "q1", .var "q1"]) := by
  rfl

/-- Negative law: equality classes carrying incompatible ground values are
rejected rather than silently choosing one value. -/
theorem leatta_connected_class_rejects_incompatible_ground_values :
    Metta.Bindings.addVarEquality
      [Metta.BindingRel.val "x" (.sym "A"),
        Metta.BindingRel.val "y" (.sym "B")]
      "x" "y" = [] := by
  exact Metta.incompatibleClassValues_rejected

def bindingReadoutLeaPattern : Metta.Atom :=
  .expr [.sym "g", .var "p", .var "p"]

def bindingReadoutLeaQuery : Metta.Atom :=
  .expr [.sym "g", .var "q1", .var "q2"]

def bindingReadoutLeaRhs : Metta.Atom :=
  .expr [.sym "f", .var "p"]

def bindingReadoutHEPattern : Atom :=
  .expression [.symbol "g", .var "p", .var "p"]

def bindingReadoutHEQuery : Atom :=
  .expression [.symbol "g", .var "q1", .var "q2"]

def bindingReadoutHERhs : Atom :=
  .expression [.symbol "f", .var "p"]

/-- Minimal two-edge LeaTTa match: both query variables remain connected to
the repeated pattern variable by explicit equality relations. -/
theorem leatta_binding_readout_match_connects_q1_q2 :
    Metta.matchAtoms bindingReadoutLeaPattern bindingReadoutLeaQuery =
      [[Metta.BindingRel.eq "p" "q2",
        Metta.BindingRel.eq "p" "q1"]] := by
  rfl

/-- Equality-only matches have no direct value readout; clients must resolve
the equality class rather than treating direct lookup as the observable. -/
theorem leatta_binding_readout_is_equality_only :
    ∀ b ∈ Metta.matchAtoms bindingReadoutLeaPattern bindingReadoutLeaQuery,
      Metta.Bindings.lookupVal b "q1" = none ∧
        Metta.Bindings.lookupVal b "q2" = none := by
  rw [leatta_binding_readout_match_connects_q1_q2]
  simp [Metta.Bindings.lookupVal]

/-- Full LeaTTa binding readout resolves both query variables to the stable
representative of their shared equality class. -/
theorem leatta_binding_readout_resolves_shared_class :
    (Metta.matchAtoms bindingReadoutLeaPattern bindingReadoutLeaQuery).map
        (fun b => Metta.instantiate b (.expr [.var "q1", .var "q2"])) =
      [.expr [.var "q1", .var "q1"]] := by
  rw [leatta_binding_readout_match_connects_q1_q2]
  change [Metta.instantiate
    [Metta.BindingRel.eq "p" "q2", Metta.BindingRel.eq "p" "q1"]
    (.expr [.var "q1", .var "q2"])] = _
  rw [LeaTTaBridge.connectedClass_lea_instantiate_oracles.1]

/-- HE's corresponding two-edge match keeps both query variables in one class. -/
theorem he_binding_readout_match_connects_q1_q2 :
    matchAtoms bindingReadoutHEQuery bindingReadoutHEPattern 20 =
      [⟨[], [("q1", "p"), ("q2", "p")]⟩] := by
  decide

/-- Both runtimes instantiate the repeated pattern variable to the same stable
query representative. -/
theorem binding_readout_equation_outputs :
    (Metta.matchAtoms bindingReadoutLeaPattern bindingReadoutLeaQuery).map
        (fun b => Metta.instantiate b bindingReadoutLeaRhs) =
      [.expr [.sym "f", .var "q1"]] ∧
    (matchAtoms bindingReadoutHEQuery bindingReadoutHEPattern 20).map
        (fun b => b.applyFull bindingReadoutHERhs 20) =
      [.expression [.symbol "f", .var "q1"]] := by
  constructor
  · rw [leatta_binding_readout_match_connects_q1_q2]
    change [Metta.instantiate
      [Metta.BindingRel.eq "p" "q2", Metta.BindingRel.eq "p" "q1"]
      (.expr [.sym "f", .var "p"])] = _
    rw [LeaTTaBridge.connectedClass_lea_instantiate_oracles.2]
  · set_option maxRecDepth 10000 in decide

theorem binding_readout_equation_outputs_alpha_equivalent :
    Metta.AlphaEq
      (.expr [.sym "f", .var "q1"])
      (.expr [.sym "f", .var "q1"]) := by
  rfl

set_option maxRecDepth 10000 in
/-- Reading both query variables exposes the shared equality class directly in
both runtimes. -/
theorem connected_class_binding_readouts :
    (Metta.matchAtoms bindingReadoutLeaPattern bindingReadoutLeaQuery).map
        (fun b => Metta.instantiate b (.expr [.var "q1", .var "q2"])) =
      [.expr [.var "q1", .var "q1"]] ∧
    (matchAtoms bindingReadoutHEQuery bindingReadoutHEPattern 20).map
        (fun b => b.applyFull (.expression [.var "q1", .var "q2"]) 20) =
      [.expression [.var "q1", .var "q1"]] := by
  constructor
  · exact leatta_binding_readout_resolves_shared_class
  · decide

theorem connected_class_binding_readouts_alpha_equivalent :
    Metta.AlphaEq
      (.expr [.var "q1", .var "q1"])
      (.expr [.var "q1", .var "q1"]) := by
  rfl

end Mettapedia.Languages.MeTTa.HE.Conformance

end
