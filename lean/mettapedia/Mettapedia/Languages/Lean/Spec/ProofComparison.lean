module

public import Mettapedia.Languages.Lean.Spec.Check

/-!
# A comparison of proofs is a comparison of their statements

Proofs of equal propositions are definitionally equal (`TypedDefEq.proofs`). The checker uses this
before it unfolds a definition. Once it has found that one side proves `P : Prop`, its answer is
the comparison of the type of the other side with `P` (`Check.run_proof`). The answer is the same
whatever the rest of the chain of steps would find, so neither proof is unfolded
(`Check.synthStep_proof`), and it is final, also when it is a refusal. In particular two constants
declared with one proposition as their type compare at a fuel that depends on the proposition
only, whatever their values are (`Check.run_constants_of_proposition`).

Examples (`ProofComparisonControls`), in one environment:

* a theorem is compared with an axiom of the same statement without being unfolded
  (`theorem_kept`), where a definition of the same shape needs a further step
  (`definition_unfolded`);
* proofs of convertible propositions are equal (`convertible`);
* proofs of different propositions are not compared further: the refusal holds at every larger fuel
  (`different_statements`), and so does the refusal of a proof against an element of a type
  (`proof_and_element`);
* the propositions themselves are not proofs: `P` and `Q` are both of type `Prop`, and are refused
  (`propositions`).

The order of the tests, proof irrelevance after the reductions without definitions and before
the unfolding of definitions, is that of Lean's kernel (`is_def_eq_core` in `type_checker.cpp`).
-/

open Lean (DefinitionSafety Name)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean
open NatLitArith (NatOp)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : Nat} {safety : DefinitionSafety}
  {Γ : List LocalDecl}

/-- **Proofs of equal propositions are equal.** -/
theorem TypedDefEq.proofs {eqs : Equation → Prop} {P Q h h' : Expr}
    (statements : TypedDefEq ext pg E eqs U safety Γ P Q (.sort .zero))
    (left : TypedHasType ext pg E eqs U safety Γ h P)
    (right : TypedHasType ext pg E eqs U safety Γ h' Q) :
    TypedDefEq ext pg E eqs U safety Γ h h' P :=
  .proofIrrel (statements.trans statements.symm) left (.defeqDF statements.symm right)

namespace Check

variable {eqL : List Equation} {arithL : List NatOp}

/-- **A comparison with a proof is decided by the statements.** When `h` is found to prove the
proposition `P` and neither side takes a core step, `h` and `h'` compare exactly when the type of
`h'` compares with `P`, whatever the rest of the chain (`tail`) would answer. -/
theorem synthStep_proof {rec : Task → Res Expr} (tail : Bool → Task → Res Expr) {h h' P : Expr}
    (distinct : h ≠ h') (literals : (literal h && literal h') = false)
    (left : stepJ ext pg E eqL arithL U safety rec Γ false false h = .no)
    (right : stepJ ext pg E eqL arithL U safety rec Γ false false h' = .no)
    (possible : mayBeProof h = true) (type : rec (.synth Γ h h) = .ok P)
    (proposition : isProp U rec Γ P = .ok ()) :
    synthStep ext pg E eqL arithL U safety rec tail Γ h h' =
      (rec (.synth Γ h' h')).bind fun Q => (conv rec Γ Q P).map fun _ => P := by
  have unequal : h.eqB h' = false := by
    rw [Bool.eq_false_iff]
    exact mt Expr.eqB_iff.mp distinct
  simp [synthStep, synthStepAt, unequal, literals, left, right, irrelOrElse, possible, type,
    proposition, Res.bindElse]

/-- **The search's answer about a proof** is the comparison of the statements, one level down. -/
theorem run_proof {fuel : Nat} {h h' P : Expr}
    (distinct : h ≠ h') (literals : (literal h && literal h') = false)
    (left : stepJ ext pg E eqL arithL U safety (run ext pg E eqL arithL U safety fuel) Γ
      false false h = .no)
    (right : stepJ ext pg E eqL arithL U safety (run ext pg E eqL arithL U safety fuel) Γ
      false false h' = .no)
    (type : run ext pg E eqL arithL U safety fuel (.synth Γ h h) = .ok P)
    (proposition : isProp U (run ext pg E eqL arithL U safety fuel) Γ P = .ok ()) :
    run ext pg E eqL arithL U safety (fuel + 1) (.synth Γ h h') =
      (run ext pg E eqL arithL U safety fuel (.synth Γ h' h')).bind fun Q =>
        (conv (run ext pg E eqL arithL U safety fuel) Γ Q P).map fun _ => P := by
  refine synthStep_proof _ distinct literals left right ?_ type proposition
  cases possible : mayBeProof h with
  | true => rfl
  | false => exact absurd proposition (mayBeProof_false_isProp_ne_ok possible type)

/-- A constant takes no core step where no equation rewrites it. -/
theorem stepJ_const (rec : Task → Res Expr) (c : Name) (ls : List VLevel) :
    stepJ ext pg E [] arithL U safety rec Γ false false (.const c ls) = .no := rfl

/-- The type inferred for a constant is the one of its record. -/
theorem run_const {fuel : Nat} {c : Name} {ls : List VLevel} {P : Expr}
    (typed : constJ E U safety c ls ls = some P) :
    run ext pg E eqL arithL U safety (fuel + 1) (.synth Γ (.const c ls) (.const c ls)) =
      .ok P := by
  rw [run_diag_eq]
  simp only [cong, nameEqB_iff.mpr rfl, ↓reduceIte, typed, Res.ofOption]

/-- **Constants with one proposition as their type are equal**, at two levels of fuel more than
it takes to see that `P` is a proposition. The values of the constants do not matter: they may be
theorems with long proofs, or axioms. -/
theorem run_constants_of_proposition {fuel : Nat} {c d : Name} {ls ls' : List VLevel} {P : Expr}
    (left : constJ E U safety c ls ls = some P) (right : constJ E U safety d ls' ls' = some P)
    (distinct : Expr.const c ls ≠ .const d ls')
    (proposition : isProp U (run ext pg E [] arithL U safety (fuel + 1)) Γ P = .ok ()) :
    run ext pg E [] arithL U safety (fuel + 2) (.synth Γ (.const c ls) (.const d ls')) =
      .ok P := by
  rw [run_proof distinct rfl (stepJ_const ..) (stepJ_const ..) (run_const left) proposition,
    run_const right]
  simp [Res.bind, Res.map, conv, Expr.eqB_iff.mpr rfl]

end Check

/-! ## Examples -/

namespace ProofComparisonControls

open Check

/-- The propositions `P` and `Q`, the definition `S := P`, a proof of each, the theorem
`t : P := p`, a type `D` with an element `d`, and the definition `e : D := d`. -/
def env : Env := Env.ofInfos
  [.axiomInfo `P 0 (.sort .zero) false, .axiomInfo `Q 0 (.sort .zero) false,
    .defnInfo `S 0 (.sort .zero) (.const `P []) .safe,
    .axiomInfo `p 0 (.const `P []) false, .axiomInfo `q 0 (.const `Q []) false,
    .axiomInfo `s 0 (.const `S []) false, .thmInfo `t 0 (.const `P []) (.const `p []),
    .axiomInfo `D 0 (.sort (.succ .zero)) false, .axiomInfo `d 0 (.const `D []) false,
    .defnInfo `e 0 (.const `D []) (.const `d []) .safe]

variable (pg : ProjGuardPolicy)

/-- `t ≡ p : P`, with no step left for the chain: the theorem is not unfolded. -/
theorem theorem_kept :
    synthStep true pg env [] [] 0 .safe (run true pg env [] [] 0 .safe 2) (fun _ _ => .out) []
      (.const `t []) (.const `p []) = .ok (.const `P []) := rfl

/-- `e ≡ d : D` needs the next step of the chain: the definition is unfolded. -/
theorem definition_unfolded :
    synthStep true pg env [] [] 0 .safe (run true pg env [] [] 0 .safe 2) (fun _ _ => .out) []
      (.const `e []) (.const `d []) = .out ∧
    run true pg env [] [] 0 .safe 3 (.synth [] (.const `e []) (.const `d [])) =
      .ok (.const `D []) := ⟨rfl, rfl⟩

/-- `s ≡ p : S`, where `s : S`, `p : P` and `S := P`. -/
theorem convertible (eqs : Equation → Prop) :
    TypedDefEq true pg env eqs 0 .safe [] (.const `s []) (.const `p []) (.const `S []) :=
  run_sound (eqL := []) (arithL := []) (fun _ h => nomatch h) (fun _ h => nomatch h) 6
    (.synth [] (.const `s []) (.const `p [])) _ rfl

/-- **Proofs of different propositions are refused**, `t : P` and `q : Q`, at every fuel from 5
on. -/
theorem different_statements {fuel : Nat} (enough : 5 ≤ fuel) :
    run true pg env [] [] 0 .safe fuel (.synth [] (.const `t []) (.const `q [])) = .no :=
  run_no_mono enough rfl

/-- **A proof and an element of a type are refused**, `t : P` and `d : D`. -/
theorem proof_and_element {fuel : Nat} (enough : 5 ≤ fuel) :
    run true pg env [] [] 0 .safe fuel (.synth [] (.const `t []) (.const `d [])) = .no :=
  run_no_mono enough rfl

/-- **Propositions are not proofs**: `P` and `Q`, both of type `Prop`, are refused, while `S` and
`P` are equal by the definition of `S`. -/
theorem propositions {fuel : Nat} (enough : 5 ≤ fuel) :
    run true pg env [] [] 0 .safe fuel (.synth [] (.const `P []) (.const `Q [])) = .no ∧
    run true pg env [] [] 0 .safe 5 (.synth [] (.const `S []) (.const `P [])) =
      .ok (.sort .zero) := ⟨run_no_mono enough rfl, rfl⟩

end ProofComparisonControls

end Mettapedia.Languages.Lean.Spec
