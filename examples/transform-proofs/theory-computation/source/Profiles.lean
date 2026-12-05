import Lean
open Lean

theorem proofCase (P : Prop) (p q : P) : p = q := Eq.refl p
theorem selfCase (A : Type) (a : A) : a = a := Eq.refl a

-- Inspect the declared type and the proof, preserving the bound-variable ports.
private def peel : Expr → Expr
  | .forallE _ _ b _ | .lam _ _ b _ => peel b
  | e => e
private def port (e : Expr) : MetaM Nat := do
  let .bvar i := e.consumeMData | throwError "expected a variable"
  return i
private def inspectProof (n : Name) : MetaM Unit := do
  let .thmInfo info ← getConstInfo n | throwError "expected theorem"
  let target := peel info.type
  let witness ← Meta.whnf (peel info.value)
  let #[_,p,q] := target.getAppArgs | throwError "expected equality"
  let #[_,a] := witness.getAppArgs | throwError "expected reflexivity"
  unless target.getAppFn.isConstOf ``Eq && witness.getAppFn.isConstOf ``Eq.refl do
    throwError "unexpected source proof"
  IO.println s!"SOURCE {n} (= {← port p} {← port q}) (refl {← port a})"
#eval inspectProof ``proofCase
#eval inspectProof ``selfCase

-- Read the installed core theorem, independently of the local test.
#eval inspectProof ``proof_irrel
