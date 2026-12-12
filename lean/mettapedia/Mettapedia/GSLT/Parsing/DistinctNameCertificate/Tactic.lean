module

public import Mettapedia.GSLT.Parsing.DistinctNameCertificate
public meta import Mettapedia.GSLT.Parsing.DistinctNameCertificate
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Eval

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.DistinctNameCertificate

public theorem joinChecked {modulus seen middle finish : Nat} {left right : List String}
    (first : advanceNames modulus seen left = some middle)
    (second : advanceNames modulus middle right = some finish) :
    advanceNames modulus seen (left ++ right) = some finish := by
  rw [advanceNames_append, first]
  exact second

public meta section

open Lean Meta Elab Tactic

private structure CheckedBlock where
  names : Expr
  initial : Nat
  finish : Nat
  proof : Expr

private def checkBlock (modulus initial : Nat) (names : List String) : TacticM CheckedBlock := do
  let some finish := advanceNames modulus initial names
    | throwError "the name certificate found a repeated key"
  let names := toExpr names
  let step := mkApp3 (mkConst ``advanceNames) (toExpr modulus) (toExpr initial) names
  let result := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (toExpr finish)
  let claim ← mkEq step result
  let proof ← mkDecideProof claim
  let cert ← withOptions (Elab.async.set · false) <| mkAuxLemma [] claim proof
  return ⟨names, initial, finish, mkConst cert⟩

private def joinBlocks (modulus : Nat) (left right : CheckedBlock) : CheckedBlock :=
  let names := mkApp3 (mkConst ``List.append [0]) (mkConst ``String) left.names right.names
  let proof := mkAppN (mkConst ``joinChecked) #[
    toExpr modulus, toExpr left.initial, toExpr left.finish, toExpr right.finish,
    left.names, right.names, left.proof, right.proof]
  ⟨names, left.initial, right.finish, proof⟩

private def pairBlocks (modulus : Nat) : List CheckedBlock → List CheckedBlock
  | left :: right :: rest => joinBlocks modulus left right :: pairBlocks modulus rest
  | remaining => remaining

private partial def joinAll (modulus : Nat) : List CheckedBlock → TacticM CheckedBlock
  | [] => checkBlock modulus 0 []
  | [block] => pure block
  | blocks => joinAll modulus (pairBlocks modulus blocks)

/-- Check a closed name sequence in small kernel-checked transitions. The
    numeric key and intermediate states propose a proof. The final transport
    requires the concatenation to be definitionally the original sequence. -/
elab "certify_distinct_names " keyModulus:num : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let_expr List.Nodup _ names := target
    | throwError "expected a List.Nodup goal"
  let concrete ← unsafe evalExpr (List String) (toTypeExpr (List String)) names
  let modulus := keyModulus.getNat
  let mut blocks := #[]
  let mut state := 0
  let mut remaining := concrete
  for _ in [:((concrete.length + 19) / 20)] do
    let (part, rest) := remaining.splitAt 20
    remaining := rest
    let block ← checkBlock modulus state part
    state := block.finish
    blocks := blocks.push block
  let checked ← joinAll modulus blocks.toList
  let partition ← mkEq names checked.names
  let partitionCert ← withOptions (Elab.async.set · false) <|
    mkAuxLemma [] partition (← mkEqRefl checked.names)
  let equality ← mkAppM ``congrArg #[mkApp (mkConst ``List.Nodup [0]) (mkConst ``String),
    mkConst partitionCert]
  let proof := mkApp4 (mkConst ``distinct_sound) (toExpr modulus)
    (toExpr checked.finish) checked.names checked.proof
  closeMainGoal `certify_distinct_names (← mkAppM ``Eq.mpr #[equality, proof])

end

end Mettapedia.GSLT.Parsing.DistinctNameCertificate
