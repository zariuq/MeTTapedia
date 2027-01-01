module

public import Mettapedia.Languages.Lean.Spec.CheckDecl

/-!
# Why the checker refuses a declaration

`checkDecl` answers whether it admits a declaration; when it refuses one, `diagnose` tells why,
from the searches the check rests on, taken in the check's order. A search ends in one of three
ways (`Res`): an answer, a refusal with fuel to spare, or the end of the fuel. The diagnosis
(`Diagnosis`) names the first search that does not answer and how it ended:

* the search for the sort of a declared type (`typeOut`, `typeNo`), each type's before any
  value's;
* the search for the type of a declared value (`valueOut`, `valueNo`), in the environment the
  value is checked in;
* for a block of inductive types that fails the block check, its claims (`blockOut` when a sort
  they ask for, or the check of a claim, ended with the fuel; `block` otherwise).

When every search answers, a side condition refused the declaration (`side`): a name, the axiom
policy, the universe parameters, the sort of a theorem's type, or a value that is not closed.

The diagnosis of a declaration is assembled from the diagnoses of its parts: a declared type's
sort and value (`diagSort`, `diagValue`), the types and values of a block of mutual definitions
(`diagSorts`, `diagValues`), and a block's claims (`diagClaims`, with `anyClaimOut`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Check

open NatLitArith (NatOp)

/-- Whether a search ended with the fuel. -/
def Res.isOut {α : Type} : Res α → Bool
  | .ok _ => false
  | .no => false
  | .out => true

/-- Whether the search of some claim's check ends with the fuel. -/
def anyClaimOut (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : Nat) : List Block.Claim → Bool
  | [] => false
  | c :: cs =>
    (claimRes ext pg E eqL safety fuel c).isOut || anyClaimOut ext pg E eqL safety fuel cs

/-- Why the checker refuses a declaration: the first search that does not answer, and how it
ended; or, every search having answered, a side condition. -/
inductive Diagnosis where
  /-- The search for the sort of a declared type ended with the fuel. -/
  | typeOut
  /-- The search for the sort of a declared type refused. -/
  | typeNo
  /-- The search for the type of a declared value ended with the fuel. -/
  | valueOut
  /-- The search for the type of a declared value refused. -/
  | valueNo
  /-- Every search answered: a side condition refused the declaration. -/
  | side
  /-- A block's claims were refused, or the check of a claim refused. -/
  | block
  /-- A sort a block's claims ask for, or the check of a claim, ended with the fuel. -/
  | blockOut
  deriving DecidableEq, Repr

/-- The diagnosis by the check of a declared value, given its answer. -/
def diagValue : Res Unit → Diagnosis
  | .ok _ => .side
  | .no => .valueNo
  | .out => .valueOut

/-- The diagnosis by the search for the sort of a declared type `ty`, given its answer, then by
the check of the declared value, if any, in `E`, the environment it is checked in. -/
def diagSort (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat) (ty : Expr) :
    Res VLevel → Option Expr → Diagnosis
  | .out, _ => .typeOut
  | .no, _ => .typeNo
  | .ok _, none => .side
  | .ok _, some v => diagValue (checkRes ext pg E eqL arithL U safety fuel [] v v ty)

/-- The diagnosis by the checks of the values of a block of definitions, in order, in `E`. -/
def diagValues (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat) :
    List (Name × Expr × Expr) → Diagnosis
  | [] => .side
  | (_, ty, v) :: defs =>
    match checkRes ext pg E eqL arithL U safety fuel [] v v ty with
    | .ok _ => diagValues ext pg E eqL arithL U safety fuel defs
    | .no => .valueNo
    | .out => .valueOut

/-- The diagnosis of the block of mutual definitions `all`: by the searches for the sorts of the
types of `defs`, in order, in `E`; once every one answered, by the checks of the values of `all`,
in `EV`. -/
def diagSorts (ext : Bool) (pg : ProjGuardPolicy) (E EV : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (fuel : Nat)
    (all : List (Name × Expr × Expr)) : List (Name × Expr × Expr) → Diagnosis
  | [] => diagValues ext pg EV eqL arithL U safety fuel all
  | (_, ty, _) :: defs =>
    match sortRes ext pg E eqL arithL U safety fuel ty with
    | .ok _ => diagSorts ext pg E EV eqL arithL U safety fuel all defs
    | .no => .typeNo
    | .out => .typeOut

/-- The diagnosis of a block of inductive types that fails the block check, by the answer of its
claims: refused (`block`); a sort they ask for ended with the fuel (`blockOut`); computed, the
check of some claim ended with the fuel (`blockOut`) or none did, so one refused (`block`). The
claims are checked in `E`, those about the type formers in `ET`. -/
def diagClaims (ext : Bool) (pg : ProjGuardPolicy) (E ET : Env) (eqL : List Equation)
    (safety : DefinitionSafety) (fuel : Nat) :
    Res (List Block.Claim × List Block.Claim) → Diagnosis
  | .ok (cs, csT) =>
    if anyClaimOut ext pg E eqL safety fuel cs || anyClaimOut ext pg ET eqL safety fuel csT then
      .blockOut
    else .block
  | .no => .block
  | .out => .blockOut

/-- **Why the checker refuses a declaration**, from the searches `checkDecl` rests on, in its
order and its environments: the sort of each declared type, then the type of each declared value
(an `unsafe` definition's in the environment extended by the definition, a block of mutual
definitions' in the environment extended by the block); for a block of inductive types, the block
check, then its claims. -/
def diagnose (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (fuel : Nat) : Decl → Diagnosis
  | .axiomDecl _ U ty u =>
    diagSort ext pg E eqL arithL U (if u then .unsafe else .safe) fuel ty
      (sortRes ext pg E eqL arithL U (if u then .unsafe else .safe) fuel ty) none
  | .defnDecl nm U ty v .unsafe =>
    diagSort ext pg (extendN E (.defnInfo nm U ty v .unsafe)) eqL arithL U .unsafe fuel ty
      (sortRes ext pg E eqL arithL U .unsafe fuel ty) (some v)
  | .defnDecl _ U ty v .safe | .defnDecl _ U ty v .partial | .thmDecl _ U ty v
  | .opaqueDecl _ U ty v _ =>
    diagSort ext pg E eqL arithL U .safe fuel ty (sortRes ext pg E eqL arithL U .safe fuel ty)
      (some v)
  | .quotDecl => .side
  | .inductDecl u d =>
    let safety : DefinitionSafety := if u then .unsafe else .safe
    let ET := (Block.typeInfos d u).foldl extendN E
    if checkB ext pg E ET eqL safety fuel d then .side
    else
      diagClaims ext pg E ET eqL safety fuel
        (Block.blockClaims (sortOf ext pg E eqL safety fuel) (fieldOracle ext pg ET eqL safety fuel) d
          (decide (safety = .unsafe)))
  | .mutualDecl U s defs =>
    diagSorts ext pg E ((mutualRecords U s defs).foldl extendN E) eqL arithL U s fuel defs defs

end Check

end Mettapedia.Languages.Lean.Spec
