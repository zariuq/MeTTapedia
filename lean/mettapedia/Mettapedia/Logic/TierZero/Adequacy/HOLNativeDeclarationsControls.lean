module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations
-- Upstream Init/Batteries bodies needed for kernel reduction in decide proofs.
import all Batteries.Data.List.Basic
import all Init.Data.Array.Basic
import all Init.Data.Array.Lex.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Char.Basic
import all Init.Data.List.Sort.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Compare
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Legacy
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.ToSlice
import all Init.Data.UInt.Basic
import all Init.Prelude

/-! # Positive and negative executable controls for graph-native HOL declarations

Exercises `installConstant` and `installType` directly on concrete `Graph`,
`DeclTable`, and `Cache` states (without reconstructing `SourceTerm`/`DBTerm`
trees at runtime):
- Positive controls: closed constant definition (`identity := λx:bool. x`),
  polymorphic two-output type definition (`polyEndo` over type parameter `A`
  carrying an explicit axiom grant `[0]`), verifying zero new axioms, distinct
  pointwise equation slots, exact grant inheritance, and aligned declaration
  tables across chained definitions.
- Nine negative controls: duplicate constant name, free variable in constant
  body, hidden unconstrained type variable in constant body, duplicate type
  operator name, coincident `abs`/`rep` names, existing-constant collision on
  `abs`, undischarged hypothesis on type witness, free variable in type
  predicate, and missing/wrong `typeParams`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationsControls

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeSignature HOLNativeInference HOLNativePreservation
open HOLNativeHosted (licensedGraph)
open HOLNativeDeclarations

/-- Minimal core HOL graph with `fnOp = 0`, `boolOp = 1`, `eqConst = 0`,
type variable `A` (id 0), `bool` (id 1), `A → bool` (id 2), and the polymorphic
equality schema `A → A → bool` (id 3). -/
def coreGraph : Graph :=
  { ops := { fnOp := 0, boolOp := 1, eqConst := 0 }
    types := #[
      .var (Name.global "A"),
      .op 1 [],
      .op 0 [0, 1],
      .op 0 [0, 2]
    ]
    terms := #[]
    named := #[]
    scopes := #[]
    uses := #[] }

/-- Core declaration table aligned with `coreGraph`: `fun` (arity 2), `bool`
(arity 0), and `=` (schema id 3). -/
def coreTable : DeclTable :=
  { registry := { arities := #[2, 0], schemes := #[3] }
    typeNames := #[Name.global "fun", Name.global "bool"]
    constNames := #[Name.global "="] }

theorem coreGraph_licensed : licensedGraph coreTable.registry coreGraph = true := by
  decide +kernel

theorem coreTable_aligned : coreTable.aligned = true := by
  decide +kernel

/-- Summary of the positive chained constant + polymorphic two-output type
definition control. -/
structure PositiveSummary where
  constId : Id
  constGrants : List Id
  opId : Id
  absId : Id
  repId : Id
  eqDistinct : Bool
  absRepHypsEmpty : Bool
  repAbsHypsEmpty : Bool
  absRepGrants : List Id
  repAbsGrants : List Id
  finalAligned : Bool
  finalArities : Nat
  finalSchemes : Nat
  deriving DecidableEq, Repr

/-- Executable positive control chaining `installConstant` and `installType`. -/
def runPositiveChain : Option PositiveSummary := do
  let c0 ← HOLNativePreservation.start coreGraph
  -- 1. Build named `x : bool` and `λx:bool. x`
  let bx ← c0.buildNamed (.var (Name.global "x") 1)
  let bid ← bx.cache.buildNamed (.abs (Name.global "x") 1 bx.id)
  -- Install constant `identity := λx:bool. x`
  let rConst ← installConstant coreTable bid.cache (Name.global "identity") bid.id ("ctrl", 1)
  -- 2. Build polymorphic type `A → A` and predicate `P := λf:(A→A). f = f`
  let btAA ← rConst.cache.buildType (.op 0 [0, 0])          -- A → A
  let btAAB ← btAA.cache.buildType (.op 0 [btAA.id, 1])     -- (A → A) → bool
  let btAAEq ← btAAB.cache.buildType (.op 0 [btAA.id, btAAB.id]) -- (A → A) → (A → A) → bool
  let bf ← btAAEq.cache.buildNamed (.var (Name.global "f") btAA.id)
  let beq ← bf.cache.buildNamed (.const 0 btAAEq.id)
  let bhalf ← beq.cache.buildNamed (.app beq.id bf.id)
  let bff ← bhalf.cache.buildNamed (.app bhalf.id bf.id)
  let bpred ← bff.cache.buildNamed (.abs (Name.global "f") btAA.id bff.id)
  -- Build witness `w := λy:A. y` and application `P w`
  let byA ← bpred.cache.buildNamed (.var (Name.global "y") 0)
  let bw ← byA.cache.buildNamed (.abs (Name.global "y") 0 byA.id)
  let bpw ← bw.cache.buildNamed (.app bpred.id bw.id)
  let pwRow ← bpw.graph.named[bpw.id]?
  let witParts : Parts := ⟨[], pwRow.term, [0]⟩
  -- Install two-output polymorphic type `polyEndo` with parameter `[A]`
  let rType ← installType rConst.declTable bpw.cache
    (Name.global "polyEndo") (Name.global "mkPolyEndo") (Name.global "destPolyEndo")
    [Name.global "A"] bpred.id 0 witParts ("ctrl", 2)
  return PositiveSummary.mk
    rConst.constId rConst.parts.grants
    rType.opId rType.absId rType.repId
    (rType.eq1Id != rType.eq2Id)
    rType.absRepParts.hypotheses.isEmpty
    rType.repAbsParts.hypotheses.isEmpty
    rType.absRepParts.grants
    rType.repAbsParts.grants
    rType.declTable.aligned
    rType.declTable.registry.arities.size
    rType.declTable.registry.schemes.size

/-- Positive control: chained constant definition (`identity`) followed by
polymorphic two-output type definition (`polyEndo` over `A` with grant `[0]`)
succeeds with exact fresh IDs, zero axiom laundering on `identity`, distinct
pointwise equation slots, exact grant preservation on both type-def outputs,
and aligned final registry tables. -/
theorem positive_chain_verified :
    runPositiveChain = some
      { constId := 1
        constGrants := []
        opId := 2
        absId := 2
        repId := 3
        eqDistinct := true
        absRepHypsEmpty := true
        repAbsHypsEmpty := true
        absRepGrants := [0]
        repAbsGrants := [0]
        finalAligned := true
        finalArities := 3
        finalSchemes := 4 } := by
  decide +kernel

/-! ## Negative Refusal Controls (9 Distinct Guard Violations) -/

/-- 1. Duplicate constant name is refused. -/
def runDuplicateConstant : Option Bool := do
  let c0 ← HOLNativePreservation.start coreGraph
  let bx ← c0.buildNamed (.var (Name.global "x") 1)
  let bid ← bx.cache.buildNamed (.abs (Name.global "x") 1 bx.id)
  let r1 ← installConstant coreTable bid.cache (Name.global "identity") bid.id ("ctrl", 1)
  let r2 ← installConstant r1.declTable r1.cache (Name.global "identity") bid.id ("ctrl", 2)
  return r2.declTable.aligned

theorem duplicate_constant_refused : runDuplicateConstant = none := by
  decide +kernel

/-- 2. Constant body containing a free variable (`x : bool`) is refused. -/
def runFreeVarConstant : Option Bool := do
  let c0 ← HOLNativePreservation.start coreGraph
  let bx ← c0.buildNamed (.var (Name.global "x") 1)
  let r ← installConstant coreTable bx.cache (Name.global "badFree") bx.id ("ctrl", 3)
  return r.declTable.aligned

theorem free_var_constant_refused : runFreeVarConstant = none := by
  decide +kernel

/-- 3. Closed constant body of type `bool` hiding an unconstrained type variable
`A` (`(λx:A. x) = (λx:A. x)`) is refused. -/
def runHiddenTypeVarConstant : Option Bool := do
  let c0 ← HOLNativePreservation.start coreGraph
  let btAA ← c0.buildType (.op 0 [0, 0])
  let btAAB ← btAA.cache.buildType (.op 0 [btAA.id, 1])
  let btAAEq ← btAAB.cache.buildType (.op 0 [btAA.id, btAAB.id])
  let bx ← btAAEq.cache.buildNamed (.var (Name.global "x") 0)
  let bidA ← bx.cache.buildNamed (.abs (Name.global "x") 0 bx.id)
  let beq ← bidA.cache.buildNamed (.const 0 btAAEq.id)
  let bhalf ← beq.cache.buildNamed (.app beq.id bidA.id)
  let bfull ← bhalf.cache.buildNamed (.app bhalf.id bidA.id)
  let r ← installConstant coreTable bfull.cache (Name.global "badHiddenTV") bfull.id ("ctrl", 4)
  return r.declTable.aligned

theorem hidden_type_var_constant_refused : runHiddenTypeVarConstant = none := by
  decide +kernel

/-- Helper building the polymorphic predicate `P := λf:(A→A). f = f`, witness
`w := λy:A. y`, and `P w` application in a checked cache. -/
protected def setupPolyTypeEnv : Option (Σ g : Graph, Cache g × Id × Id) := do
  let c0 ← HOLNativePreservation.start coreGraph
  let btAA ← c0.buildType (.op 0 [0, 0])
  let btAAB ← btAA.cache.buildType (.op 0 [btAA.id, 1])
  let btAAEq ← btAAB.cache.buildType (.op 0 [btAA.id, btAAB.id])
  let bf ← btAAEq.cache.buildNamed (.var (Name.global "f") btAA.id)
  let beq ← bf.cache.buildNamed (.const 0 btAAEq.id)
  let bhalf ← beq.cache.buildNamed (.app beq.id bf.id)
  let bff ← bhalf.cache.buildNamed (.app bhalf.id bf.id)
  let bpred ← bff.cache.buildNamed (.abs (Name.global "f") btAA.id bff.id)
  let byA ← bpred.cache.buildNamed (.var (Name.global "y") 0)
  let bw ← byA.cache.buildNamed (.abs (Name.global "y") 0 byA.id)
  let bpw ← bw.cache.buildNamed (.app bpred.id bw.id)
  let pwRow ← bpw.graph.named[bpw.id]?
  return ⟨bpw.graph, bpw.cache, bpred.id, pwRow.term⟩
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationsControls (setupPolyTypeEnv)

/-- 4. Duplicate type operator name is refused. -/
def runDuplicateType : Option Bool := do
  let ⟨_, cache, predNamed, pwId⟩ ← setupPolyTypeEnv
  let witParts : Parts := ⟨[], pwId, []⟩
  let r1 ← installType coreTable cache
    (Name.global "polyEndo") (Name.global "mk1") (Name.global "dest1")
    [Name.global "A"] predNamed 0 witParts ("ctrl", 5)
  let r2 ← installType r1.declTable r1.cache
    (Name.global "polyEndo") (Name.global "mk2") (Name.global "dest2")
    [Name.global "A"] predNamed 0 witParts ("ctrl", 6)
  return r2.declTable.aligned

theorem duplicate_type_refused : runDuplicateType = none := by
  decide +kernel

/-- 5. Coincident `absName = repName` is refused. -/
def runCoincidentAbsRep : Option Bool := do
  let ⟨_, cache, predNamed, pwId⟩ ← setupPolyTypeEnv
  let r ← installType coreTable cache
    (Name.global "polyEndo") (Name.global "sameName") (Name.global "sameName")
    [Name.global "A"] predNamed 0 ⟨[], pwId, []⟩ ("ctrl", 7)
  return r.declTable.aligned

theorem coincident_abs_rep_refused : runCoincidentAbsRep = none := by
  decide +kernel

/-- 6. Witness with non-empty hypotheses is refused. -/
def runNonEmptyHypWitness : Option Bool := do
  let ⟨_, cache, predNamed, pwId⟩ ← setupPolyTypeEnv
  let r ← installType coreTable cache
    (Name.global "polyEndo") (Name.global "mk") (Name.global "dest")
    [Name.global "A"] predNamed 0 ⟨[pwId], pwId, []⟩ ("ctrl", 8)
  return r.declTable.aligned

theorem nonempty_hyp_witness_refused : runNonEmptyHypWitness = none := by
  decide +kernel

/-- 7. Type predicate containing a free variable (`z : bool`) is refused. -/
def runFreeVarPredicate : Option Bool := do
  let c0 ← HOLNativePreservation.start coreGraph
  let btBB ← c0.buildType (.op 0 [1, 1])
  let btBBB ← btBB.cache.buildType (.op 0 [1, btBB.id])
  let bx ← btBBB.cache.buildNamed (.var (Name.global "x") 1)
  let bz ← bx.cache.buildNamed (.var (Name.global "z") 1)
  let beq ← bz.cache.buildNamed (.const 0 btBBB.id)
  let bhalf ← beq.cache.buildNamed (.app beq.id bx.id)
  let bxz ← bhalf.cache.buildNamed (.app bhalf.id bz.id)
  let bpred ← bxz.cache.buildNamed (.abs (Name.global "x") 1 bxz.id)
  let bw ← bpred.cache.buildNamed (.var (Name.global "w") 1)
  let bpw ← bw.cache.buildNamed (.app bpred.id bw.id)
  let pwRow ← bpw.graph.named[bpw.id]?
  let r ← installType coreTable bpw.cache
    (Name.global "badFreePred") (Name.global "mk") (Name.global "dest")
    [] bpred.id 0 ⟨[], pwRow.term, []⟩ ("ctrl", 9)
  return r.declTable.aligned

theorem free_var_predicate_refused : runFreeVarPredicate = none := by
  decide +kernel

/-- 8. Missing or wrong `typeParams` list is refused. -/
def runWrongTypeParams : Option Bool := do
  let ⟨_, cache, predNamed, pwId⟩ ← setupPolyTypeEnv
  let r ← installType coreTable cache
    (Name.global "polyEndo") (Name.global "mk") (Name.global "dest")
    [] predNamed 0 ⟨[], pwId, []⟩ ("ctrl", 10)
  return r.declTable.aligned

theorem wrong_type_params_refused : runWrongTypeParams = none := by
  decide +kernel

/-- 9. `absName` colliding with an existing constant (`=`) is refused. -/
def runAbsCollisionWithExistingConst : Option Bool := do
  let ⟨_, cache, predNamed, pwId⟩ ← setupPolyTypeEnv
  let r ← installType coreTable cache
    (Name.global "polyEndo") (Name.global "=") (Name.global "dest")
    [Name.global "A"] predNamed 0 ⟨[], pwId, []⟩ ("ctrl", 11)
  return r.declTable.aligned

theorem abs_collision_with_existing_const_refused :
    runAbsCollisionWithExistingConst = none := by
  decide +kernel

#print axioms coreGraph_licensed
#print axioms positive_chain_verified
#print axioms duplicate_constant_refused
#print axioms free_var_constant_refused
#print axioms hidden_type_var_constant_refused
#print axioms duplicate_type_refused
#print axioms coincident_abs_rep_refused
#print axioms nonempty_hyp_witness_refused
#print axioms free_var_predicate_refused
#print axioms wrong_type_params_refused
#print axioms abs_collision_with_existing_const_refused

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationsControls
