module

public import Algorithms.MeTTa.HE.Lowering
public import Algorithms.MeTTa.Simple.Session
public import Mettapedia.Languages.MeTTa.HE.Eval

public meta import Algorithms.MeTTa.HE.Lowering
public meta import Algorithms.MeTTa.Simple.Session
public meta import Mettapedia.Languages.MeTTa.HE.Eval

public section

namespace Mettapedia.Conformance.SimpleHE

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Algorithms.MeTTa.HE
open Algorithms.MeTTa.Simple
open MeTTailCore.MeTTaIL.Syntax (Pattern Premise RewriteRule)

private def fsym (s : String) : FrozenHEAtom := FrozenHEAtom.symbol s
def fvar (s : String) : FrozenHEAtom := FrozenHEAtom.variable s
private def fexpr (xs : List FrozenHEAtom) : FrozenHEAtom := FrozenHEAtom.expr xs

private def atomToFrozen? : Atom → Option FrozenHEAtom
  | .symbol s => some (FrozenHEAtom.symbol s)
  | .var v => some (FrozenHEAtom.variable v)
  | .expression xs => do
      let ys ← xs.mapM atomToFrozen?
      some (FrozenHEAtom.expr ys)
  | .grounded _ => none

private def frozenToAtom : FrozenHEAtom → Atom
  | FrozenHEAtom.symbol s => .symbol s
  | FrozenHEAtom.variable v => .var v
  | FrozenHEAtom.expr xs => .expression (xs.map frozenToAtom)

def equationFromAtom? : Atom → Option FrozenHEEquation
  | .expression [.symbol "=", lhs, rhs] => do
      let lhs' ← atomToFrozen? lhs
      let rhs' ← atomToFrozen? rhs
      some { lhs := lhs', rhs := rhs' }
  | _ => none

def frozenConfigOfSpace (space : Space) : FrozenHEConfig :=
  { equations := space.atoms.filterMap equationFromAtom?
    maxSteps := 100
    maxNodes := 8192 }

/-! ## Syntax/lowering invariants (direct, non-native_decide) -/

theorem frozenConfigOfSpace_equations_def (space : Space) :
    (frozenConfigOfSpace space).equations = space.atoms.filterMap equationFromAtom? := by
  rfl

private def resultAtoms (out : ResultSet) : List Atom :=
  out.map Prod.fst

private def toSession (cfg : FrozenHEConfig) : Session :=
  Session.new (toSpecBundle cfg)

def runSimple (space : Space) (query : Atom) : List Atom :=
  resultAtoms (eval space query 100)

private def runSimpleWithCfg (cfg : FrozenHEConfig) (query : FrozenHEAtom) : List Atom :=
  let sess := toSession cfg
  let out := Session.eval sess query.toPattern
  out.filterMap (fun p => (FrozenHEAtom.ofPattern? p).map frozenToAtom)

-- The bounded model still leaves these two calls unreduced. Keep that
-- observation separate from the answers a program obtains from its tables.
private def runBounded (cfg : FrozenHEConfig) (query : FrozenHEAtom) : List Atom :=
  let out := (Session.evalWithState (toSession cfg) query.toPattern).2
  out.filterMap (fun p => (FrozenHEAtom.ofPattern? p).map frozenToAtom)

def spaceSimple : Space :=
  Space.ofList [
    Atom.equality
      (.expression [.symbol "f", .symbol "a"])
      (.symbol "b")
  ]

def spaceNested : Space :=
  Space.ofList [
    Atom.equality
      (.expression [.symbol "g", .symbol "a"])
      (.expression [.symbol "f", .symbol "a"]),
    Atom.equality
      (.expression [.symbol "f", .symbol "a"])
      (.symbol "b")
  ]

def spaceNondet : Space :=
  Space.ofList [
    Atom.equality
      (.expression [.symbol "choose", .symbol "seed"])
      (.symbol "red"),
    Atom.equality
      (.expression [.symbol "choose", .symbol "seed"])
      (.symbol "blue")
  ]

def spacePatternVar : Space :=
  Space.ofList [
    Atom.equality
      (.expression [.symbol "f", .var "x"])
      (.expression [.symbol "result", .var "x"])
  ]

private def spaceUntypedId : Space :=
  Space.ofList [
    Atom.equality
      (.expression [.symbol "id", .var "x"])
      (.var "x")
  ]

def spaceDuplicate : Space :=
  Space.ofList [
    Atom.equality
      (.expression [.symbol "dup", .symbol "seed"])
      (.symbol "x"),
    Atom.equality
      (.expression [.symbol "dup", .symbol "seed"])
      (.symbol "x")
  ]

private def cfgDuplicate : FrozenHEConfig :=
  { equations :=
      [ { lhs := fexpr [fsym "dup", fsym "seed"], rhs := fsym "x" }
      , { lhs := fexpr [fsym "dup", fsym "seed"], rhs := fsym "x" }
      ]
    maxSteps := 100
    maxNodes := 8192 }

def cfgPremiseRelation : FrozenHEConfig :=
  { equations :=
      [ { lhs := fexpr [fsym "fromRel", fsym "seed"]
          rhs := fvar "x"
          premises := [.relationQuery "allowed" [fvar "x"]] }
      ]
    relationFacts :=
      [ { relation := "allowed", tuple := [fsym "alpha"] }
      , { relation := "allowed", tuple := [fsym "beta"] }
      ]
    maxSteps := 100
    maxNodes := 8192 }

def cfgPremiseBuiltin : FrozenHEConfig :=
  { equations :=
      [ { lhs := fexpr [fsym "fromBuiltin", fsym "seed"]
          rhs := fvar "x"
          premises := [.relationQuery "palette" [fvar "x"]] }
      ]
    builtinFacts :=
      [ { relation := "palette", tuple := [fsym "warm"] }
      , { relation := "palette", tuple := [fsym "cool"] }
      ]
    maxSteps := 100
    maxNodes := 8192 }

def expectedSimple : List Atom := [.symbol "b"]
def expectedNested : List Atom := [.symbol "b"]
def expectedNondet : List Atom := [.symbol "red", .symbol "blue"]
def expectedNoReduction : List Atom := [.expression [.symbol "unknown", .symbol "arg"]]
def expectedPatternVar : List Atom := [.expression [.symbol "result", .symbol "hello"]]
def expectedDuplicate : List Atom := [.symbol "x", .symbol "x"]
private def expectedPremiseRelation : List Atom := [.symbol "alpha", .symbol "beta"]
private def expectedPremiseBuiltin : List Atom := [.symbol "warm", .symbol "cool"]
private def expectedPremiseRelationRuntimeFallback : List Atom :=
  [.expression [.symbol "fromRel", .symbol "seed"]]
private def expectedPremiseBuiltinRuntimeFallback : List Atom :=
  [.expression [.symbol "fromBuiltin", .symbol "seed"]]
def expectedPremiseRelationPremises : List (List Premise) :=
  [[.relationQuery "allowed" [fvar "x" |>.toPattern]]]
def expectedPremiseBuiltinPremises : List (List Premise) :=
  [[.relationQuery "palette" [fvar "x" |>.toPattern]]]
def expectedAllowedRows : List (List Pattern) :=
  [[fsym "alpha" |>.toPattern], [fsym "beta" |>.toPattern]]
def expectedPaletteRows : List (List Pattern) :=
  [[fsym "warm" |>.toPattern], [fsym "cool" |>.toPattern]]

def checkSimple : Bool :=
  decide (
    runSimple spaceSimple (.expression [.symbol "f", .symbol "a"]) =
      expectedSimple
  )

def checkNested : Bool :=
  decide (
    runSimple spaceNested (.expression [.symbol "g", .symbol "a"]) =
      expectedNested
  )

def checkNondet : Bool :=
  decide (
    runSimple spaceNondet (.expression [.symbol "choose", .symbol "seed"]) =
      expectedNondet
  )

def checkNoReduction : Bool :=
  decide (
    runSimple Space.empty (.expression [.symbol "unknown", .symbol "arg"]) =
      expectedNoReduction
  )

def checkPatternVar : Bool :=
  decide (
    runSimple spacePatternVar (.expression [.symbol "f", .symbol "hello"]) =
      expectedPatternVar
  )

def checkUntypedId : Bool :=
  decide (
    runSimple spaceUntypedId (.expression [.symbol "id", .symbol "five"]) =
      [.symbol "five"]
  )

def checkDuplicate : Bool :=
  decide (
    runSimple spaceDuplicate (.expression [.symbol "dup", .symbol "seed"]) = expectedDuplicate
  )

def checkPremiseRelationLowering : Bool :=
  decide (
    ((toSpecBundle cfgPremiseRelation).language.rewrites.map RewriteRule.premises =
        expectedPremiseRelationPremises) ∧
      ((toSpecBundle cfgPremiseRelation).relationEnv.tuples "allowed" [Pattern.fvar "_"] =
        expectedAllowedRows)
  )

def checkPremiseBuiltinLowering : Bool :=
  decide (
    ((toSpecBundle cfgPremiseBuiltin).language.rewrites.map RewriteRule.premises =
        expectedPremiseBuiltinPremises) ∧
      ((toSpecBundle cfgPremiseBuiltin).builtins.relation "palette" [Pattern.fvar "_"] =
        expectedPaletteRows)
  )

private def relationCall := fexpr [fsym "fromRel", fsym "seed"]
private def builtinCall := fexpr [fsym "fromBuiltin", fsym "seed"]

def checkPremiseRelationRuntime : Bool :=
  decide (runSimpleWithCfg cfgPremiseRelation relationCall = expectedPremiseRelation ∧
    runSimpleWithCfg {cfgPremiseRelation with relationFacts := []} relationCall =
      expectedPremiseRelationRuntimeFallback)

def checkPremiseBuiltinRuntime : Bool :=
  decide (runSimpleWithCfg cfgPremiseBuiltin builtinCall = expectedPremiseBuiltin ∧
    runSimpleWithCfg {cfgPremiseBuiltin with builtinFacts := []} builtinCall =
      expectedPremiseBuiltinRuntimeFallback)

def checkPremiseRelationModelFrontier : Bool :=
  decide (runBounded cfgPremiseRelation relationCall = expectedPremiseRelationRuntimeFallback)

def checkPremiseBuiltinModelFrontier : Bool :=
  decide (runBounded cfgPremiseBuiltin builtinCall = expectedPremiseBuiltinRuntimeFallback)

def allChecks : List (String × Bool) :=
  [ ("simple", checkSimple)
  , ("nested", checkNested)
  , ("nondet", checkNondet)
  , ("noReduction", checkNoReduction)
  , ("patternVar", checkPatternVar)
  , ("untypedId", checkUntypedId)
  , ("duplicate", checkDuplicate)
  , ("premiseRelationLowering", checkPremiseRelationLowering)
  , ("premiseBuiltinLowering", checkPremiseBuiltinLowering)
  , ("premiseRelationRuntime", checkPremiseRelationRuntime)
  , ("premiseBuiltinRuntime", checkPremiseBuiltinRuntime)
  ]

def allChecksPass : Bool :=
  allChecks.all (fun c => c.2)

def frontierChecks : List (String × Bool) :=
  [ ("premiseRelationModelFrontier", checkPremiseRelationModelFrontier)
  , ("premiseBuiltinModelFrontier", checkPremiseBuiltinModelFrontier)
  ]

def frontierChecksObserved : Bool :=
  frontierChecks.all (fun c => c.2)

/-! ## Conformance theorem scaffolding (non-native_decide path) -/

theorem simple_conformance_of_check
    (h : checkSimple = true) :
    runSimple spaceSimple (.expression [.symbol "f", .symbol "a"]) =
      expectedSimple := by
  unfold checkSimple at h
  exact (decide_eq_true_eq.mp h)

theorem nondet_conformance_of_check
    (h : checkNondet = true) :
    runSimple spaceNondet (.expression [.symbol "choose", .symbol "seed"]) =
      expectedNondet := by
  unfold checkNondet at h
  exact (decide_eq_true_eq.mp h)

theorem premise_relation_lowering_of_check
    (h : checkPremiseRelationLowering = true) :
    ((toSpecBundle cfgPremiseRelation).language.rewrites.map RewriteRule.premises =
        expectedPremiseRelationPremises) ∧
      ((toSpecBundle cfgPremiseRelation).relationEnv.tuples "allowed" [Pattern.fvar "_"] =
        expectedAllowedRows) := by
  unfold checkPremiseRelationLowering at h
  exact (decide_eq_true_eq.mp h)

theorem premise_builtin_lowering_of_check
    (h : checkPremiseBuiltinLowering = true) :
    ((toSpecBundle cfgPremiseBuiltin).language.rewrites.map RewriteRule.premises =
        expectedPremiseBuiltinPremises) ∧
      ((toSpecBundle cfgPremiseBuiltin).builtins.relation "palette" [Pattern.fvar "_"] =
        expectedPaletteRows) := by
  unfold checkPremiseBuiltinLowering at h
  exact (decide_eq_true_eq.mp h)

/-! ## I/O fixture theorem anchors (by fixture ID) -/

theorem he_io_anchor_he_simple_rewrite :
    (h : checkSimple = true) →
    runSimple spaceSimple (.expression [.symbol "f", .symbol "a"]) =
      expectedSimple := by
  intro h
  unfold checkSimple at h
  exact (decide_eq_true_eq.mp h)

theorem he_io_anchor_he_nested_rewrite :
    (h : checkNested = true) →
    runSimple spaceNested (.expression [.symbol "g", .symbol "a"]) =
      expectedNested := by
  intro h
  unfold checkNested at h
  exact (decide_eq_true_eq.mp h)

theorem he_io_anchor_he_nondet_choose_bag :
    (h : checkNondet = true) →
    runSimple spaceNondet (.expression [.symbol "choose", .symbol "seed"]) =
      expectedNondet := by
  intro h
  unfold checkNondet at h
  exact (decide_eq_true_eq.mp h)

theorem he_io_anchor_he_unknown_expr_preserved :
    (h : checkNoReduction = true) →
    runSimple Space.empty (.expression [.symbol "unknown", .symbol "arg"]) =
      expectedNoReduction := by
  intro h
  unfold checkNoReduction at h
  exact (decide_eq_true_eq.mp h)

theorem he_io_anchor_he_pattern_variable_substitution :
    (h : checkPatternVar = true) →
    runSimple spacePatternVar (.expression [.symbol "f", .symbol "hello"]) =
      expectedPatternVar := by
  intro h
  unfold checkPatternVar at h
  exact (decide_eq_true_eq.mp h)

theorem he_io_anchor_he_duplicate_multiplicity_preserved :
    (h : checkDuplicate = true) →
    runSimple spaceDuplicate (.expression [.symbol "dup", .symbol "seed"]) = expectedDuplicate := by
  intro h
  unfold checkDuplicate at h
  exact (decide_eq_true_eq.mp h)

#eval ("expectedSimple", expectedSimple)
#eval ("runtimeSimple", runSimple spaceSimple (.expression [.symbol "f", .symbol "a"]))

#eval ("expectedNested", expectedNested)
#eval ("runtimeNested", runSimple spaceNested (.expression [.symbol "g", .symbol "a"]))

#eval ("expectedNondet", expectedNondet)
#eval ("runtimeNondet", runSimple spaceNondet (.expression [.symbol "choose", .symbol "seed"]))

#eval ("expectedNoReduction", expectedNoReduction)
#eval ("runtimeNoReduction", runSimple Space.empty (.expression [.symbol "unknown", .symbol "arg"]))

#eval ("expectedPatternVar", expectedPatternVar)
#eval ("runtimePatternVar", runSimple spacePatternVar (.expression [.symbol "f", .symbol "hello"]))

#eval ("expectedDuplicate", expectedDuplicate)
#eval ("runtimeDuplicate", runSimple spaceDuplicate (.expression [.symbol "dup", .symbol "seed"]))

#eval ("expectedPremiseRelation", expectedPremiseRelation)
#eval ("runtimePremiseRelation", runSimpleWithCfg cfgPremiseRelation (fexpr [fsym "fromRel", fsym "seed"]))
#eval ("expectedPremiseBuiltin", expectedPremiseBuiltin)
#eval ("runtimePremiseBuiltin", runSimpleWithCfg cfgPremiseBuiltin (fexpr [fsym "fromBuiltin", fsym "seed"]))

#eval allChecks
#eval ("allChecksPass", allChecksPass)
#eval frontierChecks
#eval ("frontierChecksObserved", frontierChecksObserved)

#guard allChecksPass
#guard frontierChecksObserved

end Mettapedia.Conformance.SimpleHE

end
