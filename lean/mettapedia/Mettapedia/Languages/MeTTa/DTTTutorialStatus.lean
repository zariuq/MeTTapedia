module

meta import Mettapedia.Tools.ExposedRepr
/-!
# DTT Tutorial Status Map

Compiled status table for the current he-prime DTT tutorial ladder. This is a
small audit artifact: it records which substrate currently carries each case,
without turning runtime golden tests into proof evidence.
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.DTTTutorialStatus

inductive AxisStatus where
  | proved
  | syntaxSupport
  | represented
  | partialSupport
  | openIssue
deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.MeTTa.DTTTutorialStatus.AxisStatus

structure LadderCaseStatus where
  caseName : String
  twoSortKernel : AxisStatus
  mettail : AxisStatus
  mm2 : AxisStatus
  hePrime : AxisStatus
  nextObligation : String
derive_exposed_repr _root_.Mettapedia.Languages.MeTTa.DTTTutorialStatus.LadderCaseStatus

inductive SpecRelation where
  | conservative
  | capacityGap
  | openQuestion
  | intentionalDivergence
deriving BEq, DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.MeTTa.DTTTutorialStatus.SpecRelation

structure CapacitySpecLedgerCase where
  caseName : String
  relation : SpecRelation
  note : String
derive_exposed_repr _root_.Mettapedia.Languages.MeTTa.DTTTutorialStatus.CapacitySpecLedgerCase

def boolNatStatus : LadderCaseStatus :=
  { caseName := "Bool/Nat foundations"
    twoSortKernel := .proved
    mettail := .represented
    mm2 := .represented
    hePrime := .syntaxSupport
    nextObligation := "keep constants aligned across declaration specs and syntax annotations" }

def finVecStatus : LadderCaseStatus :=
  { caseName := "Fin-indexed Vec safe indexing"
    twoSortKernel := .openIssue
    mettail := .represented
    mm2 := .openIssue
    hePrime := .syntaxSupport
    nextObligation := "add indexed-family declaration/elaboration proof path" }

def equalityCongStatus : LadderCaseStatus :=
  { caseName := "Equality refl/congruence"
    twoSortKernel := .proved
    mettail := .represented
    mm2 := .openIssue
    hePrime := .syntaxSupport
    nextObligation := "connect source equality proofs to TwoSortPiSigmaId Id terms" }

def dependentPairStatus : LadderCaseStatus :=
  { caseName := "Dependent pair/proof packaging"
    twoSortKernel := .proved
    mettail := .represented
    mm2 := .openIssue
    hePrime := .syntaxSupport
    nextObligation := "expose Sigma packaging through the syntax elaborator" }

def capabilityStatus : LadderCaseStatus :=
  { caseName := "Capability-indexed proof objects"
    twoSortKernel := .proved
    mettail := .represented
    mm2 := .openIssue
    hePrime := .syntaxSupport
    nextObligation := "connect capability proof objects to runtime authority checks" }

def unitRecOracleStatus : LadderCaseStatus :=
  { caseName := "UnitRec runtime/oracle bridge"
    twoSortKernel := .proved
    mettail := .represented
    mm2 := .openIssue
    hePrime := .syntaxSupport
    nextObligation := "generalize the one-example bridge only when NatRec or Vec forces it" }

def natRecStatus : LadderCaseStatus :=
  { caseName := "NatRec / eliminators"
    twoSortKernel := .partialSupport
    mettail := .represented
    mm2 := .openIssue
    hePrime := .syntaxSupport
    nextObligation := "derive Nat iota rules from inductive declarations and cross-check runtime reduction" }

def tutorialLadderStatus : List LadderCaseStatus :=
  [ boolNatStatus
  , finVecStatus
  , equalityCongStatus
  , dependentPairStatus
  , capabilityStatus
  , unitRecOracleStatus
  , natRecStatus
  ]

theorem tutorialLadderStatus_count :
    tutorialLadderStatus.length = 7 := rfl

theorem natRec_is_the_partial_case :
    natRecStatus.twoSortKernel = .partialSupport ∧ natRecStatus.mm2 = .openIssue :=
  ⟨rfl, rfl⟩

theorem unitRec_has_runtime_oracle_bridge :
    unitRecOracleStatus.twoSortKernel = .proved ∧ unitRecOracleStatus.hePrime = .syntaxSupport :=
  ⟨rfl, rfl⟩

theorem capability_has_pureKernel_seed :
    capabilityStatus.twoSortKernel = .proved :=
  rfl

theorem finVec_needs_indexed_family_oracle :
    finVecStatus.twoSortKernel = .openIssue :=
  rfl

def capacitySpecLedger : List CapacitySpecLedgerCase :=
  [ { caseName := "UnitRec syntax/oracle seed"
      relation := .capacityGap
      note := "he-prime emits the UnitRec certificate atom; TwoSortPiSigmaId checks the exact shape; general trace bridge is still narrow" }
  , { caseName := "Capability forged read"
      relation := .conservative
      note := "he-prime rejects the attack; TwoSortPiSigmaId seed now has a closed certificate rejection" }
  , { caseName := "NatRec eliminator"
      relation := .capacityGap
      note := "NatRec type, generated obligations, and generated zero iota rule exist; succ rule and reduction semantics are still absent" }
  , { caseName := "Grounded Number-indexed VecN"
      relation := .openQuestion
      note := "negative numeric indices are an index-refinement question, not an intentional language fork" }
  ]

def hasIntentionalDivergence (c : CapacitySpecLedgerCase) : Bool :=
  c.relation == .intentionalDivergence

theorem capacitySpecLedger_has_no_intentional_divergence :
    capacitySpecLedger.any hasIntentionalDivergence = false :=
  rfl

end Mettapedia.Languages.MeTTa.DTTTutorialStatus
