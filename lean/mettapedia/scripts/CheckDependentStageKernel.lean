import Mettapedia.Validation.GSLT.DependentCollectionStages
import Mettapedia.GSLT.Compilation.Correctness.FieldRefutation
import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Lean

/-!
# Formation and transport across three authored stages

Set `CETTA_ROOT` to the CeTTa checkout and `STAGE_INPUT` to the directory
emitted by the dependent stage test. Run with
`lake env lean scripts/CheckDependentStageKernel.lean`.

Each run asks the grammar parser for a unique tree at each source file.
Only that raw tree is quoted. The kernel checks the subsequent selection,
assembly, dependent object formation, maps and firing witnesses.
The external parser supplies the trees at the boundary of this check.
The final decision reduces all three stages in the kernel. A resource
limit during reduction can appear as a stuck decision on `build`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace CheckDependentStageKernel

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleGrammar (Files)
open DependentJudgments
open DependentGuardStageTransport S7ThreeStage

deriving instance Lean.ToExpr for GroundedValue
deriving instance Lean.ToExpr for Atom

scoped elab "stageTree% " file:str : term => do
  let some root ← IO.getEnv "CETTA_ROOT" | throwError "set CETTA_ROOT"
  let some dir ← IO.getEnv "STAGE_INPUT" | throwError "set STAGE_INPUT"
  let tree ← CheckJudgmentSources.readTree root (System.FilePath.mk dir / file.getString)
  return Lean.toExpr tree

def f0 : Files Atom := ⟨[], stageTree% "Stage1NoZeroEq.module"⟩
def f1 : Files Atom := ⟨[], stageTree% "JoinStage1.module"⟩
def f2 : Files Atom := ⟨[], stageTree% "JoinStage2.module"⟩

private def reading (f : Files Atom) (ok : (SharedJudgments.read f).isOk) :
    SharedJudgments.Reading f :=
  match h : SharedJudgments.read f with
  | .ok r => r
  | .error _ => False.elim (by rw [h] at ok; contradiction)

def r0 := reading f0 (by decide +kernel)
def r1 := reading f1 (by decide +kernel)
def r2 := reading f2 (by decide +kernel)

/-- Use the same proposal and bound as the stage construction. -/
def formed {f : Files Atom} (r : SharedJudgments.Reading f) (p : Pattern) (a : Term 0) :=
  let e := r.language.entry
  Objects.admitWith e .nil p a (propose e (stageAllowance e))

theorem single : Objects.Admissible r0.language.entry .nil pSingleZero tAnswer :=
  (Objects.formed_iff ..).mp ⟨(formed r0 pSingleZero tAnswer).get (by decide +kernel)⟩

theorem fresh : Objects.Admissible r1.language.entry .nil pPinFresh tFlag :=
  (Objects.formed_iff ..).mp ⟨(formed r1 pPinFresh tFlag).get (by decide +kernel)⟩

theorem pair : Objects.Admissible r2.language.entry .nil pPair01 tAnswer :=
  (Objects.formed_iff ..).mp ⟨(formed r2 pPair01 tAnswer).get (by decide +kernel)⟩

theorem bag : Objects.Admissible r2.language.entry .nil pBagTriple tAnswer :=
  (Objects.formed_iff ..).mp ⟨(formed r2 pBagTriple tAnswer).get (by decide +kernel)⟩

def mixed : Pattern :=
  .apply "Check" [pNat, .collection .hashBag [pZero, .apply "Tt" []] none]

/-- The second bag member has type `El Bool` at a slot requiring `El Nat`.
A checked conflict refutes every possible formation receipt. -/
theorem mixed_refuted : ¬ Objects.Admissible r2.language.entry .nil mixed tAnswer :=
  Objects.mismatch_refutes _ _ _ _ (fuel := 3) (path := [2,3,2]) (by decide +kernel)

set_option maxHeartbeats 4800000 in
/-- The maps are checked on these very stages. The returned bundle
retains the selected events, their source positions, and the failure
of the indicated set reduction before the extra equation. -/
theorem built : (S7ThreeStage.build f0 f1 f2).isOk = true := by decide +kernel

def verified : Bundle f0 f1 f2 :=
  match h : S7ThreeStage.build f0 f1 f2 with
  | .ok b => b
  | .error _ => False.elim (by have ok := built; rw [h] at ok; contradiction)

#print axioms built
#print axioms verified
#print axioms single
#print axioms fresh
#print axioms pair
#print axioms bag
#print axioms mixed_refuted

end CheckDependentStageKernel
