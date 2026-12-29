module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Projection
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Projection
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Profiles
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Profiles
import all Init.Data.Repr

/-!
# Pattern diagnostics have no authority over the kernel

Read the two profiles of Dedukti. Remove the diagnostic inferences
in both. For the ordinary profile the remainder is exactly the original
inferences. For the extensional profile the additional eta judgments
remain present. In neither case can diagnostic facts supply a step of
typing, conversion or rule admission.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.ProfileProjection

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open FamilyFormation (Reading readings)
open Profiles
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

theorem initial : shapes = families ++ shapes.drop families.length := by kernel_reflexivity

theorem separate : (shapes.map (·.head.name)).Nodup := by decide +kernel

theorem extends_base : Extends K H :=
  ParametricImports.included (initial ▸ List.subset_append_left _ _) separate

def slots : FormerPlaces H := .heads separate

/-- The extension is inserted immediately before the common meanings.
The positions are positions of the mathematical presentation. -/
def start : Nat := evaluated% ((patterns.rules.map (·.body.label)).idxOf "ConstraintsVariable")
def stop : Nat := evaluated% ((patterns.rules.map (·.body.label)).idxOf "MeansFires")

def retained (d : ParametricDecode.Declarations H) : List Nat :=
  List.range start ++ List.range' stop (d.rules.length - stop)

def diagnosticStart : Nat := evaluated% kernel.judgments.length
def diagnosticEnd : Nat := evaluated% patterns.judgments.length

def observes (i : Nat) : Bool := Nat.blt i diagnosticStart || Nat.ble diagnosticEnd i

def core := withRules patterns (part patterns.rules (retained patterns))

/-- The entire intensional kernel, with identical positions for all
constructors, judgments and selected inferences. -/
def original : FamilyImports.Embedding extends_base kernel core :=
  .beginning (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity)

theorem no_more : core.rules.length = kernel.rules.length := by kernel_reflexivity

theorem eta_extra :
    (part extensional.rules (retained extensional)).length = kernel.rules.length + 7 := by
  kernel_reflexivity

def plain : List (InferenceCode × Bool) :=
  evaluated% ((found patterns).map (CodedDerivations.inspect slots))

def extra : List (InferenceCode × Bool) :=
  evaluated% ((found extensional).map (CodedDerivations.inspect slots))

def portion (k : Nat) : Bool :=
  codedFrom (d := patterns) (CodedDerivations.inspect slots) (0 + k * 5) ((plain.drop (k * 5)).take 5)

def more (k : Nat) : Bool :=
  codedFrom (d := extensional) (CodedDerivations.inspect slots) (0 + k * 5) ((extra.drop (k * 5)).take 5)

kernel_checks portions : portion below 47
kernel_checks further : more below 49

theorem plain_read : (readings patterns).isOk = true ∧
    (found patterns).map (CodedDerivations.inspect slots) = plain :=
  found_of_coded (by kernel_reflexivity) (codedFrom_portions 5 47 (by decide +kernel) portions)

theorem extra_read : (readings extensional).isOk = true ∧
    (found extensional).map (CodedDerivations.inspect slots) = extra :=
  found_of_coded (by kernel_reflexivity) (codedFrom_portions 5 49 (by decide +kernel) further)

theorem ordinary : CodedDerivations.Projection slots patterns observes (retained patterns) :=
  .of_tests plain_read.1 plain_read.2 (by kernel_reflexivity)
    (by kernel_reflexivity) (by kernel_reflexivity)

theorem extended : CodedDerivations.Projection slots extensional observes (retained extensional) :=
  .of_tests extra_read.1 extra_read.2 (by kernel_reflexivity)
    (by kernel_reflexivity) (by kernel_reflexivity)

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.ProfileProjection
