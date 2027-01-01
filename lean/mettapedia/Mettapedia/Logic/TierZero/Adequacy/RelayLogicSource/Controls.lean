module

public import Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource.Checking
public meta import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs
import all Init.Data.Repr

/-!
# Small derivations in the dependent Relay theories

The same proof of a number is tested against two different types.
A bound variable can be cited where it was introduced. A closed
constant of the same type is a different term.
-/

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource.Controls

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open JudgmentsWithProofs (WrittenSequent WrittenTerm)
open scoped JudgmentsWithProofs.WrittenNotation

section Core
open Core

variable (B : Frame (ParametricSource.objects signature Empty)) [DecidableEq B.Names]

def numberAt (a : WrittenTerm (Ty H Empty)) : WrittenSequent (Ty H Empty) where
  judgment := written% (has Zero !a)

def initial : WrittenTerm (Ty (withSort H "Proof") Empty) :=
  written% (AtHome (Initial Here))

theorem number : (numberAt (written% Nat)).answer fresh B initial = some true := by
  kernel_rfl

theorem wrong_type : (numberAt (written% Bool)).answer fresh B initial = some false := by
  kernel_rfl

def identityAt (t : WrittenTerm (Ty H Empty)) : WrittenSequent (Ty H Empty) where
  judgment := written% (has (Lam Nat [x] !t) (Pi Nat [x] Nat))

def identityProof : WrittenTerm (Ty (withSort H "Proof") Empty) :=
  written% (AtHome (Abstraction (Classify (Natural Here) (UniverseHead Base)) [h x] h))

theorem identity : (identityAt (written% x)).answer fresh B identityProof = some true := by
  kernel_rfl

theorem other_body : (identityAt (written% Zero)).answer fresh B identityProof = some false := by
  kernel_rfl

end Core

/-- A bare binder uses its expected domain in ExplicitPaths. In
a premise the innermost variable names the local proof, then the
object it describes. -/
def bare (l : Profile) (body : WrittenTerm (Ty l.sorts Empty)) :
    WrittenSequent (Ty l.sorts Empty) where
  judgment := written% (fits Here (BareLambda [x] !body) (Pi Nat [z] Nat))

def checkBare (l : Profile) : WrittenTerm (Ty (withSort l.sorts "Proof") Empty) :=
  written% (CheckBare Here (FunctionHead Nat [z] Nat) [h x] (Use h (SameShape Here Nat)))

theorem bare_identity (B : Frame (ParametricSource.objects Profile.explicitPaths.rules Empty))
    [DecidableEq B.Names] :
    (bare .explicitPaths (written% x)).answer Profile.explicitPaths.fresh B
      (checkBare .explicitPaths) = some true := by
  kernel_rfl

theorem changed_body (B : Frame (ParametricSource.objects Profile.explicitPaths.rules Empty))
    [DecidableEq B.Names] :
    (bare .explicitPaths (written% Zero)).answer Profile.explicitPaths.fresh B
      (checkBare .explicitPaths) = some false := by
  kernel_rfl

/-- The term is in the common syntax. The CheckBare inference
is absent from Core, so the proof itself cannot be read there. -/
theorem missing_rule (B : Frame (ParametricSource.objects Profile.core.rules Empty))
    [DecidableEq B.Names] :
    (bare .core (written% x)).answer Profile.core.fresh B (checkBare .core) = none := by
  kernel_rfl

end Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource.Controls
