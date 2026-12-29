module

import all Init.Prelude

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarationCertificate
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarationCertificate
public meta import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-! # Declaration certificates and rejection controls -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean
open LeanCore (levels nilT)

namespace ReplayControls

open Check

def frame : Frame := ⟨0, []⟩

def identity : Decl :=
  .defnDecl `idProp 0 (.forallE (.sort .zero) (.sort .zero))
    (.lam (.sort .zero) (.bvar 0)) .safe

def unsafeIdentity : Decl :=
  .defnDecl `idProp 0 (.forallE (.sort .zero) (.sort .zero))
    (.lam (.sort .zero) (.bvar 0)) .unsafe

def zeroClaim : DeclClaim := ⟨0, .safe, [], .sort .zero, .sort .zero, .sort (.succ .zero)⟩
def wrongClaim : DeclClaim := {zeroClaim with A := .sort .zero}

def accepted (c : DeclClaim) :=
  (Certificate.tryProduce true .semEqZero Spec.Env.empty (fun _ => False) frame c).isSome

def tryPlan (d : Decl) : Bool :=
  match prepare true .semEqZero Spec.Env.empty [] [] 12 d with
  | none => false
  | some p =>
    p.claims.all accepted && p.typeClaims.all fun c =>
      (Certificate.tryProduce true .semEqZero (p.typesEnv Spec.Env.empty)
        (fun _ => False) frame c).isSome
theorem accepted_sort : accepted zeroClaim = true := by decide +kernel

theorem wrong_type : accepted wrongClaim = false := by decide +kernel

theorem id_checked : checkDecl true .semEqZero {} Spec.Env.empty [] [] 12 identity = true := by
  decide +kernel

theorem bool_checked :
    checkDecl true .semEqZero {} Spec.Env.empty [] [] 12 (.inductDecl false boolDecl) = true := by
  decide +kernel

theorem nat_checked :
    checkDecl true .semEqZero {} Spec.Env.empty [] [] 12 (.inductDecl false natDecl) = true := by
  decide +kernel

theorem unsafe_checked :
    checkDecl true .semEqZero {allowUnsafe := true} Spec.Env.empty [] [] 12 unsafeIdentity = true := by
  decide +kernel

def emitEmpty {policy : AxiomPolicy} {d : Decl}
    (ok : checkDecl true .semEqZero policy Spec.Env.empty [] [] 12 d = true)
    (written : d.parametersB = true) : Packet :=
  (Packet.emit (eqL := []) (ops := []) frame envClosed_empty (fun _ h => nomatch h)
    (fun _ _ _ h => nomatch h) ok written).val

def replayEmpty (p : Packet) :=
  p.replay true .semEqZero Spec.Env.empty (fun _ => False) frame

-- Check that these examples need no enumeration before running the full producer.
#guard tryPlan identity
#guard tryPlan unsafeIdentity
#guard tryPlan (.inductDecl false boolDecl)
#guard tryPlan (.inductDecl false natDecl)

def summary (p : Packet) :=
  (p.initial.map (·.proof.length), p.extended.map (·.proof.length), replayEmpty p)

theorem identity_replays : summary (emitEmpty id_checked rfl) = ([5,5], [], true) := by
  decide +kernel

theorem unsafe_replays : summary (emitEmpty unsafe_checked rfl) = ([5], [5], true) := by
  decide +kernel

theorem bool_replays : summary (emitEmpty bool_checked rfl) = ([2], [1,1], true) := by
  decide +kernel

theorem nat_replays : summary (emitEmpty nat_checked rfl) = ([2], [1,1,1,3], true) := by
  decide +kernel

theorem dropped_constructor :
    replayEmpty {emitEmpty bool_checked rfl with extended := (emitEmpty bool_checked rfl).extended.tail}
      = false := by decide +kernel

theorem swapped_claims :
    replayEmpty {emitEmpty id_checked rfl with initial := (emitEmpty id_checked rfl).initial.reverse}
      = false := by decide +kernel

theorem missing_scope :
    replayEmpty {emitEmpty unsafe_checked rfl with extended := []} = false := by decide +kernel

theorem altered_root :
    replayEmpty {emitEmpty id_checked rfl with initial :=
      ((emitEmpty id_checked rfl).initial.map fun b => {b with root := .node 0})} = false := by
  decide +kernel

theorem extra_claim :
    replayEmpty {emitEmpty id_checked rfl with extended := (emitEmpty bool_checked rfl).initial}
      = false := by decide +kernel

#print axioms identity_replays
#print axioms nat_replays
#print axioms altered_root

end ReplayControls
end Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner
