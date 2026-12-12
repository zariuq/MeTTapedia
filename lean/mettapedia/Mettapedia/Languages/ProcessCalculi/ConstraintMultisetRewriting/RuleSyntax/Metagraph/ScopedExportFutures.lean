module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualResidual

/-! # Later equations observe aliases, not an export's private spelling
Transport all pending equations and the caller's later observations using
one scope permutation. A bijection of assignments into *every* later
declaration family preserves and reflects models. It is not a statement
about running an arbitrary host constraint solver or its search order. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (Problem Models mapProblem)
open Activation (decl)
open ContextualFreshening (declarations)
open PartTransfer (Spine)
variable {S : Signature} {L C Later : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {target : Later → MetaArity S}
local notation "D" => decl locals captures
local notation "T" => declarations locals captures

theorem cancel (π : Equiv.Perm Nat) :
    Assignment.compose (action (locals:=locals) (captures:=captures) π.symm) (action π) = generator D := by
  apply reindex_left_inverse
  rintro (⟨n,k⟩ | c)
  · simp [mapKey]
  · rfl

def futures (π : Equiv.Perm Nat) : Assignment D target ≃ Assignment D target where
  toFun h := Assignment.compose h (action π.symm)
  invFun h := Assignment.compose h (action π)
  left_inv h := by
    change Assignment.compose (Assignment.compose h (action π.symm)) (action π) = h
    rw [← Assignment.compose_associative,cancel,Assignment.compose_identity_right]
  right_inv h := by
    change Assignment.compose (Assignment.compose h (action π)) (action π.symm) = h
    rw [← Assignment.compose_associative,show Assignment.compose (action (locals:=locals) (captures:=captures) π)
      (action π.symm) = generator D from cancel π.symm,Assignment.compose_identity_right]

theorem future_models (π : Equiv.Perm Nat) (h : Assignment D target) (problem : Problem D) :
    Models (futures π h) (mapProblem (action π) problem) ↔ Models h problem := by
  rw [ContextualResidual.models_mapProblem]
  change Models (Assignment.compose (Assignment.compose h (action π.symm)) (action π)) problem ↔ _
  rw [← Assignment.compose_associative,cancel,Assignment.compose_identity_right]

/-- Every solution of the relocated residual problem comes from exactly
one solution of the original in the specified later frame, and vice versa. -/
def solutions (π : Equiv.Perm Nat) (problem : Problem D) (target : Later → MetaArity S) :
    {h : Assignment D target // Models h problem} ≃
      {h : Assignment D target // Models h (mapProblem (action π) problem)} where
  toFun h := ⟨futures π h.1,(future_models π h.1 problem).mpr h.2⟩
  invFun h := ⟨(futures π).symm h.1,(future_models π ((futures π).symm h.1) problem).mp (by simpa using h.2)⟩
  left_inv h := Subtype.ext ((futures π).left_inv h.1)
  right_inv h := Subtype.ext ((futures π).right_inv h.1)

theorem future_value (π : Equiv.Perm Nat) (h : Assignment D target)
    {Γ : Ctx S} {s : S.Srt} (t : Term (Ext S D) Γ s) :
    instantiate (futures π h) (instantiate (action π) t) = instantiate h t := by
  change instantiate (Assignment.compose h (action π.symm)) _ = _
  rw [Assignment.instantiate_compose,inverse]

variable [DecidableEq S.Srt]
local instance : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

/-- The concrete exported replacements have equal readbacks after *any*
corresponding later solution. This includes an unavailable capture. -/
theorem continued (π : Equiv.Perm Nat) (h : Assignment D target) {Γ Δ Θ : Ctx S} {s : S.Srt} (n : Nat)
    (cs : Spine (Ext S D) Δ Γ) (us : Spine (Ext S T) Δ Θ) (v : Term (Ext S D) Γ s)
    (fixed : ∀ k ∈ support v, mapKey π k=k) :
    (PartTransfer.move? cs (opened (π n) us) v).map (instantiate (futures π h)) =
    (PartTransfer.move? cs (opened n us) v).map (instantiate h) := by
  rw [← moved π n cs us v fixed]
  cases PartTransfer.move? cs (opened n us) v with
  | none => rfl
  | some t => exact congrArg some (future_value π h t)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
