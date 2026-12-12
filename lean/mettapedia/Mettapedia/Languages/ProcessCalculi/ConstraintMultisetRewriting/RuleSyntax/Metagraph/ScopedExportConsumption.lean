module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportFutures

/-! # A contextual capture can read an earlier exported unknown
After a successful producer, the next capture need not be fixed by the
allocation permutation. Transport the recovered body itself, including
earlier exports. The inverse direction preserves scope-escape refusals. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualFreshening (declarations)
open Activation (decl)
open PartTransfer (Spine)
variable {S : Signature} {L C Later : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures
local notation "E" => Ext S (decl locals captures)
local notation "T" => declarations locals captures
variable [DecidableEq S.Srt]
local instance consumptionSortEq : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

omit [DecidableEq S.Srt] in
private theorem lowered (π : Equiv.Perm Nat) {Γ Δ : Ctx S} {s : S.Srt} {rho : Ren E Δ Γ}
    (inv : Strengthener rho) {v : Term E Γ s} {b : Term E Δ s} (ok : strengthenT inv v = some b) :
    strengthenT inv (instantiate (action π) v) = some (instantiate (action π) b) := by
  apply (strengthenT_eq_some_iff ..).mpr
  rw [← ContextualFamily.instantiate_rename (S:=S) (action π) rho b,rename_strengthenT inv v b ok]

theorem recover_action (π : Equiv.Perm Nat) {Γ Δ : Ctx S} {s : S.Srt}
    (cs : Spine E Δ Γ) (v : Term E Γ s) :
    recover cs (instantiate (action π) v) = (recover cs v).map (instantiate (action π)) := by
  unfold recover
  cases h : recognizeVariableArguments cs with
  | none => rfl
  | some sel =>
    simp only [Option.bind_some]
    cases hit : strengthenT sel.inverse v with
    | some b => exact lowered π sel.inverse hit
    | none =>
      cases other : strengthenT sel.inverse (instantiate (action π) v) with
      | none => rfl
      | some b =>
        have back := lowered π.symm sel.inverse other
        rw [inverse,hit] at back
        cases back

omit [DecidableEq S.Srt] in
theorem apply_args (π : Equiv.Perm Nat) {Δ Θ : Ctx S} {s : S.Srt}
    (us : Spine E Δ Θ) (b : Term E Δ s) :
    instantiate (action π) (bind (argsToSub us) b) =
    bind (argsToSub (instantiateArgs (action π) us)) (instantiate (action π) b) := by
  rw [instantiate_bind]
  congr 1
  funext sort i
  exact (argsToSub_instantiateArgs (action π) Δ us sort i).symm

theorem consumed (π : Equiv.Perm Nat) {Γ Δ Θ : Ctx S} {s : S.Srt} (n : Nat)
    (cs : Spine E Δ Γ) (us : Spine (Ext S T) Δ Θ) (v : Term E Γ s) :
    (PartTransfer.move? cs (opened n us) v).map (instantiate (action π)) =
      PartTransfer.move? cs (opened (π n) us) (instantiate (action π) v) := by
  have as_recovery (u : Spine E Δ Θ) (t : Term E Γ s) :
      PartTransfer.move? cs u t = (recover cs t).map (bind (argsToSub u)) := by
    unfold PartTransfer.move? recover
    cases recognizeVariableArguments cs <;> rfl
  rw [as_recovery,as_recovery,recover_action]
  cases recover cs v with
  | none => rfl
  | some b =>
    apply congrArg some
    exact (apply_args π (opened n us) b).trans (by rw [opened_action])

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
