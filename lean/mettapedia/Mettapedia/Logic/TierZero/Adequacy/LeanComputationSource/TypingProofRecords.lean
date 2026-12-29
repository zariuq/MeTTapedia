module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingAlternatives

/-!
# Projection guards on proposition-valued structures

The result universe is read from the actual arity. If it is zero
at every assignment then both projection guard policies force the
chosen field's type into the proposition universe, even when the
arity is known through conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {P : Name → Prop} {l : VLevel}

def ProofRecords (t : Theory) :=
  ∀ ⦃n iu T np ni nn all ctor recFlag reflFlag risk⦄,
    t.visible.lookup n = some (.inductInfo n iu T np ni nn all [ctor] recFlag reflFlag risk) →
    t.allow Features.projections n = true →
    ∀ ⦃Δ l⦄, T.ArityForm iu (np+ni) Δ l → l ≈ VLevel.zero

theorem ProofRecords.inactive (quiet : ProjectionFree.Inactive t) : ProofRecords t := by
  intro _ _ _ _ _ _ _ _ _ _ _ hit grant
  exact (quiet hit grant).elim

theorem possible (pg : ProjGuardPolicy) (zero : l ≈ VLevel.zero) : ¬ projStructNeverProp pg l := by
  cases pg with
  | strictNeverZero => exact fun never => never [] (VLevel.equiv_def.mp zero [])
  | semEqZero => exact fun other => other zero

theorem ProofRecords.selections (proofs : ProofRecords t) (ok : Generation t s) :
    ProofSelections t U s P := by
  intro Γ n i x S A ctx pick
  obtain ⟨_,observed,_⟩ := pick
  cases observed with
  | @read _ _ _ _ _ _ _ _ _ _ _ _ _ _ ls _ _ _ _ _ lT _ _
      grant head _ arity _ _ _ _ _ _ _ _ _ _ _ typed guard =>
    have zero : lT.inst ls ≈ VLevel.zero := VLevel.inst_congr_l (proofs head grant arity)
    exact ok.lower ctx typed ((Theory.field_sound guard).resolve_left (possible _ zero))

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
