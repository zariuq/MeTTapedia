module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalExtensionSignature

/-!
# Transport of typed conversion to the larger natural policy

Only the recursor changes its arity. All type former, constructor
and literal data are preserved, so the common head action transports
the local and projection rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open InversionTransfer

namespace NaturalExtension

local notation "φ" => natSmallTranslate

variable {t u : Theory}

theorem Extension.interprets (move : Extension t u) : HeadAction.Interprets t u φ where
  source := move.source.revision.symm
  target := move.target.revision.symm
  projections := move.projections
  eta := move.eta
  action := syntax_action
  closed := move.closed
  record _ _ hit kind := by
    obtain ⟨away,seen,fixed⟩ := move.head hit (by cases kind <;> nofun)
    exact ⟨seen,fixed,name away⟩
  literals _ := natSmallTranslate_natLitToConstructor
  constant _ _ _ _ _ := move.constant (Γ := [])
  delta _ _ _ _ _ seen safe body dom val wf size := by
    obtain ⟨ne,hit,fixed⟩ := move.head seen (by rintro rfl; cases body)
    rw [name ne,syntax_action.levels,move.values seen body,syntax_action.levels,fixed]
    exact .delta hit safe body dom val wf size
  equation _ _ _ seen safe left right ty wf size := by
    obtain ⟨hit,l,r,v⟩ := move.laws seen
    rw [syntax_action.levels,syntax_action.levels,syntax_action.levels,l,r,v]
    exact .extra hit safe left right ty wf size

end NaturalExtension
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
