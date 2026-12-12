module

public import Mettapedia.GSLT.Compilation.Uniform.RenamingClauses

/-!
# Controls: renaming bound indices, as clauses

The clauses of scopes and of renamings form a renaming program. On it the exchange of the two innermost binders
renames `PiOut(#0, #1)` to `PiOut(#1, #0)`, leaves the index bound under one more binder and exchanges the two past
it, and has exactly one preimage of a term. The shift by one binder has no preimage at `#0`, and the exchange moves
`PiOut(#0, #1)`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.RenamingClausesControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt renameAmbientBVarsAt_comp
  renameAmbientBVarsAt_id)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (encode numeral)
open DemandTransformation (Clause Derives)
open RenamingClauses (Renaming renamingRow renamingClauses renamingClauses_relation RenamingProgram renameRelation
  preimageRelation rename_iff preimage_iff rename_shift)

/-- The clauses of scopes and of renamings. -/
def renamingProgramClauses : List Clause := ScopeClauses.scopeClauses ++ renamingClauses

/-- **The clauses of scopes and of renamings form a renaming program.** -/
theorem renamingProgramClauses_renaming : RenamingProgram renamingProgramClauses := by
  refine ⟨⟨fun c inside => List.mem_append_left _ inside, fun c inside _ high => ?_⟩,
    fun c inside => List.mem_append_right _ inside, fun c inside low _ => ?_⟩
  · rcases List.mem_append.mp inside with inScope | inRenaming
    · exact inScope
    · have bounds := renamingClauses_relation c inRenaming
      simp only [renameRelation, ScopeClauses.instantiateListRelation] at bounds high
      omega
  · rcases List.mem_append.mp inside with inScope | inRenaming
    · have bounds := ScopeClauses.scopeClauses_relation c inScope
      simp only [ScopeClauses.instantiateListRelation, renameRelation] at bounds low
      omega
    · exact inRenaming

/-- The exchange of the two innermost bound indices. -/
def swap : Renaming := ⟨[1, 0], 2⟩

theorem swap_apply_zero : swap.apply 0 = 1 := rfl

theorem swap_apply_one : swap.apply 1 = 0 := rfl

theorem swap_apply_add_two (index : ℕ) : swap.apply (index + 2) = index + 2 := by
  simp [swap, Renaming.apply]

/-- The exchange undoes itself on indices. -/
theorem swap_apply_apply : ∀ index : ℕ, swap.apply (swap.apply index) = index
  | 0 => rfl
  | 1 => rfl
  | index + 2 => (congrArg swap.apply (swap_apply_add_two index)).trans (swap_apply_add_two index)

/-- The exchange undoes itself on terms. -/
theorem swap_involutive (cutoff : ℕ) (pattern : Pattern) :
    renameAmbientBVarsAt swap.apply cutoff (renameAmbientBVarsAt swap.apply cutoff pattern) = pattern := by
  rw [renameAmbientBVarsAt_comp, show swap.apply ∘ swap.apply = id from funext swap_apply_apply,
    renameAmbientBVarsAt_id]

/-- The exchange sends `PiOut(#0, #1)` to `PiOut(#1, #0)`. -/
theorem swap_piOut :
    renameAmbientBVarsAt swap.apply 0 (.apply "PiOut" [.bvar 0, .bvar 1]) = .apply "PiOut" [.bvar 1, .bvar 0] := by
  simp [renameAmbientBVarsAt, swap_apply_zero, swap_apply_one]

/-- **Positive: the clauses exchange the two innermost binders.** The exchange renames `PiOut(#0, #1)` to
`PiOut(#1, #0)`. -/
theorem swap_renames {R : Relations} :
    Derives R renamingProgramClauses renameRelation
      (.app (.app (numeral 0) (renamingRow swap)) (encode (.apply "PiOut" [.bvar 0, .bvar 1])))
      (encode (.apply "PiOut" [.bvar 1, .bvar 0])) :=
  (rename_iff renamingProgramClauses_renaming 0 swap _ _).mpr (by rw [swap_piOut])

/-- Under one more binder the exchange leaves `#0` and exchanges `#1` and `#2`. -/
theorem swap_under_binder :
    renameAmbientBVarsAt swap.apply 1
        (.collection .hashBag [.apply "PiOut" [.bvar 0, .bvar 1], .apply "PiOut" [.bvar 2, .bvar 0]] none) =
      .collection .hashBag [.apply "PiOut" [.bvar 0, .bvar 2], .apply "PiOut" [.bvar 1, .bvar 0]] none := by
  simp [renameAmbientBVarsAt, swap_apply_zero, swap_apply_one]

/-- **Positive: under one more binder the clauses keep its index.** At cutoff one, the exchange renames the soup
`{PiOut(#0, #1), PiOut(#2, #0)}` to `{PiOut(#0, #2), PiOut(#1, #0)}`. -/
theorem swap_renames_under_binder {R : Relations} :
    Derives R renamingProgramClauses renameRelation
      (.app (.app (numeral 1) (renamingRow swap))
        (encode (.collection .hashBag [.apply "PiOut" [.bvar 0, .bvar 1], .apply "PiOut" [.bvar 2, .bvar 0]] none)))
      (encode (.collection .hashBag [.apply "PiOut" [.bvar 0, .bvar 2], .apply "PiOut" [.bvar 1, .bvar 0]] none)) :=
  (rename_iff renamingProgramClauses_renaming 1 swap _ _).mpr (by rw [swap_under_binder])

/-- **Positive: the preimage of the exchange is one term.** The clauses derive exactly one preimage of
`PiOut(#1, #0)` under the exchange: `PiOut(#0, #1)`. -/
theorem swap_preimage {R : Relations} (w : Expr) :
    Derives R renamingProgramClauses preimageRelation
        (.app (.app (numeral 0) (renamingRow swap)) (encode (.apply "PiOut" [.bvar 1, .bvar 0]))) w ↔
      w = encode (.apply "PiOut" [.bvar 0, .bvar 1]) := by
  rw [preimage_iff renamingProgramClauses_renaming]
  constructor
  · rintro ⟨pattern, rfl, renamed⟩
    rw [← swap_involutive 0 pattern, renamed, ← swap_piOut, swap_involutive]
  · rintro rfl
    exact ⟨_, rfl, swap_piOut⟩

/-- **Negative: no term lifts to the bound index.** The clauses derive no preimage of `#0` under the shift by one
binder, so lowering by one binder fails on a term that uses the bound index. -/
theorem shift_preimage_bound_empty {R : Relations} (w : Expr) :
    ¬ Derives R renamingProgramClauses preimageRelation
      (.app (.app (numeral 0) (renamingRow (Renaming.shift 1))) (encode (.bvar 0))) w := by
  rw [preimage_iff renamingProgramClauses_renaming]
  rintro ⟨pattern, -, lifted⟩
  rw [rename_shift] at lifted
  cases pattern <;> simp [liftBVars] at lifted

/-- **Negative: the exchange moves `PiOut(#0, #1)`.** The clauses do not rename it to itself. -/
theorem swap_moves_piOut {R : Relations} :
    ¬ Derives R renamingProgramClauses renameRelation
      (.app (.app (numeral 0) (renamingRow swap)) (encode (.apply "PiOut" [.bvar 0, .bvar 1])))
      (encode (.apply "PiOut" [.bvar 0, .bvar 1])) := by
  rw [rename_iff renamingProgramClauses_renaming, swap_piOut]
  intro same
  simpa using RootRewritesOnTheStep.encode_injective same

end Mettapedia.GSLT.Compilation.Uniform.RenamingClausesControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.renamingClauses_moded
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.rename_shift
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.rename_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.renameList_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.preimage_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.preimageList_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.renamedIndex_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.preimageIndex_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.rename_shift_iff_lift
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClauses.preimage_shift_iff_lower
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClausesControls.renamingProgramClauses_renaming
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClausesControls.swap_renames
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClausesControls.swap_renames_under_binder
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClausesControls.swap_preimage
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClausesControls.shift_preimage_bound_empty
#print axioms Mettapedia.GSLT.Compilation.Uniform.RenamingClausesControls.swap_moves_piOut
