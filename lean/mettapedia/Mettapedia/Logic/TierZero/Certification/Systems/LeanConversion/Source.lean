module

public import Mettapedia.Logic.TierZero.Certification.Inclusion
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
meta import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.Languages.Lean.Spec.Check
import all Init.Data.Repr

/-! # The conversion questions read from the higher-order module -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open ProofLanguage

section Source
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../../../../metta/gslt/module/LeanConversion.module"
end Source

namespace LeanConversion
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews in
def definition : LanguageDef.Source := module_language_view% LeanConversion.language.toOption

theorem loaded : LeanConversion.language.toOption = some definition := by decide +kernel

theorem shapes : definition.rewrites.all runs = true := by decide +kernel

theorem closed_operands : definition.rewrites.all closed = true := by decide +kernel

theorem fires : definition.rewrites.all
    (fun c => c.premises.isEmpty && GeneralScopedMatch.fires c (declaration c)) = true := by
  decide +kernel

theorem instantiate {c : RewriteRule} (member : c ∈ definition.rewrites)
    (operands : String → Pattern) :
    Rewrites definition (questionTerm c operands) (answerTerm c operands) := by
  have shape := List.all_eq_true.mp fires c member
  simp only [Bool.and_eq_true, List.isEmpty_iff] at shape
  refine .here member shape.1 (answers_instance
    (ambient := (c.left.freeFvarNames.map fun n => (operands n).looseBVarRange).sum) shape.2
    fun n inside => (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr ?_)
  exact Nat.le_add_left_of_le (List.le_sum_of_mem (List.mem_map_of_mem inside))

end LeanConversion
end Mettapedia.Logic.TierZero.Certification.Systems
