module

public import Mettapedia.Languages.Lean.KernelModule.Source
public import Mettapedia.Languages.Lean.KernelModule.Value

/-! # Structural checks on both source modules -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

/-- Checking adjacent parts uses the original predicate at each
position, including the original whole-program label type. -/
private theorem halves {α} (l : List α) (p : α → Bool)
    (left : (l.take (l.length / 2)).all p = true)
    (right : (l.drop (l.length / 2)).all p = true) : l.all p = true := by
  rw [← List.take_append_drop (l.length / 2) l,List.all_append,left,right]
  rfl

theorem source_shape : rowsShapeB rows = true := by
  unfold rowsShapeB
  apply halves
  all_goals apply halves
  all_goals decide +kernel

theorem source_restricted : allRangeRestrictedBool rows = true := by
  unfold allRangeRestrictedBool
  apply halves
  all_goals apply halves
  all_goals decide +kernel

#print axioms source_shape
#print axioms source_restricted

end Mettapedia.Languages.Lean.KernelModule
