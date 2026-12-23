module

public import Mettapedia.Logic.SaturatedModels.FiniteModelReflected

/-!
# Complete 94 / 94 Lean 4 Kernel Verification of STAMP Finite Countermodels

Verifies ALL 94 finite magma countermodels from the 304-problem STAMP corpus directly
inside Lean 4's kernel via pure `decide +kernel` (zero `native_decide`, zero `sorry`,
strictly standard axioms), bound directly to the raw 2-clause equational problems (`Models`).

All 94 problems fall into 13 exact `(axiom, multiplication table)` groups (sizes 11, 21, 25),
each encoded with an `O(log k)` binary-tree lookup table (`Fin k → Fin k → Fin k`) so every
universal magma law (`checkLaw2`/`checkLaw3`) and every ground disequality (`checkDiseq0`)
evaluates cleanly inside Lean's kernel, plus kernel-checked negative controls.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Mettapedia.Validation.SaturatedModels.STAMP94FiniteTables

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.SaturatedModels.FiniteModelReflected

/-- Group 0: size 11, 2-variable law, 1 STAMP problems. -/
def row_0_0 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨2, by decide⟩ else (if y.val < 7 then ⟨9, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 9 then ⟨1, by decide⟩ else (if y.val < 10 then ⟨8, by decide⟩ else ⟨4, by decide⟩))))
def row_0_1 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨0, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨3, by decide⟩ else (if y.val < 7 then ⟨10, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 9 then ⟨2, by decide⟩ else (if y.val < 10 then ⟨9, by decide⟩ else ⟨5, by decide⟩))))
def row_0_2 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨4, by decide⟩ else (if y.val < 7 then ⟨0, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 9 then ⟨3, by decide⟩ else (if y.val < 10 then ⟨10, by decide⟩ else ⟨6, by decide⟩))))
def row_0_3 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨3, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨5, by decide⟩ else (if y.val < 7 then ⟨1, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 9 then ⟨4, by decide⟩ else (if y.val < 10 then ⟨0, by decide⟩ else ⟨7, by decide⟩))))
def row_0_4 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨4, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨7, by decide⟩ else (if y.val < 4 then ⟨3, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨6, by decide⟩ else (if y.val < 7 then ⟨2, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 9 then ⟨5, by decide⟩ else (if y.val < 10 then ⟨1, by decide⟩ else ⟨8, by decide⟩))))
def row_0_5 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨5, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨7, by decide⟩ else (if y.val < 7 then ⟨3, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 9 then ⟨6, by decide⟩ else (if y.val < 10 then ⟨2, by decide⟩ else ⟨9, by decide⟩))))
def row_0_6 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨9, by decide⟩ else (if y.val < 4 then ⟨5, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨8, by decide⟩ else (if y.val < 7 then ⟨4, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 9 then ⟨7, by decide⟩ else (if y.val < 10 then ⟨3, by decide⟩ else ⟨10, by decide⟩))))
def row_0_7 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨10, by decide⟩ else (if y.val < 4 then ⟨6, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨9, by decide⟩ else (if y.val < 7 then ⟨5, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 9 then ⟨8, by decide⟩ else (if y.val < 10 then ⟨4, by decide⟩ else ⟨0, by decide⟩))))
def row_0_8 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨10, by decide⟩ else (if y.val < 7 then ⟨6, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 9 then ⟨9, by decide⟩ else (if y.val < 10 then ⟨5, by decide⟩ else ⟨1, by decide⟩))))
def row_0_9 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨9, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨8, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨0, by decide⟩ else (if y.val < 7 then ⟨7, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 9 then ⟨10, by decide⟩ else (if y.val < 10 then ⟨6, by decide⟩ else ⟨2, by decide⟩))))
def row_0_10 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨10, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨1, by decide⟩ else (if y.val < 7 then ⟨8, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 9 then ⟨0, by decide⟩ else (if y.val < 10 then ⟨7, by decide⟩ else ⟨3, by decide⟩))))
def op_0 (x y : Fin 11) : Fin 11 := (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_0_0 y else row_0_1 y) else (if x.val < 3 then row_0_2 y else (if x.val < 4 then row_0_3 y else row_0_4 y))) else (if x.val < 8 then (if x.val < 6 then row_0_5 y else (if x.val < 7 then row_0_6 y else row_0_7 y)) else (if x.val < 9 then row_0_8 y else (if x.val < 10 then row_0_9 y else row_0_10 y))))
def axL_0 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_0 : MTerm 0 2 := (.mul (.var ⟨1, by decide⟩) (.mul (.mul (.mul (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩)) (.var ⟨1, by decide⟩)) (.var ⟨1, by decide⟩)))
theorem law_ok_0 : checkLaw2 op_0 Fin.elim0 axL_0 axR_0 = true := by decide +kernel

def cVal_1279_203 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_1279_203 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_1279_203 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))) (.const ⟨0, by decide⟩))
theorem diseq_ok_1279_203 : checkDiseq0 op_0 cVal_1279_203 goalL_1279_203 goalR_1279_203 = true := by decide +kernel
theorem models_1279_203 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_0.liftConst.toTerm, axR_0.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1279_203.toGround.toTerm, goalR_1279_203.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_0 cVal_1279_203) :=
  checkMagmaBatch2_sound op_0 axL_0 axR_0 law_ok_0 cVal_1279_203 goalL_1279_203 goalR_1279_203 diseq_ok_1279_203

/-- Group 1: size 11, 2-variable law, 1 STAMP problems. -/
def row_1_0 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨3, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨5, by decide⟩ else (if y.val < 7 then ⟨6, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 9 then ⟨8, by decide⟩ else (if y.val < 10 then ⟨9, by decide⟩ else ⟨10, by decide⟩))))
def row_1_1 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨9, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨1, by decide⟩ else (if y.val < 7 then ⟨2, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 9 then ⟨4, by decide⟩ else (if y.val < 10 then ⟨5, by decide⟩ else ⟨6, by decide⟩))))
def row_1_2 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨3, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨6, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨8, by decide⟩ else (if y.val < 7 then ⟨9, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 9 then ⟨0, by decide⟩ else (if y.val < 10 then ⟨1, by decide⟩ else ⟨2, by decide⟩))))
def row_1_3 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨10, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨4, by decide⟩ else (if y.val < 7 then ⟨5, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 9 then ⟨7, by decide⟩ else (if y.val < 10 then ⟨8, by decide⟩ else ⟨9, by decide⟩))))
def row_1_4 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨0, by decide⟩ else (if y.val < 7 then ⟨1, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 9 then ⟨3, by decide⟩ else (if y.val < 10 then ⟨4, by decide⟩ else ⟨5, by decide⟩))))
def row_1_5 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨5, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨7, by decide⟩ else (if y.val < 7 then ⟨8, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 9 then ⟨10, by decide⟩ else (if y.val < 10 then ⟨0, by decide⟩ else ⟨1, by decide⟩))))
def row_1_6 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨9, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨3, by decide⟩ else (if y.val < 7 then ⟨4, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 9 then ⟨6, by decide⟩ else (if y.val < 10 then ⟨7, by decide⟩ else ⟨8, by decide⟩))))
def row_1_7 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨5, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 3 then ⟨7, by decide⟩ else (if y.val < 4 then ⟨8, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨10, by decide⟩ else (if y.val < 7 then ⟨0, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 9 then ⟨2, by decide⟩ else (if y.val < 10 then ⟨3, by decide⟩ else ⟨4, by decide⟩))))
def row_1_8 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨6, by decide⟩ else (if y.val < 7 then ⟨7, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 9 then ⟨9, by decide⟩ else (if y.val < 10 then ⟨10, by decide⟩ else ⟨0, by decide⟩))))
def row_1_9 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 3 then ⟨10, by decide⟩ else (if y.val < 4 then ⟨0, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨2, by decide⟩ else (if y.val < 7 then ⟨3, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 9 then ⟨5, by decide⟩ else (if y.val < 10 then ⟨6, by decide⟩ else ⟨7, by decide⟩))))
def row_1_10 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨4, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨9, by decide⟩ else (if y.val < 7 then ⟨10, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 9 then ⟨1, by decide⟩ else (if y.val < 10 then ⟨2, by decide⟩ else ⟨3, by decide⟩))))
def op_1 (x y : Fin 11) : Fin 11 := (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_1_0 y else row_1_1 y) else (if x.val < 3 then row_1_2 y else (if x.val < 4 then row_1_3 y else row_1_4 y))) else (if x.val < 8 then (if x.val < 6 then row_1_5 y else (if x.val < 7 then row_1_6 y else row_1_7 y)) else (if x.val < 9 then row_1_8 y else (if x.val < 10 then row_1_9 y else row_1_10 y))))
def axL_1 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_1 : MTerm 0 2 := (.mul (.mul (.var ⟨1, by decide⟩) (.mul (.var ⟨1, by decide⟩) (.mul (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩)))) (.var ⟨1, by decide⟩))
theorem law_ok_1 : checkLaw2 op_1 Fin.elim0 axL_1 axR_1 = true := by decide +kernel

def cVal_2328_99 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_2328_99 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2328_99 : MTerm 1 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2328_99 : checkDiseq0 op_1 cVal_2328_99 goalL_2328_99 goalR_2328_99 = true := by decide +kernel
theorem models_2328_99 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_1.liftConst.toTerm, axR_1.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2328_99.toGround.toTerm, goalR_2328_99.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_1 cVal_2328_99) :=
  checkMagmaBatch2_sound op_1 axL_1 axR_1 law_ok_1 cVal_2328_99 goalL_2328_99 goalR_2328_99 diseq_ok_2328_99

/-- Group 2: size 11, 2-variable law, 1 STAMP problems. -/
def row_2_0 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨4, by decide⟩ else (if y.val < 7 then ⟨7, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 9 then ⟨2, by decide⟩ else (if y.val < 10 then ⟨5, by decide⟩ else ⟨8, by decide⟩))))
def row_2_1 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨9, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨2, by decide⟩ else (if y.val < 7 then ⟨5, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 9 then ⟨0, by decide⟩ else (if y.val < 10 then ⟨3, by decide⟩ else ⟨6, by decide⟩))))
def row_2_2 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨5, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨0, by decide⟩ else (if y.val < 7 then ⟨3, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 9 then ⟨9, by decide⟩ else (if y.val < 10 then ⟨1, by decide⟩ else ⟨4, by decide⟩))))
def row_2_3 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨5, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨3, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨9, by decide⟩ else (if y.val < 7 then ⟨1, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 9 then ⟨7, by decide⟩ else (if y.val < 10 then ⟨10, by decide⟩ else ⟨2, by decide⟩))))
def row_2_4 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨3, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 3 then ⟨9, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨7, by decide⟩ else (if y.val < 7 then ⟨10, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 9 then ⟨5, by decide⟩ else (if y.val < 10 then ⟨8, by decide⟩ else ⟨0, by decide⟩))))
def row_2_5 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 3 then ⟨7, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨5, by decide⟩ else (if y.val < 7 then ⟨8, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 9 then ⟨3, by decide⟩ else (if y.val < 10 then ⟨6, by decide⟩ else ⟨9, by decide⟩))))
def row_2_6 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨10, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨8, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨3, by decide⟩ else (if y.val < 7 then ⟨6, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 9 then ⟨1, by decide⟩ else (if y.val < 10 then ⟨4, by decide⟩ else ⟨7, by decide⟩))))
def row_2_7 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨6, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨1, by decide⟩ else (if y.val < 7 then ⟨4, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 9 then ⟨10, by decide⟩ else (if y.val < 10 then ⟨2, by decide⟩ else ⟨5, by decide⟩))))
def row_2_8 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨10, by decide⟩ else (if y.val < 7 then ⟨2, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 9 then ⟨8, by decide⟩ else (if y.val < 10 then ⟨0, by decide⟩ else ⟨3, by decide⟩))))
def row_2_9 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨4, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨10, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨8, by decide⟩ else (if y.val < 7 then ⟨0, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 9 then ⟨6, by decide⟩ else (if y.val < 10 then ⟨9, by decide⟩ else ⟨1, by decide⟩))))
def row_2_10 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨0, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨6, by decide⟩ else (if y.val < 7 then ⟨9, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 9 then ⟨4, by decide⟩ else (if y.val < 10 then ⟨7, by decide⟩ else ⟨10, by decide⟩))))
def op_2 (x y : Fin 11) : Fin 11 := (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_2_0 y else row_2_1 y) else (if x.val < 3 then row_2_2 y else (if x.val < 4 then row_2_3 y else row_2_4 y))) else (if x.val < 8 then (if x.val < 6 then row_2_5 y else (if x.val < 7 then row_2_6 y else row_2_7 y)) else (if x.val < 9 then row_2_8 y else (if x.val < 10 then row_2_9 y else row_2_10 y))))
def axL_2 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_2 : MTerm 0 2 := (.mul (.mul (.var ⟨1, by decide⟩) (.mul (.var ⟨1, by decide⟩) (.mul (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)))) (.var ⟨1, by decide⟩))
theorem law_ok_2 : checkLaw2 op_2 Fin.elim0 axL_2 axR_2 = true := by decide +kernel

def cVal_2338_3079 : Fin 2 → Fin 11 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_2338_3079 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2338_3079 : MTerm 2 0 := (.mul (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨1, by decide⟩)) (.const ⟨1, by decide⟩)) (.const ⟨1, by decide⟩))
theorem diseq_ok_2338_3079 : checkDiseq0 op_2 cVal_2338_3079 goalL_2338_3079 goalR_2338_3079 = true := by decide +kernel
theorem models_2338_3079 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_2.liftConst.toTerm, axR_2.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2338_3079.toGround.toTerm, goalR_2338_3079.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_2 cVal_2338_3079) :=
  checkMagmaBatch2_sound op_2 axL_2 axR_2 law_ok_2 cVal_2338_3079 goalL_2338_3079 goalR_2338_3079 diseq_ok_2338_3079

/-- Group 3: size 11, 2-variable law, 1 STAMP problems. -/
def row_3_0 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨6, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨10, by decide⟩ else (if y.val < 7 then ⟨1, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 9 then ⟨5, by decide⟩ else (if y.val < 10 then ⟨7, by decide⟩ else ⟨9, by decide⟩))))
def row_3_1 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨10, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨5, by decide⟩ else (if y.val < 7 then ⟨7, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 9 then ⟨0, by decide⟩ else (if y.val < 10 then ⟨2, by decide⟩ else ⟨4, by decide⟩))))
def row_3_2 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨0, by decide⟩ else (if y.val < 7 then ⟨2, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 9 then ⟨6, by decide⟩ else (if y.val < 10 then ⟨8, by decide⟩ else ⟨10, by decide⟩))))
def row_3_3 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨6, by decide⟩ else (if y.val < 7 then ⟨8, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 9 then ⟨1, by decide⟩ else (if y.val < 10 then ⟨3, by decide⟩ else ⟨5, by decide⟩))))
def row_3_4 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨8, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨1, by decide⟩ else (if y.val < 7 then ⟨3, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 9 then ⟨7, by decide⟩ else (if y.val < 10 then ⟨9, by decide⟩ else ⟨0, by decide⟩))))
def row_3_5 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨3, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨7, by decide⟩ else (if y.val < 7 then ⟨9, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 9 then ⟨2, by decide⟩ else (if y.val < 10 then ⟨4, by decide⟩ else ⟨6, by decide⟩))))
def row_3_6 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨3, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨7, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨2, by decide⟩ else (if y.val < 7 then ⟨4, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 9 then ⟨8, by decide⟩ else (if y.val < 10 then ⟨10, by decide⟩ else ⟨1, by decide⟩))))
def row_3_7 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨9, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨8, by decide⟩ else (if y.val < 7 then ⟨10, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 9 then ⟨3, by decide⟩ else (if y.val < 10 then ⟨5, by decide⟩ else ⟨7, by decide⟩))))
def row_3_8 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨4, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨3, by decide⟩ else (if y.val < 7 then ⟨5, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 9 then ⟨9, by decide⟩ else (if y.val < 10 then ⟨0, by decide⟩ else ⟨2, by decide⟩))))
def row_3_9 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨10, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨5, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨9, by decide⟩ else (if y.val < 7 then ⟨0, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 9 then ⟨4, by decide⟩ else (if y.val < 10 then ⟨6, by decide⟩ else ⟨8, by decide⟩))))
def row_3_10 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨5, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨9, by decide⟩ else (if y.val < 4 then ⟨0, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨4, by decide⟩ else (if y.val < 7 then ⟨6, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 9 then ⟨10, by decide⟩ else (if y.val < 10 then ⟨1, by decide⟩ else ⟨3, by decide⟩))))
def op_3 (x y : Fin 11) : Fin 11 := (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_3_0 y else row_3_1 y) else (if x.val < 3 then row_3_2 y else (if x.val < 4 then row_3_3 y else row_3_4 y))) else (if x.val < 8 then (if x.val < 6 then row_3_5 y else (if x.val < 7 then row_3_6 y else row_3_7 y)) else (if x.val < 9 then row_3_8 y else (if x.val < 10 then row_3_9 y else row_3_10 y))))
def axL_3 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_3 : MTerm 0 2 := (.mul (.mul (.mul (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)) (.mul (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))) (.var ⟨1, by decide⟩))
theorem law_ok_3 : checkLaw2 op_3 Fin.elim0 axL_3 axR_3 = true := by decide +kernel

def cVal_2700_2035 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_2700_2035 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2700_2035 : MTerm 1 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2700_2035 : checkDiseq0 op_3 cVal_2700_2035 goalL_2700_2035 goalR_2700_2035 = true := by decide +kernel
theorem models_2700_2035 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_3.liftConst.toTerm, axR_3.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2700_2035.toGround.toTerm, goalR_2700_2035.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_3 cVal_2700_2035) :=
  checkMagmaBatch2_sound op_3 axL_3 axR_3 law_ok_3 cVal_2700_2035 goalL_2700_2035 goalR_2700_2035 diseq_ok_2700_2035

/-- Group 4: size 11, 2-variable law, 4 STAMP problems. -/
def row_4_0 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨3, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨5, by decide⟩ else (if y.val < 7 then ⟨6, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 9 then ⟨8, by decide⟩ else (if y.val < 10 then ⟨9, by decide⟩ else ⟨10, by decide⟩))))
def row_4_1 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨5, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨7, by decide⟩ else (if y.val < 7 then ⟨8, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 9 then ⟨10, by decide⟩ else (if y.val < 10 then ⟨0, by decide⟩ else ⟨1, by decide⟩))))
def row_4_2 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨4, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨9, by decide⟩ else (if y.val < 7 then ⟨10, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 9 then ⟨1, by decide⟩ else (if y.val < 10 then ⟨2, by decide⟩ else ⟨3, by decide⟩))))
def row_4_3 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨0, by decide⟩ else (if y.val < 7 then ⟨1, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 9 then ⟨3, by decide⟩ else (if y.val < 10 then ⟨4, by decide⟩ else ⟨5, by decide⟩))))
def row_4_4 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 3 then ⟨10, by decide⟩ else (if y.val < 4 then ⟨0, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨2, by decide⟩ else (if y.val < 7 then ⟨3, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 9 then ⟨5, by decide⟩ else (if y.val < 10 then ⟨6, by decide⟩ else ⟨7, by decide⟩))))
def row_4_5 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨10, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨4, by decide⟩ else (if y.val < 7 then ⟨5, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 9 then ⟨7, by decide⟩ else (if y.val < 10 then ⟨8, by decide⟩ else ⟨9, by decide⟩))))
def row_4_6 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨6, by decide⟩ else (if y.val < 7 then ⟨7, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 9 then ⟨9, by decide⟩ else (if y.val < 10 then ⟨10, by decide⟩ else ⟨0, by decide⟩))))
def row_4_7 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨3, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨6, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨8, by decide⟩ else (if y.val < 7 then ⟨9, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 9 then ⟨0, by decide⟩ else (if y.val < 10 then ⟨1, by decide⟩ else ⟨2, by decide⟩))))
def row_4_8 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨5, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 3 then ⟨7, by decide⟩ else (if y.val < 4 then ⟨8, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨10, by decide⟩ else (if y.val < 7 then ⟨0, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 9 then ⟨2, by decide⟩ else (if y.val < 10 then ⟨3, by decide⟩ else ⟨4, by decide⟩))))
def row_4_9 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨9, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨1, by decide⟩ else (if y.val < 7 then ⟨2, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 9 then ⟨4, by decide⟩ else (if y.val < 10 then ⟨5, by decide⟩ else ⟨6, by decide⟩))))
def row_4_10 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨9, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨3, by decide⟩ else (if y.val < 7 then ⟨4, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 9 then ⟨6, by decide⟩ else (if y.val < 10 then ⟨7, by decide⟩ else ⟨8, by decide⟩))))
def op_4 (x y : Fin 11) : Fin 11 := (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_4_0 y else row_4_1 y) else (if x.val < 3 then row_4_2 y else (if x.val < 4 then row_4_3 y else row_4_4 y))) else (if x.val < 8 then (if x.val < 6 then row_4_5 y else (if x.val < 7 then row_4_6 y else row_4_7 y)) else (if x.val < 9 then row_4_8 y else (if x.val < 10 then row_4_9 y else row_4_10 y))))
def axL_4 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_4 : MTerm 0 2 := (.mul (.mul (.mul (.var ⟨1, by decide⟩) (.mul (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩))) (.var ⟨1, by decide⟩)) (.var ⟨1, by decide⟩))
theorem law_ok_4 : checkLaw2 op_4 Fin.elim0 axL_4 axR_4 = true := by decide +kernel

def cVal_2903_2035 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_2903_2035 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2903_2035 : MTerm 1 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2903_2035 : checkDiseq0 op_4 cVal_2903_2035 goalL_2903_2035 goalR_2903_2035 = true := by decide +kernel
theorem models_2903_2035 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_4.liftConst.toTerm, axR_4.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2903_2035.toGround.toTerm, goalR_2903_2035.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_4 cVal_2903_2035) :=
  checkMagmaBatch2_sound op_4 axL_4 axR_4 law_ok_4 cVal_2903_2035 goalL_2903_2035 goalR_2903_2035 diseq_ok_2903_2035

def cVal_2903_2644 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_2903_2644 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2903_2644 : MTerm 1 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))) (.const ⟨0, by decide⟩))
theorem diseq_ok_2903_2644 : checkDiseq0 op_4 cVal_2903_2644 goalL_2903_2644 goalR_2903_2644 = true := by decide +kernel
theorem models_2903_2644 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_4.liftConst.toTerm, axR_4.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2903_2644.toGround.toTerm, goalR_2903_2644.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_4 cVal_2903_2644) :=
  checkMagmaBatch2_sound op_4 axL_4 axR_4 law_ok_4 cVal_2903_2644 goalL_2903_2644 goalR_2903_2644 diseq_ok_2903_2644

def cVal_2903_411 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_2903_411 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2903_411 : MTerm 1 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))))
theorem diseq_ok_2903_411 : checkDiseq0 op_4 cVal_2903_411 goalL_2903_411 goalR_2903_411 = true := by decide +kernel
theorem models_2903_411 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_4.liftConst.toTerm, axR_4.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2903_411.toGround.toTerm, goalR_2903_411.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_4 cVal_2903_411) :=
  checkMagmaBatch2_sound op_4 axL_4 axR_4 law_ok_4 cVal_2903_411 goalL_2903_411 goalR_2903_411 diseq_ok_2903_411

def cVal_2903_99 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_2903_99 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2903_99 : MTerm 1 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2903_99 : checkDiseq0 op_4 cVal_2903_99 goalL_2903_99 goalR_2903_99 = true := by decide +kernel
theorem models_2903_99 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_4.liftConst.toTerm, axR_4.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2903_99.toGround.toTerm, goalR_2903_99.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_4 cVal_2903_99) :=
  checkMagmaBatch2_sound op_4 axL_4 axR_4 law_ok_4 cVal_2903_99 goalL_2903_99 goalR_2903_99 diseq_ok_2903_99

/-- Group 5: size 11, 2-variable law, 4 STAMP problems. -/
def row_5_0 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨6, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨10, by decide⟩ else (if y.val < 7 then ⟨1, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 9 then ⟨5, by decide⟩ else (if y.val < 10 then ⟨7, by decide⟩ else ⟨9, by decide⟩))))
def row_5_1 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨0, by decide⟩ else (if y.val < 7 then ⟨2, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 9 then ⟨6, by decide⟩ else (if y.val < 10 then ⟨8, by decide⟩ else ⟨10, by decide⟩))))
def row_5_2 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨8, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨1, by decide⟩ else (if y.val < 7 then ⟨3, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 9 then ⟨7, by decide⟩ else (if y.val < 10 then ⟨9, by decide⟩ else ⟨0, by decide⟩))))
def row_5_3 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨3, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨7, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨2, by decide⟩ else (if y.val < 7 then ⟨4, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 9 then ⟨8, by decide⟩ else (if y.val < 10 then ⟨10, by decide⟩ else ⟨1, by decide⟩))))
def row_5_4 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨4, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨3, by decide⟩ else (if y.val < 7 then ⟨5, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 9 then ⟨9, by decide⟩ else (if y.val < 10 then ⟨0, by decide⟩ else ⟨2, by decide⟩))))
def row_5_5 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨5, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨9, by decide⟩ else (if y.val < 4 then ⟨0, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨4, by decide⟩ else (if y.val < 7 then ⟨6, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 9 then ⟨10, by decide⟩ else (if y.val < 10 then ⟨1, by decide⟩ else ⟨3, by decide⟩))))
def row_5_6 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨10, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨5, by decide⟩ else (if y.val < 7 then ⟨7, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 9 then ⟨0, by decide⟩ else (if y.val < 10 then ⟨2, by decide⟩ else ⟨4, by decide⟩))))
def row_5_7 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨6, by decide⟩ else (if y.val < 7 then ⟨8, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 9 then ⟨1, by decide⟩ else (if y.val < 10 then ⟨3, by decide⟩ else ⟨5, by decide⟩))))
def row_5_8 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨3, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨7, by decide⟩ else (if y.val < 7 then ⟨9, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 9 then ⟨2, by decide⟩ else (if y.val < 10 then ⟨4, by decide⟩ else ⟨6, by decide⟩))))
def row_5_9 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨9, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨8, by decide⟩ else (if y.val < 7 then ⟨10, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 9 then ⟨3, by decide⟩ else (if y.val < 10 then ⟨5, by decide⟩ else ⟨7, by decide⟩))))
def row_5_10 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨10, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨5, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨9, by decide⟩ else (if y.val < 7 then ⟨0, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 9 then ⟨4, by decide⟩ else (if y.val < 10 then ⟨6, by decide⟩ else ⟨8, by decide⟩))))
def op_5 (x y : Fin 11) : Fin 11 := (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_5_0 y else row_5_1 y) else (if x.val < 3 then row_5_2 y else (if x.val < 4 then row_5_3 y else row_5_4 y))) else (if x.val < 8 then (if x.val < 6 then row_5_5 y else (if x.val < 7 then row_5_6 y else row_5_7 y)) else (if x.val < 9 then row_5_8 y else (if x.val < 10 then row_5_9 y else row_5_10 y))))
def axL_5 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_5 : MTerm 0 2 := (.mul (.var ⟨1, by decide⟩) (.mul (.var ⟨1, by decide⟩) (.mul (.mul (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩)) (.var ⟨1, by decide⟩))))
theorem law_ok_5 : checkLaw2 op_5 Fin.elim0 axL_5 axR_5 = true := by decide +kernel

def cVal_704_1426 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_704_1426 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_704_1426 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_704_1426 : checkDiseq0 op_5 cVal_704_1426 goalL_704_1426 goalR_704_1426 = true := by decide +kernel
theorem models_704_1426 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_5.liftConst.toTerm, axR_5.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_704_1426.toGround.toTerm, goalR_704_1426.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_5 cVal_704_1426) :=
  checkMagmaBatch2_sound op_5 axL_5 axR_5 law_ok_5 cVal_704_1426 goalL_704_1426 goalR_704_1426 diseq_ok_704_1426

def cVal_704_203 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_704_203 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_704_203 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))) (.const ⟨0, by decide⟩))
theorem diseq_ok_704_203 : checkDiseq0 op_5 cVal_704_203 goalL_704_203 goalR_704_203 = true := by decide +kernel
theorem models_704_203 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_5.liftConst.toTerm, axR_5.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_704_203.toGround.toTerm, goalR_704_203.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_5 cVal_704_203) :=
  checkMagmaBatch2_sound op_5 axL_5 axR_5 law_ok_5 cVal_704_203 goalL_704_203 goalR_704_203 diseq_ok_704_203

def cVal_704_3050 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_704_3050 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_704_3050 : MTerm 1 0 := (.mul (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩))
theorem diseq_ok_704_3050 : checkDiseq0 op_5 cVal_704_3050 goalL_704_3050 goalR_704_3050 = true := by decide +kernel
theorem models_704_3050 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_5.liftConst.toTerm, axR_5.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_704_3050.toGround.toTerm, goalR_704_3050.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_5 cVal_704_3050) :=
  checkMagmaBatch2_sound op_5 axL_5 axR_5 law_ok_5 cVal_704_3050 goalL_704_3050 goalR_704_3050 diseq_ok_704_3050

def cVal_704_817 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_704_817 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_704_817 : MTerm 1 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_704_817 : checkDiseq0 op_5 cVal_704_817 goalL_704_817 goalR_704_817 = true := by decide +kernel
theorem models_704_817 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_5.liftConst.toTerm, axR_5.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_704_817.toGround.toTerm, goalR_704_817.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_5 cVal_704_817) :=
  checkMagmaBatch2_sound op_5 axL_5 axR_5 law_ok_5 cVal_704_817 goalL_704_817 goalR_704_817 diseq_ok_704_817

/-- Group 6: size 11, 2-variable law, 2 STAMP problems. -/
def row_6_0 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨8, by decide⟩ else (if y.val < 7 then ⟨3, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 9 then ⟨4, by decide⟩ else (if y.val < 10 then ⟨10, by decide⟩ else ⟨5, by decide⟩))))
def row_6_1 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨10, by decide⟩ else (if y.val < 7 then ⟨5, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 9 then ⟨6, by decide⟩ else (if y.val < 10 then ⟨1, by decide⟩ else ⟨7, by decide⟩))))
def row_6_2 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨4, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨0, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨1, by decide⟩ else (if y.val < 7 then ⟨7, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 9 then ⟨8, by decide⟩ else (if y.val < 10 then ⟨3, by decide⟩ else ⟨9, by decide⟩))))
def row_6_3 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨7, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨3, by decide⟩ else (if y.val < 7 then ⟨9, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 9 then ⟨10, by decide⟩ else (if y.val < 10 then ⟨5, by decide⟩ else ⟨0, by decide⟩))))
def row_6_4 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨9, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨5, by decide⟩ else (if y.val < 7 then ⟨0, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 9 then ⟨1, by decide⟩ else (if y.val < 10 then ⟨7, by decide⟩ else ⟨2, by decide⟩))))
def row_6_5 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨10, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨6, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨7, by decide⟩ else (if y.val < 7 then ⟨2, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 9 then ⟨3, by decide⟩ else (if y.val < 10 then ⟨9, by decide⟩ else ⟨4, by decide⟩))))
def row_6_6 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨8, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨9, by decide⟩ else (if y.val < 7 then ⟨4, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 9 then ⟨5, by decide⟩ else (if y.val < 10 then ⟨0, by decide⟩ else ⟨6, by decide⟩))))
def row_6_7 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨3, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨0, by decide⟩ else (if y.val < 7 then ⟨6, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 9 then ⟨7, by decide⟩ else (if y.val < 10 then ⟨2, by decide⟩ else ⟨8, by decide⟩))))
def row_6_8 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨5, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨2, by decide⟩ else (if y.val < 7 then ⟨8, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 9 then ⟨9, by decide⟩ else (if y.val < 10 then ⟨4, by decide⟩ else ⟨10, by decide⟩))))
def row_6_9 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨3, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨4, by decide⟩ else (if y.val < 7 then ⟨10, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 9 then ⟨0, by decide⟩ else (if y.val < 10 then ⟨6, by decide⟩ else ⟨1, by decide⟩))))
def row_6_10 (y : Fin 11) : Fin 11 := (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨9, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 3 then ⟨10, by decide⟩ else (if y.val < 4 then ⟨5, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 8 then (if y.val < 6 then ⟨6, by decide⟩ else (if y.val < 7 then ⟨1, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 9 then ⟨2, by decide⟩ else (if y.val < 10 then ⟨8, by decide⟩ else ⟨3, by decide⟩))))
def op_6 (x y : Fin 11) : Fin 11 := (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_6_0 y else row_6_1 y) else (if x.val < 3 then row_6_2 y else (if x.val < 4 then row_6_3 y else row_6_4 y))) else (if x.val < 8 then (if x.val < 6 then row_6_5 y else (if x.val < 7 then row_6_6 y else row_6_7 y)) else (if x.val < 9 then row_6_8 y else (if x.val < 10 then row_6_9 y else row_6_10 y))))
def axL_6 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_6 : MTerm 0 2 := (.mul (.var ⟨1, by decide⟩) (.mul (.mul (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)) (.mul (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))))
theorem law_ok_6 : checkLaw2 op_6 Fin.elim0 axL_6 axR_6 = true := by decide +kernel

def cVal_907_1426 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_907_1426 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_907_1426 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_907_1426 : checkDiseq0 op_6 cVal_907_1426 goalL_907_1426 goalR_907_1426 = true := by decide +kernel
theorem models_907_1426 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_6.liftConst.toTerm, axR_6.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_907_1426.toGround.toTerm, goalR_907_1426.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_6 cVal_907_1426) :=
  checkMagmaBatch2_sound op_6 axL_6 axR_6 law_ok_6 cVal_907_1426 goalL_907_1426 goalR_907_1426 diseq_ok_907_1426

def cVal_907_614 : Fin 1 → Fin 11 := ![⟨1, by decide⟩]
def goalL_907_614 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_907_614 : MTerm 1 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩))))
theorem diseq_ok_907_614 : checkDiseq0 op_6 cVal_907_614 goalL_907_614 goalR_907_614 = true := by decide +kernel
theorem models_907_614 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_6.liftConst.toTerm, axR_6.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_907_614.toGround.toTerm, goalR_907_614.toGround.toTerm))]]
      (Fin 11) (magmaFinStruct op_6 cVal_907_614) :=
  checkMagmaBatch2_sound op_6 axL_6 axR_6 law_ok_6 cVal_907_614 goalL_907_614 goalR_907_614 diseq_ok_907_614

/-- Group 7: size 21, 3-variable law, 37 STAMP problems. -/
def row_7_0 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 3 then ⟨12, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨6, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨18, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨18, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨18, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨6, by decide⟩ else ⟨18, by decide⟩)))))
def row_7_1 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨19, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨8, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨20, by decide⟩)))))
def row_7_2 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨13, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))))
def row_7_3 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨15, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨15, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))))
def row_7_4 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 3 then ⟨12, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨6, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨9, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨6, by decide⟩ else ⟨9, by decide⟩)))))
def row_7_5 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))))
def row_7_6 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨18, by decide⟩ else ⟨13, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨18, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨19, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨18, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨18, by decide⟩)))))
def row_7_7 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨17, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨9, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨18, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨17, by decide⟩ else ⟨9, by decide⟩)))))
def row_7_8 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨15, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨15, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))))
def row_7_9 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨17, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨8, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨17, by decide⟩ else ⟨20, by decide⟩)))))
def row_7_10 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨16, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨9, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨9, by decide⟩)))))
def row_7_11 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨16, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨14, by decide⟩ else ⟨15, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨15, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨8, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨14, by decide⟩)))))
def row_7_12 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))))
def row_7_13 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨3, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨17, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨9, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨18, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨17, by decide⟩ else ⟨9, by decide⟩)))))
def row_7_14 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨6, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨8, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨6, by decide⟩ else ⟨20, by decide⟩)))))
def row_7_15 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 3 then ⟨12, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨17, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨9, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨18, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨17, by decide⟩ else ⟨9, by decide⟩)))))
def row_7_16 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨14, by decide⟩ else ⟨13, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨19, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨14, by decide⟩)))))
def row_7_17 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨18, by decide⟩ else ⟨13, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨18, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨19, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨18, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨18, by decide⟩)))))
def row_7_18 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨16, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨8, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨20, by decide⟩)))))
def row_7_19 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 3 then ⟨5, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨14, by decide⟩ else ⟨13, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨19, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨14, by decide⟩)))))
def row_7_20 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨8, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨17, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨8, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨17, by decide⟩ else ⟨20, by decide⟩)))))
def op_7 (x y : Fin 21) : Fin 21 := (if x.val < 10 then (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_7_0 y else row_7_1 y) else (if x.val < 3 then row_7_2 y else (if x.val < 4 then row_7_3 y else row_7_4 y))) else (if x.val < 7 then (if x.val < 6 then row_7_5 y else row_7_6 y) else (if x.val < 8 then row_7_7 y else (if x.val < 9 then row_7_8 y else row_7_9 y)))) else (if x.val < 15 then (if x.val < 12 then (if x.val < 11 then row_7_10 y else row_7_11 y) else (if x.val < 13 then row_7_12 y else (if x.val < 14 then row_7_13 y else row_7_14 y))) else (if x.val < 18 then (if x.val < 16 then row_7_15 y else (if x.val < 17 then row_7_16 y else row_7_17 y)) else (if x.val < 19 then row_7_18 y else (if x.val < 20 then row_7_19 y else row_7_20 y)))))
def axL_7 : MTerm 0 3 := (.var ⟨0, by decide⟩)
def axR_7 : MTerm 0 3 := (.mul (.mul (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)) (.mul (.var ⟨0, by decide⟩) (.mul (.var ⟨2, by decide⟩) (.var ⟨2, by decide⟩))))
theorem law_ok_7 : checkLaw3 op_7 Fin.elim0 axL_7 axR_7 = true := by
  unfold checkLaw3 allFin
  -- Prove each fixed-x slice (21 × 21 = 441 pairs) by kernel decide, then combine!
  have hslice : ∀ x : Fin 21, allFin 21 (fun y => allFin 21 (fun z => decide (evalMTerm op_7 Fin.elim0 ![x, y, z] axL_7 = evalMTerm op_7 Fin.elim0 ![x, y, z] axR_7))) = true := by
    intro x; fin_cases x <;> decide +kernel
  have hall : ∀ (i : ℕ) (hi : i ≤ 21), allFinAux 21 (fun x => allFin 21 (fun y => allFin 21 (fun z => decide (evalMTerm op_7 Fin.elim0 ![x, y, z] axL_7 = evalMTerm op_7 Fin.elim0 ![x, y, z] axR_7)))) i hi = true := by
    intro i; induction i with | zero => intro _; rfl | succ m ih => intro hm; simp only [allFinAux]; rw [hslice ⟨m, hm⟩, ih (Nat.le_of_succ_le hm)]; rfl
  exact hall 21 le_rfl

def cVal_1486_1427 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_1486_1427 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1427 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))))
theorem diseq_ok_1486_1427 : checkDiseq0 op_7 cVal_1486_1427 goalL_1486_1427 goalR_1486_1427 = true := by decide +kernel
theorem models_1486_1427 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1427.toGround.toTerm, goalR_1486_1427.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1427) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1427 goalL_1486_1427 goalR_1486_1427 diseq_ok_1486_1427

def cVal_1486_1428 : Fin 2 → Fin 21 := ![⟨2, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_1428 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1428 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_1486_1428 : checkDiseq0 op_7 cVal_1486_1428 goalL_1486_1428 goalR_1486_1428 = true := by decide +kernel
theorem models_1486_1428 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1428.toGround.toTerm, goalR_1486_1428.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1428) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1428 goalL_1486_1428 goalR_1486_1428 diseq_ok_1486_1428

def cVal_1486_1430 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_1486_1430 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1430 : MTerm 3 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩))))
theorem diseq_ok_1486_1430 : checkDiseq0 op_7 cVal_1486_1430 goalL_1486_1430 goalR_1486_1430 = true := by decide +kernel
theorem models_1486_1430 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1430.toGround.toTerm, goalR_1486_1430.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1430) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1430 goalL_1486_1430 goalR_1486_1430 diseq_ok_1486_1430

def cVal_1486_1479 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_1486_1479 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1479 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))))
theorem diseq_ok_1486_1479 : checkDiseq0 op_7 cVal_1486_1479 goalL_1486_1479 goalR_1486_1479 = true := by decide +kernel
theorem models_1486_1479 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1479.toGround.toTerm, goalR_1486_1479.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1479) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1479 goalL_1486_1479 goalR_1486_1479 diseq_ok_1486_1479

def cVal_1486_1480 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_1486_1480 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1480 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩))))
theorem diseq_ok_1486_1480 : checkDiseq0 op_7 cVal_1486_1480 goalL_1486_1480 goalR_1486_1480 = true := by decide +kernel
theorem models_1486_1480 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1480.toGround.toTerm, goalR_1486_1480.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1480) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1480 goalL_1486_1480 goalR_1486_1480 diseq_ok_1486_1480

def cVal_1486_1481 : Fin 2 → Fin 21 := ![⟨2, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_1481 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1481 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_1486_1481 : checkDiseq0 op_7 cVal_1486_1481 goalL_1486_1481 goalR_1486_1481 = true := by decide +kernel
theorem models_1486_1481 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1481.toGround.toTerm, goalR_1486_1481.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1481) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1481 goalL_1486_1481 goalR_1486_1481 diseq_ok_1486_1481

def cVal_1486_1483 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_1486_1483 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1483 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩))))
theorem diseq_ok_1486_1483 : checkDiseq0 op_7 cVal_1486_1483 goalL_1486_1483 goalR_1486_1483 = true := by decide +kernel
theorem models_1486_1483 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1483.toGround.toTerm, goalR_1486_1483.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1483) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1483 goalL_1486_1483 goalR_1486_1483 diseq_ok_1486_1483

def cVal_1486_1484 : Fin 3 → Fin 21 := ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_1484 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1484 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨2, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_1486_1484 : checkDiseq0 op_7 cVal_1486_1484 goalL_1486_1484 goalR_1486_1484 = true := by decide +kernel
theorem models_1486_1484 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1484.toGround.toTerm, goalR_1486_1484.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1484) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1484 goalL_1486_1484 goalR_1486_1484 diseq_ok_1486_1484

def cVal_1486_1485 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_1485 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1485 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨2, by decide⟩) (.const ⟨1, by decide⟩))))
theorem diseq_ok_1486_1485 : checkDiseq0 op_7 cVal_1486_1485 goalL_1486_1485 goalR_1486_1485 = true := by decide +kernel
theorem models_1486_1485 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1485.toGround.toTerm, goalR_1486_1485.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1485) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1485 goalL_1486_1485 goalR_1486_1485 diseq_ok_1486_1485

def cVal_1486_1487 : Fin 4 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_1486_1487 : MTerm 4 0 := (.const ⟨0, by decide⟩)
def goalR_1486_1487 : MTerm 4 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨2, by decide⟩) (.const ⟨3, by decide⟩))))
theorem diseq_ok_1486_1487 : checkDiseq0 op_7 cVal_1486_1487 goalL_1486_1487 goalR_1486_1487 = true := by decide +kernel
theorem models_1486_1487 :
    @Models (MagmaSig 4)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_1487.toGround.toTerm, goalR_1486_1487.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_1487) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_1487 goalL_1486_1487 goalR_1486_1487 diseq_ok_1486_1487

def cVal_1486_151 : Fin 1 → Fin 21 := ![⟨0, by decide⟩]
def goalL_1486_151 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_1486_151 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1486_151 : checkDiseq0 op_7 cVal_1486_151 goalL_1486_151 goalR_1486_151 = true := by decide +kernel
theorem models_1486_151 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_151.toGround.toTerm, goalR_1486_151.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_151) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_151 goalL_1486_151 goalR_1486_151 diseq_ok_1486_151

def cVal_1486_152 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_152 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_152 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_152 : checkDiseq0 op_7 cVal_1486_152 goalL_1486_152 goalR_1486_152 = true := by decide +kernel
theorem models_1486_152 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_152.toGround.toTerm, goalR_1486_152.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_152) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_152 goalL_1486_152 goalR_1486_152 diseq_ok_1486_152

def cVal_1486_166 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_166 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_166 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1486_166 : checkDiseq0 op_7 cVal_1486_166 goalL_1486_166 goalR_1486_166 = true := by decide +kernel
theorem models_1486_166 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_166.toGround.toTerm, goalR_1486_166.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_166) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_166 goalL_1486_166 goalR_1486_166 diseq_ok_1486_166

def cVal_1486_167 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_167 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_167 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_167 : checkDiseq0 op_7 cVal_1486_167 goalL_1486_167 goalR_1486_167 = true := by decide +kernel
theorem models_1486_167 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_167.toGround.toTerm, goalR_1486_167.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_167) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_167 goalL_1486_167 goalR_1486_167 diseq_ok_1486_167

def cVal_1486_168 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_168 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_168 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_1486_168 : checkDiseq0 op_7 cVal_1486_168 goalL_1486_168 goalR_1486_168 = true := by decide +kernel
theorem models_1486_168 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_168.toGround.toTerm, goalR_1486_168.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_168) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_168 goalL_1486_168 goalR_1486_168 diseq_ok_1486_168

def cVal_1486_2035 : Fin 1 → Fin 21 := ![⟨0, by decide⟩]
def goalL_1486_2035 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2035 : MTerm 1 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1486_2035 : checkDiseq0 op_7 cVal_1486_2035 goalL_1486_2035 goalR_1486_2035 = true := by decide +kernel
theorem models_1486_2035 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2035.toGround.toTerm, goalR_1486_2035.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2035) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2035 goalL_1486_2035 goalR_1486_2035 diseq_ok_1486_2035

def cVal_1486_2036 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2036 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2036 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_2036 : checkDiseq0 op_7 cVal_1486_2036 goalL_1486_2036 goalR_1486_2036 = true := by decide +kernel
theorem models_1486_2036 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2036.toGround.toTerm, goalR_1486_2036.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2036) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2036 goalL_1486_2036 goalR_1486_2036 diseq_ok_1486_2036

def cVal_1486_2050 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2050 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2050 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1486_2050 : checkDiseq0 op_7 cVal_1486_2050 goalL_1486_2050 goalR_1486_2050 = true := by decide +kernel
theorem models_1486_2050 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2050.toGround.toTerm, goalR_1486_2050.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2050) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2050 goalL_1486_2050 goalR_1486_2050 diseq_ok_1486_2050

def cVal_1486_2051 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2051 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2051 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_2051 : checkDiseq0 op_7 cVal_1486_2051 goalL_1486_2051 goalR_1486_2051 = true := by decide +kernel
theorem models_1486_2051 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2051.toGround.toTerm, goalR_1486_2051.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2051) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2051 goalL_1486_2051 goalR_1486_2051 diseq_ok_1486_2051

def cVal_1486_2052 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2052 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2052 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_1486_2052 : checkDiseq0 op_7 cVal_1486_2052 goalL_1486_2052 goalR_1486_2052 = true := by decide +kernel
theorem models_1486_2052 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2052.toGround.toTerm, goalR_1486_2052.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2052) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2052 goalL_1486_2052 goalR_1486_2052 diseq_ok_1486_2052

def cVal_1486_2087 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2087 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2087 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1486_2087 : checkDiseq0 op_7 cVal_1486_2087 goalL_1486_2087 goalR_1486_2087 = true := by decide +kernel
theorem models_1486_2087 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2087.toGround.toTerm, goalR_1486_2087.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2087) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2087 goalL_1486_2087 goalR_1486_2087 diseq_ok_1486_2087

def cVal_1486_2088 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2088 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2088 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_2088 : checkDiseq0 op_7 cVal_1486_2088 goalL_1486_2088 goalR_1486_2088 = true := by decide +kernel
theorem models_1486_2088 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2088.toGround.toTerm, goalR_1486_2088.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2088) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2088 goalL_1486_2088 goalR_1486_2088 diseq_ok_1486_2088

def cVal_1486_2089 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2089 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2089 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_1486_2089 : checkDiseq0 op_7 cVal_1486_2089 goalL_1486_2089 goalR_1486_2089 = true := by decide +kernel
theorem models_1486_2089 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2089.toGround.toTerm, goalR_1486_2089.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2089) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2089 goalL_1486_2089 goalR_1486_2089 diseq_ok_1486_2089

def cVal_1486_2124 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2124 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2124 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1486_2124 : checkDiseq0 op_7 cVal_1486_2124 goalL_1486_2124 goalR_1486_2124 = true := by decide +kernel
theorem models_1486_2124 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2124.toGround.toTerm, goalR_1486_2124.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2124) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2124 goalL_1486_2124 goalR_1486_2124 diseq_ok_1486_2124

def cVal_1486_2125 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2125 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2125 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_2125 : checkDiseq0 op_7 cVal_1486_2125 goalL_1486_2125 goalR_1486_2125 = true := by decide +kernel
theorem models_1486_2125 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2125.toGround.toTerm, goalR_1486_2125.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2125) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2125 goalL_1486_2125 goalR_1486_2125 diseq_ok_1486_2125

def cVal_1486_2126 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2126 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2126 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_1486_2126 : checkDiseq0 op_7 cVal_1486_2126 goalL_1486_2126 goalR_1486_2126 = true := by decide +kernel
theorem models_1486_2126 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2126.toGround.toTerm, goalR_1486_2126.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2126) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2126 goalL_1486_2126 goalR_1486_2126 diseq_ok_1486_2126

def cVal_1486_2161 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2161 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2161 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1486_2161 : checkDiseq0 op_7 cVal_1486_2161 goalL_1486_2161 goalR_1486_2161 = true := by decide +kernel
theorem models_1486_2161 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2161.toGround.toTerm, goalR_1486_2161.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2161) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2161 goalL_1486_2161 goalR_1486_2161 diseq_ok_1486_2161

def cVal_1486_2162 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2162 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2162 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_2162 : checkDiseq0 op_7 cVal_1486_2162 goalL_1486_2162 goalR_1486_2162 = true := by decide +kernel
theorem models_1486_2162 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2162.toGround.toTerm, goalR_1486_2162.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2162) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2162 goalL_1486_2162 goalR_1486_2162 diseq_ok_1486_2162

def cVal_1486_2163 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2163 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2163 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_1486_2163 : checkDiseq0 op_7 cVal_1486_2163 goalL_1486_2163 goalR_1486_2163 = true := by decide +kernel
theorem models_1486_2163 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2163.toGround.toTerm, goalR_1486_2163.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2163) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2163 goalL_1486_2163 goalR_1486_2163 diseq_ok_1486_2163

def cVal_1486_2164 : Fin 4 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_2164 : MTerm 4 0 := (.const ⟨0, by decide⟩)
def goalR_1486_2164 : MTerm 4 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨3, by decide⟩)))
theorem diseq_ok_1486_2164 : checkDiseq0 op_7 cVal_1486_2164 goalL_1486_2164 goalR_1486_2164 = true := by decide +kernel
theorem models_1486_2164 :
    @Models (MagmaSig 4)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_2164.toGround.toTerm, goalR_1486_2164.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_2164) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_2164 goalL_1486_2164 goalR_1486_2164 diseq_ok_1486_2164

def cVal_1486_3457 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_3457 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))
def goalR_1486_3457 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_3457 : checkDiseq0 op_7 cVal_1486_3457 goalL_1486_3457 goalR_1486_3457 = true := by decide +kernel
theorem models_1486_3457 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3457.toGround.toTerm, goalR_1486_3457.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_3457) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_3457 goalL_1486_3457 goalR_1486_3457 diseq_ok_1486_3457

def cVal_1486_3511 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_3511 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_1486_3511 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1486_3511 : checkDiseq0 op_7 cVal_1486_3511 goalL_1486_3511 goalR_1486_3511 = true := by decide +kernel
theorem models_1486_3511 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3511.toGround.toTerm, goalR_1486_3511.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_3511) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_3511 goalL_1486_3511 goalR_1486_3511 diseq_ok_1486_3511

def cVal_1486_3512 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_3512 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_1486_3512 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨1, by decide⟩)))
theorem diseq_ok_1486_3512 : checkDiseq0 op_7 cVal_1486_3512 goalL_1486_3512 goalR_1486_3512 = true := by decide +kernel
theorem models_1486_3512 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3512.toGround.toTerm, goalR_1486_3512.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_3512) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_3512 goalL_1486_3512 goalR_1486_3512 diseq_ok_1486_3512

def cVal_1486_3513 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_3513 : MTerm 3 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_1486_3513 : MTerm 3 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨2, by decide⟩)))
theorem diseq_ok_1486_3513 : checkDiseq0 op_7 cVal_1486_3513 goalL_1486_3513 goalR_1486_3513 = true := by decide +kernel
theorem models_1486_3513 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3513.toGround.toTerm, goalR_1486_3513.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_3513) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_3513 goalL_1486_3513 goalR_1486_3513 diseq_ok_1486_3513

def cVal_1486_3918 : Fin 2 → Fin 21 := ![⟨1, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_3918 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_1486_3918 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))) (.const ⟨1, by decide⟩))
theorem diseq_ok_1486_3918 : checkDiseq0 op_7 cVal_1486_3918 goalL_1486_3918 goalR_1486_3918 = true := by decide +kernel
theorem models_1486_3918 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3918.toGround.toTerm, goalR_1486_3918.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_3918) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_3918 goalL_1486_3918 goalR_1486_3918 diseq_ok_1486_3918

def cVal_1486_3955 : Fin 2 → Fin 21 := ![⟨1, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_3955 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_1486_3955 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))) (.const ⟨1, by decide⟩))
theorem diseq_ok_1486_3955 : checkDiseq0 op_7 cVal_1486_3955 goalL_1486_3955 goalR_1486_3955 = true := by decide +kernel
theorem models_1486_3955 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3955.toGround.toTerm, goalR_1486_3955.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_3955) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_3955 goalL_1486_3955 goalR_1486_3955 diseq_ok_1486_3955

def cVal_1486_3993 : Fin 3 → Fin 21 := ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_3993 : MTerm 3 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_1486_3993 : MTerm 3 0 := (.mul (.mul (.const ⟨2, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))) (.const ⟨1, by decide⟩))
theorem diseq_ok_1486_3993 : checkDiseq0 op_7 cVal_1486_3993 goalL_1486_3993 goalR_1486_3993 = true := by decide +kernel
theorem models_1486_3993 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_7.liftConst.toTerm, axR_7.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3993.toGround.toTerm, goalR_1486_3993.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_7 cVal_1486_3993) :=
  checkMagmaBatch3_sound op_7 axL_7 axR_7 law_ok_7 cVal_1486_3993 goalL_1486_3993 goalR_1486_3993 diseq_ok_1486_3993

/-- Group 8: size 21, 3-variable law, 2 STAMP problems. -/
def row_8_0 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨20, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨8, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 8 then ⟨15, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨15, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨8, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨8, by decide⟩ else ⟨0, by decide⟩)))))
def row_8_1 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨14, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨12, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨0, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨12, by decide⟩ else ⟨0, by decide⟩)))))
def row_8_2 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨0, by decide⟩ else ⟨6, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨4, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨4, by decide⟩ else ⟨0, by decide⟩)))))
def row_8_3 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨15, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨11, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨18, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨18, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨18, by decide⟩ else (if y.val < 17 then ⟨4, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨4, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_4 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 3 then ⟨17, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨17, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨17, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_5 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨14, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨15, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨15, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨4, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨4, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_6 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨10, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨11, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨9, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨10, by decide⟩ else ⟨10, by decide⟩)))))
def row_8_7 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨14, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨12, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨0, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨18, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨12, by decide⟩ else ⟨0, by decide⟩)))))
def row_8_8 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 3 then ⟨17, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨17, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨17, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_9 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨14, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨12, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨18, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨12, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_10 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 3 then ⟨20, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_11 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨8, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨11, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨17, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨9, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨18, by decide⟩ else (if y.val < 17 then ⟨8, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨8, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_12 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 3 then ⟨17, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨17, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨17, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_13 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨0, by decide⟩ else ⟨6, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 13 then ⟨18, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨18, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨18, by decide⟩ else (if y.val < 17 then ⟨4, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨4, by decide⟩ else ⟨0, by decide⟩)))))
def row_8_14 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨10, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨6, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 13 then ⟨9, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨10, by decide⟩ else ⟨10, by decide⟩)))))
def row_8_15 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨11, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨17, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨4, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨4, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_16 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨12, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨11, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨17, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨12, by decide⟩ else ⟨0, by decide⟩)))))
def row_8_17 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨10, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨6, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 13 then ⟨9, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨10, by decide⟩ else ⟨10, by decide⟩)))))
def row_8_18 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨14, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨12, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨15, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨14, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨15, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨12, by decide⟩ else ⟨10, by decide⟩)))))
def row_8_19 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 3 then ⟨20, by decide⟩ else (if y.val < 4 then ⟨7, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨20, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨17, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨19, by decide⟩)))))
def row_8_20 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨2, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨9, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨8, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨6, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 13 then ⟨9, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨8, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨8, by decide⟩ else ⟨19, by decide⟩)))))
def op_8 (x y : Fin 21) : Fin 21 := (if x.val < 10 then (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_8_0 y else row_8_1 y) else (if x.val < 3 then row_8_2 y else (if x.val < 4 then row_8_3 y else row_8_4 y))) else (if x.val < 7 then (if x.val < 6 then row_8_5 y else row_8_6 y) else (if x.val < 8 then row_8_7 y else (if x.val < 9 then row_8_8 y else row_8_9 y)))) else (if x.val < 15 then (if x.val < 12 then (if x.val < 11 then row_8_10 y else row_8_11 y) else (if x.val < 13 then row_8_12 y else (if x.val < 14 then row_8_13 y else row_8_14 y))) else (if x.val < 18 then (if x.val < 16 then row_8_15 y else (if x.val < 17 then row_8_16 y else row_8_17 y)) else (if x.val < 19 then row_8_18 y else (if x.val < 20 then row_8_19 y else row_8_20 y)))))
def axL_8 : MTerm 0 3 := (.var ⟨0, by decide⟩)
def axR_8 : MTerm 0 3 := (.mul (.mul (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)) (.mul (.var ⟨0, by decide⟩) (.mul (.var ⟨2, by decide⟩) (.var ⟨2, by decide⟩))))
theorem law_ok_8 : checkLaw3 op_8 Fin.elim0 axL_8 axR_8 = true := by
  unfold checkLaw3 allFin
  -- Prove each fixed-x slice (21 × 21 = 441 pairs) by kernel decide, then combine!
  have hslice : ∀ x : Fin 21, allFin 21 (fun y => allFin 21 (fun z => decide (evalMTerm op_8 Fin.elim0 ![x, y, z] axL_8 = evalMTerm op_8 Fin.elim0 ![x, y, z] axR_8))) = true := by
    intro x; fin_cases x <;> decide +kernel
  have hall : ∀ (i : ℕ) (hi : i ≤ 21), allFinAux 21 (fun x => allFin 21 (fun y => allFin 21 (fun z => decide (evalMTerm op_8 Fin.elim0 ![x, y, z] axL_8 = evalMTerm op_8 Fin.elim0 ![x, y, z] axR_8)))) i hi = true := by
    intro i; induction i with | zero => intro _; rfl | succ m ih => intro hm; simp only [allFinAux]; rw [hslice ⟨m, hm⟩, ih (Nat.le_of_succ_le hm)]; rfl
  exact hall 21 le_rfl

def cVal_1486_3862 : Fin 1 → Fin 21 := ![⟨0, by decide⟩]
def goalL_1486_3862 : MTerm 1 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))
def goalR_1486_3862 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))) (.const ⟨0, by decide⟩))
theorem diseq_ok_1486_3862 : checkDiseq0 op_8 cVal_1486_3862 goalL_1486_3862 goalR_1486_3862 = true := by decide +kernel
theorem models_1486_3862 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_8.liftConst.toTerm, axR_8.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3862.toGround.toTerm, goalR_1486_3862.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_8 cVal_1486_3862) :=
  checkMagmaBatch3_sound op_8 axL_8 axR_8 law_ok_8 cVal_1486_3862 goalL_1486_3862 goalR_1486_3862 diseq_ok_1486_3862

def cVal_1486_3877 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_1486_3877 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))
def goalR_1486_3877 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))) (.const ⟨0, by decide⟩))
theorem diseq_ok_1486_3877 : checkDiseq0 op_8 cVal_1486_3877 goalL_1486_3877 goalR_1486_3877 = true := by decide +kernel
theorem models_1486_3877 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_8.liftConst.toTerm, axR_8.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1486_3877.toGround.toTerm, goalR_1486_3877.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_8 cVal_1486_3877) :=
  checkMagmaBatch3_sound op_8 axL_8 axR_8 law_ok_8 cVal_1486_3877 goalL_1486_3877 goalR_1486_3877 diseq_ok_1486_3877

/-- Group 9: size 21, 3-variable law, 37 STAMP problems. -/
def row_9_0 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨2, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨2, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨1, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨2, by decide⟩ else (if y.val < 17 then ⟨1, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 19 then ⟨1, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))))
def row_9_1 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨12, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨12, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨2, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 8 then ⟨3, by decide⟩ else (if y.val < 9 then ⟨2, by decide⟩ else ⟨8, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨3, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨2, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨12, by decide⟩ else (if y.val < 17 then ⟨5, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 19 then ⟨8, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨8, by decide⟩)))))
def row_9_2 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨12, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨12, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨2, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 8 then ⟨3, by decide⟩ else (if y.val < 9 then ⟨2, by decide⟩ else ⟨8, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨3, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨2, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨12, by decide⟩ else (if y.val < 17 then ⟨5, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 19 then ⟨8, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨8, by decide⟩)))))
def row_9_3 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨13, by decide⟩ else (if y.val < 4 then ⟨10, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨7, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨7, by decide⟩ else (if y.val < 9 then ⟨7, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨10, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨7, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨13, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨10, by decide⟩ else (if y.val < 20 then ⟨13, by decide⟩ else ⟨10, by decide⟩)))))
def row_9_4 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨13, by decide⟩ else (if y.val < 4 then ⟨15, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨7, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨4, by decide⟩ else (if y.val < 9 then ⟨15, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨4, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨10, by decide⟩ else (if y.val < 20 then ⟨13, by decide⟩ else ⟨10, by decide⟩)))))
def row_9_5 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨11, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 8 then ⟨17, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨16, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨11, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨17, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 19 then ⟨16, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨17, by decide⟩)))))
def row_9_6 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨14, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨14, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨14, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨4, by decide⟩ else (if y.val < 9 then ⟨0, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨4, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨14, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨14, by decide⟩ else ⟨0, by decide⟩)))))
def row_9_7 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨12, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨12, by decide⟩ else ⟨12, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨5, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 8 then ⟨5, by decide⟩ else (if y.val < 9 then ⟨12, by decide⟩ else ⟨0, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨5, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨12, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨12, by decide⟩ else (if y.val < 17 then ⟨5, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨5, by decide⟩)))))
def row_9_8 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨18, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨1, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨9, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨9, by decide⟩ else (if y.val < 17 then ⟨14, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 19 then ⟨20, by decide⟩ else (if y.val < 20 then ⟨14, by decide⟩ else ⟨20, by decide⟩)))))
def row_9_9 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨13, by decide⟩ else (if y.val < 4 then ⟨15, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨7, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨4, by decide⟩ else (if y.val < 9 then ⟨15, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨4, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨10, by decide⟩ else (if y.val < 20 then ⟨13, by decide⟩ else ⟨10, by decide⟩)))))
def row_9_10 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨18, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨1, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨9, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨9, by decide⟩ else (if y.val < 17 then ⟨14, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 19 then ⟨20, by decide⟩ else (if y.val < 20 then ⟨14, by decide⟩ else ⟨20, by decide⟩)))))
def row_9_11 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨12, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨12, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨2, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 8 then ⟨3, by decide⟩ else (if y.val < 9 then ⟨2, by decide⟩ else ⟨8, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨3, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 13 then ⟨2, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨12, by decide⟩ else (if y.val < 17 then ⟨5, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 19 then ⟨8, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨8, by decide⟩)))))
def row_9_12 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨15, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨0, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨4, by decide⟩ else (if y.val < 9 then ⟨15, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨4, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨4, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 19 then ⟨4, by decide⟩ else (if y.val < 20 then ⟨4, by decide⟩ else ⟨4, by decide⟩)))))
def row_9_13 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 3 then ⟨2, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨2, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 8 then ⟨17, by decide⟩ else (if y.val < 9 then ⟨2, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨16, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨2, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨17, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 19 then ⟨16, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨17, by decide⟩)))))
def row_9_14 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨19, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨11, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 8 then ⟨16, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨19, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨16, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨11, by decide⟩ else (if y.val < 14 then ⟨11, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 19 then ⟨16, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨19, by decide⟩)))))
def row_9_15 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨11, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨11, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 8 then ⟨3, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨8, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨3, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨11, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨3, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 19 then ⟨8, by decide⟩ else (if y.val < 20 then ⟨3, by decide⟩ else ⟨8, by decide⟩)))))
def row_9_16 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨18, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 3 then ⟨11, by decide⟩ else (if y.val < 4 then ⟨11, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 8 then ⟨18, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨10, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨11, by decide⟩ else (if y.val < 14 then ⟨18, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨18, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 19 then ⟨10, by decide⟩ else (if y.val < 20 then ⟨11, by decide⟩ else ⟨10, by decide⟩)))))
def row_9_17 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 3 then ⟨13, by decide⟩ else (if y.val < 4 then ⟨15, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨7, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨15, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨9, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨9, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 19 then ⟨20, by decide⟩ else (if y.val < 20 then ⟨13, by decide⟩ else ⟨20, by decide⟩)))))
def row_9_18 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨6, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨17, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 8 then ⟨17, by decide⟩ else (if y.val < 9 then ⟨0, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨17, by decide⟩) else (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨17, by decide⟩ else (if y.val < 17 then ⟨6, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨0, by decide⟩ else ⟨17, by decide⟩)))))
def row_9_19 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨1, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 8 then ⟨17, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨16, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨17, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 19 then ⟨16, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨17, by decide⟩)))))
def row_9_20 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨18, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨1, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨9, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨9, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨9, by decide⟩ else (if y.val < 17 then ⟨14, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 19 then ⟨20, by decide⟩ else (if y.val < 20 then ⟨14, by decide⟩ else ⟨20, by decide⟩)))))
def op_9 (x y : Fin 21) : Fin 21 := (if x.val < 10 then (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_9_0 y else row_9_1 y) else (if x.val < 3 then row_9_2 y else (if x.val < 4 then row_9_3 y else row_9_4 y))) else (if x.val < 7 then (if x.val < 6 then row_9_5 y else row_9_6 y) else (if x.val < 8 then row_9_7 y else (if x.val < 9 then row_9_8 y else row_9_9 y)))) else (if x.val < 15 then (if x.val < 12 then (if x.val < 11 then row_9_10 y else row_9_11 y) else (if x.val < 13 then row_9_12 y else (if x.val < 14 then row_9_13 y else row_9_14 y))) else (if x.val < 18 then (if x.val < 16 then row_9_15 y else (if x.val < 17 then row_9_16 y else row_9_17 y)) else (if x.val < 19 then row_9_18 y else (if x.val < 20 then row_9_19 y else row_9_20 y)))))
def axL_9 : MTerm 0 3 := (.var ⟨0, by decide⟩)
def axR_9 : MTerm 0 3 := (.mul (.mul (.mul (.var ⟨1, by decide⟩) (.var ⟨1, by decide⟩)) (.var ⟨0, by decide⟩)) (.mul (.var ⟨0, by decide⟩) (.var ⟨2, by decide⟩)))
theorem law_ok_9 : checkLaw3 op_9 Fin.elim0 axL_9 axR_9 = true := by
  unfold checkLaw3 allFin
  -- Prove each fixed-x slice (21 × 21 = 441 pairs) by kernel decide, then combine!
  have hslice : ∀ x : Fin 21, allFin 21 (fun y => allFin 21 (fun z => decide (evalMTerm op_9 Fin.elim0 ![x, y, z] axL_9 = evalMTerm op_9 Fin.elim0 ![x, y, z] axR_9))) = true := by
    intro x; fin_cases x <;> decide +kernel
  have hall : ∀ (i : ℕ) (hi : i ≤ 21), allFinAux 21 (fun x => allFin 21 (fun y => allFin 21 (fun z => decide (evalMTerm op_9 Fin.elim0 ![x, y, z] axL_9 = evalMTerm op_9 Fin.elim0 ![x, y, z] axR_9)))) i hi = true := by
    intro i; induction i with | zero => intro _; rfl | succ m ih => intro hm; simp only [allFinAux]; rw [hslice ⟨m, hm⟩, ih (Nat.le_of_succ_le hm)]; rfl
  exact hall 21 le_rfl

def cVal_2126_1426 : Fin 1 → Fin 21 := ![⟨0, by decide⟩]
def goalL_2126_1426 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1426 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_2126_1426 : checkDiseq0 op_9 cVal_2126_1426 goalL_2126_1426 goalR_2126_1426 = true := by decide +kernel
theorem models_2126_1426 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1426.toGround.toTerm, goalR_2126_1426.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1426) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1426 goalL_2126_1426 goalR_2126_1426 diseq_ok_2126_1426

def cVal_2126_1427 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1427 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1427 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))))
theorem diseq_ok_2126_1427 : checkDiseq0 op_9 cVal_2126_1427 goalL_2126_1427 goalR_2126_1427 = true := by decide +kernel
theorem models_2126_1427 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1427.toGround.toTerm, goalR_2126_1427.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1427) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1427 goalL_2126_1427 goalR_2126_1427 diseq_ok_2126_1427

def cVal_2126_1428 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1428 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1428 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_2126_1428 : checkDiseq0 op_9 cVal_2126_1428 goalL_2126_1428 goalR_2126_1428 = true := by decide +kernel
theorem models_2126_1428 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1428.toGround.toTerm, goalR_2126_1428.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1428) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1428 goalL_2126_1428 goalR_2126_1428 diseq_ok_2126_1428

def cVal_2126_1429 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1429 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1429 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨1, by decide⟩))))
theorem diseq_ok_2126_1429 : checkDiseq0 op_9 cVal_2126_1429 goalL_2126_1429 goalR_2126_1429 = true := by decide +kernel
theorem models_2126_1429 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1429.toGround.toTerm, goalR_2126_1429.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1429) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1429 goalL_2126_1429 goalR_2126_1429 diseq_ok_2126_1429

def cVal_2126_1430 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1430 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1430 : MTerm 3 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩))))
theorem diseq_ok_2126_1430 : checkDiseq0 op_9 cVal_2126_1430 goalL_2126_1430 goalR_2126_1430 = true := by decide +kernel
theorem models_2126_1430 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1430.toGround.toTerm, goalR_2126_1430.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1430) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1430 goalL_2126_1430 goalR_2126_1430 diseq_ok_2126_1430

def cVal_2126_1478 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1478 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1478 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_2126_1478 : checkDiseq0 op_9 cVal_2126_1478 goalL_2126_1478 goalR_2126_1478 = true := by decide +kernel
theorem models_2126_1478 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1478.toGround.toTerm, goalR_2126_1478.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1478) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1478 goalL_2126_1478 goalR_2126_1478 diseq_ok_2126_1478

def cVal_2126_1479 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1479 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1479 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))))
theorem diseq_ok_2126_1479 : checkDiseq0 op_9 cVal_2126_1479 goalL_2126_1479 goalR_2126_1479 = true := by decide +kernel
theorem models_2126_1479 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1479.toGround.toTerm, goalR_2126_1479.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1479) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1479 goalL_2126_1479 goalR_2126_1479 diseq_ok_2126_1479

def cVal_2126_1480 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1480 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1480 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩))))
theorem diseq_ok_2126_1480 : checkDiseq0 op_9 cVal_2126_1480 goalL_2126_1480 goalR_2126_1480 = true := by decide +kernel
theorem models_2126_1480 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1480.toGround.toTerm, goalR_2126_1480.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1480) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1480 goalL_2126_1480 goalR_2126_1480 diseq_ok_2126_1480

def cVal_2126_1481 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1481 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1481 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_2126_1481 : checkDiseq0 op_9 cVal_2126_1481 goalL_2126_1481 goalR_2126_1481 = true := by decide +kernel
theorem models_2126_1481 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1481.toGround.toTerm, goalR_2126_1481.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1481) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1481 goalL_2126_1481 goalR_2126_1481 diseq_ok_2126_1481

def cVal_2126_1482 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1482 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1482 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨1, by decide⟩))))
theorem diseq_ok_2126_1482 : checkDiseq0 op_9 cVal_2126_1482 goalL_2126_1482 goalR_2126_1482 = true := by decide +kernel
theorem models_2126_1482 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1482.toGround.toTerm, goalR_2126_1482.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1482) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1482 goalL_2126_1482 goalR_2126_1482 diseq_ok_2126_1482

def cVal_2126_1483 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1483 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1483 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩))))
theorem diseq_ok_2126_1483 : checkDiseq0 op_9 cVal_2126_1483 goalL_2126_1483 goalR_2126_1483 = true := by decide +kernel
theorem models_2126_1483 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1483.toGround.toTerm, goalR_2126_1483.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1483) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1483 goalL_2126_1483 goalR_2126_1483 diseq_ok_2126_1483

def cVal_2126_1484 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1484 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1484 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨2, by decide⟩) (.const ⟨0, by decide⟩))))
theorem diseq_ok_2126_1484 : checkDiseq0 op_9 cVal_2126_1484 goalL_2126_1484 goalR_2126_1484 = true := by decide +kernel
theorem models_2126_1484 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1484.toGround.toTerm, goalR_2126_1484.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1484) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1484 goalL_2126_1484 goalR_2126_1484 diseq_ok_2126_1484

def cVal_2126_1485 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1485 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1485 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨2, by decide⟩) (.const ⟨1, by decide⟩))))
theorem diseq_ok_2126_1485 : checkDiseq0 op_9 cVal_2126_1485 goalL_2126_1485 goalR_2126_1485 = true := by decide +kernel
theorem models_2126_1485 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1485.toGround.toTerm, goalR_2126_1485.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1485) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1485 goalL_2126_1485 goalR_2126_1485 diseq_ok_2126_1485

def cVal_2126_1486 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1486 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1486 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨2, by decide⟩) (.const ⟨2, by decide⟩))))
theorem diseq_ok_2126_1486 : checkDiseq0 op_9 cVal_2126_1486 goalL_2126_1486 goalR_2126_1486 = true := by decide +kernel
theorem models_2126_1486 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1486.toGround.toTerm, goalR_2126_1486.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1486) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1486 goalL_2126_1486 goalR_2126_1486 diseq_ok_2126_1486

def cVal_2126_1487 : Fin 4 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_1487 : MTerm 4 0 := (.const ⟨0, by decide⟩)
def goalR_2126_1487 : MTerm 4 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨2, by decide⟩) (.const ⟨3, by decide⟩))))
theorem diseq_ok_2126_1487 : checkDiseq0 op_9 cVal_2126_1487 goalL_2126_1487 goalR_2126_1487 = true := by decide +kernel
theorem models_2126_1487 :
    @Models (MagmaSig 4)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_1487.toGround.toTerm, goalR_2126_1487.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_1487) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_1487 goalL_2126_1487 goalR_2126_1487 diseq_ok_2126_1487

def cVal_2126_151 : Fin 1 → Fin 21 := ![⟨0, by decide⟩]
def goalL_2126_151 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2126_151 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2126_151 : checkDiseq0 op_9 cVal_2126_151 goalL_2126_151 goalR_2126_151 = true := by decide +kernel
theorem models_2126_151 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_151.toGround.toTerm, goalR_2126_151.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_151) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_151 goalL_2126_151 goalR_2126_151 diseq_ok_2126_151

def cVal_2126_152 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_152 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_152 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_2126_152 : checkDiseq0 op_9 cVal_2126_152 goalL_2126_152 goalR_2126_152 = true := by decide +kernel
theorem models_2126_152 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_152.toGround.toTerm, goalR_2126_152.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_152) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_152 goalL_2126_152 goalR_2126_152 diseq_ok_2126_152

def cVal_2126_166 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_166 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_166 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2126_166 : checkDiseq0 op_9 cVal_2126_166 goalL_2126_166 goalR_2126_166 = true := by decide +kernel
theorem models_2126_166 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_166.toGround.toTerm, goalR_2126_166.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_166) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_166 goalL_2126_166 goalR_2126_166 diseq_ok_2126_166

def cVal_2126_167 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_167 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_167 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_2126_167 : checkDiseq0 op_9 cVal_2126_167 goalL_2126_167 goalR_2126_167 = true := by decide +kernel
theorem models_2126_167 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_167.toGround.toTerm, goalR_2126_167.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_167) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_167 goalL_2126_167 goalR_2126_167 diseq_ok_2126_167

def cVal_2126_168 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_168 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_168 : MTerm 3 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_2126_168 : checkDiseq0 op_9 cVal_2126_168 goalL_2126_168 goalR_2126_168 = true := by decide +kernel
theorem models_2126_168 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_168.toGround.toTerm, goalR_2126_168.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_168) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_168 goalL_2126_168 goalR_2126_168 diseq_ok_2126_168

def cVal_2126_2050 : Fin 2 → Fin 21 := ![⟨2, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_2050 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2050 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2126_2050 : checkDiseq0 op_9 cVal_2126_2050 goalL_2126_2050 goalR_2126_2050 = true := by decide +kernel
theorem models_2126_2050 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2050.toGround.toTerm, goalR_2126_2050.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2050) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2050 goalL_2126_2050 goalR_2126_2050 diseq_ok_2126_2050

def cVal_2126_2051 : Fin 2 → Fin 21 := ![⟨2, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_2051 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2051 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_2126_2051 : checkDiseq0 op_9 cVal_2126_2051 goalL_2126_2051 goalR_2126_2051 = true := by decide +kernel
theorem models_2126_2051 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2051.toGround.toTerm, goalR_2126_2051.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2051) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2051 goalL_2126_2051 goalR_2126_2051 diseq_ok_2126_2051

def cVal_2126_2052 : Fin 3 → Fin 21 := ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_2052 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2052 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_2126_2052 : checkDiseq0 op_9 cVal_2126_2052 goalL_2126_2052 goalR_2126_2052 = true := by decide +kernel
theorem models_2126_2052 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2052.toGround.toTerm, goalR_2126_2052.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2052) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2052 goalL_2126_2052 goalR_2126_2052 diseq_ok_2126_2052

def cVal_2126_2087 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_2126_2087 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2087 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2126_2087 : checkDiseq0 op_9 cVal_2126_2087 goalL_2126_2087 goalR_2126_2087 = true := by decide +kernel
theorem models_2126_2087 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2087.toGround.toTerm, goalR_2126_2087.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2087) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2087 goalL_2126_2087 goalR_2126_2087 diseq_ok_2126_2087

def cVal_2126_2088 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_2126_2088 : MTerm 2 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2088 : MTerm 2 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_2126_2088 : checkDiseq0 op_9 cVal_2126_2088 goalL_2126_2088 goalR_2126_2088 = true := by decide +kernel
theorem models_2126_2088 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2088.toGround.toTerm, goalR_2126_2088.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2088) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2088 goalL_2126_2088 goalR_2126_2088 diseq_ok_2126_2088

def cVal_2126_2089 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_2089 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2089 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_2126_2089 : checkDiseq0 op_9 cVal_2126_2089 goalL_2126_2089 goalR_2126_2089 = true := by decide +kernel
theorem models_2126_2089 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2089.toGround.toTerm, goalR_2126_2089.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2089) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2089 goalL_2126_2089 goalR_2126_2089 diseq_ok_2126_2089

def cVal_2126_2161 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_2161 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2161 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2126_2161 : checkDiseq0 op_9 cVal_2126_2161 goalL_2126_2161 goalR_2126_2161 = true := by decide +kernel
theorem models_2126_2161 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2161.toGround.toTerm, goalR_2126_2161.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2161) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2161 goalL_2126_2161 goalR_2126_2161 diseq_ok_2126_2161

def cVal_2126_2162 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_2162 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2162 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)))
theorem diseq_ok_2126_2162 : checkDiseq0 op_9 cVal_2126_2162 goalL_2126_2162 goalR_2126_2162 = true := by decide +kernel
theorem models_2126_2162 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2162.toGround.toTerm, goalR_2126_2162.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2162) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2162 goalL_2126_2162 goalR_2126_2162 diseq_ok_2126_2162

def cVal_2126_2163 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_2163 : MTerm 3 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2163 : MTerm 3 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨2, by decide⟩)))
theorem diseq_ok_2126_2163 : checkDiseq0 op_9 cVal_2126_2163 goalL_2126_2163 goalR_2126_2163 = true := by decide +kernel
theorem models_2126_2163 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2163.toGround.toTerm, goalR_2126_2163.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2163) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2163 goalL_2126_2163 goalR_2126_2163 diseq_ok_2126_2163

def cVal_2126_2164 : Fin 4 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_2164 : MTerm 4 0 := (.const ⟨0, by decide⟩)
def goalR_2126_2164 : MTerm 4 0 := (.mul (.mul (.mul (.const ⟨1, by decide⟩) (.const ⟨2, by decide⟩)) (.const ⟨0, by decide⟩)) (.mul (.const ⟨0, by decide⟩) (.const ⟨3, by decide⟩)))
theorem diseq_ok_2126_2164 : checkDiseq0 op_9 cVal_2126_2164 goalL_2126_2164 goalR_2126_2164 = true := by decide +kernel
theorem models_2126_2164 :
    @Models (MagmaSig 4)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_2164.toGround.toTerm, goalR_2126_2164.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_2164) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_2164 goalL_2126_2164 goalR_2126_2164 diseq_ok_2126_2164

def cVal_2126_3511 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_2126_3511 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_2126_3511 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2126_3511 : checkDiseq0 op_9 cVal_2126_3511 goalL_2126_3511 goalR_2126_3511 = true := by decide +kernel
theorem models_2126_3511 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3511.toGround.toTerm, goalR_2126_3511.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_3511) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_3511 goalL_2126_3511 goalR_2126_3511 diseq_ok_2126_3511

def cVal_2126_3512 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩]
def goalL_2126_3512 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_2126_3512 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨1, by decide⟩)))
theorem diseq_ok_2126_3512 : checkDiseq0 op_9 cVal_2126_3512 goalL_2126_3512 goalR_2126_3512 = true := by decide +kernel
theorem models_2126_3512 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3512.toGround.toTerm, goalR_2126_3512.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_3512) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_3512 goalL_2126_3512 goalR_2126_3512 diseq_ok_2126_3512

def cVal_2126_3513 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_3513 : MTerm 3 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_2126_3513 : MTerm 3 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩)) (.const ⟨2, by decide⟩)))
theorem diseq_ok_2126_3513 : checkDiseq0 op_9 cVal_2126_3513 goalL_2126_3513 goalR_2126_3513 = true := by decide +kernel
theorem models_2126_3513 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3513.toGround.toTerm, goalR_2126_3513.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_3513) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_3513 goalL_2126_3513 goalR_2126_3513 diseq_ok_2126_3513

def cVal_2126_3877 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_3877 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))
def goalR_2126_3877 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))) (.const ⟨0, by decide⟩))
theorem diseq_ok_2126_3877 : checkDiseq0 op_9 cVal_2126_3877 goalL_2126_3877 goalR_2126_3877 = true := by decide +kernel
theorem models_2126_3877 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3877.toGround.toTerm, goalR_2126_3877.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_3877) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_3877 goalL_2126_3877 goalR_2126_3877 diseq_ok_2126_3877

def cVal_2126_3918 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_3918 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_2126_3918 : MTerm 2 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))) (.const ⟨1, by decide⟩))
theorem diseq_ok_2126_3918 : checkDiseq0 op_9 cVal_2126_3918 goalL_2126_3918 goalR_2126_3918 = true := by decide +kernel
theorem models_2126_3918 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3918.toGround.toTerm, goalR_2126_3918.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_3918) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_3918 goalL_2126_3918 goalR_2126_3918 diseq_ok_2126_3918

def cVal_2126_3955 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_3955 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_2126_3955 : MTerm 2 0 := (.mul (.mul (.const ⟨1, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))) (.const ⟨1, by decide⟩))
theorem diseq_ok_2126_3955 : checkDiseq0 op_9 cVal_2126_3955 goalL_2126_3955 goalR_2126_3955 = true := by decide +kernel
theorem models_2126_3955 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3955.toGround.toTerm, goalR_2126_3955.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_3955) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_3955 goalL_2126_3955 goalR_2126_3955 diseq_ok_2126_3955

def cVal_2126_3993 : Fin 3 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_3993 : MTerm 3 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))
def goalR_2126_3993 : MTerm 3 0 := (.mul (.mul (.const ⟨2, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨1, by decide⟩))) (.const ⟨1, by decide⟩))
theorem diseq_ok_2126_3993 : checkDiseq0 op_9 cVal_2126_3993 goalL_2126_3993 goalR_2126_3993 = true := by decide +kernel
theorem models_2126_3993 :
    @Models (MagmaSig 3)
      [[Lit.pos (.inr (axL_9.liftConst.toTerm, axR_9.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3993.toGround.toTerm, goalR_2126_3993.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_9 cVal_2126_3993) :=
  checkMagmaBatch3_sound op_9 axL_9 axR_9 law_ok_9 cVal_2126_3993 goalL_2126_3993 goalR_2126_3993 diseq_ok_2126_3993

/-- Group 10: size 21, 3-variable law, 2 STAMP problems. -/
def row_10_0 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨2, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨2, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 8 then ⟨2, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨1, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 13 then ⟨2, by decide⟩ else (if y.val < 14 then ⟨1, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨2, by decide⟩ else (if y.val < 17 then ⟨2, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 19 then ⟨2, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨2, by decide⟩)))))
def row_10_1 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨18, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨7, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨1, by decide⟩ else (if y.val < 9 then ⟨16, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨16, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨18, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨7, by decide⟩ else (if y.val < 17 then ⟨1, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 19 then ⟨1, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨2, by decide⟩)))))
def row_10_2 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨20, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨11, by decide⟩ else ⟨17, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨14, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 8 then ⟨14, by decide⟩ else (if y.val < 9 then ⟨17, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨17, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 19 then ⟨14, by decide⟩ else (if y.val < 20 then ⟨20, by decide⟩ else ⟨6, by decide⟩)))))
def row_10_3 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨1, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨7, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 8 then ⟨1, by decide⟩ else (if y.val < 9 then ⟨1, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨7, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨1, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨7, by decide⟩ else (if y.val < 17 then ⟨1, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨1, by decide⟩ else (if y.val < 20 then ⟨7, by decide⟩ else ⟨9, by decide⟩)))))
def row_10_4 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨15, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨13, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨15, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨3, by decide⟩ else (if y.val < 9 then ⟨5, by decide⟩ else ⟨3, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨5, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨5, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨13, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 19 then ⟨15, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨2, by decide⟩)))))
def row_10_5 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨19, by decide⟩ else ⟨12, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨19, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨19, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 19 then ⟨12, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨8, by decide⟩)))))
def row_10_6 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨20, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 3 then ⟨13, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨17, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨14, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨14, by decide⟩ else (if y.val < 9 then ⟨17, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨17, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨13, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 19 then ⟨14, by decide⟩ else (if y.val < 20 then ⟨20, by decide⟩ else ⟨2, by decide⟩)))))
def row_10_7 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨15, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨15, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨15, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 8 then ⟨9, by decide⟩ else (if y.val < 9 then ⟨5, by decide⟩ else ⟨0, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨5, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 13 then ⟨5, by decide⟩ else (if y.val < 14 then ⟨9, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨5, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨15, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨9, by decide⟩)))))
def row_10_8 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨20, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨11, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨11, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨11, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨11, by decide⟩ else (if y.val < 14 then ⟨0, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 19 then ⟨11, by decide⟩ else (if y.val < 20 then ⟨20, by decide⟩ else ⟨11, by decide⟩)))))
def row_10_9 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨20, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨11, by decide⟩ else ⟨17, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨14, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 8 then ⟨14, by decide⟩ else (if y.val < 9 then ⟨17, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨20, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨17, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 19 then ⟨14, by decide⟩ else (if y.val < 20 then ⟨20, by decide⟩ else ⟨6, by decide⟩)))))
def row_10_10 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨6, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨14, by decide⟩ else ⟨17, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨14, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 8 then ⟨14, by decide⟩ else (if y.val < 9 then ⟨17, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨6, by decide⟩ else ⟨17, by decide⟩) else (if y.val < 13 then ⟨17, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨17, by decide⟩ else (if y.val < 17 then ⟨17, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 19 then ⟨14, by decide⟩ else (if y.val < 20 then ⟨17, by decide⟩ else ⟨6, by decide⟩)))))
def row_10_11 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨15, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨6, by decide⟩ else (if y.val < 4 then ⟨11, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨15, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 8 then ⟨3, by decide⟩ else (if y.val < 9 then ⟨16, by decide⟩ else ⟨3, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨16, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 19 then ⟨15, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨6, by decide⟩)))))
def row_10_12 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨18, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨7, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 8 then ⟨1, by decide⟩ else (if y.val < 9 then ⟨16, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨16, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨18, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨7, by decide⟩ else (if y.val < 17 then ⟨1, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨1, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨9, by decide⟩)))))
def row_10_13 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨15, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨13, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨15, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 8 then ⟨3, by decide⟩ else (if y.val < 9 then ⟨16, by decide⟩ else ⟨3, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨16, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨13, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 19 then ⟨15, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨2, by decide⟩)))))
def row_10_14 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨7, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 3 then ⟨1, by decide⟩ else (if y.val < 4 then ⟨18, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨7, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 8 then ⟨1, by decide⟩ else (if y.val < 9 then ⟨5, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨5, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 13 then ⟨5, by decide⟩ else (if y.val < 14 then ⟨18, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨7, by decide⟩ else (if y.val < 17 then ⟨1, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 19 then ⟨1, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨9, by decide⟩)))))
def row_10_15 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨18, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨5, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 8 then ⟨18, by decide⟩ else (if y.val < 9 then ⟨5, by decide⟩ else ⟨18, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨5, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 13 then ⟨5, by decide⟩ else (if y.val < 14 then ⟨18, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨0, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨5, by decide⟩)))))
def row_10_16 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨19, by decide⟩ else ⟨12, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨19, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨19, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 19 then ⟨12, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨8, by decide⟩)))))
def row_10_17 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨8, by decide⟩ else ⟨12, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨8, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 19 then ⟨12, by decide⟩ else (if y.val < 20 then ⟨12, by decide⟩ else ⟨8, by decide⟩)))))
def row_10_18 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨3, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 3 then ⟨13, by decide⟩ else (if y.val < 4 then ⟨13, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨3, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 8 then ⟨3, by decide⟩ else (if y.val < 9 then ⟨13, by decide⟩ else ⟨3, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨3, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 13 then ⟨3, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨13, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨3, by decide⟩ else ⟨3, by decide⟩)))))
def row_10_19 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨8, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 3 then ⟨4, by decide⟩ else (if y.val < 4 then ⟨4, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨4, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 8 then ⟨12, by decide⟩ else (if y.val < 9 then ⟨19, by decide⟩ else ⟨12, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨19, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 13 then ⟨19, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 19 then ⟨12, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨8, by decide⟩)))))
def row_10_20 (y : Fin 21) : Fin 21 := (if y.val < 10 then (if y.val < 5 then (if y.val < 2 then (if y.val < 1 then ⟨0, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 3 then ⟨0, by decide⟩ else (if y.val < 4 then ⟨19, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 7 then (if y.val < 6 then ⟨19, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 8 then ⟨0, by decide⟩ else (if y.val < 9 then ⟨19, by decide⟩ else ⟨19, by decide⟩)))) else (if y.val < 15 then (if y.val < 12 then (if y.val < 11 then ⟨19, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 13 then ⟨19, by decide⟩ else (if y.val < 14 then ⟨0, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 18 then (if y.val < 16 then ⟨19, by decide⟩ else (if y.val < 17 then ⟨0, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 19 then ⟨10, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨19, by decide⟩)))))
def op_10 (x y : Fin 21) : Fin 21 := (if x.val < 10 then (if x.val < 5 then (if x.val < 2 then (if x.val < 1 then row_10_0 y else row_10_1 y) else (if x.val < 3 then row_10_2 y else (if x.val < 4 then row_10_3 y else row_10_4 y))) else (if x.val < 7 then (if x.val < 6 then row_10_5 y else row_10_6 y) else (if x.val < 8 then row_10_7 y else (if x.val < 9 then row_10_8 y else row_10_9 y)))) else (if x.val < 15 then (if x.val < 12 then (if x.val < 11 then row_10_10 y else row_10_11 y) else (if x.val < 13 then row_10_12 y else (if x.val < 14 then row_10_13 y else row_10_14 y))) else (if x.val < 18 then (if x.val < 16 then row_10_15 y else (if x.val < 17 then row_10_16 y else row_10_17 y)) else (if x.val < 19 then row_10_18 y else (if x.val < 20 then row_10_19 y else row_10_20 y)))))
def axL_10 : MTerm 0 3 := (.var ⟨0, by decide⟩)
def axR_10 : MTerm 0 3 := (.mul (.mul (.mul (.var ⟨1, by decide⟩) (.var ⟨1, by decide⟩)) (.var ⟨0, by decide⟩)) (.mul (.var ⟨0, by decide⟩) (.var ⟨2, by decide⟩)))
theorem law_ok_10 : checkLaw3 op_10 Fin.elim0 axL_10 axR_10 = true := by
  unfold checkLaw3 allFin
  -- Prove each fixed-x slice (21 × 21 = 441 pairs) by kernel decide, then combine!
  have hslice : ∀ x : Fin 21, allFin 21 (fun y => allFin 21 (fun z => decide (evalMTerm op_10 Fin.elim0 ![x, y, z] axL_10 = evalMTerm op_10 Fin.elim0 ![x, y, z] axR_10))) = true := by
    intro x; fin_cases x <;> decide +kernel
  have hall : ∀ (i : ℕ) (hi : i ≤ 21), allFinAux 21 (fun x => allFin 21 (fun y => allFin 21 (fun z => decide (evalMTerm op_10 Fin.elim0 ![x, y, z] axL_10 = evalMTerm op_10 Fin.elim0 ![x, y, z] axR_10)))) i hi = true := by
    intro i; induction i with | zero => intro _; rfl | succ m ih => intro hm; simp only [allFinAux]; rw [hslice ⟨m, hm⟩, ih (Nat.le_of_succ_le hm)]; rfl
  exact hall 21 le_rfl

def cVal_2126_3456 : Fin 1 → Fin 21 := ![⟨0, by decide⟩]
def goalL_2126_3456 : MTerm 1 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))
def goalR_2126_3456 : MTerm 1 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2126_3456 : checkDiseq0 op_10 cVal_2126_3456 goalL_2126_3456 goalR_2126_3456 = true := by decide +kernel
theorem models_2126_3456 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_10.liftConst.toTerm, axR_10.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3456.toGround.toTerm, goalR_2126_3456.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_10 cVal_2126_3456) :=
  checkMagmaBatch3_sound op_10 axL_10 axR_10 law_ok_10 cVal_2126_3456 goalL_2126_3456 goalR_2126_3456 diseq_ok_2126_3456

def cVal_2126_3457 : Fin 2 → Fin 21 := ![⟨0, by decide⟩, ⟨0, by decide⟩]
def goalL_2126_3457 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))
def goalR_2126_3457 : MTerm 2 0 := (.mul (.const ⟨0, by decide⟩) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨1, by decide⟩)))
theorem diseq_ok_2126_3457 : checkDiseq0 op_10 cVal_2126_3457 goalL_2126_3457 goalR_2126_3457 = true := by decide +kernel
theorem models_2126_3457 :
    @Models (MagmaSig 2)
      [[Lit.pos (.inr (axL_10.liftConst.toTerm, axR_10.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2126_3457.toGround.toTerm, goalR_2126_3457.toGround.toTerm))]]
      (Fin 21) (magmaFinStruct op_10 cVal_2126_3457) :=
  checkMagmaBatch3_sound op_10 axL_10 axR_10 law_ok_10 cVal_2126_3457 goalL_2126_3457 goalR_2126_3457 diseq_ok_2126_3457

/-- Group 11: size 25, 2-variable law, 1 STAMP problems. -/
def row_11_0 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨2, by decide⟩ else (if y.val < 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 4 then ⟨4, by decide⟩ else (if y.val < 5 then ⟨3, by decide⟩ else ⟨24, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨23, by decide⟩ else (if y.val < 8 then ⟨22, by decide⟩ else ⟨21, by decide⟩)) else (if y.val < 10 then ⟨20, by decide⟩ else (if y.val < 11 then ⟨18, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨15, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨14, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨12, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨7, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 24 then ⟨5, by decide⟩ else ⟨9, by decide⟩)))))
def row_11_1 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨0, by decide⟩ else (if y.val < 2 then ⟨4, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 4 then ⟨2, by decide⟩ else (if y.val < 5 then ⟨1, by decide⟩ else ⟨22, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨21, by decide⟩ else (if y.val < 8 then ⟨20, by decide⟩ else ⟨24, by decide⟩)) else (if y.val < 10 then ⟨23, by decide⟩ else (if y.val < 11 then ⟨16, by decide⟩ else ⟨15, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨19, by decide⟩ else (if y.val < 14 then ⟨18, by decide⟩ else ⟨17, by decide⟩)) else (if y.val < 16 then ⟨14, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨12, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨11, by decide⟩ else (if y.val < 20 then ⟨10, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨5, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 24 then ⟨8, by decide⟩ else ⟨7, by decide⟩)))))
def row_11_2 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨3, by decide⟩ else (if y.val < 2 then ⟨2, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 4 then ⟨0, by decide⟩ else (if y.val < 5 then ⟨4, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨24, by decide⟩ else (if y.val < 8 then ⟨23, by decide⟩ else ⟨22, by decide⟩)) else (if y.val < 10 then ⟨21, by decide⟩ else (if y.val < 11 then ⟨19, by decide⟩ else ⟨18, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨17, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 16 then ⟨12, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨14, by decide⟩ else (if y.val < 20 then ⟨13, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨8, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 24 then ⟨6, by decide⟩ else ⟨5, by decide⟩)))))
def row_11_3 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨1, by decide⟩ else (if y.val < 2 then ⟨0, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 4 then ⟨3, by decide⟩ else (if y.val < 5 then ⟨2, by decide⟩ else ⟨23, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨22, by decide⟩ else (if y.val < 8 then ⟨21, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 10 then ⟨24, by decide⟩ else (if y.val < 11 then ⟨17, by decide⟩ else ⟨16, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨15, by decide⟩ else (if y.val < 14 then ⟨19, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 16 then ⟨10, by decide⟩ else (if y.val < 17 then ⟨14, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨12, by decide⟩ else (if y.val < 20 then ⟨11, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨6, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 24 then ⟨9, by decide⟩ else ⟨8, by decide⟩)))))
def row_11_4 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨4, by decide⟩ else (if y.val < 2 then ⟨3, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 4 then ⟨1, by decide⟩ else (if y.val < 5 then ⟨0, by decide⟩ else ⟨21, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨20, by decide⟩ else (if y.val < 8 then ⟨24, by decide⟩ else ⟨23, by decide⟩)) else (if y.val < 10 then ⟨22, by decide⟩ else (if y.val < 11 then ⟨15, by decide⟩ else ⟨19, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨18, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨16, by decide⟩)) else (if y.val < 16 then ⟨13, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨10, by decide⟩ else (if y.val < 20 then ⟨14, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨9, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 24 then ⟨7, by decide⟩ else ⟨6, by decide⟩)))))
def row_11_5 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨16, by decide⟩ else (if y.val < 2 then ⟨15, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 4 then ⟨18, by decide⟩ else (if y.val < 5 then ⟨17, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨10, by decide⟩ else (if y.val < 8 then ⟨14, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 10 then ⟨12, by decide⟩ else (if y.val < 11 then ⟨6, by decide⟩ else ⟨5, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨9, by decide⟩ else (if y.val < 14 then ⟨8, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 16 then ⟨2, by decide⟩ else (if y.val < 17 then ⟨1, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨4, by decide⟩ else (if y.val < 20 then ⟨3, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨24, by decide⟩ else ⟨23, by decide⟩) else (if y.val < 24 then ⟨22, by decide⟩ else ⟨21, by decide⟩)))))
def row_11_6 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨19, by decide⟩ else (if y.val < 2 then ⟨18, by decide⟩ else ⟨17, by decide⟩)) else (if y.val < 4 then ⟨16, by decide⟩ else (if y.val < 5 then ⟨15, by decide⟩ else ⟨14, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨13, by decide⟩ else (if y.val < 8 then ⟨12, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 10 then ⟨10, by decide⟩ else (if y.val < 11 then ⟨9, by decide⟩ else ⟨8, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨4, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨2, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨23, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨22, by decide⟩ else ⟨21, by decide⟩) else (if y.val < 24 then ⟨20, by decide⟩ else ⟨24, by decide⟩)))))
def row_11_7 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨17, by decide⟩ else (if y.val < 2 then ⟨16, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 4 then ⟨19, by decide⟩ else (if y.val < 5 then ⟨18, by decide⟩ else ⟨12, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨11, by decide⟩ else (if y.val < 8 then ⟨10, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 10 then ⟨13, by decide⟩ else (if y.val < 11 then ⟨7, by decide⟩ else ⟨6, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨5, by decide⟩ else (if y.val < 14 then ⟨9, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨2, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨4, by decide⟩ else ⟨21, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨20, by decide⟩ else ⟨24, by decide⟩) else (if y.val < 24 then ⟨23, by decide⟩ else ⟨22, by decide⟩)))))
def row_11_8 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨15, by decide⟩ else (if y.val < 2 then ⟨19, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 4 then ⟨17, by decide⟩ else (if y.val < 5 then ⟨16, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨14, by decide⟩ else (if y.val < 8 then ⟨13, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 10 then ⟨11, by decide⟩ else (if y.val < 11 then ⟨5, by decide⟩ else ⟨9, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨8, by decide⟩ else (if y.val < 14 then ⟨7, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 16 then ⟨1, by decide⟩ else (if y.val < 17 then ⟨0, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨2, by decide⟩ else ⟨24, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨23, by decide⟩ else ⟨22, by decide⟩) else (if y.val < 24 then ⟨21, by decide⟩ else ⟨20, by decide⟩)))))
def row_11_9 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨18, by decide⟩ else (if y.val < 2 then ⟨17, by decide⟩ else ⟨16, by decide⟩)) else (if y.val < 4 then ⟨15, by decide⟩ else (if y.val < 5 then ⟨19, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨12, by decide⟩ else (if y.val < 8 then ⟨11, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 10 then ⟨14, by decide⟩ else (if y.val < 11 then ⟨8, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨6, by decide⟩ else (if y.val < 14 then ⟨5, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨3, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨1, by decide⟩ else (if y.val < 20 then ⟨0, by decide⟩ else ⟨22, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨21, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 24 then ⟨24, by decide⟩ else ⟨23, by decide⟩)))))
def row_11_10 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨6, by decide⟩ else (if y.val < 2 then ⟨5, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 4 then ⟨8, by decide⟩ else (if y.val < 5 then ⟨7, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨2, by decide⟩ else (if y.val < 8 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 10 then ⟨4, by decide⟩ else (if y.val < 11 then ⟨23, by decide⟩ else ⟨22, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨21, by decide⟩ else (if y.val < 14 then ⟨20, by decide⟩ else ⟨24, by decide⟩)) else (if y.val < 16 then ⟨17, by decide⟩ else (if y.val < 17 then ⟨16, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨19, by decide⟩ else (if y.val < 20 then ⟨18, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨12, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 24 then ⟨10, by decide⟩ else ⟨14, by decide⟩)))))
def row_11_11 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨9, by decide⟩ else (if y.val < 2 then ⟨8, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 4 then ⟨6, by decide⟩ else (if y.val < 5 then ⟨5, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨0, by decide⟩ else (if y.val < 8 then ⟨4, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 10 then ⟨2, by decide⟩ else (if y.val < 11 then ⟨21, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨24, by decide⟩ else (if y.val < 14 then ⟨23, by decide⟩ else ⟨22, by decide⟩)) else (if y.val < 16 then ⟨15, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨18, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨10, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 24 then ⟨13, by decide⟩ else ⟨12, by decide⟩)))))
def row_11_12 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨7, by decide⟩ else (if y.val < 2 then ⟨6, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 4 then ⟨9, by decide⟩ else (if y.val < 5 then ⟨8, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨3, by decide⟩ else (if y.val < 8 then ⟨2, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 10 then ⟨0, by decide⟩ else (if y.val < 11 then ⟨24, by decide⟩ else ⟨23, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨22, by decide⟩ else (if y.val < 14 then ⟨21, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 16 then ⟨18, by decide⟩ else (if y.val < 17 then ⟨17, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨15, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨13, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 24 then ⟨11, by decide⟩ else ⟨10, by decide⟩)))))
def row_11_13 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨5, by decide⟩ else (if y.val < 2 then ⟨9, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 4 then ⟨7, by decide⟩ else (if y.val < 5 then ⟨6, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨1, by decide⟩ else (if y.val < 8 then ⟨0, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 10 then ⟨3, by decide⟩ else (if y.val < 11 then ⟨22, by decide⟩ else ⟨21, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨20, by decide⟩ else (if y.val < 14 then ⟨24, by decide⟩ else ⟨23, by decide⟩)) else (if y.val < 16 then ⟨16, by decide⟩ else (if y.val < 17 then ⟨15, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨18, by decide⟩ else (if y.val < 20 then ⟨17, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨11, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 24 then ⟨14, by decide⟩ else ⟨13, by decide⟩)))))
def row_11_14 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨8, by decide⟩ else (if y.val < 2 then ⟨7, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 4 then ⟨5, by decide⟩ else (if y.val < 5 then ⟨9, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨4, by decide⟩ else (if y.val < 8 then ⟨3, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 10 then ⟨1, by decide⟩ else (if y.val < 11 then ⟨20, by decide⟩ else ⟨24, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨23, by decide⟩ else (if y.val < 14 then ⟨22, by decide⟩ else ⟨21, by decide⟩)) else (if y.val < 16 then ⟨19, by decide⟩ else (if y.val < 17 then ⟨18, by decide⟩ else ⟨17, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨16, by decide⟩ else (if y.val < 20 then ⟨15, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨14, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 24 then ⟨12, by decide⟩ else ⟨11, by decide⟩)))))
def row_11_15 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨22, by decide⟩ else (if y.val < 2 then ⟨21, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 4 then ⟨24, by decide⟩ else (if y.val < 5 then ⟨23, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨19, by decide⟩ else (if y.val < 8 then ⟨18, by decide⟩ else ⟨17, by decide⟩)) else (if y.val < 10 then ⟨16, by decide⟩ else (if y.val < 11 then ⟨12, by decide⟩ else ⟨11, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨10, by decide⟩ else (if y.val < 14 then ⟨14, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨9, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨7, by decide⟩ else (if y.val < 20 then ⟨6, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨4, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 24 then ⟨2, by decide⟩ else ⟨1, by decide⟩)))))
def row_11_16 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨20, by decide⟩ else (if y.val < 2 then ⟨24, by decide⟩ else ⟨23, by decide⟩)) else (if y.val < 4 then ⟨22, by decide⟩ else (if y.val < 5 then ⟨21, by decide⟩ else ⟨18, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨17, by decide⟩ else (if y.val < 8 then ⟨16, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 10 then ⟨19, by decide⟩ else (if y.val < 11 then ⟨10, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨13, by decide⟩ else (if y.val < 14 then ⟨12, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 16 then ⟨8, by decide⟩ else (if y.val < 17 then ⟨7, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨5, by decide⟩ else (if y.val < 20 then ⟨9, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨2, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 24 then ⟨0, by decide⟩ else ⟨4, by decide⟩)))))
def row_11_17 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨23, by decide⟩ else (if y.val < 2 then ⟨22, by decide⟩ else ⟨21, by decide⟩)) else (if y.val < 4 then ⟨20, by decide⟩ else (if y.val < 5 then ⟨24, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨15, by decide⟩ else (if y.val < 8 then ⟨19, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 10 then ⟨17, by decide⟩ else (if y.val < 11 then ⟨13, by decide⟩ else ⟨12, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨11, by decide⟩ else (if y.val < 14 then ⟨10, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 16 then ⟨6, by decide⟩ else (if y.val < 17 then ⟨5, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨8, by decide⟩ else (if y.val < 20 then ⟨7, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨0, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 24 then ⟨3, by decide⟩ else ⟨2, by decide⟩)))))
def row_11_18 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨21, by decide⟩ else (if y.val < 2 then ⟨20, by decide⟩ else ⟨24, by decide⟩)) else (if y.val < 4 then ⟨23, by decide⟩ else (if y.val < 5 then ⟨22, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨18, by decide⟩ else (if y.val < 8 then ⟨17, by decide⟩ else ⟨16, by decide⟩)) else (if y.val < 10 then ⟨15, by decide⟩ else (if y.val < 11 then ⟨11, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨14, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 16 then ⟨9, by decide⟩ else (if y.val < 17 then ⟨8, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨3, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 24 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))))
def row_11_19 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨24, by decide⟩ else (if y.val < 2 then ⟨23, by decide⟩ else ⟨22, by decide⟩)) else (if y.val < 4 then ⟨21, by decide⟩ else (if y.val < 5 then ⟨20, by decide⟩ else ⟨17, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨16, by decide⟩ else (if y.val < 8 then ⟨15, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 10 then ⟨18, by decide⟩ else (if y.val < 11 then ⟨14, by decide⟩ else ⟨13, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨12, by decide⟩ else (if y.val < 14 then ⟨11, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 16 then ⟨7, by decide⟩ else (if y.val < 17 then ⟨6, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨9, by decide⟩ else (if y.val < 20 then ⟨8, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨1, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 24 then ⟨4, by decide⟩ else ⟨3, by decide⟩)))))
def row_11_20 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨11, by decide⟩ else (if y.val < 2 then ⟨10, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 4 then ⟨13, by decide⟩ else (if y.val < 5 then ⟨12, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨9, by decide⟩ else (if y.val < 8 then ⟨8, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 10 then ⟨6, by decide⟩ else (if y.val < 11 then ⟨0, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨3, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 16 then ⟨20, by decide⟩ else (if y.val < 17 then ⟨24, by decide⟩ else ⟨23, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨22, by decide⟩ else (if y.val < 20 then ⟨21, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨19, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 24 then ⟨17, by decide⟩ else ⟨16, by decide⟩)))))
def row_11_21 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨14, by decide⟩ else (if y.val < 2 then ⟨13, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 4 then ⟨11, by decide⟩ else (if y.val < 5 then ⟨10, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨7, by decide⟩ else (if y.val < 8 then ⟨6, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 10 then ⟨9, by decide⟩ else (if y.val < 11 then ⟨3, by decide⟩ else ⟨2, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨0, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 16 then ⟨23, by decide⟩ else (if y.val < 17 then ⟨22, by decide⟩ else ⟨21, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨20, by decide⟩ else (if y.val < 20 then ⟨24, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨17, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 24 then ⟨15, by decide⟩ else ⟨19, by decide⟩)))))
def row_11_22 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨12, by decide⟩ else (if y.val < 2 then ⟨11, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 4 then ⟨14, by decide⟩ else (if y.val < 5 then ⟨13, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨5, by decide⟩ else (if y.val < 8 then ⟨9, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 10 then ⟨7, by decide⟩ else (if y.val < 11 then ⟨1, by decide⟩ else ⟨0, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 16 then ⟨21, by decide⟩ else (if y.val < 17 then ⟨20, by decide⟩ else ⟨24, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨23, by decide⟩ else (if y.val < 20 then ⟨22, by decide⟩ else ⟨16, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨15, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 24 then ⟨18, by decide⟩ else ⟨17, by decide⟩)))))
def row_11_23 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨10, by decide⟩ else (if y.val < 2 then ⟨14, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 4 then ⟨12, by decide⟩ else (if y.val < 5 then ⟨11, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨8, by decide⟩ else (if y.val < 8 then ⟨7, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 10 then ⟨5, by decide⟩ else (if y.val < 11 then ⟨4, by decide⟩ else ⟨3, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨2, by decide⟩ else (if y.val < 14 then ⟨1, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 16 then ⟨24, by decide⟩ else (if y.val < 17 then ⟨23, by decide⟩ else ⟨22, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨21, by decide⟩ else (if y.val < 20 then ⟨20, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨18, by decide⟩ else ⟨17, by decide⟩) else (if y.val < 24 then ⟨16, by decide⟩ else ⟨15, by decide⟩)))))
def row_11_24 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨13, by decide⟩ else (if y.val < 2 then ⟨12, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 4 then ⟨10, by decide⟩ else (if y.val < 5 then ⟨14, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨6, by decide⟩ else (if y.val < 8 then ⟨5, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 10 then ⟨8, by decide⟩ else (if y.val < 11 then ⟨2, by decide⟩ else ⟨1, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 16 then ⟨22, by decide⟩ else (if y.val < 17 then ⟨21, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨24, by decide⟩ else (if y.val < 20 then ⟨23, by decide⟩ else ⟨17, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨16, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 24 then ⟨19, by decide⟩ else ⟨18, by decide⟩)))))
def op_11 (x y : Fin 25) : Fin 25 := (if x.val < 12 then (if x.val < 6 then (if x.val < 3 then (if x.val < 1 then row_11_0 y else (if x.val < 2 then row_11_1 y else row_11_2 y)) else (if x.val < 4 then row_11_3 y else (if x.val < 5 then row_11_4 y else row_11_5 y))) else (if x.val < 9 then (if x.val < 7 then row_11_6 y else (if x.val < 8 then row_11_7 y else row_11_8 y)) else (if x.val < 10 then row_11_9 y else (if x.val < 11 then row_11_10 y else row_11_11 y)))) else (if x.val < 18 then (if x.val < 15 then (if x.val < 13 then row_11_12 y else (if x.val < 14 then row_11_13 y else row_11_14 y)) else (if x.val < 16 then row_11_15 y else (if x.val < 17 then row_11_16 y else row_11_17 y))) else (if x.val < 21 then (if x.val < 19 then row_11_18 y else (if x.val < 20 then row_11_19 y else row_11_20 y)) else (if x.val < 23 then (if x.val < 22 then row_11_21 y else row_11_22 y) else (if x.val < 24 then row_11_23 y else row_11_24 y)))))
def axL_11 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_11 : MTerm 0 2 := (.mul (.var ⟨1, by decide⟩) (.mul (.mul (.var ⟨1, by decide⟩) (.mul (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩))) (.var ⟨1, by decide⟩)))
theorem law_ok_11 : checkLaw2 op_11 Fin.elim0 axL_11 axR_11 = true := by decide +kernel

def cVal_1110_1629 : Fin 1 → Fin 25 := ![⟨5, by decide⟩]
def goalL_1110_1629 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_1110_1629 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.mul (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)) (.const ⟨0, by decide⟩)))
theorem diseq_ok_1110_1629 : checkDiseq0 op_11 cVal_1110_1629 goalL_1110_1629 goalR_1110_1629 = true := by decide +kernel
theorem models_1110_1629 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_11.liftConst.toTerm, axR_11.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_1110_1629.toGround.toTerm, goalR_1110_1629.toGround.toTerm))]]
      (Fin 25) (magmaFinStruct op_11 cVal_1110_1629) :=
  checkMagmaBatch2_sound op_11 axL_11 axR_11 law_ok_11 cVal_1110_1629 goalL_1110_1629 goalR_1110_1629 diseq_ok_1110_1629

/-- Group 12: size 25, 2-variable law, 1 STAMP problems. -/
def row_12_0 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨4, by decide⟩ else (if y.val < 2 then ⟨2, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 4 then ⟨3, by decide⟩ else (if y.val < 5 then ⟨1, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨17, by decide⟩ else (if y.val < 8 then ⟨15, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 10 then ⟨16, by decide⟩ else (if y.val < 11 then ⟨5, by decide⟩ else ⟨8, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨6, by decide⟩ else (if y.val < 14 then ⟨9, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 16 then ⟨24, by decide⟩ else (if y.val < 17 then ⟨22, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨23, by decide⟩ else (if y.val < 20 then ⟨21, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨13, by decide⟩ else ⟨11, by decide⟩) else (if y.val < 24 then ⟨14, by decide⟩ else ⟨12, by decide⟩)))))
def row_12_1 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨3, by decide⟩ else (if y.val < 2 then ⟨1, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 4 then ⟨2, by decide⟩ else (if y.val < 5 then ⟨0, by decide⟩ else ⟨18, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨16, by decide⟩ else (if y.val < 8 then ⟨19, by decide⟩ else ⟨17, by decide⟩)) else (if y.val < 10 then ⟨15, by decide⟩ else (if y.val < 11 then ⟨9, by decide⟩ else ⟨7, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨5, by decide⟩ else (if y.val < 14 then ⟨8, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 16 then ⟨23, by decide⟩ else (if y.val < 17 then ⟨21, by decide⟩ else ⟨24, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨22, by decide⟩ else (if y.val < 20 then ⟨20, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨12, by decide⟩ else ⟨10, by decide⟩) else (if y.val < 24 then ⟨13, by decide⟩ else ⟨11, by decide⟩)))))
def row_12_2 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨2, by decide⟩ else (if y.val < 2 then ⟨0, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 4 then ⟨1, by decide⟩ else (if y.val < 5 then ⟨4, by decide⟩ else ⟨17, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨15, by decide⟩ else (if y.val < 8 then ⟨18, by decide⟩ else ⟨16, by decide⟩)) else (if y.val < 10 then ⟨19, by decide⟩ else (if y.val < 11 then ⟨8, by decide⟩ else ⟨6, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨9, by decide⟩ else (if y.val < 14 then ⟨7, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 16 then ⟨22, by decide⟩ else (if y.val < 17 then ⟨20, by decide⟩ else ⟨23, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨21, by decide⟩ else (if y.val < 20 then ⟨24, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨11, by decide⟩ else ⟨14, by decide⟩) else (if y.val < 24 then ⟨12, by decide⟩ else ⟨10, by decide⟩)))))
def row_12_3 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨1, by decide⟩ else (if y.val < 2 then ⟨4, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 4 then ⟨0, by decide⟩ else (if y.val < 5 then ⟨3, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨19, by decide⟩ else (if y.val < 8 then ⟨17, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 10 then ⟨18, by decide⟩ else (if y.val < 11 then ⟨7, by decide⟩ else ⟨5, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨8, by decide⟩ else (if y.val < 14 then ⟨6, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 16 then ⟨21, by decide⟩ else (if y.val < 17 then ⟨24, by decide⟩ else ⟨22, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨20, by decide⟩ else (if y.val < 20 then ⟨23, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨10, by decide⟩ else ⟨13, by decide⟩) else (if y.val < 24 then ⟨11, by decide⟩ else ⟨14, by decide⟩)))))
def row_12_4 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨0, by decide⟩ else (if y.val < 2 then ⟨3, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 4 then ⟨4, by decide⟩ else (if y.val < 5 then ⟨2, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨18, by decide⟩ else (if y.val < 8 then ⟨16, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 10 then ⟨17, by decide⟩ else (if y.val < 11 then ⟨6, by decide⟩ else ⟨9, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨7, by decide⟩ else (if y.val < 14 then ⟨5, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 16 then ⟨20, by decide⟩ else (if y.val < 17 then ⟨23, by decide⟩ else ⟨21, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨24, by decide⟩ else (if y.val < 20 then ⟨22, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨14, by decide⟩ else ⟨12, by decide⟩) else (if y.val < 24 then ⟨10, by decide⟩ else ⟨13, by decide⟩)))))
def row_12_5 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨22, by decide⟩ else (if y.val < 2 then ⟨20, by decide⟩ else ⟨23, by decide⟩)) else (if y.val < 4 then ⟨21, by decide⟩ else (if y.val < 5 then ⟨24, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨14, by decide⟩ else (if y.val < 8 then ⟨12, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 10 then ⟨13, by decide⟩ else (if y.val < 11 then ⟨4, by decide⟩ else ⟨2, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨0, by decide⟩ else (if y.val < 14 then ⟨3, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 16 then ⟨16, by decide⟩ else (if y.val < 17 then ⟨19, by decide⟩ else ⟨17, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨15, by decide⟩ else (if y.val < 20 then ⟨18, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨9, by decide⟩ else ⟨7, by decide⟩) else (if y.val < 24 then ⟨5, by decide⟩ else ⟨8, by decide⟩)))))
def row_12_6 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨21, by decide⟩ else (if y.val < 2 then ⟨24, by decide⟩ else ⟨22, by decide⟩)) else (if y.val < 4 then ⟨20, by decide⟩ else (if y.val < 5 then ⟨23, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨13, by decide⟩ else (if y.val < 8 then ⟨11, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 10 then ⟨12, by decide⟩ else (if y.val < 11 then ⟨3, by decide⟩ else ⟨1, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨4, by decide⟩ else (if y.val < 14 then ⟨2, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 16 then ⟨15, by decide⟩ else (if y.val < 17 then ⟨18, by decide⟩ else ⟨16, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨19, by decide⟩ else (if y.val < 20 then ⟨17, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨8, by decide⟩ else ⟨6, by decide⟩) else (if y.val < 24 then ⟨9, by decide⟩ else ⟨7, by decide⟩)))))
def row_12_7 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨20, by decide⟩ else (if y.val < 2 then ⟨23, by decide⟩ else ⟨21, by decide⟩)) else (if y.val < 4 then ⟨24, by decide⟩ else (if y.val < 5 then ⟨22, by decide⟩ else ⟨14, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨12, by decide⟩ else (if y.val < 8 then ⟨10, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 10 then ⟨11, by decide⟩ else (if y.val < 11 then ⟨2, by decide⟩ else ⟨0, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨3, by decide⟩ else (if y.val < 14 then ⟨1, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 16 then ⟨19, by decide⟩ else (if y.val < 17 then ⟨17, by decide⟩ else ⟨15, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨18, by decide⟩ else (if y.val < 20 then ⟨16, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨7, by decide⟩ else ⟨5, by decide⟩) else (if y.val < 24 then ⟨8, by decide⟩ else ⟨6, by decide⟩)))))
def row_12_8 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨24, by decide⟩ else (if y.val < 2 then ⟨22, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 4 then ⟨23, by decide⟩ else (if y.val < 5 then ⟨21, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨11, by decide⟩ else (if y.val < 8 then ⟨14, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 10 then ⟨10, by decide⟩ else (if y.val < 11 then ⟨1, by decide⟩ else ⟨4, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨2, by decide⟩ else (if y.val < 14 then ⟨0, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 16 then ⟨18, by decide⟩ else (if y.val < 17 then ⟨16, by decide⟩ else ⟨19, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨17, by decide⟩ else (if y.val < 20 then ⟨15, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨6, by decide⟩ else ⟨9, by decide⟩) else (if y.val < 24 then ⟨7, by decide⟩ else ⟨5, by decide⟩)))))
def row_12_9 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨23, by decide⟩ else (if y.val < 2 then ⟨21, by decide⟩ else ⟨24, by decide⟩)) else (if y.val < 4 then ⟨22, by decide⟩ else (if y.val < 5 then ⟨20, by decide⟩ else ⟨12, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨10, by decide⟩ else (if y.val < 8 then ⟨13, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 10 then ⟨14, by decide⟩ else (if y.val < 11 then ⟨0, by decide⟩ else ⟨3, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨1, by decide⟩ else (if y.val < 14 then ⟨4, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 16 then ⟨17, by decide⟩ else (if y.val < 17 then ⟨15, by decide⟩ else ⟨18, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨16, by decide⟩ else (if y.val < 20 then ⟨19, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨5, by decide⟩ else ⟨8, by decide⟩) else (if y.val < 24 then ⟨6, by decide⟩ else ⟨9, by decide⟩)))))
def row_12_10 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨18, by decide⟩ else (if y.val < 2 then ⟨16, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 4 then ⟨17, by decide⟩ else (if y.val < 5 then ⟨15, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨9, by decide⟩ else (if y.val < 8 then ⟨7, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 10 then ⟨8, by decide⟩ else (if y.val < 11 then ⟨20, by decide⟩ else ⟨23, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨21, by decide⟩ else (if y.val < 14 then ⟨24, by decide⟩ else ⟨22, by decide⟩)) else (if y.val < 16 then ⟨14, by decide⟩ else (if y.val < 17 then ⟨12, by decide⟩ else ⟨10, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨13, by decide⟩ else (if y.val < 20 then ⟨11, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨1, by decide⟩ else ⟨4, by decide⟩) else (if y.val < 24 then ⟨2, by decide⟩ else ⟨0, by decide⟩)))))
def row_12_11 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨17, by decide⟩ else (if y.val < 2 then ⟨15, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 4 then ⟨16, by decide⟩ else (if y.val < 5 then ⟨19, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨8, by decide⟩ else (if y.val < 8 then ⟨6, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 10 then ⟨7, by decide⟩ else (if y.val < 11 then ⟨24, by decide⟩ else ⟨22, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨20, by decide⟩ else (if y.val < 14 then ⟨23, by decide⟩ else ⟨21, by decide⟩)) else (if y.val < 16 then ⟨13, by decide⟩ else (if y.val < 17 then ⟨11, by decide⟩ else ⟨14, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨12, by decide⟩ else (if y.val < 20 then ⟨10, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨0, by decide⟩ else ⟨3, by decide⟩) else (if y.val < 24 then ⟨1, by decide⟩ else ⟨4, by decide⟩)))))
def row_12_12 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨16, by decide⟩ else (if y.val < 2 then ⟨19, by decide⟩ else ⟨17, by decide⟩)) else (if y.val < 4 then ⟨15, by decide⟩ else (if y.val < 5 then ⟨18, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨7, by decide⟩ else (if y.val < 8 then ⟨5, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 10 then ⟨6, by decide⟩ else (if y.val < 11 then ⟨23, by decide⟩ else ⟨21, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨24, by decide⟩ else (if y.val < 14 then ⟨22, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 16 then ⟨12, by decide⟩ else (if y.val < 17 then ⟨10, by decide⟩ else ⟨13, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨11, by decide⟩ else (if y.val < 20 then ⟨14, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨4, by decide⟩ else ⟨2, by decide⟩) else (if y.val < 24 then ⟨0, by decide⟩ else ⟨3, by decide⟩)))))
def row_12_13 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨15, by decide⟩ else (if y.val < 2 then ⟨18, by decide⟩ else ⟨16, by decide⟩)) else (if y.val < 4 then ⟨19, by decide⟩ else (if y.val < 5 then ⟨17, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨6, by decide⟩ else (if y.val < 8 then ⟨9, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 10 then ⟨5, by decide⟩ else (if y.val < 11 then ⟨22, by decide⟩ else ⟨20, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨23, by decide⟩ else (if y.val < 14 then ⟨21, by decide⟩ else ⟨24, by decide⟩)) else (if y.val < 16 then ⟨11, by decide⟩ else (if y.val < 17 then ⟨14, by decide⟩ else ⟨12, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨10, by decide⟩ else (if y.val < 20 then ⟨13, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨3, by decide⟩ else ⟨1, by decide⟩) else (if y.val < 24 then ⟨4, by decide⟩ else ⟨2, by decide⟩)))))
def row_12_14 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨19, by decide⟩ else (if y.val < 2 then ⟨17, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 4 then ⟨18, by decide⟩ else (if y.val < 5 then ⟨16, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨5, by decide⟩ else (if y.val < 8 then ⟨8, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 10 then ⟨9, by decide⟩ else (if y.val < 11 then ⟨21, by decide⟩ else ⟨24, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨22, by decide⟩ else (if y.val < 14 then ⟨20, by decide⟩ else ⟨23, by decide⟩)) else (if y.val < 16 then ⟨10, by decide⟩ else (if y.val < 17 then ⟨13, by decide⟩ else ⟨11, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨14, by decide⟩ else (if y.val < 20 then ⟨12, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨2, by decide⟩ else ⟨0, by decide⟩) else (if y.val < 24 then ⟨3, by decide⟩ else ⟨1, by decide⟩)))))
def row_12_15 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨14, by decide⟩ else (if y.val < 2 then ⟨12, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 4 then ⟨13, by decide⟩ else (if y.val < 5 then ⟨11, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨4, by decide⟩ else (if y.val < 8 then ⟨2, by decide⟩ else ⟨0, by decide⟩)) else (if y.val < 10 then ⟨3, by decide⟩ else (if y.val < 11 then ⟨17, by decide⟩ else ⟨15, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨18, by decide⟩ else (if y.val < 14 then ⟨16, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 16 then ⟨6, by decide⟩ else (if y.val < 17 then ⟨9, by decide⟩ else ⟨7, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨5, by decide⟩ else (if y.val < 20 then ⟨8, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨23, by decide⟩ else ⟨21, by decide⟩) else (if y.val < 24 then ⟨24, by decide⟩ else ⟨22, by decide⟩)))))
def row_12_16 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨13, by decide⟩ else (if y.val < 2 then ⟨11, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 4 then ⟨12, by decide⟩ else (if y.val < 5 then ⟨10, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨3, by decide⟩ else (if y.val < 8 then ⟨1, by decide⟩ else ⟨4, by decide⟩)) else (if y.val < 10 then ⟨2, by decide⟩ else (if y.val < 11 then ⟨16, by decide⟩ else ⟨19, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨17, by decide⟩ else (if y.val < 14 then ⟨15, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 16 then ⟨5, by decide⟩ else (if y.val < 17 then ⟨8, by decide⟩ else ⟨6, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨9, by decide⟩ else (if y.val < 20 then ⟨7, by decide⟩ else ⟨24, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨22, by decide⟩ else ⟨20, by decide⟩) else (if y.val < 24 then ⟨23, by decide⟩ else ⟨21, by decide⟩)))))
def row_12_17 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨12, by decide⟩ else (if y.val < 2 then ⟨10, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 4 then ⟨11, by decide⟩ else (if y.val < 5 then ⟨14, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨2, by decide⟩ else (if y.val < 8 then ⟨0, by decide⟩ else ⟨3, by decide⟩)) else (if y.val < 10 then ⟨1, by decide⟩ else (if y.val < 11 then ⟨15, by decide⟩ else ⟨18, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨16, by decide⟩ else (if y.val < 14 then ⟨19, by decide⟩ else ⟨17, by decide⟩)) else (if y.val < 16 then ⟨9, by decide⟩ else (if y.val < 17 then ⟨7, by decide⟩ else ⟨5, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨8, by decide⟩ else (if y.val < 20 then ⟨6, by decide⟩ else ⟨23, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨21, by decide⟩ else ⟨24, by decide⟩) else (if y.val < 24 then ⟨22, by decide⟩ else ⟨20, by decide⟩)))))
def row_12_18 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨11, by decide⟩ else (if y.val < 2 then ⟨14, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 4 then ⟨10, by decide⟩ else (if y.val < 5 then ⟨13, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨1, by decide⟩ else (if y.val < 8 then ⟨4, by decide⟩ else ⟨2, by decide⟩)) else (if y.val < 10 then ⟨0, by decide⟩ else (if y.val < 11 then ⟨19, by decide⟩ else ⟨17, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨15, by decide⟩ else (if y.val < 14 then ⟨18, by decide⟩ else ⟨16, by decide⟩)) else (if y.val < 16 then ⟨8, by decide⟩ else (if y.val < 17 then ⟨6, by decide⟩ else ⟨9, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨7, by decide⟩ else (if y.val < 20 then ⟨5, by decide⟩ else ⟨22, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨20, by decide⟩ else ⟨23, by decide⟩) else (if y.val < 24 then ⟨21, by decide⟩ else ⟨24, by decide⟩)))))
def row_12_19 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨10, by decide⟩ else (if y.val < 2 then ⟨13, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 4 then ⟨14, by decide⟩ else (if y.val < 5 then ⟨12, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨0, by decide⟩ else (if y.val < 8 then ⟨3, by decide⟩ else ⟨1, by decide⟩)) else (if y.val < 10 then ⟨4, by decide⟩ else (if y.val < 11 then ⟨18, by decide⟩ else ⟨16, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨19, by decide⟩ else (if y.val < 14 then ⟨17, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 16 then ⟨7, by decide⟩ else (if y.val < 17 then ⟨5, by decide⟩ else ⟨8, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨6, by decide⟩ else (if y.val < 20 then ⟨9, by decide⟩ else ⟨21, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨24, by decide⟩ else ⟨22, by decide⟩) else (if y.val < 24 then ⟨20, by decide⟩ else ⟨23, by decide⟩)))))
def row_12_20 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨5, by decide⟩ else (if y.val < 2 then ⟨8, by decide⟩ else ⟨6, by decide⟩)) else (if y.val < 4 then ⟨9, by decide⟩ else (if y.val < 5 then ⟨7, by decide⟩ else ⟨20, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨23, by decide⟩ else (if y.val < 8 then ⟨21, by decide⟩ else ⟨24, by decide⟩)) else (if y.val < 10 then ⟨22, by decide⟩ else (if y.val < 11 then ⟨10, by decide⟩ else ⟨13, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨11, by decide⟩ else (if y.val < 14 then ⟨14, by decide⟩ else ⟨12, by decide⟩)) else (if y.val < 16 then ⟨0, by decide⟩ else (if y.val < 17 then ⟨3, by decide⟩ else ⟨1, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨4, by decide⟩ else (if y.val < 20 then ⟨2, by decide⟩ else ⟨15, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨18, by decide⟩ else ⟨16, by decide⟩) else (if y.val < 24 then ⟨19, by decide⟩ else ⟨17, by decide⟩)))))
def row_12_21 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨9, by decide⟩ else (if y.val < 2 then ⟨7, by decide⟩ else ⟨5, by decide⟩)) else (if y.val < 4 then ⟨8, by decide⟩ else (if y.val < 5 then ⟨6, by decide⟩ else ⟨24, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨22, by decide⟩ else (if y.val < 8 then ⟨20, by decide⟩ else ⟨23, by decide⟩)) else (if y.val < 10 then ⟨21, by decide⟩ else (if y.val < 11 then ⟨14, by decide⟩ else ⟨12, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨10, by decide⟩ else (if y.val < 14 then ⟨13, by decide⟩ else ⟨11, by decide⟩)) else (if y.val < 16 then ⟨4, by decide⟩ else (if y.val < 17 then ⟨2, by decide⟩ else ⟨0, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨3, by decide⟩ else (if y.val < 20 then ⟨1, by decide⟩ else ⟨19, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨17, by decide⟩ else ⟨15, by decide⟩) else (if y.val < 24 then ⟨18, by decide⟩ else ⟨16, by decide⟩)))))
def row_12_22 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨8, by decide⟩ else (if y.val < 2 then ⟨6, by decide⟩ else ⟨9, by decide⟩)) else (if y.val < 4 then ⟨7, by decide⟩ else (if y.val < 5 then ⟨5, by decide⟩ else ⟨23, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨21, by decide⟩ else (if y.val < 8 then ⟨24, by decide⟩ else ⟨22, by decide⟩)) else (if y.val < 10 then ⟨20, by decide⟩ else (if y.val < 11 then ⟨13, by decide⟩ else ⟨11, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨14, by decide⟩ else (if y.val < 14 then ⟨12, by decide⟩ else ⟨10, by decide⟩)) else (if y.val < 16 then ⟨3, by decide⟩ else (if y.val < 17 then ⟨1, by decide⟩ else ⟨4, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨2, by decide⟩ else (if y.val < 20 then ⟨0, by decide⟩ else ⟨18, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨16, by decide⟩ else ⟨19, by decide⟩) else (if y.val < 24 then ⟨17, by decide⟩ else ⟨15, by decide⟩)))))
def row_12_23 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨7, by decide⟩ else (if y.val < 2 then ⟨5, by decide⟩ else ⟨8, by decide⟩)) else (if y.val < 4 then ⟨6, by decide⟩ else (if y.val < 5 then ⟨9, by decide⟩ else ⟨22, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨20, by decide⟩ else (if y.val < 8 then ⟨23, by decide⟩ else ⟨21, by decide⟩)) else (if y.val < 10 then ⟨24, by decide⟩ else (if y.val < 11 then ⟨12, by decide⟩ else ⟨10, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨13, by decide⟩ else (if y.val < 14 then ⟨11, by decide⟩ else ⟨14, by decide⟩)) else (if y.val < 16 then ⟨2, by decide⟩ else (if y.val < 17 then ⟨0, by decide⟩ else ⟨3, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨1, by decide⟩ else (if y.val < 20 then ⟨4, by decide⟩ else ⟨17, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨15, by decide⟩ else ⟨18, by decide⟩) else (if y.val < 24 then ⟨16, by decide⟩ else ⟨19, by decide⟩)))))
def row_12_24 (y : Fin 25) : Fin 25 := (if y.val < 12 then (if y.val < 6 then (if y.val < 3 then (if y.val < 1 then ⟨6, by decide⟩ else (if y.val < 2 then ⟨9, by decide⟩ else ⟨7, by decide⟩)) else (if y.val < 4 then ⟨5, by decide⟩ else (if y.val < 5 then ⟨8, by decide⟩ else ⟨21, by decide⟩))) else (if y.val < 9 then (if y.val < 7 then ⟨24, by decide⟩ else (if y.val < 8 then ⟨22, by decide⟩ else ⟨20, by decide⟩)) else (if y.val < 10 then ⟨23, by decide⟩ else (if y.val < 11 then ⟨11, by decide⟩ else ⟨14, by decide⟩)))) else (if y.val < 18 then (if y.val < 15 then (if y.val < 13 then ⟨12, by decide⟩ else (if y.val < 14 then ⟨10, by decide⟩ else ⟨13, by decide⟩)) else (if y.val < 16 then ⟨1, by decide⟩ else (if y.val < 17 then ⟨4, by decide⟩ else ⟨2, by decide⟩))) else (if y.val < 21 then (if y.val < 19 then ⟨0, by decide⟩ else (if y.val < 20 then ⟨3, by decide⟩ else ⟨16, by decide⟩)) else (if y.val < 23 then (if y.val < 22 then ⟨19, by decide⟩ else ⟨17, by decide⟩) else (if y.val < 24 then ⟨15, by decide⟩ else ⟨18, by decide⟩)))))
def op_12 (x y : Fin 25) : Fin 25 := (if x.val < 12 then (if x.val < 6 then (if x.val < 3 then (if x.val < 1 then row_12_0 y else (if x.val < 2 then row_12_1 y else row_12_2 y)) else (if x.val < 4 then row_12_3 y else (if x.val < 5 then row_12_4 y else row_12_5 y))) else (if x.val < 9 then (if x.val < 7 then row_12_6 y else (if x.val < 8 then row_12_7 y else row_12_8 y)) else (if x.val < 10 then row_12_9 y else (if x.val < 11 then row_12_10 y else row_12_11 y)))) else (if x.val < 18 then (if x.val < 15 then (if x.val < 13 then row_12_12 y else (if x.val < 14 then row_12_13 y else row_12_14 y)) else (if x.val < 16 then row_12_15 y else (if x.val < 17 then row_12_16 y else row_12_17 y))) else (if x.val < 21 then (if x.val < 19 then row_12_18 y else (if x.val < 20 then row_12_19 y else row_12_20 y)) else (if x.val < 23 then (if x.val < 22 then row_12_21 y else row_12_22 y) else (if x.val < 24 then row_12_23 y else row_12_24 y)))))
def axL_12 : MTerm 0 2 := (.var ⟨0, by decide⟩)
def axR_12 : MTerm 0 2 := (.mul (.mul (.var ⟨1, by decide⟩) (.mul (.mul (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩)) (.var ⟨1, by decide⟩))) (.var ⟨1, by decide⟩))
theorem law_ok_12 : checkLaw2 op_12 Fin.elim0 axL_12 axR_12 = true := by decide +kernel

def cVal_2497_1832 : Fin 1 → Fin 25 := ![⟨5, by decide⟩]
def goalL_2497_1832 : MTerm 1 0 := (.const ⟨0, by decide⟩)
def goalR_2497_1832 : MTerm 1 0 := (.mul (.mul (.const ⟨0, by decide⟩) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩))) (.mul (.const ⟨0, by decide⟩) (.const ⟨0, by decide⟩)))
theorem diseq_ok_2497_1832 : checkDiseq0 op_12 cVal_2497_1832 goalL_2497_1832 goalR_2497_1832 = true := by decide +kernel
theorem models_2497_1832 :
    @Models (MagmaSig 1)
      [[Lit.pos (.inr (axL_12.liftConst.toTerm, axR_12.liftConst.toTerm))],
       [Lit.neg (.inr (goalL_2497_1832.toGround.toTerm, goalR_2497_1832.toGround.toTerm))]]
      (Fin 25) (magmaFinStruct op_12 cVal_2497_1832) :=
  checkMagmaBatch2_sound op_12 axL_12 axR_12 law_ok_12 cVal_2497_1832 goalL_2497_1832 goalR_2497_1832 diseq_ok_2497_1832

/-! ## Mandatory Negative Controls (Kernel-Checked Refusals) -/

/-- Negative control 1: tautological ground equality (`goalL = goalL`) MUST be refused by `checkDiseq0`. -/
theorem negControl_sameGoal_refused :
    checkDiseq0 op_0 cVal_1279_203 goalL_1279_203 goalL_1279_203 = false := by decide +kernel

/-- Negative control 2: corrupting `(0, 0)` of `op_0` breaks the universal magma law. -/
def op_0_corrupted (x y : Fin 11) : Fin 11 :=
  if x.val = 0 ∧ y.val = 0 then ⟨((op_0 x y).val + 1) % 11, Nat.mod_lt _ (by decide)⟩ else op_0 x y

theorem negControl_corruptedTable_refused :
    checkLaw2 op_0_corrupted Fin.elim0 axL_0 axR_0 = false := by decide +kernel

/-- Exact verified count theorem: all 94 distinct STAMP IDs certified. -/
def verified94Ids : List String :=
  ["1110_1629", "1279_203", "1486_1427", "1486_1428", "1486_1430", "1486_1479", "1486_1480", "1486_1481", "1486_1483", "1486_1484", "1486_1485", "1486_1487", "1486_151", "1486_152", "1486_166", "1486_167", "1486_168", "1486_2035", "1486_2036", "1486_2050", "1486_2051", "1486_2052", "1486_2087", "1486_2088", "1486_2089", "1486_2124", "1486_2125", "1486_2126", "1486_2161", "1486_2162", "1486_2163", "1486_2164", "1486_3457", "1486_3511", "1486_3512", "1486_3513", "1486_3862", "1486_3877", "1486_3918", "1486_3955", "1486_3993", "2126_1426", "2126_1427", "2126_1428", "2126_1429", "2126_1430", "2126_1478", "2126_1479", "2126_1480", "2126_1481", "2126_1482", "2126_1483", "2126_1484", "2126_1485", "2126_1486", "2126_1487", "2126_151", "2126_152", "2126_166", "2126_167", "2126_168", "2126_2050", "2126_2051", "2126_2052", "2126_2087", "2126_2088", "2126_2089", "2126_2161", "2126_2162", "2126_2163", "2126_2164", "2126_3456", "2126_3457", "2126_3511", "2126_3512", "2126_3513", "2126_3877", "2126_3918", "2126_3955", "2126_3993", "2328_99", "2338_3079", "2497_1832", "2700_2035", "2903_2035", "2903_2644", "2903_411", "2903_99", "704_1426", "704_203", "704_3050", "704_817", "907_1426", "907_614"]

theorem verified94_count : verified94Ids.length = 94 := rfl

#print axioms models_1279_203
#print axioms negControl_sameGoal_refused
#print axioms negControl_corruptedTable_refused

end Mettapedia.Validation.SaturatedModels.STAMP94FiniteTables
