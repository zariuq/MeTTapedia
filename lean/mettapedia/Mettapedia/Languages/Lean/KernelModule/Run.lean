module

public import Mettapedia.Languages.Lean.KernelModule.Claims

/-! # The fuel and continuation rules of the kernel search -/

@[expose] public section
set_option autoImplicit false

open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

theorem tail_positive (K : Setting) (f c : ℕ) (t : Check.Task) (hc : 0 < c) :
    Step.tailK K f c t =
      runChain K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K f) (c - 1) t := by
  cases c with
  | zero => contradiction
  | succ => rfl

theorem tailD_positive (K : Setting) (f c : ℕ) (Γ : List LocalDecl) (A B : Expr) (hc : 0 < c) :
    Step.tailAtK K f c false (.synth Γ A B) =
      synthStepAt false K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K f)
        (Step.tailAtK K f (c - 1)) Γ A B := by
  cases c with
  | zero => contradiction
  | succ c =>
    show runChainAt K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K f) c false
      (.synth Γ A B) = _
    rw [Step.runChainAt_eq]; rfl

theorem run_positive (K : Setting) (f : ℕ) (t : Check.Task) (hf : 0 < f) :
    Conv.runK K f t =
      runChain K.ext K.pg K.E K.eqL K.arithL K.U K.safety (Conv.runK K (f - 1))
        ((f - 1) * (f - 1) + 1) t := by
  cases f with
  | zero => contradiction
  | succ => rfl

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host} {F : KernelModule.Heads}

theorem «TAIL-0» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TAIL-0") := by
  row_intro; step_heads
  kclose [Step.tailK, Step.tailAtK, Step.chainTailAt]

theorem «TAIL-S» [Data.Heads S] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TAIL-S") := by
  row_intro; data_heads; step_heads
  kclose [tail_positive]

theorem «TAILD-0» [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TAILD-0") := by
  row_intro; step_heads
  kclose [Step.tailAtK, Step.chainTailAt]

theorem «TAILD-S» [Data.Heads S] [Step.Heads S h F] :
    ValSoundW S H (kernel_row% "TAILD-S") := by
  row_intro; data_heads; step_heads
  kclose [tailD_positive]

theorem «RUN-0» [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "RUN-0") := by
  row_intro; conv_heads
  kclose [Conv.runK, Check.run]

theorem «RUN-S» [Data.Heads S] [Step.Heads S h F] [Conv.Heads S h F] :
    ValSoundW S H (kernel_row% "RUN-S") := by
  row_intro; data_heads; step_heads; conv_heads
  kclose [run_positive]

end Rows
end Mettapedia.Languages.Lean.KernelModule
