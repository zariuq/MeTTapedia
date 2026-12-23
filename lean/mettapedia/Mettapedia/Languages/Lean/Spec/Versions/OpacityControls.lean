module

public import Mettapedia.Languages.Lean.Spec.Versions.Opacity

/-! # An admitted theorem that stops unfolding without losing its equality -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.OpacityControls

def statement := Expr.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
def evidence := Expr.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
def asserted := ConstInfo.thmInfo `propIdentity 0 statement evidence
def history := Env.empty.extend asserted

theorem admitted (policy : AxiomPolicy) :
    TypedEnvExt false .strictNeverZero policy (Env.empty,fun _ => False) (history,fun _ => False) := by
  refine .step (.refl _) (.addThm `propIdentity 0 statement evidence
    (.imax (.succ .zero) (.imax .zero .zero)) rfl ?_ (by decide) (by decide) ?_ ?_ ?_)
  · simp [isQuotFamily,quotName,quotMkName,quotLiftName,quotIndName]
  · exact .forallEDF (.sortDF trivial trivial rfl) (.forallEDF (.bvar .zeroC) (.bvar (.succ .zeroC)))
  · decide +kernel
  · exact positive_control_prop_id _

theorem found : history.lookup `propIdentity = some asserted :=
  Env.lookup_extend_self Env.empty asserted

theorem old_step :
    unfoldAt .v436 history 0 .safe `propIdentity [] = some (evidence,statement) := by
  unfold unfoldAt visible Check.deltaJ
  rw [found]
  rfl

theorem new_stop :
    unfoldAt .v438 history 0 .safe `propIdentity [] = none :=
  theorem_hidden found

theorem still_equal :
    TypedDefEq false .strictNeverZero (visible .v438 history) (fun _ => False) 0 .safe []
      (.const `propIdentity []) evidence statement :=
  transport_delta (fun _ _ => projGuardStable_strict _) (admitted {}) old_step

theorem edited_body (v : Expr) :
    visible .v438 (Env.empty.extend (.thmInfo `propIdentity 0 statement v)) =
      visible .v438 history := by
  simp only [visible,history,asserted,Env.hideProofs,Env.mk.injEq]
  refine ⟨?_,rfl⟩
  funext n
  by_cases same : n = `propIdentity
  · subst n
    have fresh (x : Expr) :
        (Env.empty.extend (.thmInfo `propIdentity 0 statement x)).lookup `propIdentity =
          some (.thmInfo `propIdentity 0 statement x) := Env.lookup_extend_self _ _
    rw [fresh,fresh]
    rfl
  · rw [Env.lookup_extend_ne _ _ same,Env.lookup_extend_ne _ _ same]

end Mettapedia.Languages.Lean.Spec.Revision.OpacityControls
