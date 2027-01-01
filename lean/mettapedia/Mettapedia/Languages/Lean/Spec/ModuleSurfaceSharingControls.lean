module

public import Mettapedia.Languages.Lean.Spec.ModuleSurfaceSharing
public import Mettapedia.Languages.Lean.Spec.Versions.OpacityControls
public import Mettapedia.Languages.Lean.Spec.Versions.RecursorObservation

/-!
# A provider and two import paths

The provider has checked the identity theorem, with no axioms. The
client on one path has only its statement. Earlier kernels can tell
these apart by a request for the body even though the equality is
derivable on both revisions. A table serving those requests must
make the distinction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Controls

open _root_.Lean (Name)
open Revision.OpacityControls

def advertised := header asserted
def consumer := Env.empty.extend advertised

theorem provider_grants_both : Granted history asserted ∧ Granted history advertised :=
  ⟨⟨asserted, found, .full _⟩, ⟨asserted, found, .theoremBody _ _ _ _⟩⟩

theorem unchanged_name : advertised.name = asserted.name := rfl

theorem consumer_step (r : Revision) :
    r.unfoldAt consumer 0 .safe `propIdentity [] = none := by
  have visible : consumer.lookup `propIdentity = some advertised :=
    Env.lookup_extend_self _ _
  cases r
  · unfold Revision.unfoldAt Revision.visible Check.deltaJ
    rw [visible]
    rfl
  · unfold Revision.unfoldAt Revision.visible Check.deltaJ
    rw [Env.lookup_hideProofs visible]
    rfl

theorem separates_iff (release : Release) :
    release.revision.unfoldAt history 0 .safe `propIdentity [] =
        release.revision.unfoldAt consumer 0 .safe `propIdentity [] ↔
      release = .v438 := by
  rw [consumer_step]
  cases release <;> simp only [Release.revision, old_step, new_stop] <;> simp

theorem body_bit_iff (release : Release) :
    code release.revision asserted = code release.revision advertised ↔ release = .v438 := by
  simp only [code, unchanged_name, Prod.mk.injEq, true_and]
  cases release <;> simp [Release.revision, asserted, advertised, header, statement, offers]

/-- This lower bound does not assume a particular representation of a
table. Even with the provider and all names fixed, an earlier lookup
needs at least two distinguishable codes. -/
theorem distinguish {K : Type} (key : ConstInfo → K) (read : K → Option (Expr × Expr))
    {release : Release} (earlier : release ≠ .v438)
    (full : read (key asserted) = release.revision.unfoldAt history 0 .safe `propIdentity [])
    (limited : read (key advertised) =
      release.revision.unfoldAt consumer 0 .safe `propIdentity []) :
    key asserted ≠ key advertised := by
  intro eq
  apply earlier
  exact (separates_iff release).mp (full.symm.trans ((congrArg read eq).trans limited))

/-- A proof body can be invisible without changing the judgment that
the client is entitled to make. -/
theorem still_proves :
    TypedDefEq false .strictNeverZero consumer (fun _ => False) 0 .safe []
      (.const `propIdentity []) evidence Revision.OpacityControls.statement := by
  have same : consumer = Revision.visible .v438 history := by
    simp only [consumer, history, Revision.visible, Env.hideProofs, Env.extend, Env.mk.injEq]
    refine ⟨?_, trivial⟩
    funext n
    rw [unchanged_name]
    by_cases h : n = asserted.name <;> simp only [h, ite_true, ite_false] <;> rfl
  rw [same]
  exact still_equal

/-- Equal spelling is insufficient if the alias chosen for a
dependency differs, even when both headers have identical access. -/
theorem dependency_matters {n a b : Name} (different : a ≠ b) (r : Revision) :
    let x := ConstInfo.axiomInfo n 0 (.const a []) false
    let y := ConstInfo.axiomInfo n 0 (.const b []) false
    code r x = code r y ∧ exposed r x ≠ exposed r y := by
  refine ⟨rfl, ?_⟩
  intro h
  exact different (Expr.const.inj (congrArg ConstInfo.type h) |>.1)

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Controls
