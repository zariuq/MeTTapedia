module

public import Mettapedia.Languages.Lean.Spec.Versions.Quotient
public import Mettapedia.Languages.Lean.Spec.NestedClaims

/-!
# When the block's own type names enter scope

Public families are checked before their names are available. An
auxiliary family stands for an earlier container applied to arguments
which may mention one of the new names. It is checked after the public
type formers and before the constructors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Layout

open Block

def Formation (v : Revision) (J : Judgment) (old : InductDecl → Prop)
    (JT : Judgment) (d : InductDecl) (marked : Bool := false) : Prop :=
  match v with
  | .v436 => WF J old JT d marked
  | .v438 => Nested.Staged J old JT d marked

variable {v : Revision} {J J' JT JT' : Judgment} {old newer : InductDecl → Prop}
    {d : InductDecl} {marked : Bool}

theorem Formation.mono (h : Formation v J old JT d marked)
    (before : ∀ U Γ e f A, J U Γ e f A → J' U Γ e f A)
    (prior : ∀ c, old c → newer c)
    (later : ∀ U Γ e f A, JT U Γ e f A → JT' U Γ e f A) :
    Formation v J' newer JT' d marked := by
  cases v with
  | v436 => exact WF.mono before prior later h
  | v438 =>
    change Nested.Staged J old JT d marked at h
    exact ⟨h.positive,h.copies,h.params.mono before,
      fun t m => (h.declared t m).mono before prior,
      fun t m => (h.applied t m).mono later prior,
      fun dc m => (h.constructors dc m).mono later⟩

theorem Formation.together (h : Formation v J old JT d marked)
    (raise : ∀ U Γ e f A, J U Γ e f A → JT U Γ e f A) : WF JT old JT d marked := by
  cases v with
  | v436 => exact WF.mono raise (fun _ => id) (fun _ _ _ _ _ => id) h
  | v438 => exact Nested.Staged.together h raise

theorem Formation.typeInfos_closed (h : Formation v J old JT d marked) (closed : J.Closed) (u : Bool) :
    ∀ ci ∈ typeInfos d u, ci.type.ClosedN 0 := by
  cases v with
  | v436 => exact WF.typeInfos_closed closed h u
  | v438 =>
    change Nested.Staged J old JT d marked at h
    intro ci m
    obtain ⟨t,here,rfl⟩ := List.mem_map.mp m
    have formed := (h.declared t here).2.2.2
    rw [InductDecl.container_of_take here] at formed
    obtain ⟨_,ty⟩ := formed
    exact (closed (Γ := []) trivial ty).1

theorem Formation.positive (h : Formation v J old JT d marked) : 0 < d.norig := by
  cases v with
  | v436 => exact h.1
  | v438 => exact Nested.Staged.positive h

theorem Formation.ordinary (v : Revision) (flat : d.norig = d.ntypes) :
    Formation v J old JT d marked ↔ WF J old JT d marked := by
  cases v with
  | v436 => exact Iff.rfl
  | v438 => exact Nested.ordinary_iff flat

theorem ordinary_of_check {ext pg E ET eqL safety fuel}
    (checked : Check.checkB ext pg E ET eqL safety fuel d = true) : d.norig = d.ntypes := by
  by_cases opposite : d.norig = d.ntypes
  · exact opposite
  have wrong : d.norig ≠ d.types.length := opposite
  simp [Check.checkB,blockClaims,wrong] at checked

end Mettapedia.Languages.Lean.Spec.Revision.Layout
