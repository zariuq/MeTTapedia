module

/-!
# Which solutions a binding leaves visible

An observer may identify assignments that differ on hidden names. A
refinement is invisible to all such observations exactly when every old
solution has a new representative in its class. Test the whole class at
once, since separately possible values may have become correlated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.VisibleSolutions

universe u v w
variable {M : Type u} {agree : M → M → Prop} {old new : M → Prop}

def Preserves (agree : M → M → Prop) (old new : M → Prop) : Prop :=
  ∀ x, old x → ∃ y, new y ∧ agree y x

def ReadsOnly (agree : M → M → Prop) (p : M → Prop) : Prop :=
  ∀ x y, agree x y → (p x ↔ p y)

theorem possible_iff (keep : Preserves agree old new) (restrict : ∀ x, new x → old x)
    {p : M → Prop} (locality : ReadsOnly agree p) :
    (∃ x, new x ∧ p x) ↔ ∃ x, old x ∧ p x := by
  constructor
  · rintro ⟨x, hx, px⟩
    exact ⟨x, restrict x hx, px⟩
  · rintro ⟨x, hx, px⟩
    obtain ⟨y, hy, same⟩ := keep x hx
    exact ⟨y, hy, (locality y x same).mpr px⟩

theorem reflect (keep : Preserves agree old new) {p : M → Prop} (locality : ReadsOnly agree p)
    (after : ∀ y, new y → p y) (x : M) (hx : old x) : p x := by
  obtain ⟨y, hy, same⟩ := keep x hx
  exact (locality y x same).mp (after y hy)

/-- The separating observation asks whether the visible assignment
still has a representative. It gives the extension witness directly. -/
theorem preserves_iff_reflects (eqv : Equivalence agree) :
    Preserves agree old new ↔
      ∀ p : M → Prop, ReadsOnly agree p → (∀ y, new y → p y) → ∀ x, old x → p x := by
  refine ⟨fun keep _ => reflect keep, fun reflects => ?_⟩
  apply reflects (fun x => ∃ y, new y ∧ agree y x)
  · intro x y same
    exact ⟨fun ⟨z, hz, zx⟩ => ⟨z, hz, eqv.trans zx same⟩,
      fun ⟨z, hz, zy⟩ => ⟨z, hz, eqv.trans zy (eqv.symm same)⟩⟩
  · exact fun y hy => ⟨y, hy, eqv.refl y⟩

/-- Agreement on every visible name, including dependently typed fields. -/
theorem agreement {I : Type v} {V : I → Type w} (visible : I → Prop) :
    Equivalence (fun x y : ∀ i, V i => ∀ i, visible i → x i = y i) where
  refl _ _ _ := rfl
  symm same i h := (same i h).symm
  trans one two i h := (one i h).trans (two i h)

end Mettapedia.Languages.ProcessCalculi.VisibleSolutions
