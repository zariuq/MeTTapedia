module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyDomains

/-!
# Interpreting sorted indices

Index tuples are dependent sums over declared axes. A parameter
and the list over that parameter are interpreted in the same base.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Paths

open Mettapedia.TypeTheory.MaterialSets.Hypersets

universe u

variable {p n m : ℕ} {Γ : Context p n} {Δ : Context p m}
    {b : Base.{u} p} {axes : List (Axis p)}

def Axis.Value (b : Base.{u} p) : Axis p → Type u
  | .number => ULift ℕ
  | .item j => (b.basic j).carrier
  | .sequence j => List (b.basic j).carrier

noncomputable def Axis.model (b : Base.{u} p) : (a : Axis p) → PresentedType (a.Value b)
  | .number => PresentedType.ordinals
  | .item j => (b.basic j).material
  | .sequence j => (b.basic j).material.lists

def Indices (b : Base.{u} p) : List (Axis p) → Type u
  | [] => PUnit
  | a::as => Σ _ : a.Value b, Indices b as

noncomputable def indices (b : Base.{u} p) :
    (as : List (Axis p)) → PresentedType (Indices b as)
  | [] => PresentedType.onePosition
  | a::as => (a.model b).sum (fun _ => indices b as)

def Access.value (e : Values b Γ) : {s : Slot p} → Access Γ s → s.Value b
  | _,.localAt i => e i
  | _,.left a => (a.value e).1
  | _,.right a => (a.value e).2

def Sequence.value {j : Fin p} (e : Values b Γ) : Sequence Γ j → List (b.basic j).carrier
  | .variableAt a => a.value e
  | .nil _ => []
  | .cons _ x xs => x.value e :: xs.value e

def evaluate (e : Values b Γ) : (a : Axis p) → Coordinate Γ a → a.Value b
  | .number,i => ⟨Index.atEnv (numbers e) i⟩
  | .item _,v => Access.value e v
  | .sequence _,xs => Sequence.value e xs

def Target.run (e : Values b Γ) : {as : List (Axis p)} → Target Γ as → Indices b as
  | [],.done => .unit
  | a::_,.next x xs => ⟨evaluate e a x,xs.run e⟩

def single : ℕ ≃ (Σ _ : ULift.{u} ℕ, PUnit.{u+1}) where
  toFun n := ⟨⟨n⟩,.unit⟩
  invFun x := x.1.down
  left_inv _ := rfl
  right_inv _ := rfl

def Renaming.values (r : Renaming Γ Δ) (e : Values b Δ) : Values b Γ :=
  fun i => get e (r.map i) (r.respects i)

theorem Renaming.agrees (r : Renaming Γ Δ) (e : Values b Δ) :
    numbers (r.values e) = r.pull (numbers e) := by
  funext i
  have move {s t : Slot p} (h : s = t) (u : s.Value b) :
      t.numbers b (h ▸ u) = (h ▸ s.numbers b u) := by cases h; rfl
  exact move (r.respects i) (e (r.map i))

theorem Access.value_rename (r : Renaming Γ Δ) (e : Values b Δ) {s : Slot p} (a : Access Γ s) :
    (a.rename r).value e = a.value (r.values e) := by
  induction a with
  | localAt i =>
    have move {s t : Slot p} (h : s = t) (u : Access Δ s) :
        (h ▸ u : Access Δ t).value e = (h ▸ u.value e) := by cases h; rfl
    exact move (r.respects i) (.localAt (r.map i))
  | left _ ih | right _ ih => simp [Access.rename,Access.value,ih]

variable {j : Fin p}

def Sequence.rename (r : Renaming Γ Δ) : Sequence Γ j → Sequence Δ j
  | .variableAt a => .variableAt (a.rename r)
  | .nil t => .nil (t.rename r)
  | .cons t x xs => .cons (t.rename r) (x.rename r) (xs.rename r)

theorem Sequence.read_rename (r : Renaming Γ Δ) (e : Values b Δ) (s : Sequence Γ j) :
    (s.rename r).value e = s.value (r.values e) := by
  induction s with
  | variableAt a => exact a.value_rename r e
  | nil => rfl
  | cons t x xs h => exact congrArg₂ List.cons (x.value_rename r e) h

theorem Sequence.write_rename (r : Renaming Γ Δ) (s : Sequence Γ j) :
    (s.rename r).raw = Presentation.rename r.map s.raw := by
  induction s <;> simp_all [Sequence.rename,Sequence.raw,Presentation.rename,Access.rename_raw]

def renameAt (r : Renaming Γ Δ) : (a : Axis p) → Coordinate Γ a → Coordinate Δ a
  | .number,i => Index.rename r i
  | .item _,v => Access.rename r v
  | .sequence _,xs => Sequence.rename r xs

def Target.rename (r : Renaming Γ Δ) : {as : List (Axis p)} → Target Γ as → Target Δ as
  | [],.done => .done
  | a::_,.next x xs => .next (renameAt r a x) (xs.rename r)

theorem Target.read_rename (r : Renaming Γ Δ) (e : Values b Δ) (s : Target Γ axes) :
    (s.rename r).run e = s.run (r.values e) := by
  induction s with
  | done => rfl
  | @next a as v rest ih =>
    have head : evaluate e a (renameAt r a v) = evaluate (r.values e) a v := by
      cases a
      · change Index Γ at v
        change ULift.up (Index.atEnv (numbers e) (Index.rename r v)) =
          ULift.up (Index.atEnv (numbers (r.values e)) v)
        rw [Index.read_rename,Renaming.agrees]
      · exact Access.value_rename r e v
      · exact Sequence.read_rename r e v
    exact congrArg₂ (fun x y => (⟨x,y⟩ : Indices b (a::as))) head ih

theorem Target.write_rename (r : Renaming Γ Δ) (s : Target Γ axes) :
    (s.rename r).terms = s.terms.map (Presentation.rename r.map) := by
  induction s with
  | done => rfl
  | @next a as v rest ih =>
    have head : write (Γ := Δ) a (renameAt r a v) =
        Presentation.rename r.map (write (Γ := Γ) a v) := by
      cases a
      · exact Index.write_rename r v
      · exact Access.rename_raw r v
      · exact Sequence.write_rename r v
    exact congrArg₂ List.cons head ih

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
