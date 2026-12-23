module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages
public import Mettapedia.GSLT.Compilation.Correctness.ModalReceipts

/-!
# Modal guards on a received world

The generated transition theory uses the actual admitted firings as edges.
A positive possibility carries one such firing. A negative possibility
requires a complete frontier. The receipt is data at the rule site.
The present receipt library uses small state spaces.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages

open Interface (Frames Execution)
open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.Correctness.ModalReceipts
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {X : Frames Tm Hom} {W I : Type} [DecidableEq I] {F : W → Type}
  (A : Execution X I W F) {Atom : Type} (observe : Atom → W → Bool)

def theory : GSLT where
  Term := W
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites := A.Moves
  rewrites_resp_left := by rintro x _ y rfl h; exact ⟨y,h,rfl⟩
  rewrites_resp_right := by rintro x y _ h rfl; exact h

def readings : Readings (theory A) Atom where
  valuation a := ⟨fun s => observe a s = true, by intro x y h; cases h; rfl⟩
  Literal a x b := PLift (observe a x = b)
  valid := by
    rintro a x b ⟨eq⟩
    exact iff_of_eq (congrArg (· = true) eq)
  Edge x := {f : F x // A.allows f}
  target e := A.result e.val e.property
  checked e := ⟨e.val,e.property,rfl⟩

theorem supplied : Supplied (readings A observe) where
  literal a x b h := ⟨⟨Bool.eq_iff_iff.mpr h⟩⟩
  step := by rintro x y ⟨f,h,rfl⟩; exact ⟨⟨f,h⟩,rfl⟩

/-- The selected program asks a question of the *private result* before
publishing it. A negative test uses a negative receipt directly. -/
def asks (q : Question Atom) (b : Bool) : Policy X A :=
  fun _ _ after _ => Receipt (readings A observe) q after b

variable {A observe} {q : Question Atom} {b : Bool}

theorem native (p : Trial A (asks A observe q b)) :
    (gsltOSLF (theory A)).satisfies (S := ()) p.after
      (formulaNativeType (IndexedOperational.logic (readings A observe).valuation) q).pred ↔ b = true :=
  Receipt.native p.permitted

theorem no_contradiction (p : Trial A (asks A observe q true))
    (negative : Receipt (readings A observe) q p.after false) : False :=
  Receipt.consistent p.permitted negative

/-- Guard availability for a specified path. Only completeness requires
finite branching. A finite search budget is no substitute for coverage. -/
theorem admits_test_iff (finite : (IndexedOperational.logic (readings A observe).valuation).ImageFiniteModulo)
    {Slot : Type} [DecidableEq Slot] (s : State (Term Tm W) Slot) (i j : Slot)
    (mode : Access) (x y : W) (path : A.Path x y) (q : Question Atom) (b : Bool) :
    (∃ h : Receipt (readings A observe) q y b,
      (offer s.frame (⟨mode,x,y,path,h⟩ : Trial A (asks A observe q b)) i j).Admits (extend X W) s) ↔
      ((IndexedOperational.logic (readings A observe).valuation).sat q y ↔ b = true) ∧
        (extend X W).Solvable s.knowledge ∧ s.label i = .inr x ∧ i ∈ s.present ∧
          (mode = .move → j ∉ s.present) := by
  constructor
  · rintro ⟨receipt,ok⟩
    exact ⟨receipt.sound, (admits_iff _ _ _ _).mp ok⟩
  · rintro ⟨semantic,ok⟩
    obtain ⟨receipt⟩ := (exists_iff (p := q) (x := y) (b := b) (supplied A observe) finite).mpr semantic
    exact ⟨receipt,(admits_iff _ _ _ _).mpr ok⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages
