module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementLimit

/-!
# A sharp horizon and its consequences for compiled proof streams

The revision horizon for m commands can already be tight on one
term and at level zero. The distinction between later agreement
separately and simultaneous agreement persists on the compiled side.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Audit
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)

def alphabet (n : ℕ) := (Finset.range (n+1)).image record

theorem dimension (n : ℕ) : (alphabet n).card = n+1 := by
  rw [alphabet,Finset.card_image_of_injective _ exact_steps,Finset.card_range]

theorem closed (n : ℕ) : ∀ c ∈ alphabet n, reduction.edit c ∈ alphabet n := by
  intro c mem
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
  rw [decreases]
  exact Finset.mem_image.mpr ⟨i-1,Finset.mem_range.mpr (by rw [Finset.mem_range] at hi;omega),rfl⟩

theorem tight (n : ℕ) :
    record n ∈ alphabet n ∧ record 0 ∈ alphabet n ∧
    ∀ k, reduction.edit^[k] (record n) = reduction.edit^[k] (record 0) ↔
      (alphabet n).card - 1 ≤ k := by
  refine ⟨Finset.mem_image.mpr ⟨n,by simp,rfl⟩,Finset.mem_image.mpr ⟨0,by simp,rfl⟩,?_⟩
  intro k
  rw [sharp,dimension,Nat.add_sub_cancel]

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

theorem each (i : ℕ) :
    Translation.compile X a prior reduction.series (strict.pack reduction.series 0 {growing.val.take 0 i}) =
    Translation.compile X a prior reduction.series (strict.pack reduction.series 0 {short.val.take 0 i}) :=
  congrArg _ (finite i)

theorem not_together :
    Flow.compile X a prior reduction.series (stream_strict.pack reduction.series 0 {growing}) ≠
    Flow.compile X a prior reduction.series (stream_strict.pack reduction.series 0 {short}) :=
  (Flow.compile X a prior reduction.series).injective.ne apart

end Audit

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
