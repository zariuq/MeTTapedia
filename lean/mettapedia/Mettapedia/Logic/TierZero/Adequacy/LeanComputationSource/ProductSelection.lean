module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSaturation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSupports

/-!
# Selecting the observations of a dependent minor

Given a minor and a proposed result type, retain a supported
family of the minor's observations that has typing witnesses at
the result. The family can grow by union. At a reflexive call
the known typing of the minor recovers all of its observations.
This supplies the lower bound as well as the upper bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace ProductObservation

variable {w : Target} {x : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}

def Select (w : Target) (X Y : Data) : Data := fun p =>
  ∃ I, Supplies X I ∧ Realizes w (Given w I) Y ∧ Given w I p

theorem Select.closed (w : Target) (X Y : Data) : Closed w (Select w X Y) := by
  rintro p q low ⟨I,got,typed,seen⟩
  exact ⟨I,got,typed,Given.closed _ _ low seen⟩

theorem Select.realizes (w : Target) (X Y : Data) : Realizes w (Select w X Y) Y := by
  rintro p ⟨I,got,typed,seen⟩
  obtain ⟨r,q,read,low,kind,ty⟩ := typed seen
  exact ⟨r,q,⟨I,got,typed,read⟩,low,kind,ty⟩

theorem Select.upper (closed : Closed w X) : Select w X Y ≤ X := by
  rintro _ ⟨I,got,_,seen⟩
  exact got.use closed seen

theorem Select.maximal (closed : Closed w Z) (valid : Realizes w Z Y) (supplies : Z ≤ X) :
    Z ≤ Select w X Y := by
  intro p h
  obtain ⟨I,ok,more,typed⟩ := valid.saturate closed (Supplies.one.mpr h)
  exact ⟨I,fun r h => supplies r (ok h),typed,Given.supplies _ _ (more (single.mpr rfl))⟩

theorem Select.full (closed : Closed w X) (valid : Realizes w X Y) :
    Select w X Y = X := by
  funext p
  exact propext ⟨Select.upper closed p,Select.maximal closed valid (fun _ x => x) p⟩

theorem Select.mono {X' Y' : Data} (left : X ≤ X') (right : Y ≤ Y') :
    Select w X Y ≤ Select w X' Y' := by
  rintro p ⟨I,got,typed,seen⟩
  exact ⟨I,fun q h => left q (got h),typed.mono right,seen⟩

theorem Supported.select {seed : Data} {f g : Inputs → Data}
    (value : Supported seed X f) (result : Supported seed Y g) :
    Supported seed (Select w X Y) (fun I => Select w (f I) (g I)) := by
  refine ⟨fun _ _ h => Select.mono (value.increase h) (result.increase h),?_⟩
  rintro p ⟨I,got,typed,seen⟩
  obtain ⟨_,first,input⟩ := value.all got
  obtain ⟨_,second,check⟩ := result.domain typed
  obtain ⟨_,both,l,r⟩ := union first second
  exact ⟨_,both,I,fun q h => value.increase l q (input h),check.mono (result.increase r),seen⟩

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
