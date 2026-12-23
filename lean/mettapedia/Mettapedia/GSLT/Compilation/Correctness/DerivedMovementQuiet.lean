module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementPositive

/-!
# Silent and positive paths

A path with no proper events yields a checked conversion, at exactly
the depth computed by the summary. A path with a proper event yields
an ordinary positive block. The two forms can be distinguished at a
fixed pair of endpoints.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

open Frames (conversion)
open Relation (TransGen)

/-- Fold a conversion-only path to one checkable derivation. The
original list still records every intermediate representative. -/
def certificate : Word → Option Proof
  | [] => some .refl
  | .convert _ y h :: xs => (certificate xs).map (Proof.trans y h)
  | .fire _ :: _ => none

theorem certificate_iff (xs : Word) : (certificate xs).isSome ↔ Silent xs := by
  induction xs with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons c xs ih =>
    cases c with
    | fire => simp [certificate,Silent,proper,Command.event]
    | convert =>
      rw [certificate,Option.isSome_map]
      exact ih

theorem exact_depth {xs : Word} {h : Proof} (yes : certificate xs = some h) (y : Pattern) :
    summarize y xs = .quiet h.depth := by
  induction xs generalizing h with
  | nil => cases yes;rfl
  | cons c xs ih =>
    cases c with
    | fire => contradiction
    | convert a b p =>
      obtain ⟨q,read,rfl⟩ := Option.map_eq_some_iff.mp yes
      change prepend y _ (summarize y xs) = _
      rw [ih read]
      simp [prepend,Proof.trans,Proof.depth,Proof.depthList,
        EngineCoded.Schematic.Uniform.Conversion.Label.cost]

theorem conversion_proof {xs : Word} {x y : Pattern} {h : Proof}
    (ok : Checked A x y xs) (yes : certificate xs = some h) :
    h.verify A.provider A.definition (.conv x y) := by
  induction xs generalizing h x with
  | nil =>
    cases yes
    obtain rfl := (nil ..).mp ok
    simp [Proof.refl,Proof.verify,EngineCoded.Schematic.Uniform.Conversion.rules,Proof.verifyList]
  | cons c xs ih =>
    cases c with
    | fire => contradiction
    | convert a b p =>
      obtain ⟨q,read,rfl⟩ := Option.map_eq_some_iff.mp yes
      obtain ⟨rfl,here,rest⟩ := (cons ..).mp ok
      exact (Proof.trans_iff ..).mpr ⟨here,ih rest read⟩

theorem silent_iff (A : Stage) (x y : Pattern) :
    (∃ xs, Checked A x y xs ∧ Silent xs) ↔ Equivalent A.provider A.definition x y := by
  constructor
  · rintro ⟨xs,ok,h⟩
    obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp ((certificate_iff ..).mpr h)
    exact ⟨p.depth,Proof.exact_at _ _ _ (conversion_proof ok hit)⟩
  · intro step
    obtain ⟨p,verified⟩ := (Proof.verified_iff A.provider A.definition (.conv x y)).mpr step
    exact ⟨[.convert x y p],(cons ..).mpr ⟨rfl,verified,(nil ..).mpr rfl⟩,rfl⟩

theorem positive_iff (A : Stage) (x y : Pattern) :
    (∃ xs, Checked A x y xs ∧ ¬Silent xs) ↔ TransGen A.execution.Step x y := by
  constructor
  · rintro ⟨xs,yes,productive⟩
    obtain ⟨b,_⟩ := Option.isSome_iff_exists.mp ((Path.returns ⟨x,y,xs,yes⟩).mpr productive)
    exact erase b
  · intro step
    obtain ⟨b⟩ := (inhabited (A := A) (x := x) (y := y)).mpr step
    let p : History A := ⟨x,y,b⟩
    exact ⟨(Path.positive p).steps,(Path.positive p).checked,(Path.returns _).mp
      (Option.isSome_of_eq_some (Path.original p))⟩

theorem reaches (A : Stage) (x y : Pattern) :
    (∃ xs, Checked A x y xs) ↔
      Equivalent A.provider A.definition x y ∨ TransGen A.execution.Step x y := by
  rw [← silent_iff,← positive_iff]
  constructor
  · rintro ⟨xs,yes⟩
    by_cases h : Silent xs
    · exact .inl ⟨xs,yes,h⟩
    exact .inr ⟨xs,yes,h⟩
  rintro (⟨xs,h,_⟩|⟨xs,h,_⟩) <;> exact ⟨xs,h⟩

theorem alternatives (p : Path A) :
    ((certificate p.steps).isSome ∧ p.recover = none) ∨
    (certificate p.steps = none ∧ p.recover.isSome) := by
  by_cases h : Silent p.steps
  · exact .inl ⟨(certificate_iff ..).mpr h,by
      cases eq : p.recover with
      | none => rfl
      | some b => exact ((p.returns.mp (Option.isSome_of_eq_some eq)) h).elim⟩
  exact .inr ⟨by
    cases eq : certificate p.steps with
    | none => rfl
    | some b => exact (h ((certificate_iff ..).mp (Option.isSome_of_eq_some eq))).elim,
    p.returns.mpr h⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
