module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEqualityDomains

/-!
# The six domains of Eq.rec under their own binders

The minor refers to the reflexive instance of the motive. The
last domain mentions the newly introduced index. All lookups
and applications below are at those dependent types, also for
different but equivalent universe parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)

namespace ProductObservation

open ProjectionShapes (Constant)
open EqualityShapes (motive minorTy)
open EqualityRecursion (relation resultType)

namespace Equality

variable {w : Target} {C : Interpretation} {c : Constant} {Γ : List LocalDecl}
    {u u' v v' : VLevel} {A a b : Expr}

abbrev atCarrier (u : VLevel) (Γ : List LocalDecl) := LocalDecl.cdecl (.sort u) :: Γ
abbrev atIndex (u : VLevel) (Γ : List LocalDecl) := LocalDecl.cdecl (.bvar 0) :: atCarrier u Γ
abbrev atMotive (v u : VLevel) (Γ : List LocalDecl) := LocalDecl.cdecl (motive v u) :: atIndex u Γ
abbrev atMinor (v u : VLevel) (Γ : List LocalDecl) := LocalDecl.cdecl (minorTy u) :: atMotive v u Γ
abbrev atOther (v u : VLevel) (Γ : List LocalDecl) := LocalDecl.cdecl (.bvar 3) :: atMinor v u Γ

abbrev proofType (u : VLevel) := relation u (.bvar 4) (.bvar 3) (.bvar 0)

abbrev atProof (v u : VLevel) (Γ : List LocalDecl) :=
  LocalDecl.cdecl (proofType u) :: atOther v u Γ

abbrev output := resultType (.bvar 3) (.bvar 1) (.bvar 0)
abbrev loop (u : VLevel) := EqualityRecursion.reflexive u (.bvar 3) (.bvar 2)

theorem index : Prepared w C (atCarrier u Γ) (.bvar 0) (.bvar 0) (.sort u) :=
  .var .zeroC

theorem other : Prepared w C (atMinor v u Γ) (.bvar 3) (.bvar 3) (.sort u) :=
  .var (.succ (.succ (.succ .zeroC)))

variable (basis : Basis w c C) (levels : Levels w v u v' u')
include basis levels

theorem motives : Prepared w C (atIndex u Γ) (motive v u) (motive v' u')
    (.sort (.imax u (.imax .zero (.succ v)))) := by
  have dom : Prepared w C (atIndex u Γ) (.bvar 1) (.bvar 1) (.sort u) :=
    .var (.succ .zeroC)
  have rel := at_indices (Γ := .cdecl (.bvar 1) :: atIndex u Γ) (A := .bvar 2)
    (a := .bvar 1) (b := .bvar 0) basis levels
    (.var (.succ (.succ .zeroC))) (.var (.succ .zeroC)) (.var .zeroC)
  exact dom.product basis.model (rel.product basis.model
    (.sort levels.result levels.otherResult levels.results))

theorem minors : Prepared w C (atMotive v u Γ) (minorTy u) (minorTy u') (.sort v) := by
  have fn : Prepared w C (atMotive v u Γ) (.bvar 0) (.bvar 0)
      (.forallE (.bvar 2) (.forallE (relation u (.bvar 3) (.bvar 2) (.bvar 0)) (.sort v))) :=
    .var .zeroC
  have arg : Prepared w C (atMotive v u Γ) (.bvar 1) (.bvar 1) (.bvar 2) :=
    .var (.succ .zeroC)
  have proof := at_loop basis levels (.var (.succ (.succ .zeroC))) arg
  have applyIndex := fn.app basis.stable arg
  change Prepared _ _ _ _ _ (.forallE (relation u (.bvar 2) (.bvar 1) (.bvar 1)) (.sort v)) at applyIndex
  exact applyIndex.app basis.stable proof

theorem major : Prepared w C (atOther v u Γ) (proofType u) (proofType u') (.sort .zero) :=
  at_indices basis levels (.var (.succ (.succ (.succ (.succ .zeroC)))))
    (.var (.succ (.succ (.succ .zeroC)))) (.var .zeroC)

theorem reflexive : Prepared w C (atMinor v u Γ) (loop u) (loop u')
    (relation u (.bvar 3) (.bvar 2) (.bvar 2)) :=
  at_loop basis levels other (.var (.succ (.succ .zeroC)))

omit levels in
theorem applied : Prepared w C (atProof v u Γ) output output (.sort v) := by
  have fn : Prepared w C (atProof v u Γ) (.bvar 3) (.bvar 3)
      (.forallE (.bvar 5) (.forallE (relation u (.bvar 6) (.bvar 5) (.bvar 0)) (.sort v))) :=
    .var (.succ (.succ (.succ .zeroC)))
  have arg : Prepared w C (atProof v u Γ) (.bvar 1) (.bvar 1) (.bvar 5) := .var (.succ .zeroC)
  have applyIndex := fn.app basis.stable arg
  change Prepared _ _ _ _ _ (.forallE (relation u (.bvar 5) (.bvar 4) (.bvar 1)) (.sort v)) at applyIndex
  exact applyIndex.app basis.stable (.var .zeroC)

end Equality

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
