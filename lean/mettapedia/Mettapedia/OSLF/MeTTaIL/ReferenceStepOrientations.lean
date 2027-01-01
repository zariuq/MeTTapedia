module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-!
# Controls: orientations and places of equations that declare nothing

An equation that declares no binding dependency is read by the capture convention. An orientation is read when its
matched side stands under its capture binders and the other side uses every value under at least those
(`ReferenceStep.readsOriented`). The equation keeps its places (`EquationSemantics.keepsPlace`) when both
orientations are read and neither side uses a value deeper than the other captures it; plain substitution then
instantiates it. Otherwise each value is lifted from the binders it is captured under to those it is used under
(`EquationInstanceAt.moving`).

- **Positive: places kept.** `F(X, Y) = F(Y, X)` has no binder, and `G(^x. X) = H(^x. X)` uses `X` on each side under
  the binder it is captured under: both keep their places. Their instances are plain substitutions.
- **Negative: a value moves.** Eta, `^x. App(M, #0) = M`, captures `M` under one binder on the left and uses it under
  none on the right. Its forward orientation is not read, since its value may name the binder it leaves; its reverse
  orientation is read and moves `M` under the binder.
- **Positive: the moving instance.** Under an outer binder, `#0` reads back through eta as `^x. App(#1, #0)`: the value
  is lifted past the new binder.
- **Negative: plain substitution is not an instance.** It would give `^x. App(#0, #0)`, where the new binder captures
  the value. No instance relates `#0` to it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStepOrientations

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator PremisesAt)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (readsOriented)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationInstanceAt keepsPlace readsRaw)

/-- `F(X, Y) = F(Y, X)`. -/
def swap : Equation where
  name := "Swap"
  typeContext := [("X", .base "T"), ("Y", .base "T")]
  premises := []
  left := .apply "F" [.fvar "X", .fvar "Y"]
  right := .apply "F" [.fvar "Y", .fvar "X"]

/-- `G(^x. X) = H(^x. X)`. -/
def rename : Equation where
  name := "Rename"
  typeContext := [("X", .base "T")]
  premises := []
  left := .apply "G" [.lambda none (.fvar "X")]
  right := .apply "H" [.lambda none (.fvar "X")]

/-- Eta, declaring nothing: `^x. App(M, #0) = M`. -/
def eta : Equation where
  name := "Eta"
  typeContext := [("M", .base "T")]
  premises := []
  left := .lambda none (.apply "App" [.fvar "M", .bvar 0])
  right := .fvar "M"

/-! ## Places kept -/

theorem swap_keepsPlace : keepsPlace swap = true := by decide +kernel

theorem rename_keepsPlace : keepsPlace rename = true := by decide +kernel

/-- A language whose one equation is `F(X, Y) = F(Y, X)`. -/
def swapLanguage : LanguageDef.Source := { LanguageDef.Source.empty "Swap" with equations := [swap] }

/-- **An instance of an equation that keeps its places is a plain substitution.** -/
theorem swap_instance (base : BasePremiseEvaluator) :
    EquationInstanceAt base swapLanguage 0 (.apply "F" [.bvar 0, .bvar 1]) (.apply "F" [.bvar 1, .bvar 0]) :=
  .forward (initialBindings := [("Y", .bvar 1), ("X", .bvar 0)]) (finalBindings := [("Y", .bvar 1), ("X", .bvar 0)])
    (List.mem_singleton.mpr rfl) (by decide +kernel) (by decide +kernel) (.nil _) (by decide +kernel)

/-! ## A value moves -/

theorem eta_moves : keepsPlace eta = false := by decide +kernel

/-- Eta is read by the capture convention: it declares nothing. -/
theorem eta_raw : readsRaw eta = true := by decide +kernel

/-- **Eta's forward orientation is not read**: `M` is captured under the binder and used under none. -/
theorem eta_forward_unread : readsOriented eta .forward = false := by decide +kernel

/-- **Eta's reverse orientation is read**: `M` is captured under no binder. -/
theorem eta_reverse_read : readsOriented eta .reverse = true := by decide +kernel

/-- A language whose one equation is eta. -/
def etaLanguage : LanguageDef.Source := { LanguageDef.Source.empty "Eta" with equations := [eta] }

/-- `^x. App(#1, #0)`: `#0` read back through eta under an outer binder. -/
def expanded : Pattern := .lambda none (.apply "App" [.bvar 1, .bvar 0])

/-- `^x. App(#0, #0)`: plain substitution of `#0` into the left side of eta. -/
def captured : Pattern := .lambda none (.apply "App" [.bvar 0, .bvar 0])

theorem expanded_ne_captured : expanded ≠ captured := by decide

/-- **The moving instance**: the value is lifted past the binder it is moved under. -/
theorem eta_expands (base : BasePremiseEvaluator) : EquationInstanceAt base etaLanguage 0 (.bvar 0) expanded :=
  .moving (equation := eta) (orientation := .reverse) (initialBindings := [("M", .bvar 0)])
    (finalBindings := [("M", .bvar 0)]) (List.mem_singleton.mpr rfl) eta_moves eta_reverse_read (by decide +kernel)
    (.nil _) (by decide +kernel)

/-- **Plain substitution gives no instance**: no instance relates `#0` to `^x. App(#0, #0)`. -/
theorem eta_captured_not_instance (base : BasePremiseEvaluator) (fuel : Nat) :
    ¬ EquationInstanceAt base etaLanguage fuel (.bvar 0) captured := by
  intro step
  cases step with
  | forward member _ _ _ _ plain =>
      rw [List.mem_singleton.mp member] at plain
      exact absurd plain (by decide +kernel)
  | reverse member _ _ _ _ plain =>
      rw [List.mem_singleton.mp member] at plain
      exact absurd plain (by decide +kernel)
  | declared member notRaw _ =>
      rw [List.mem_singleton.mp member] at notRaw
      exact absurd notRaw (by decide +kernel)
  | @moving equation orientation _ _ initial final member _ read matched premises applied =>
      have isEta : equation = eta := List.mem_singleton.mp member
      subst isEta
      cases orientation with
      | forward => exact absurd read (by decide +kernel)
      | reverse =>
          have only : matchPattern eta.right (.bvar 0) = [[("M", .bvar 0)]] := by decide +kernel
          change initial ∈ matchPattern eta.right (.bvar 0) at matched
          rw [only, List.mem_singleton] at matched
          subst matched
          cases premises
          exact expanded_ne_captured (by rw [← applied]; decide +kernel)

end Mettapedia.OSLF.MeTTaIL.ReferenceStepOrientations
