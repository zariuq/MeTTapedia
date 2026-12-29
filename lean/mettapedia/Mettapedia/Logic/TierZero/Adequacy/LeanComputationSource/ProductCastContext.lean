module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductVariableControl

/-!
# A neutral transport between different fibres

The context has a carrier, two variables of that carrier and
a proof of their equality. A family P and a second family Q
depend on the first variable supplied to them. The final
argument has type P y, while the minor takes an argument at P x.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace ProductObservation

open ShapeLogRelCore (SafeCtx)
open EqualityModel (base)
open EqualityRecursion (relation)
open Equality (indicesContext one two)
namespace DependentCast

abbrev H := relation one (.bvar 2) (.bvar 1) (.bvar 0)
abbrev P := Expr.forallE (.bvar 3) (.sort one)
abbrev Q := Expr.forallE (.bvar 4) (.forallE (.app (.bvar 1) (.bvar 0)) (.sort one))
abbrev entries := [Expr.app (.bvar 1) (.bvar 3),Q,P,H,Expr.bvar 1]
abbrev scope := indicesContext entries

abbrev D := Revision.Derives base 0 .safe
abbrev J := D scope

abbrev carrier := Expr.bvar 6
abbrev x := Expr.bvar 5
abbrev y := Expr.bvar 4
abbrev h := Expr.bvar 3
abbrev first := Expr.bvar 2
abbrev second := Expr.bvar 1
abbrev a := Expr.bvar 0
abbrev fiber (i : Expr) := first.app i
abbrev maps (i : Expr) := Expr.forallE (fiber i) (.sort one)
abbrev witness (i : Expr) := relation one carrier x i

theorem valid : SafeCtx base 0 scope := by
  let C₁ := Equality.atCarrier one []
  let C₂ := Equality.atIndex one []
  let C₃ := LocalDecl.cdecl (.bvar 1) :: C₂
  let C₄ := LocalDecl.cdecl H :: C₃
  let C₅ := LocalDecl.cdecl P :: C₄
  let C₆ := LocalDecl.cdecl Q :: C₅
  have sort : ∀ Γ, D Γ (.sort one) (.sort one) (.sort two) :=
    fun _ => .sortDF trivial trivial rfl
  have start : SafeCtx base 0 C₁ := .cdecl .nil (sort _)
  have old : SafeCtx base 0 C₂ := .cdecl start (u := one) (.bvar .zeroC)
  have both : SafeCtx base 0 C₃ := .cdecl old (u := one) (.bvar (.succ .zeroC))
  have proof : D C₃ H H (.sort .zero) :=
    EqualityRecursion.compare_indices (.refl base) (u := one) (A := .bvar 2)
      (a := .bvar 1) (b := .bvar 0) trivial (.bvar (.succ (.succ .zeroC)))
      (.bvar (.succ .zeroC)) (.bvar .zeroC)
  have middle : SafeCtx base 0 C₄ := .cdecl both proof
  have init : SafeCtx base 0 C₅ :=
    .cdecl middle (.forallEDF (u := one) (.bvar (.succ (.succ (.succ .zeroC)))) (sort _))
  have input : D (.cdecl (.bvar 4) :: C₅) (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 1) (.bvar 0)) (.sort one) :=
    .appDF (A := .bvar 5) (B := .sort one) (.bvar (.succ .zeroC)) (.bvar .zeroC)
  have later : SafeCtx base 0 C₆ :=
    .cdecl init (.forallEDF (u := one) (.bvar (.succ (.succ (.succ (.succ .zeroC)))))
      (.forallEDF input (sort _)))
  exact .cdecl later (u := one)
    (.appDF (A := .bvar 5) (B := .sort one) (.bvar (.succ .zeroC)) (.bvar (.succ (.succ (.succ .zeroC)))))

theorem kind : J carrier carrier (.sort one) :=
  .bvar (.succ (.succ (.succ (.succ (.succ (.succ .zeroC))))))

theorem left : J x x carrier := .bvar (.succ (.succ (.succ (.succ (.succ .zeroC)))))
theorem right : J y y carrier := .bvar (.succ (.succ (.succ (.succ .zeroC))))
theorem proof : J h h (witness y) := .bvar (.succ (.succ (.succ .zeroC)))
theorem family : J first first (.forallE carrier (.sort one)) := .bvar (.succ (.succ .zeroC))
theorem argument : J a a (fiber y) := .bvar .zeroC

theorem at_index {i : Expr} (typed : J i i carrier) : J (fiber i) (fiber i) (.sort one) :=
  .appDF family typed

theorem apart : ¬ J x y carrier :=
  Equality.separate (ds := entries) SortObservation.equality_base.toModel
    (ShapeSoundCore.InertCtx.levelScope_of_closed SortObservation.equality_base.closed
      (ShapeCalculus.context valid)) (by decide : 4 < entries.length)

end DependentCast

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
