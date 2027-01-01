module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObservation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingPrincipal

/-!
# Distinguishing the first type argument of an abstract family

Instantiate the family by a method sending A and its dependent
suffix to the function type A → R. Splitting a product comparison
then recovers a path between the two supplied types. The construction
works for every predicate, even on large types, by impredicativity.
It also works for a family of types when the function type fits the
declared result universe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObservation

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)
open ProjectionWalk (Through)
open TypedProjection (Typed)
open TypeGeneration (Path)
open Expr

variable {t : Theory} {U i j : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {u v : VLevel} {A B R T : Expr} {xs ys : List Expr}
    (closed : EnvClosed t.visible t.equations)

local notation "J" => Revision.Derives t U s

def tag (A R : Expr) := Expr.forallE A R.lift
def observer (u : VLevel) (T R : Expr) :=
  Expr.lam (.sort u) (ignore T (tag (.bvar 0) R.lift))

/-- The suffix terms are independent of the family variable. They
can vary between the two sides, including their types. -/
def call (A : Expr) (xs : List Expr) :=
  (Expr.app (.bvar 0) A.lift).appN (xs.map Expr.lift)

theorem call_inst (A h : Expr) (xs : List Expr) :
    (call A xs).inst h = (Expr.app h A).appN xs := by
  rw [call,inst_appN,List.map_map]
  have remove : (fun e : Expr => e.inst h) ∘ Expr.lift = id :=
    funext fun _ => inst_lift_self ..
  rw [remove,List.map_id]
  have head : (Expr.bvar 0).inst h = h := by rw [inst_bvar_self,liftN_zero]
  exact congrArg (·.appN xs) (congrArg₂ Expr.app head (inst_lift_self ..))

theorem tag_inst (R A : Expr) : (tag (.bvar 0) R.lift).inst A = tag A R := by
  have x : (Expr.bvar 0).inst A = A := by rw [inst_bvar_self,liftN_zero]
  have y : R.lift.lift.inst A 1 = R.lift := by
    unfold lift
    rw [← liftN_inst_lo R.lift A 1 0 0 (Nat.zero_le _)]
    rw [lift,inst_lift_self]
  exact congrArg₂ Expr.forallE x y

structure Carrier (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (u v : VLevel) (R : Expr) : Prop where
  domain : u.WF U
  range : v.WF U
  level : VLevel.imax u v ≈ v
  type : Revision.Derives t U s Γ R R (.sort v)

theorem predicate (wf : u.WF U) (prop : J Γ R R (.sort .zero)) :
    Carrier t U s Γ u .zero R :=
  ⟨wf,trivial,VLevel.imax_zero,prop⟩

variable (result : Carrier t U s Γ u v R)
    (tail : Returns t U s v (.cdecl (.sort u) :: Γ) T)
include closed result tail

theorem under :
    J (.cdecl (.sort u) :: Γ) (ignore T (tag (.bvar 0) R.lift))
      (ignore T (tag (.bvar 0) R.lift)) T := by
  apply tail.method closed
  have outer : J (.cdecl (.sort u) :: Γ) (.bvar 0) (.bvar 0) (.sort u) := .bvar .zeroC
  exact .defeqDF (.sortDF (l := .imax u v) (l' := v) ⟨result.domain,result.range⟩ result.range result.level)
    (.forallEDF outer ((result.type.weak closed _).weak closed _))

theorem typed :
    J Γ (observer u T R) (observer u T R) (.forallE (.sort u) T) :=
  .lamDF (.sortDF result.domain result.domain rfl) (under closed result tail)

theorem read (input : J Γ A A (.sort u))
    (args : Through (Typed t U s Γ) i (T.inst A) xs (.sort v)) :
    J Γ ((Expr.app (observer u T R) A).appN xs) (tag A R) (.sort v) := by
  have step := Revision.Derives.beta (under closed result tail) input
  rw [tail.inst,tag_inst] at step
  have tagType : J Γ (tag A R) (tag A R) (.sort v) :=
    .defeqDF (.sortDF (l := .imax u v) (l' := v) ⟨result.domain,result.range⟩ result.range result.level)
      (.forallEDF input (result.type.weak closed _))
  have more := tail.supply closed (d := .cdecl (.sort u)) input .zero
  exact (at_arguments step args).trans (more.value closed tagType args)

/-- Only inversion of product domains is needed from the ambient
theory. The two payload lists need no pairwise comparison. -/
theorem first_type
    (domains : ∀ ⦃X Y Z W⦄, Path t U s Γ (.forallE X Y) (.forallE Z W) → Path t U s Γ X Z)
    (left : J Γ A A (.sort u)) (right : J Γ B B (.sort u))
    (first : Through (Typed t U s Γ) i (T.inst A) xs (.sort v))
    (second : Through (Typed t U s Γ) j (T.inst B) ys (.sort v))
    (same : J (.cdecl (.forallE (.sort u) T) :: Γ) (call A xs) (call B ys) (.sort v)) :
    Path t U s Γ A B := by
  have tested := same.inst_cdecl closed (typed closed result tail)
  rw [call_inst,call_inst] at tested
  have path := (read closed result tail left first).symm.trans
    (tested.trans (read closed result tail right second))
  exact domains (Path.one path)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObservation
