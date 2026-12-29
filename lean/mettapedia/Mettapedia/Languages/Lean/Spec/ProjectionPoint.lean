module

public import Mettapedia.Languages.Lean.Spec.ProjectionBeta
public import Mettapedia.Languages.Lean.Spec.CheckControls
import all Lean.Level

/-!
# An indexed family with a field at a variable universe

Point A x has a constructor taking an element of A. The element is
also the index. The family has a single parameter and a single index.
A constructor application takes the parameter and the value. Treating
the index as a second parameter would leave no field to project.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionPoint

open Lean4Lean
open Block Check
open FieldGuard (Instances)
open ProjectionWalk (Parameters Through)

def universe0 := VLevel.param 0
def levels := [universe0]
def type := Expr.forallE (.sort universe0) (.forallE (.bvar 0) (.sort universe0))
def point (a x : Expr) := Expr.app (.app (.const `Guard.Point levels) a) x
def decl : InductDecl where
  uvars := 1
  params := [.sort universe0]
  types := [{
    name := `Guard.Point
    type := type
    indices := [.bvar 0]
    level := universe0
    ctors := [⟨`Guard.Point.mk, [.sort universe0],
      [⟨.bvar 0, .bvar 0, universe0, .nonrecursive⟩], [.bvar 0]⟩]
  }]

def theory := (blockInfos decl false).foldl Env.extend Env.empty

theorem checked (pg : ProjGuardPolicy) :
    checkB true pg Env.empty ((typeInfos decl false).foldl Env.extend Env.empty)
      [] .safe 40 decl = true := by
  cases pg <;> rw [Env.foldl_extend_empty] <;> decide +kernel

theorem names : (blockInfos decl false).map ConstInfo.name =
    [`Guard.Point, `Guard.Point.mk, recName `Guard.Point] := rfl

theorem reserved : ∀ ci ∈ blockInfos decl false, isQuotFamily ci.name = false := by
  intro ci hit
  have inside := List.mem_map_of_mem (f := ConstInfo.name) hit
  rw [names] at inside
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at inside
  rcases inside with h | h | h <;> rw [h] <;>
    simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

theorem admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (Env.empty, fun _ => False)
      (theory, fun df => False ∨ df ∈ blockEqns decl false) :=
  admit_of_checkB (CheckControls.nil_eqs _) (checked pg) rfl (fun h => nomatch h) reserved
    (fun _ _ => rfl) (by rw [names]; simp [recName])

def body := Expr.forallE (.bvar 0) (point (.bvar 1) (.bvar 0))
def header : StructRec :=
  ⟨1, 1, 1, false, `Guard.Point.mk, 1, 1,
    [.sort universe0, .bvar 0], universe0, [.sort universe0, .bvar 0],
    point (.bvar 1) (.bvar 0)⟩

theorem typeInfo :
    theory.lookup `Guard.Point = some (.inductInfo `Guard.Point 1 type 1 1 0
      [`Guard.Point] [`Guard.Point.mk] false false false) := by
  rw [theory, Env.foldl_extend_empty]
  rfl

theorem constructor :
    theory.lookup `Guard.Point.mk = some (.ctorInfo `Guard.Point.mk 1
      (.forallE (.sort universe0) body) `Guard.Point 0 1 1 false) := by
  rw [theory, Env.foldl_extend_empty]
  rfl

theorem record : structRec? theory `Guard.Point = some header := by
  unfold structRec?
  rw [typeInfo]
  dsimp only
  rw [constructor]
  rfl

def ctx : List LocalDecl := [.cdecl (.bvar 0), .cdecl (.sort universe0)]
def obj := (Expr.const `Guard.Point.mk levels).appN [.bvar 1, .bvar 0]
def specialized := Expr.forallE (.bvar 1) (point (.bvar 2) (.bvar 0))

theorem opens : Parameters (header.ctorTy.instL levels) [.bvar 1] specialized :=
  .apply .start

theorem retained :
    ¬ Parameters (header.ctorTy.instL levels) [.bvar 1, .bvar 0] specialized := by
  intro read
  cases read with
  | apply tail =>
    change Parameters specialized [.bvar 0] specialized at tail
    cases tail with
    | apply done =>
      change Parameters (point (.bvar 1) (.bvar 0)) [] specialized at done
      cases done

variable (eqs : Equation → Prop)

theorem parameter :
    Instances theory eqs .safe ctx (.bvar 1) (.bvar 1) (.sort universe0) := by
  intro U us _
  exact .bvar (LocalTyLookup.instL us (show LocalTyLookup ctx 1 (.sort universe0) from .succ .zeroC))

theorem item : Instances theory eqs .safe ctx (.bvar 0) (.bvar 0) (.bvar 1) := by
  intro U us _
  exact .bvar (LocalTyLookup.instL us (show LocalTyLookup ctx 0 (.bvar 1) from .zeroC))

theorem arguments : Through (ProjectionBeta.arguments theory eqs .safe ctx) 0
    (header.ctorTy.instL levels) [.bvar 1, .bvar 0] (point (.bvar 1) (.bvar 0)) :=
  .enter (parameter eqs) (.enter (item eqs) .stop)

theorem family :
    Instances theory eqs .safe ctx (point (.bvar 1) (.bvar 0)) (point (.bvar 1) (.bvar 0))
      (.sort universe0) := by
  have f : Instances theory eqs .safe ctx (.const `Guard.Point levels) (.const `Guard.Point levels)
      (type.instL levels) := ProjectionBeta.constant typeInfo (by decide) (by decide) rfl
  have p : Through (ProjectionBeta.arguments theory eqs .safe ctx) 0 (type.instL levels)
      [.bvar 1, .bvar 0] (.sort universe0) :=
    .enter (parameter eqs) (.enter (item eqs) .stop)
  exact ProjectionBeta.applied p f

end Mettapedia.Languages.Lean.Spec.ProjectionPoint
