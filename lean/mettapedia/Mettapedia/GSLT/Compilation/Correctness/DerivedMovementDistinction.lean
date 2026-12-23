module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementSingle

/-!
# Success without a firing survives under filtered growth

Every interpretation maps an empty path to the empty path at the new
term. Thus even a partial change of language cannot lose such a result.
Two successful empty paths meet exactly when their terms meet.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)

variable {D E : IndDiagram Object}

theorem remains {i : D.I} {x : Pattern} {s : Set (Path (D.F.obj i).stage)}
    (kept : Path.stay x ∈ s) (j : D.I) :
    strict.pack D i s ≠ strict.pack D j ∅ := by
  intro eq
  obtain ⟨l,u,v,same⟩ := (strict.pack_eq ..).mp eq
  have one : Path.stay ((D.F.map u).term x) ∈ paths.direct (D.F.map u) s :=
    ⟨_,kept,(stay ..).mpr rfl⟩
  rw [same,paths.direct_empty] at one
  exact one

/-- A nonempty input can be deleted at a particular leg, in which
case its resulting set contains an empty execution. No later partial
interpretation can turn this success into a missing result. -/
theorem success {f : D.value ⟶ E.value} {i : D.I} {j : E.I}
    {r : D.F.obj i ⟶ E.F.obj j} (leg : Represents f i j r)
    {p : Path (D.F.obj i).stage} {y : Pattern} (yes : r.carries p (Path.stay y)) (k : E.I) :
    strict.send f (strict.pack D i {p}) ≠ strict.pack E k ∅ := by
  rw [strict.send_pack leg]
  exact remains (D := E) (i := j) (s := paths.direct r {p}) (x := y)
    ⟨p,Set.mem_singleton _,yes⟩ k

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

theorem distinguish {f : D.value ⟶ E.value} {i : D.I} {j : E.I}
    {r : D.F.obj i ⟶ E.F.obj j} (leg : Represents f i j r)
    {p : Path (D.F.obj i).stage} {y : Pattern} (yes : r.carries p (Path.stay y)) (k : E.I) :
    (Translation.exact X a prior).send f
        (Translation.compile X a prior D (strict.pack D i {p})) ≠
      Translation.compile X a prior E (strict.pack E k ∅) := by
  rw [← Translation.square]
  exact (Translation.compile X a prior E).injective.ne (success leg yes k)

theorem same_result {i : D.I} {x y : Pattern} :
    strict.pack D i {Path.stay x} = strict.pack D i {Path.stay y} ↔
      ∃ (j : D.I) (u : i ⟶ j), (D.F.map u).term x = (D.F.map u).term y := by
  have move {j : D.I} (u : i ⟶ j) (z : Pattern) :
      paths.direct (D.F.map u) {Path.stay z} = {Path.stay ((D.F.map u).term z)} := by
    ext p
    exact (paths.mem_direct_singleton ..).trans (stay ..)
  rw [strict.pack_eq_at]
  refine exists_congr fun j => exists_congr fun u => ?_
  erw [move,move,Set.singleton_eq_singleton_iff]
  exact ⟨fun h => congrArg Path.start h,fun eq => congrArg Path.stay eq⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
