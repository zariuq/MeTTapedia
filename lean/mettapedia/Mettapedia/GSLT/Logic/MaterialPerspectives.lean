module

public import Mettapedia.GSLT.Core.Ultrainfinite
public import Mettapedia.SetTheory.Hyperuniverse.Observation

/-!
# Material perspectives: the same observations, two different apices

A cone in types models the graded readouts, not the syntax of a set
theory. It reconstructs the compact completion. The identical diagram
under all hypersets has a split comparison map but is not a limit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Ultrainfinite.Material

open CategoryTheory CategoryTheory.Limits Opposite
open Mettapedia.SetTheory.Hyperuniverse
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Mettapedia.SetTheory.OpenTower.AntiFounded

noncomputable section

def stages : ℕᵒᵖ ⥤ Type 1 where
  obj n := ULift.{1} (Stage n.unop)
  map {n k} f := TypeCat.ofHom fun x =>
    ULift.up (below n.unop x.down k.unop (leOfHom f.unop))
  map_id n := by
    ext x
    exact below_self _ _
  map_comp {n k j} f g := by
    ext x
    change below n.unop x.down j.unop _ =
      below k.unop (below n.unop x.down k.unop _) j.unop _
    have hp := stagePoint_proj n.unop x.down
    rw [← hp, proj_below, proj_below, proj_below]

def views (A : Type 1) (read : A → N) : PerspectiveCone stages where
  cone := {
    pt := A
    π := {
      app := fun n => TypeCat.ofHom fun x => ULift.up (proj n.unop (read x))
      naturality := by
        intro n k f
        ext x
        exact congrArg ULift.up (proj_below (read x) n.unop k.unop (leOfHom f.unop)).symm
    }
  }

def compact := views (ULift.{1} N) ULift.down
def material := views HSet.{0} shadow

def assemble (s : Cone stages) (x : s.pt) : N where
  atStage n := (s.π.app (op n) x).down
  compat n := by
    have e := ConcreteCategory.congr_hom (s.w (homOfLE (Nat.le_succ n)).op) x
    change ULift.up (below (n+1) _ n _) = _ at e
    simpa [below, below_self] using! congrArg ULift.down e

theorem compact_reconstructs : compact.Reconstructs := by
  refine ⟨{ lift := fun s => TypeCat.ofHom fun x => ULift.up (assemble s x)
            fac := ?_, uniq := ?_ }⟩
  · intro s j
    rfl
  · intro s f h
    ext x
    apply ULift.ext
    apply N.ext
    funext n
    exact congrArg ULift.down (ConcreteCategory.congr_hom (h (op n)) x)

def forget : material.ambient ⟶ compact.ambient :=
  TypeCat.ofHom fun x => ULift.up (shadow x)

def realize : compact.ambient ⟶ material.ambient :=
  TypeCat.ofHom fun p => decorateN p.down

theorem forget_projects (n : ℕᵒᵖ) :
    forget ≫ compact.project n = material.project n := rfl

theorem section_law : realize ≫ forget = 𝟙 compact.ambient := by
  ext p
  exact congrArg ULift.up (shadow_decorateN p.down)

theorem material_not_reconstructed : ¬ material.Reconstructs := by
  rintro ⟨limit⟩
  let a : PUnit.{2} ⟶ material.ambient := TypeCat.ofHom fun _ => chains
  let b : PUnit.{2} ⟶ material.ambient :=
    TypeCat.ofHom fun _ => (insert HSet.quineAtom chains : HSet.{0})
  have equal : a = b := by
    apply limit.hom_ext
    intro j
    ext z
    exact congrArg (fun p => ULift.up (proj j.unop p)) chains_collision.{0}.1
  exact chains_collision.{0}.2 (ConcreteCategory.congr_hom equal PUnit.unit)

/-- Even throwing away an arbitrary finite prefix loses no information
on coherent observations. This need not hold for arbitrary streams. -/
theorem tail_iff (p q : N) (k : ℕ) :
    (∀ n ≥ k, proj n p = proj n q) ↔ p = q := by
  refine ⟨fun h => ?_, fun e n _ => e ▸ rfl⟩
  apply N.ext
  funext n
  have e := congrArg (fun z => below (max k n) z n (le_max_right k n))
    (h _ (le_max_left k n))
  rw [proj_below, proj_below] at e
  exact e

end

end Mettapedia.GSLT.Ultrainfinite.Material

end
