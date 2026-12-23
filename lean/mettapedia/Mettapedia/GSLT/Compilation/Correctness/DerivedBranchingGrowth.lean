module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockExchange
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# A persistent choice and its terminal obstruction

Keep the language fixed and offer a global exchange of parallel
proofs at every strict refinement. With no last stage, a later
exchange can recover any choice. No transition between distinct
stages needs to be single-valued.

Stopping after the first refinement has a different effect.
Identifying all the connected proofs now lets two maps compose
through different terminal proofs, even when their composite is
the identity. Keeping the full alternatives avoids this behaviour.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Exchange

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

variable {A : Stage} (u : Rule A)

/-- A strict leg admits the entire exchange orbit. -/
def system (J : Type) [PartialOrder J] [DecidableEq J] : J ⥤ Language where
  obj _ := ⟨A⟩
  map {i j} _ := if i = j then 𝟙 _ else arrow u
  map_id _ := ite_eq_left rfl
  map_comp := by
    intro i j k a b
    by_cases ij : i = j
    · subst j
      simp
    by_cases jk : j = k
    · subst k
      simp
    have ne : i ≠ k := fun eq => ij (le_antisymm (leOfHom a) ((leOfHom b).trans eq.ge))
    rw [ite_eq_right ne,ite_eq_right ij,ite_eq_right jk,idempotent]

abbrev stages (J : Type) [PartialOrder J] [DecidableEq J] [IsFiltered J] :
    IndDiagram Language where
  I := J
  F := system u J

section
variable {J : Type} [PartialOrder J] [DecidableEq J] [IsFiltered J]

theorem fixed {i j : J} (v : i ⟶ j) (p : History A) :
    ((stages u J).F.map v).carries p p := by
  change (if i = j then 𝟙 _ else arrow u).carries p p
  split
  · exact image_id p
  · exact keep u _

theorem serial : histories.Serial (stages u J) :=
  fun v p => ⟨p,fixed u v p⟩

theorem changed {i j : J} (v : i ⟶ j) (ne : i ≠ j) (p q : History A) :
    ((stages u J).F.map v).carries p q ↔ (arrow u).carries p q := by
  change (if i = j then 𝟙 _ else arrow u).carries p q ↔ _
  rw [ite_eq_right ne]

theorem absorbs [NoMaxOrder J] : histories.Absorbs (stages u J) := by
  intro i j v p q r
  change ((stages u J).F.map v).carries p q at r
  have pq : (arrow u).carries p q := by
    by_cases same : i = j
    · change (if i = j then 𝟙 _ else arrow u).carries p q at r
      rw [ite_eq_left same] at r
      have eq := Growth.strict.normal _ p q r
      exact eq ▸ keep u p
    · exact (changed u v same p q).mp r
  obtain ⟨k,lt⟩ := exists_gt (j : J)
  let w : (j : J) ⟶ k := homOfLE lt.le
  refine ⟨k,w,fun z hit => ?_⟩
  have ne : i ≠ k := (lt_of_le_of_lt (leOfHom v) lt).ne
  exact (changed u w lt.ne q z).mpr (trans u (inverse u pq)
    ((changed u (v ≫ w) ne p z).mp hit))

theorem ambiguous {i j : J} (v : i ⟶ j) (ne : i ≠ j) (e : Firing A) (diff : u.flip e ≠ e) :
    ¬ histories.Univalent ((stages u J).F.map v) := by
  intro h
  have deliver := (changed u v ne _ _).mpr (exchange u e)
  exact diff (unit_injective (h _ _ _ deliver (fixed u v (unit e))))

/-- Neither a deterministic leg nor an eventual deterministic leg
is required for absorption. -/
theorem always_ambiguous (e : Firing A) (diff : u.flip e ≠ e) :
    histories.Serial (stages u ℕ) ∧ histories.Absorbs (stages u ℕ) ∧
      ∀ i j : ℕ, ∀ v : i ⟶ j, i ≠ j → ¬ histories.Univalent ((stages u ℕ).F.map v) :=
  ⟨serial u,absorbs u,fun _ _ v h => ambiguous u v h e diff⟩

end

abbrev stopped := stages u (Fin 2)
abbrev topOnly := stages u (Fin 1)

theorem top_unique : Growth.Unique (topOnly u) := by
  intro i j a p
  obtain rfl : i = j := Subsingleton.elim _ _
  erw [show a = 𝟙 i from Subsingleton.elim _ _,(topOnly u).F.map_id]
  exact ⟨p,image_id p,fun q h => (Growth.strict.normal _ p q h).symm⟩

def enter : IndDiagram.Family (topOnly u) (stopped u) where
  stage _ := 1
  leg _ := 𝟙 _
  commutes := by
    intro i j a
    obtain rfl : i = j := Subsingleton.elim _ _
    erw [show a = 𝟙 i from Subsingleton.elim _ _,(topOnly u).F.map_id,Category.id_comp]
    exact ⟨1,𝟙 _,𝟙 _,rfl⟩

def last (i : Fin 2) : i ⟶ (1 : Fin 2) := homOfLE (by revert i; decide)

def leave : IndDiagram.Family (stopped u) (topOnly u) where
  stage _ := 0
  leg i := (stopped u).F.map (last i)
  commutes := by
    intro i j a
    refine ⟨0,𝟙 _,𝟙 _,?_⟩
    erw [← (stopped u).F.map_comp a (last j), show a ≫ last j = last i from Subsingleton.elim _ _]

theorem enter_rep :
    Represents (enter u).hom 0 1 (𝟙 (⟨A⟩ : Language)) :=
  (enter u).rep 0

theorem leave_rep :
    Represents (leave u).hom 1 0 (𝟙 (⟨A⟩ : Language)) :=
  (leave u).rep 1

theorem enter_leave : (enter u).hom ≫ (leave u).hom = 𝟙 (topOnly u).value := by
  apply IndDiagram.hom_ext
  intro i
  have only : i = (0 : (topOnly u).I) := Subsingleton.elim _ _
  subst i
  have h := (enter_rep u).comp (leave_rep u)
  have pair : Represents ((enter u).hom ≫ (leave u).hom) 0 0
      (𝟙 ((topOnly u).F.obj 0) ≫ 𝟙 _) := h
  rw [Category.id_comp] at pair
  exact Eq.trans (Eq.symm pair) (IndDiagram.represents_id (topOnly u) 0)


/-- The middle quotient has glued the two terminal labels. -/
theorem linked (e : Firing A) :
    histories.component (stopped u) 1 (unit e) =
      histories.component (stopped u) 1 (unit (u.flip e)) := by
  let v : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have both := (changed u v (by decide) _ _).mpr (exchange u e)
  exact (histories.component_step (X := stopped u) v (fixed u v (unit e))).symm.trans
    (histories.component_step (X := stopped u) v both)

/-- In the single-stage diagram each occurrence is still visible. -/
theorem seen (e d : Firing A)
    (h : histories.component (topOnly u) 0 (unit e) =
      histories.component (topOnly u) 0 (unit d)) : e = d := by
  obtain ⟨k,a,b,r,l,m⟩ :=
    (Growth.meet_iff (Growth.unique_absorbs (top_unique u)) (serial u) _ _).mp h
  have eq := (top_unique u a _).unique (fixed u a (unit e)) l
  have eq' := (top_unique u b _).unique (fixed u b (unit d)) m
  exact unit_injective (eq.trans eq'.symm)

theorem stopped_failure (e : Firing A) (diff : u.flip e ≠ e) :
    let p := histories.component (topOnly u) 0 (unit e)
    let q := histories.component (stopped u) 1 (unit e)
    let r := histories.component (topOnly u) 0 (unit (u.flip e))
    histories.Tracks (enter u).hom p q ∧ histories.Tracks (leave u).hom q r ∧
      ¬ histories.Tracks ((enter u).hom ≫ (leave u).hom) p r := by
  refine ⟨⟨0,1,_,_,_,enter_rep u,rfl,rfl,image_id (unit e)⟩,
    ⟨1,0,_,_,_,leave_rep u,(linked u e).symm,rfl,image_id (unit (u.flip e))⟩,?_⟩
  intro hit
  rw [enter_leave] at hit
  exact diff (seen u _ _ ((Growth.class_id (serial u) _ _).mp hit)).symm

theorem not_absorbing (e : Firing A) (diff : u.flip e ≠ e) :
    ¬ histories.Absorbs (stopped u) := by
  intro h
  obtain ⟨l,r,apart⟩ := stopped_failure u e diff
  exact apart ((Growth.class_comp h (serial u) _ _ _ _).mpr ⟨_,l,r⟩)

/-- The map on full alternatives does compose on the stopped diagram,
and does not confuse the two proof labels. -/
theorem stopped_exact (e : Firing A) (diff : u.flip e ≠ e) :
    let p := Growth.strict.pack (topOnly u) 0 {unit e}
    let r := Growth.strict.pack (topOnly u) 0 {unit (u.flip e)}
    Growth.move (leave u).hom (Growth.move (enter u).hom p) = p ∧ p ≠ r := by
  intro p r
  constructor
  · rw [← Growth.move_comp,enter_leave,Growth.move_id]
  · intro eq
    have same := Growth.strict.single_injective (Growth.unique_serial (top_unique u))
      (Growth.unique_absorbs (top_unique u)) (a₁ := histories.component (topOnly u) 0 (unit e))
      (a₂ := histories.component (topOnly u) 0 (unit (u.flip e))) eq
    exact diff (seen u e (u.flip e) same).symm

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Exchange
