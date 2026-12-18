module

public import Mettapedia.GSLT.Core.InferenceColimits

/-!
# Filtered consequence with changing hypotheses

A later stage can add assumptions or replace one by a proof from other
assumptions. In the colimit, permit every image of a local assumption.
A finite derivation using any of these images already has a proof from
the local hypotheses at one later stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InferenceTheory

open _root_.CategoryTheory

universe u

variable (S : InferenceTheory.{u}) (Γ : S.Judgment → Prop)

/-- Adjoin the given judgments as nullary inferences. The judgments
are fixed instances in the caller's context. -/
def adjoin : InferenceTheory.{u} where
  Judgment := S.Judgment
  rule x ps := S.rule x ps ∨ (ps = [] ∧ Γ x)

def includeOriginal : S ⟶ S.adjoin Γ where
  map := id
  realize rule _ earlier := .infer (.inl rule) earlier

theorem assumed {x : S.Judgment} (given : Γ x) (Δ : S.Judgment → Prop) :
    (S.adjoin Γ).Derives Δ x :=
  .infer (ps := []) (.inr ⟨rfl,given⟩) (by simp)

theorem adjoin_iff (x : S.Judgment) :
    (S.adjoin Γ).Holds x ↔ S.Derives Γ x := by
  constructor
  · have use : ∀ y : (S.adjoin Γ).Judgment, (S.adjoin Γ).Holds y → S.Derives Γ y := by
      intro y h
      induction h with
      | hyp p => exact p.elim
      | infer rule _ children =>
        rcases rule with ordinary | given
        · exact .infer ordinary children
        · exact .hyp given.2
    exact use x
  · exact (S.includeOriginal Γ).derives (fun _ given => S.assumed Γ given _)

def adjoinMap {S T : InferenceTheory.{u}} (f : S ⟶ T)
    {Γ : S.Judgment → Prop} {Δ : T.Judgment → Prop}
    (proof : ∀ x, Γ x → T.Derives Δ (f.map x)) : S.adjoin Γ ⟶ T.adjoin Δ where
  map := f.map
  realize := by
    intro x ps rule Φ children
    rcases rule with ordinary | given
    · exact (f ≫ T.includeOriginal Δ).realize ordinary children
    · exact (T.includeOriginal Δ).derives (fun _ use => T.assumed Δ use Φ) (proof x given.2)

variable {J : Type u} [SmallCategory J] (D : J ⥤ InferenceTheory.{u})
  (context : (i : J) → (D.obj i).Judgment → Prop)
  (carries : ∀ {i j : J} (u : i ⟶ j) (x), context i x →
    (D.obj j).Derives (context j) ((D.map u).map x))

def adjoined : J ⥤ InferenceTheory.{u} where
  obj i := (D.obj i).adjoin (context i)
  map u := adjoinMap (D.map u) (carries u)
  map_id i := by
    apply Translation.ext
    change (D.map (𝟙 i)).map = _
    rw [D.map_id]
    rfl
  map_comp f g := by
    apply Translation.ext
    change (D.map (f ≫ g)).map = _
    rw [D.map_comp]
    rfl

noncomputable section

def assumptions (x : (ambient D).Judgment) : Prop :=
  ∃ (i : J) (a : (D.obj i).Judgment), context i a ∧ inject D i a = x

theorem adjoined_rule (x : (ambient D).Judgment) (ps : List (ambient D).Judgment) :
    (ambient (adjoined D context carries)).rule x ps ↔
      ((ambient D).adjoin (assumptions D context)).rule x ps := by
  constructor
  · rintro ⟨i,a,qs,ordinary | ⟨rfl,h⟩,same,parents⟩
    · exact .inl ⟨i,a,qs,ordinary,same,parents⟩
    · exact .inr ⟨parents.symm,i,a,h,same⟩
  · rintro (⟨i,a,qs,rule,same,parents⟩ | ⟨rfl,i,a,h,same⟩)
    · exact ⟨i,a,qs,.inl rule,same,parents⟩
    · exact ⟨i,a,[],.inr ⟨rfl,h⟩,same,rfl⟩

/-- Adjoining the assumptions and realizing the inference system
commute on the original colimit of the judgment carriers. -/
theorem adjoined_iff (x : (ambient D).Judgment) :
    (ambient (adjoined D context carries)).Holds x ↔
      (ambient D).Derives (assumptions D context) x := by
  refine Iff.trans ?_ ((ambient D).adjoin_iff _ _)
  let f : ambient (adjoined D context carries) ⟶ (ambient D).adjoin (assumptions D context) :=
    ⟨id,fun {_ _} rule {_} children => .infer ((adjoined_rule D context carries _ _).mp rule) children⟩
  let g : (ambient D).adjoin (assumptions D context) ⟶ ambient (adjoined D context carries) :=
    ⟨id,fun {_ _} rule {_} children => .infer ((adjoined_rule D context carries _ _).mpr rule) children⟩
  exact ⟨f.holds,g.holds⟩

include carries in
theorem finite_stage [IsFilteredOrEmpty J] {i : J} (x : (D.obj i).Judgment) :
    (ambient D).Derives (assumptions D context) (inject D i x) ↔
      ∃ (j : J) (u : i ⟶ j), (D.obj j).Derives (context j) ((D.map u).map x) := by
  refine (adjoined_iff D context carries _).symm.trans ?_
  refine (holds_iff (adjoined D context carries) (i := i) x).trans ?_
  exact exists_congr fun j => exists_congr fun u =>
    (D.obj j).adjoin_iff (context j) ((D.map u).map x)

end

#print axioms adjoined_iff
#print axioms finite_stage

end Mettapedia.GSLT.InferenceTheory
