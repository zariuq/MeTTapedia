module

public import Mettapedia.Logic.WorldModel.SeparatingCatalogues
public import Mettapedia.Logic.TheoryModel.FiniteConsequence
public import Mettapedia.TypeTheory.BubbleWeakness

/-!
# Strict models that have to survive a change of conversion rules

A fixed collection of questions is answered at every extension of an
initial base of equations. The least sufficient catalogue consists
exactly of the congruences maximal among those still keeping some
requested pair apart. This statement concerns the equational
comparison core; it does not assert decidability of conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.BubbleCatalogue

open Mettapedia.Logic.TheoryModel CommitmentFrontier
open Mettapedia.Logic.WorldModel Satisfaction SeparatingCatalogues
open Mettapedia.Logic.HOL Embedding.SimpleSliceOfDependent
open BubbleConversion BubbleWeakness Set

variable {B : Type*} {K : Ty B → Type*}
abbrev Eqn (B : Type*) (K : Ty B → Type*) := Expr B K × Expr B K

theorem faithful :
    Function.Injective (profile (strictSat (Base := B) (Const := K))) := by
  intro m n e
  apply Congruence.ext
  funext x y
  exact propext (show (x,y) ∈ profile strictSat m ↔ (x,y) ∈ profile strictSat n by rw [e])

private theorem one_model {C : Set (Set (Eqn B K))}
    (real : C ⊆ range (profile strictSat)) {x y : Expr B K}
    (step : Rewrite (fun a b => (a,b) ∈ ⋃₀ C) x y) :
    ∃ m : Congruence B K, profile strictSat m ∈ C ∧ Rewrite m.rel x y := by
  induction step with
  | root h =>
    obtain ⟨T,mem,s⟩ := mem_sUnion.mp h
    obtain ⟨m,rfl⟩ := real mem
    exact ⟨m,mem,.root s⟩
  | _ _ ih =>
    obtain ⟨m,mem,part⟩ := ih
    refine ⟨m,mem,?_⟩
    first
    | exact .piDomain part
    | exact .piBody part
    | exact .lamDomain part
    | exact .lamBody part
    | exact .appFunction part
    | exact .appArgument part
    | exact .andLeft part
    | exact .andRight part
    | exact .orLeft part
    | exact .orRight part
    | exact .impLeft part
    | exact .impRight part
    | exact .notBody part
    | exact .eqLeft part
    | exact .eqRight part
    | exact .allDomain part
    | exact .allBody part
    | exact .exDomain part
    | exact .exBody part

/-- Directedness is needed for transitivity. For a contextual
    rewrite one member of the family already supplies its root step. -/
theorem directed : FiniteConsequence.directedClosed (strictSat (Base := B) (Const := K)) := by
  intro C real chain used
  let R : Expr B K → Expr B K → Prop := fun a b => (a,b) ∈ ⋃₀ C
  have eqv : Equivalence R := by
    constructor
    · intro x
      obtain ⟨T,mem⟩ := used
      obtain ⟨m,rfl⟩ := real mem
      exact mem_sUnion.mpr ⟨_,mem,m.equivalence.refl x⟩
    · intro x y h
      obtain ⟨T,mem,s⟩ := mem_sUnion.mp h
      obtain ⟨m,rfl⟩ := real mem
      exact mem_sUnion.mpr ⟨_,mem,m.equivalence.symm s⟩
    intro x y z xy yz
    obtain ⟨T,t,h⟩ := mem_sUnion.mp xy
    obtain ⟨U,u,g⟩ := mem_sUnion.mp yz
    obtain ⟨V,mem,l,r⟩ := chain T t U u
    obtain ⟨m,rfl⟩ := real mem
    exact mem_sUnion.mpr ⟨_,mem,m.equivalence.trans
      (show (x,y) ∈ profile strictSat m from l h) (show (y,z) ∈ profile strictSat m from r g)⟩
  have compat : ∀ {x y}, Rewrite R x y → R x y := by
    intro x y step
    obtain ⟨m,mem,held⟩ := one_model real step
    exact mem_sUnion.mpr ⟨_,mem,m.compatible held⟩
  exact ⟨⟨R,eqv,compat⟩,rfl⟩

theorem chains : chainClosed (strictSat (Base := B) (Const := K)) :=
  fun C sub chain used => directed C sub chain.directedOn used

theorem generic : FiniteConsequence.realizesClosures
    (strictSat (Base := B) (Const := K)) := by
  intro Γ
  let rules : Expr B K → Expr B K → Prop := fun e e' => (e,e') ∈ Γ
  refine ⟨conversionModel rules,?_⟩
  ext ⟨x,y⟩
  exact convertible_iff_entails (rules := rules) (e := x) (e' := y)

/-- Every conversion uses only finitely many of the declared equations.
    The ambient family of admissible equations may itself be infinite. -/
theorem compact : FiniteConsequence.compact
    (strictSat (Base := B) (Const := K)) :=
  (FiniteConsequence.compact_iff _ generic).mpr directed

abbrev requiredModels (base queries : Set (Eqn B K)) := essential strictSat base queries

theorem fixed_iff (base queries : Set (Eqn B K)) (C : Set (Congruence B K)) :
    (∀ r : Expr B K → Expr B K → Prop, base ⊆ equations r → ∀ e f, (e,f) ∈ queries →
      (CatalogSupports strictSat C (equations r) (e,f) ↔ Convertible r e f)) ↔
      requiredModels base queries ⊆ C := by
  rw [requiredModels, ← essential_iff _ _ _ chains faithful]
  constructor
  · rintro solve Γ sub ⟨e,f⟩ want
    let r : Expr B K → Expr B K → Prop := fun x y => (x,y) ∈ Γ
    exact (solve r sub e f want).trans convertible_iff_entails
  intro solve r sub e f want
  exact (solve _ sub _ want).trans convertible_iff_entails.symm

/-- The congruence identifying every expression is never required
    to witness nonconversion. -/
theorem total_not_required (base queries : Set (Eqn B K)) :
    total ∉ requiredModels base queries := by
  rintro ⟨q,_,h⟩
  obtain ⟨m,refutes,e⟩ := h.1
  have eq : m = total := faithful e
  subst m
  exact refutes.2 (total_strictSat q)

theorem at_least_one :
    (requiredModels (∅ : Set (Eqn B K)) {(.univ,.prop)}).Nonempty := by
  have answer := (essential_iff _ (∅ : Set (Eqn B K)) {(.univ,.prop)} chains faithful
    _).mpr (Set.Subset.refl _)
  by_contra! empty
  have support : CatalogSupports strictSat (requiredModels (∅ : Set (Eqn B K)) {(.univ,.prop)})
      ∅ (.univ,.prop) := by simp [empty,CatalogSupports]
  have bad : (Expr.univ : Expr B K) = Expr.prop :=
    (answer _ (Set.Subset.refl _) _ (mem_singleton _)).mp support
      (m := syntactic) (by simp)
  cases bad

end Mettapedia.TypeTheory.BubbleCatalogue
