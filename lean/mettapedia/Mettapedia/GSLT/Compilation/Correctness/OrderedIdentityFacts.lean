module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityControls
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NeutralHeads
import all Init.Prelude
import all Init.Data.String.Basic

/-!
# Normalization and separation of the registered indices

The newly added J constant satisfies the semantic constant lemma
for the based eliminator. Every object declaration retains a rigid
head. This allows discrimination by the heads Zero and Succ in
the typed equality of the extended package.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

theorem laws : setting.E.Laws extension setting.roles :=
  declarative_laws setting.roles setting.levels

theorem constants : SemanticConstants setting := by
  intro name type u know typed hu
  by_cases eq : name = J
  · subst name
    rw [declared.declared] at know
    cases know
    exact declared.semantic laws
  · exact SemanticConstant.rigid laws know typed hu (by simp [setting,TowerEliminatorModel.roles,eq])

theorem facts : FormFacts extension setting.roles := .ofSemantic (S := setting) laws constants

theorem roots : RootPreserving extension := by
  intro n Γ l r A formed step typing
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,h,k⟩ := step
  subst h k
  exact declared.rule_preserves (S := setting) facts (RulesSub.refl _) formed typing

theorem heads : HeadPreserving extension := TowerModel.heads_of_level_policy rfl rfl rfl

theorem algebra : CumulativeAlgebra extension :=
  { TowerModel.algebra (L := Nat) with }

theorem algorithmic : SemanticConstants (algorithmicSetting setting) := by
  have law := algorithmicSetting_laws (S := setting) laws constants roots heads algebra
  have decl : DeclaresEliminator (algorithmicSetting setting) J U U := {declared with}
  intro name type u know typed hu
  by_cases eq : name = J
  · subst name
    rw [decl.declared] at know
    cases know
    exact decl.semantic law
  · exact SemanticConstant.rigid law know typed hu
      (by simp [algorithmicSetting,setting,TowerEliminatorModel.roles,eq])

theorem complete : AlgorithmicComplete extension setting.roles :=
  AlgorithmicComplete.ofSemantic (S := setting) laws constants roots heads algebra algorithmic

theorem different {n : Nat} {Γ : Context n} (formed : CtxFormed extension Γ) :
    ¬ Equal extension Γ (succ zero) zero nat := by
  have left : Neutral setting.roles (succ (zero (n:=n))) :=
    .rigid [zero] (by rfl)
  have right : Neutral setting.roles (zero (n:=n)) := .rigid [] (by rfl)
  exact not_equal_of_neutral_heads (S := setting) complete formed left right
    (fun h => (by decide : (`Succ : DeclName) ≠ `Zero) (Tm.const.inj h))

theorem normal_identity {n : Nat} {Γ : Context n} {p : Term n}
    (formed : CtxFormed extension Γ) (proof : Has Γ p Down) :
    ∃ t, Neutral setting.roles t ∧ Has Γ t Down := by
  obtain ⟨r,h⟩ := Typed.reducible (S := setting) laws constants proof formed
  obtain ⟨rA,l⟩ := Typed.reducible (S := setting) laws constants (successor origin) formed
  obtain ⟨_,u⟩ := Typed.reducible (S := setting) laws constants origin formed
  rw [r.unique laws (rA.ident laws l u)] at h
  obtain ⟨t,reduces,_,h⟩ := h
  rcases h with ⟨x,_,_,one,two⟩ | ⟨neutral,_⟩
  · have e := rA.escape laws
    exact False.elim (different formed (.trans (e.eqTm one) (.symm (e.eqTm two))))
  · exact ⟨t,neutral,reduces.target⟩

#print axioms facts
#print axioms complete
#print axioms different
#print axioms normal_identity

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
