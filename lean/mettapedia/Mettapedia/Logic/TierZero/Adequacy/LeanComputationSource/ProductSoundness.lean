module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEta
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductLocal

/-!
# Soundness of typed product observations

The signature supplies the observations at a constant and
validates each registered law at all permitted level vectors.
The induction handles the conversion calculus once, uniformly
in its target context and paired substitutions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst)
open Lean4Lean (VLevel)

namespace ProductObservation

open ProjectionShapes (Constant)
variable {w : Target} {A x y : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ τ : Subst} {n : Nat}
variable {Γ : List LocalDecl} {u v : VLevel} {c : Constant}

structure Language (w : Target) (c : Constant) (C : Interpretation) : Prop where
  structural : w.model c
  noProject : ∀ n, w.theory.allow Features.projections n = false
  noExpand : ∀ n, w.theory.allow Features.eta n = false
  stable : Stable w C
  constants : ∀ ⦃name ci⦄ ⦃ls us : List VLevel⦄,
    w.theory.visible.lookup name = some ci → constAllowed .safe ci →
    (∀ l ∈ ls, l.WF w.levels) → (∀ l ∈ us, l.WF w.levels) →
    ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls us →
    C name ls = C name us ∧ ∀ ρ σ, Realizes w (C name ls) (Read w C ρ σ (ci.type.instL ls))
  equations : ∀ ⦃df⦄ ⦃ls : List VLevel⦄, w.theory.equations df → eqAllowed .safe df →
    (∀ l ∈ ls, l.WF w.levels) → ls.length = df.uvars →
    ∀ Γ, Valid w C Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)

open NatShapeLattice (vlevelNonZero_congr vlevelNonZero_succ)

theorem Valid.sort (eq : u ≈ v) : Valid w C Γ (.sort u) (.sort v) (.sort (.succ u)) := by
  intro ρ σ τ _
  rw [Read,Read,Read,vlevelNonZero_succ,vlevelNonZero_congr eq]
  refine ⟨rfl,?_⟩
  rintro _ rfl
  exact ⟨_,_,rfl,.refl _,.level,rfl⟩

theorem Language.sound (language : Language w c C) (h : w.judges Γ x y A) :
    Valid w C Γ x y A := by
  have model := language.structural
  have ok := language.stable
  induction h with
  | bvar lookup =>
    intro _ _ _ pair
    exact ⟨rfl,pair.first.variableAt lookup⟩
  | bvarZeta lookup =>
    intro _ _ _ pair
    exact ⟨pair.second.value lookup,pair.first.variableAt (NatShapeLattice.LocalValLookup.toTyLookup lookup)⟩
  | symm _ ih => exact ih.symm model
  | trans _ _ left right => exact left.trans model right
  | sortDF _ _ eq => exact Valid.sort eq
  | constDF hit safe _ wf wf' size eq =>
    obtain ⟨same,typed⟩ := language.constants hit safe wf wf' size eq
    exact fun _ _ _ _ => ⟨same,typed _ _⟩
  | appDF _ arg fn value => exact Valid.app ok arg fn value
  | lamDF hd _ dom body => exact Valid.lam model hd dom body
  | forallEDF hd hb dom body => exact Valid.product model hd hb dom body
  | defeqDF _ _ ty val => exact Valid.convert model ty val
  | beta _ hx body value => exact Valid.beta model ok hx value body
  | eta _ fn => exact Valid.eta ok fn
  | proofIrrel _ _ _ small left right => exact Valid.proofIrrel model small left right
  | delta hit _ used => rw [model.no_delta hit] at used; contradiction
  | extra active safe _ _ _ wf len => exact language.equations active safe wf len _
  | letDF _ hv _ _ value body => exact Valid.letE model ok hv value body
  | zeta hv _ value body => exact Valid.zeta model ok hv value body
  | natLitDF _ _ ih =>
    intro ρ σ τ pair
    obtain ⟨same,typed⟩ := ih pair
    rw [number_step,number_step] at same
    rw [number_step] at typed
    rw [number_step,Read]
    exact ⟨same,typed⟩
  | strLitDF rev => rw [model.revision] at rev; contradiction
  | projDF grant | projBeta grant => rw [language.noProject] at grant; contradiction
  | structEta grant => rw [language.noExpand] at grant; contradiction
  | unique _ hx hy _ left right both => exact Valid.unique model ok hx hy left right both

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
