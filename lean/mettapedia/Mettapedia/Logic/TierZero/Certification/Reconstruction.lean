module

public import Mettapedia.Logic.RuleMulticategory
public import Mettapedia.Logic.TierZero.Certification.LCF
public import Mettapedia.Logic.TierZero.ProofReconstruction
public import Mettapedia.TypeTheory.JudgmentDerivationPolynomial

/-!
# Open derivations of a presentation

Rule parameters remain proof data, even when two parameter choices have the
same effect. Context entries and premise positions are indexed by occurrence.
A side condition is discharged at instantiation and consumes no child.

Open derivations form the free cartesian multicategory. Closing the context
by allowing each hypothesis as an axiom gives the indexed polynomial
presentation. The correspondence below concerns judgments. It does not
identify distinct derivations or recover sharing from an unfolded tree.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.ProofReconstruction

open Mettapedia.TypeTheory JudgmentDerivation

universe u v
variable {P : Presentation.{u}}

/-- Keep the full ordered list, including any discharged side conditions. -/
def signature (P : Presentation.{u}) : RuleSignature.{u,u} P.J :=
  fun js c => {x : P.R × P.A × List P.J //
    P.inst x.1 x.2.1 = some (x.2.2,c) ∧ judgmentPremises P x.2.2 = js}

abbrev OpenDerivation (P : Presentation.{u}) (Γ : List P.J) (j : P.J) :=
  RuleSignature.Term (signature P) Γ.get j

theorem derivable_iff_open (Γ : List P.J) (j : P.J) :
    Derivable P Γ j ↔ Nonempty (OpenDerivation P Γ j) := by
  constructor
  · intro d
    induction d with
    | hyp mem =>
      obtain ⟨i,rfl⟩ := List.get_of_mem mem
      exact ⟨.var i⟩
    | @rule r a ps c ok _ ih =>
      refine ⟨.node (premises := judgmentPremises P ps) ⟨(r,a,ps),ok,rfl⟩ fun i => ?_⟩
      have mem := List.get_mem (judgmentPremises P ps) i
      obtain ⟨hp,hs⟩ := List.mem_filter.mp mem
      exact Classical.choice (ih _ hp (by simpa using hs))
  · rintro ⟨t⟩
    induction t with
    | var i => exact .hyp (List.get_mem Γ i)
    | node rule _ ih =>
      obtain ⟨⟨r,a,ps⟩,ok,rfl⟩ := rule
      refine .rule ok ?_
      intro p mem ordinary
      have kept : p ∈ judgmentPremises P ps := List.mem_filter.mpr ⟨mem,by simp [ordinary]⟩
      obtain ⟨i,rfl⟩ := List.get_of_mem kept
      exact ih i

/-- Cut is admissible also for reconstructed proofs. Two occurrences of
one hypothesis may be filled differently. -/
theorem cut [DecidableEq P.J] (M : Matcher P) {Γ Δ : List P.J} {j : P.J}
    (proof : List (ImplicitNode P)) (root : Kid)
    (accepted : checkImplicit M Γ proof root j = true)
    (fill : ∀ i : Fin Γ.length, ∃ d k, checkImplicit M Δ d k (Γ.get i) = true) :
    ∃ d k, checkImplicit M Δ d k j = true := by
  obtain ⟨t⟩ := (derivable_iff_open Γ j).mp (checkImplicit_sound M accepted)
  apply (checkImplicit_iff_derivable M Δ j).mpr
  apply (derivable_iff_open Δ j).mpr
  exact ⟨t.subst fun i => Classical.choice ((derivable_iff_open Δ _).mp
    ((checkImplicit_iff_derivable M Δ _).mp (fill i)))⟩

theorem implicit_iff_polynomial [DecidableEq P.J] (M : Matcher P) (Γ : List P.J) (j : P.J) :
    (∃ d k, checkImplicit M Γ d k j = true) ↔
      Nonempty (IndexedPolynomial.Fix
        (Certification.ofPresentation P Γ).signature.polynomial () j) := by
  rw [checkImplicit_iff_derivable, Certification.derivable_iff_provable]
  exact (derivationEquiv (S := (Certification.ofPresentation P Γ).signature) j).nonempty_congr

/-- LCF clients can construct only reachable values. No injectivity of
the theorem algebra is required. -/
theorem implicit_iff_reachable [DecidableEq P.J] (M : Matcher P) (Γ : List P.J)
    (A : Algebra.{u,v} (Certification.ofPresentation P Γ).signature) (j : P.J) :
    (∃ d k, checkImplicit M Γ d k j = true) ↔ ∃ t : A.Carrier j, A.Reachable t := by
  rw [checkImplicit_iff_derivable, Certification.derivable_iff_provable]
  exact (A.exists_reachable_iff j).symm

/-- Replacing each rule by a derivation over its premise positions
commutes with filling hypotheses, even in a different target theory. -/
theorem interpret_subst {Q : Presentation.{v}} {f : P.J → Q.J}
    (φ : RuleSignature.Interpretation (signature P) (RuleSignature.free (signature Q)) f)
    {Γ Δ : List P.J} {j : P.J} (d : OpenDerivation P Γ j)
    (σ : (i : Fin Γ.length) → OpenDerivation P Δ (Γ.get i)) :
    (d.subst σ).lift φ =
      RuleSignature.Term.subst (d.lift φ) (fun i => (σ i).lift φ) :=
  RuleSignature.Term.lift_subst φ d σ

#print axioms derivable_iff_open
#print axioms cut
#print axioms implicit_iff_polynomial
#print axioms implicit_iff_reachable
#print axioms interpret_subst

end Mettapedia.Logic.TierZero.ProofReconstruction
