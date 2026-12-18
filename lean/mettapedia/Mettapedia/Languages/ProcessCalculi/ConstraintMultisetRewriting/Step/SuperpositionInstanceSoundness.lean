module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionLiftingCompleteness

/-!
# Consequence of a non-ground inference

The ordering tests need not survive instantiation. Thus an arbitrary
grounding of a legal non-ground inference need not be a legal ordered
ground inference. Prove consequence directly in every congruence, and
only use the ordering for coverage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

open Mettapedia.Logic.LP
open Resolution (A)

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)]
variable {ord : StableOrder sig} {side : Option (NClause sig)} {main concl : NClause sig}
  {μ : Subst sig}

omit [LinearOrder (GroundTerm sig)] in
theorem unified_ground (g : Grounding sig) {s t : Term sig}
    (mgu : (A sig).Principal [(s,t)] μ) :
    (groundAfter g μ).groundTerm s = (groundAfter g μ).groundTerm t := by
  have eq : μ.applyTerm s = μ.applyTerm t := mgu.sound _ List.mem_cons_self
  rw [← groundTerm_applyTerm,← groundTerm_applyTerm,eq]

theorem NInference.sound (infer : NInference ord side main μ concl)
    (I : Congruence sig) (g : Grounding sig)
    (sides : ∀ D ∈ side, Models I.rel (NClause.ground (groundAfter g μ) D))
    (major : Models I.rel (NClause.ground (groundAfter g μ) main)) :
    Models I.rel (NClause.ground g concl) := by
  have symm : ∀ a b, I.rel a b → I.rel b a := fun _ _ h => I.equivalence.symm h
  cases infer with
  | eqRes L C μ mgu ok =>
    rw [NClause.ground_subst]
    rw [NClause.ground_cons,models_cons,NLit.ground,Lit.holds_make symm,ok.1,ite_eq_left rfl,
      unified_ground g mgu] at major
    exact major.resolve_left (fun h => h (I.equivalence.refl _))
  | eqFact L K C μ mgu ok =>
    rw [NClause.ground_subst,eqFactConclusion,NClause.ground_cons,models_cons]
    rw [NClause.ground_cons,models_cons] at major
    rcases major with lit|tail
    · rw [NLit.ground,Lit.holds_make symm,ok.1,ite_eq_right Bool.false_ne_true,
        unified_ground g mgu] at lit
      by_cases h : I.rel ((groundAfter g μ).groundTerm L.rhs) ((groundAfter g μ).groundTerm K.rhs)
      · right
        rw [NClause.ground_cons,models_cons]
        left
        rw [NLit.ground,Lit.holds_make symm,ok.2.1,ite_eq_right Bool.false_ne_true]
        exact I.equivalence.trans lit h
      left
      rw [NLit.ground,Lit.holds_make symm]
      exact h
    exact Or.inr tail
  | sup D C L c u l r μ pos mgu _ =>
    rw [NClause.ground_subst,supConclusion,NClause.ground_cons,models_cons,
      NClause.ground_append,models_add]
    have side := sides _ rfl
    rw [NClause.ground_cons,models_cons] at side major
    rcases side with rule|inD
    · rcases major with lit|inC
      · rw [NLit.ground,posLit,Lit.holds_make symm] at rule
        have rel : I.rel ((groundAfter g μ).groundTerm u) ((groundAfter g μ).groundTerm r) := by
          rw [← unified_ground g mgu]
          exact rule
        left
        rw [NLit.ground,pos,groundTerm_fill] at lit
        simp only [NLit.ground,groundTerm_fill]
        exact (Lit.holds_make_congr I _ (I.compatible _ rel) (I.equivalence.refl _)).mp lit
      exact Or.inr (Or.inr inC)
    exact Or.inr (Or.inl inD)

variable {P : Set (NClause sig)}

theorem Copies.instances (copy : Copies P side main) (θ : Grounding sig) :
    NClause.ground θ main ∈ groundInstances P ∧
      ∀ D ∈ side, NClause.ground θ D ∈ groundInstances P := by
  obtain ⟨C,c,π,_,reorient,rest⟩ := copy
  constructor
  · rw [reorient.ground θ,NClause.ground_rename]
    exact ⟨_,c,_,rfl⟩
  intro D h
  obtain ⟨B,b,ρ,_,_,aligned⟩ := rest D h
  rw [aligned.ground θ,NClause.ground_rename]
  exact ⟨_,b,_,rfl⟩

theorem NInference.consequence (infer : NInference ord side main μ concl)
    (copy : Copies P side main) (g : Grounding sig) :
    Entails (groundInstances P) (NClause.ground g concl) := by
  intro I all
  obtain ⟨major,minor⟩ := copy.instances (groundAfter g μ)
  exact infer.sound I g (fun D mem => all _ (minor D mem)) (all _ major)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
