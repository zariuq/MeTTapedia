module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionSearch

/-!
# The ordinary fragment of computed inferences

Every ordinary proof is still available in a program containing its
rules. When all the rules are ordinary the converse also holds. This
includes open derivations under a telescope of local assumptions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program

open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments
open Motion (Endpoint Sequent Scheme)
open JointDerivation (Goal System)

variable (P : Program)

def Extends := ∀ r ∈ P.ordinary.instructions, Motion.ofInference r ∈ P.schemes

def Ordinary := P.schemes = P.ordinary.instructions.map Motion.ofInference

theorem extends_of_ordinary (same : P.Ordinary) : P.Extends := by
  intro r m
  rw [show P.schemes = _ from same]
  exact List.mem_map_of_mem m

variable (host : LanguageDef.Source) (env : Engine.RelationEnv)
  {n : Nat} {D : P.Claim → Prop}

theorem apply_at (closed : P.Closed host env D)
    (Γ : Context n) (hs : List (Call P.ordinary.judgments n))
    {r : Scheme P.ordinary.judgments} (mem : r ∈ P.schemes)
    (σ : Assignment r.size n) (q : P.Claim)
    (enabled : let f := Motion.applyAt r Γ hs σ
      f.result = Motion.ask q ∧ Valid P.ordinary.entry f.obligations.checks ∧
        f.obligations.waiting = [] ∧
        ∀ x ∈ f.obligations.children, P.satisfied D (P.supply host env D) x) :
    D q := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  exact closed ⟨⟨n,Γ,hs⟩,.inr ⟨i,σ⟩⟩ q enabled

theorem includes (extend : P.Extends) (q : P.Claim) :
    DependentJudgments.Derives P.ordinary q → P.Derives host env q := by
  intro proof D closed
  induction proof with
  | premise _ no _ => contradiction
  | hypothesis Γ hs j mem valid =>
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact closed ⟨⟨_,Γ,hs⟩,.inl i⟩ _ ⟨rfl,valid,rfl,fun _ h => by cases h⟩
  | rule i Γ hs σ valid _ ih =>
    apply P.apply_at host env closed Γ hs (extend _ (List.get_mem _ i)) σ
    simp only [Motion.ofInference_open,Motion.expand,List.forall_mem_map,true_and]
    exact ⟨valid,ih⟩

private theorem from_rule (same : P.Ordinary) (Γ : Context n)
    (hs : List (Call P.ordinary.judgments n))
    {s : Scheme P.ordinary.judgments} (mem : s ∈ P.schemes)
    (σ : Assignment s.size n) (q : P.Claim) (enabled :
      let f := Motion.applyAt s Γ hs σ
      f.result = Motion.ask q ∧ Valid P.ordinary.entry f.obligations.checks ∧
        f.obligations.waiting = [] ∧
        ∀ x ∈ f.obligations.children,
          P.satisfied (DependentJudgments.Derives P.ordinary)
            (P.supply host env (DependentJudgments.Derives P.ordinary)) x) :
    DependentJudgments.Derives P.ordinary q := by
  rw [show P.schemes = _ from same] at mem
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  dsimp only at enabled
  erw [Motion.ofInference_open (P.ordinary.instructions.get i) Γ hs σ] at enabled
  simp only [Motion.expand,List.forall_mem_map] at enabled
  obtain ⟨eq,valid,_,children⟩ := enabled
  rw [← Motion.ask_injective eq]
  exact .rule i Γ hs σ valid children

theorem ordinary_iff (same : P.Ordinary) (q : P.Claim) :
    P.Derives host env q ↔ DependentJudgments.Derives P.ordinary q := by
  refine ⟨?_,P.includes host env (P.extends_of_ordinary same) q⟩
  intro proof
  apply proof (DependentJudgments.Derives P.ordinary)
  rintro ⟨⟨n,Γ,hs⟩,i | ⟨i,σ⟩⟩ q enabled
  · have eq : Motion.ask (Request.mk n Γ hs (hs.get i)) = Motion.ask q := enabled.1
    rw [← Motion.ask_injective eq]
    exact .hypothesis Γ hs _ (List.get_mem _ i) enabled.2.1
  · exact P.from_rule host env same Γ hs (List.get_mem _ i) σ q enabled

theorem formation_iff (same : P.Ordinary) :
    P.Formed ↔ DependentJudgments.Formed P.ordinary := by
  have one (r : Inference P.ordinary.judgments) :
      (Motion.ofInference r).formation = r.formation := by
    simp only [Motion.Scheme.formation,Motion.ofInference,Inference.formation]
    change (Motion.applyAt (Motion.ofInference r) r.telescope [] _).obligations.checks = _
    rw [Motion.ofInference_open]
    rfl
  rw [← P.declared,← formed_iff]
  unfold declarations Language.declarations
  rw [show P.schemes = _ from same,List.flatMap_map]
  simp only [one]

#print axioms includes
#print axioms ordinary_iff
#print axioms formation_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program
