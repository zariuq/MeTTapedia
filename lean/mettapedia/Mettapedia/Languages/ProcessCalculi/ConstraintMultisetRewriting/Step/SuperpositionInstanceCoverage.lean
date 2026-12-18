module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionAgenda
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionInstanceSoundness
public import Mettapedia.GSLT.Core.UnaryBinaryGeneration

/-!
# One finite batch covers the lifted inferences on given premises

Use one chosen pair of disjoint renamings. For each ground inference
from instances of these premises, the batch contains a representative
of its conclusion, or a smaller instance makes the inference redundant.
Hence coverage does not quantify the queue over all names or all most
general unifiers. This module does not assume fairness of search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core.GivenClauseLoop.Generation

structure Renamings (sig : LPSignature) where
  side : sig.vars → sig.vars
  main : sig.vars → sig.vars
  left : Function.Injective side
  right : Function.Injective main
  apart : ∀ i j, side i ≠ main j

variable {sig : LPSignature}

def Renamings.evenOdd (e : sig.vars ≃ ℕ) : Renamings sig where
  side i := e.symm (2 * e i)
  main i := e.symm (2 * e i + 1)
  left _ _ h := e.injective (by have := e.symm.injective h; omega)
  right _ _ h := e.injective (by have := e.symm.injective h; omega)
  apart _ _ h := by have := e.symm.injective h; omega

theorem Renamings.supply (r : Renamings sig) : VariableSupply sig :=
  ⟨r.side,r.main,r.left,r.right,r.apart⟩

theorem supply_iff : Nonempty (Renamings sig) ↔ VariableSupply sig :=
  ⟨fun ⟨r⟩ => r.supply,fun ⟨s,m,l,g,h⟩ => ⟨⟨s,m,l,g,h⟩⟩⟩

variable [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
variable (ord : StableOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt]
  (r : Renamings sig)

def rules : Rules (NClause sig) where
  unary := unary ord
  binary D C := binary ord (D.rename r.side) (C.rename r.main)

variable {P : Set (NClause sig)} {C D E : NClause sig}

theorem unary_from (h : E ∈ unary ord C) (inC : C ∈ P) :
    ∃ B μ, Copies P none B ∧ NInference ord none B μ E := by
  obtain ⟨B,μ,aligned,infer⟩ := unary_inference ord h
  exact ⟨B,μ,⟨C,inC,id,Function.injective_id,by rwa [NClause.rename_id],
    fun _ e => by cases e⟩,infer⟩

theorem binary_from (h : E ∈ (rules ord r).binary D C) (inD : D ∈ P) (inC : C ∈ P) :
    ∃ S M μ, Copies P (some S) M ∧ NInference ord (some S) M μ E := by
  obtain ⟨S,M,μ,minor,major,infer⟩ := binary_inference ord h
  refine ⟨S,M,μ,⟨C,inC,r.main,r.right,major,?_⟩,infer⟩
  intro X hx
  obtain rfl := Option.some.inj (show some S = some X from hx)
  exact ⟨D,inD,r.side,r.left,r.apart,minor⟩

section Instances

variable [LinearOrder (GroundTerm sig)] [GroundSimplification sig]
  (order : GroundedOrder sig) [DecidableRel order.gt] [DecidableRel order.litGt]
  {goal : Clause (GroundTerm sig)}

theorem unary_covers (batch : ∀ c ∈ unary order.toStableOrder C, c ∈ P)
    (θ : Grounding sig) (step : Inference none (NClause.ground θ C) goal) :
    RedundantInference (groundInstances P) (NClause.ground θ C) goal := by
  apply RedundantInference.of_mem step
  rcases lift_unary order θ step rfl rfl with witness|witness
  · refine witness.elim fun w => ?_
    obtain ⟨B,h,ν,e⟩ := resolve_lift order.toStableOrder w
    exact ⟨B,batch _ h,ν,e⟩
  refine witness.elim fun w => ?_
  obtain ⟨B,h,ν,e⟩ := factor_lift order.toStableOrder w
  exact ⟨B,batch _ h,ν,e⟩

theorem binary_covers (inD : D ∈ P) (inC : C ∈ P)
    (batch : ∀ c ∈ (rules order.toStableOrder r).binary D C, c ∈ P)
    (gD gC : Grounding sig)
    (step : Inference (some (NClause.ground gD D)) (NClause.ground gC C) goal) :
    RedundantInference (groundInstances P) (NClause.ground gC C) goal := by
  obtain ⟨θ,side,main⟩ := standardize r.left r.right r.apart gD gC
  have d : NClause.ground θ (D.rename r.side) = NClause.ground gD D := by
    rw [NClause.ground_rename,funext side]
  have c : NClause.ground θ (C.rename r.main) = NClause.ground gC C := by
    rw [NClause.ground_rename,funext main]
  rcases lift_binary order θ step (congrArg some d.symm) c.symm with witness|below
  · refine witness.elim fun w => ?_
    obtain ⟨B,h,ν,e⟩ := overlap_lift order.toStableOrder w
    exact RedundantInference.of_mem step ⟨B,batch _ h,ν,e⟩
  have red := below (groundInstances P)
    (d.symm ▸ ground_mem_groundInstances inD gD)
    (fun τ => by rw [NClause.ground_rename]; exact ground_mem_groundInstances inC _)
  rwa [c] at red

end Instances

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda
