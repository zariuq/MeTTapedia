module

public import Mettapedia.GSLT.Compilation.DispatchStoreCheckpoints
import all Mettapedia.GSLT.Compilation.DispatchStoreCheckpoints
public import Mettapedia.ProbabilityTheory.BayesianInference.SensoryActiveInterface
public import Batteries.Tactic.OpenPrivate

/-! # The next observable answer of effectful dispatch

In this experiment the internal bit supplies the saved initial store.
After one complete invocation the new external bit says whether Offer
reported ReadWritten; the blanket and internal coordinate remain fixed.
The kernels below concern this explicit observation and intervention.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchPolicyPrediction
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open GuardedResolution.DispatchMachine (Mode)
open DispatchSourceResolution (Result Resolves)
open Mettapedia.InformationTheory
open Mettapedia.InformationTheory.FiniteRV
open Mettapedia.ProbabilityTheory.FiniteLumpability
open Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.ProbabilityTheory.BayesianInference.FiniteMarkovBlanket (forkLaw)
open Mettapedia.GSLT.Compilation.DispatchStoreCheckpoints (readout)
open Mettapedia.GSLT.Compilation.DispatchStoreCheckpoints (world)
open Mettapedia.GSLT.Compilation.DispatchStoreCheckpoints (source)

def reportedWritten : Result → Bool
  | (.commit "Offer" (.apply "ReadWritten" []),_) => true
  | _ => false

private theorem published_bit (m : Mode) (saved : Bool) :
    reportedWritten (readout m saved) = if m = .immediate then true else saved := by
  cases m <;> cases saved <;> rfl

noncomputable def kernel (m : Mode) (_ : Unit) (w : SensoryActive.World) : Prob SensoryActive.World :=
  Prob.dirac (reportedWritten (readout m w.2.2),w.2.1,w.2.2)

/-- The bit is determined by the real guest's publication from that store.
This also certifies existence of such a publication for each kernel row. -/
theorem sourced (m : Mode) (w : SensoryActive.World) :
    (∃ r, Resolves (source m) ["Draft","Offer"] (world w.2.2) r) ∧
    ∀ r, Resolves (source m) ["Draft","Offer"] (world w.2.2) r →
      kernel m () w = Prob.dirac (reportedWritten r,w.2.1,w.2.2) := by
  have law := (DispatchStoreCheckpoints.authored_residual m w.2.2).2.2
  exact ⟨⟨_,((law _).1).mpr rfl⟩,fun r h => (law r).1.mp h ▸ rfl⟩

private theorem at_private {m : Mode} (private_ : m ≠ .immediate) :
    kernel m = SensoryActive.copyInternal := by
  funext _ w
  simp [kernel,published_bit,private_,SensoryActive.copyInternal]

theorem lumpable_iff (m : Mode) :
    StrongLumpability SensoryActive.sensory (kernel m) ↔ m = .immediate := by
  by_cases live : m = .immediate
  · subst m
    refine iff_of_true ?_ rfl
    intro _ w v same
    simpa [kernel,published_bit,SensoryActive.applyAction,SensoryActive.writeExternal] using
      SensoryActive.apply_lumpable true w v same
  · rw [at_private live]
    exact iff_of_false SensoryActive.copy_not_lumpable live

/-- The selected action alphabet admits an exact sensory dynamics just when
each offered action runs the immediate policy. -/
theorem actions_lumpable_iff {Action : Type} (choose : Action → Mode) :
    StrongLumpability SensoryActive.sensory (fun action => kernel (choose action) ()) ↔
      ∀ action, choose action = .immediate := by
  constructor
  · intro rows action
    exact (lumpable_iff _).mp (fun _ x y same => rows action x y same)
  · intro all action x y same
    exact (lumpable_iff _).mpr (all action) () x y same

/-- Keeping the saved flag and blanket is sufficient for the next observed
answer under every policy. The old external answer can be dropped. -/
theorem saved_predicts (m : Mode) (prior : Prob SensoryActive.World) :
    Prob.coarsen (Prob.bind prior (kernel m ())) SensoryActive.sensory =
      Prob.bind (Prob.coarsen prior Prod.snd)
        (fun s => Prob.dirac (if m = .immediate then true else s.2,s.1)) := by
  apply coarsen_bind_of_rows
  intro w
  rw [kernel,Prob.coarsen_dirac,published_bit]
  rfl

/-- Shielding of the joint law is compatible with a failure of exact
prediction for the hidden-state-dependent private replay. Immediate dispatch,
on the very same law, admits a coarse kernel valid for every prior. -/
theorem fork_controlled (blanket : Prob Bool) (external internal : Bool → Prob Bool) :
    CondIndep (forkLaw blanket external internal).1 Prod.fst
        (fun w : SensoryActive.World => w.2.1) (fun w => w.2.2) ∧
    (¬ ∃ k : Unit → (Bool × Bool) → Prob (Bool × Bool), ∀ a prior,
      Prob.coarsen (Prob.bind prior (kernel .speculative a)) SensoryActive.sensory =
        Prob.bind (Prob.coarsen prior SensoryActive.sensory) (k a)) ∧
    (∃ k : Unit → (Bool × Bool) → Prob (Bool × Bool), ∀ a prior,
      Prob.coarsen (Prob.bind prior (kernel .immediate a)) SensoryActive.sensory =
        Prob.bind (Prob.coarsen prior SensoryActive.sensory) (k a)) := by
  refine ⟨FiniteMarkovBlanket.fork_conditionalIndependent blanket external internal,?_,?_⟩
  · rw [at_private (m := .speculative) (by decide)]
    exact SensoryActive.copy_has_no_exact_prediction
  · exact (strongLumpability_iff_prediction _ _ _ SensoryActive.sensory_section).mp ((lumpable_iff _).mpr rfl)

/-- A different normalized joint law holds the blanket fixed while
copying a fair external bit into the internal coordinate. -/
noncomputable def correlated : Prob SensoryActive.World :=
  ⟨fun w => if w.2.1 = false ∧ w.1 = w.2.2 then 1/2 else 0,
    fun _ => by dsimp only; split <;> norm_num,by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]⟩

theorem prediction_without_shielding :
    StrongLumpability SensoryActive.sensory (kernel .immediate) ∧
    ¬ CondIndep correlated.1 Prod.fst (fun w : SensoryActive.World => w.2.1) (fun w => w.2.2) := by
  refine ⟨(lumpable_iff ..).mpr rfl,?_⟩
  intro independent
  have contradiction_ := independent (false,false,true)
  norm_num [correlated,law3,law2,pushforward_eq_sum_ite,Fintype.sum_prod_type,Fintype.sum_bool] at contradiction_

end Mettapedia.GSLT.Compilation.DispatchPolicyPrediction
