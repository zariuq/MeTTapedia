module

public import Mettapedia.CognitiveArchitecture.NoisySensorRevision
public import Mettapedia.ProbabilityTheory.BayesianInference.Coarsening
public import Mathlib.CategoryTheory.Category.Basic

/-! # Transport of sensor models and calibration histories

At a fixed observation type, a map translates latent states and interventions
and preserves the response law. For finite latent spaces this condition is
necessary and sufficient to preserve the evidence of every intervention log
for every prior. Bayesian replay commutes with the resulting aggregation of
states, including observations of zero evidence.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.CalibrationTransport
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.BayesianInference SensorModelRepair
open _root_.CategoryTheory
universe u v
structure System (O : Type v) [Fintype O] where
  Hidden : Type u
  Input : Type u
  sensor : Library Hidden Input O

variable {O : Type v} [Fintype O]
@[ext] structure Hom (S T : System.{u,v} O) where
  state : S.Hidden → T.Hidden
  act : S.Input → T.Input
  response : ∀ h i, T.sensor (state h) (act i) = S.sensor h i

instance : Category (System.{u,v} O) where
  Hom := Hom
  id := fun _ => ⟨id,id,fun _ _ => rfl⟩
  comp := fun f g => ⟨g.state ∘ f.state,g.act ∘ f.act,fun h i => (g.response _ _).trans (f.response h i)⟩

variable {S T : System.{u,v} O}

def translate {I J : Type*} (act : I → J) (log : List (I × O)) := log.map (Prod.map act id)

private theorem law_likelihood (f : Hom S T) (log : List (S.Input × O)) :
    likelihood T.sensor (translate f.act log) ∘ f.state = likelihood S.sensor log := by
  funext h
  simp only [likelihood,translate,Function.comp_apply,List.map_map]
  apply congrArg List.prod
  exact List.map_congr_left fun io _ => congrArg (fun (p : Prob O) => p.1 io.2) (f.response h io.1)

variable [Fintype S.Hidden] [Fintype T.Hidden] [DecidableEq T.Hidden]

theorem evidence_transport (f : Hom S T) (prior : Prob S.Hidden) (log : List (S.Input × O)) :
    evidence (Prob.coarsen prior f.state) (likelihood T.sensor (translate f.act log)) =
      evidence prior (likelihood S.sensor log) := by
  rw [evidence_coarsen,law_likelihood]

/-- Observable necessity. A point-mass preparation and a single experiment
recover every response probability. -/
theorem exact_iff (state : S.Hidden → T.Hidden) (act : S.Input → T.Input) :
    (∀ prior log, evidence (Prob.coarsen prior state) (likelihood T.sensor (translate act log)) =
      evidence prior (likelihood S.sensor log)) ↔ ∀ h i, T.sensor (state h) (act i) = S.sensor h i := by
  classical
  constructor
  · intro all h i
    apply Subtype.ext
    funext o
    have test := all (Prob.dirac h) [(i,o)]
    simpa [translate,likelihood,Prob.coarsen_dirac] using test
  · exact fun law => evidence_transport ⟨state,act,law⟩

theorem replay_transport (f : Hom S T) (prior : Prob S.Hidden) (log : List (S.Input × O)) :
    replay T.sensor (Prob.coarsen prior f.state) (translate f.act log) =
      (replay S.sensor prior log).map (fun post => Prob.coarsen post f.state) := by
  let L := likelihood T.sensor (translate f.act log)
  have fine : L ∘ f.state = likelihood S.sensor log := law_likelihood f log
  by_cases ok : 0 < evidence prior (L ∘ f.state)
  · have coarse : 0 < evidence (Prob.coarsen prior f.state) L := by rwa [evidence_coarsen]
    have pos : 0 < evidence prior (likelihood S.sensor log) := fine ▸ ok
    dsimp only [L] at coarse
    simp only [replay,dite_eq_left coarse,dite_eq_left pos,Option.map_some,Option.some.injEq]
    have eqPost : posterior prior (L ∘ f.state) (fun h => likelihood_nonneg T.sensor _ (f.state h)) ok =
        posterior prior (likelihood S.sensor log) (likelihood_nonneg S.sensor log) pos := by
      apply Subtype.ext
      funext h
      simp only [posterior_apply,fine]
    exact (coarsen_posterior prior f.state L (likelihood_nonneg T.sensor _) ok).symm.trans
      (congrArg (fun p => Prob.coarsen p f.state) eqPost)
  · have coarse : ¬ 0 < evidence (Prob.coarsen prior f.state) L := by rwa [evidence_coarsen]
    have stop : ¬ 0 < evidence prior (likelihood S.sensor log) := fine ▸ ok
    dsimp only [L] at coarse
    simp only [replay,dite_eq_right coarse,dite_eq_right stop,Option.map_none]

namespace Controls
open Mettapedia.ProbabilityTheory.BayesianInference.Controls NoisySensorRevision
noncomputable def passive : System (Fin 2) := ⟨Fin 2,Unit,fun _ _ => fair⟩
noncomputable def single : System (Fin 2) := ⟨Unit,Unit,fun _ _ => fair⟩
noncomputable def active : System (Fin 2) := ⟨Fin 2,Calibration,lamp⟩

/-- Watching alone permits identifying the wires. Access to the active
pulse forbids *any* response-preserving map into a single fair-lamp model. -/
theorem probing_distinguishes : Nonempty (Hom passive single) ∧ IsEmpty (Hom active single) := by
  refine ⟨⟨⟨fun _ => (),id,fun _ _ => rfl⟩⟩,⟨fun f => ?_⟩⟩
  have distinguishing := congrArg (fun (p : Prob (Fin 2)) => p.1 0) (f.response (0 : Fin 2) .pulse)
  change fair.1 0 = (models 0 0).1 0 at distinguishing
  norm_num [models,shiftedPrior,fair,binaryPrior] at distinguishing

end Controls
end Mettapedia.CognitiveArchitecture.CalibrationTransport
