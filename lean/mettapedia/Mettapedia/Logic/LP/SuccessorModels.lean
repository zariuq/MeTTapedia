module

public import Mettapedia.Logic.LP.FiniteClauseModels
public import Mettapedia.Computability.DiscreteRay

/-! A pair of universal clauses separating finite table search from
symbolic model discovery. The constant denotes a point outside the
image of an injective operation. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ClauseModels.Successor

open FirstOrderBridge

abbrev signature : LPSignature where
  constants := Unit
  vars := Bool
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Unit
  functionArity := fun _ => 1

def applyStep (t : Term signature) : Term signature := .app () (fun _ => t)

def clauses : Problem signature :=
  [[.neg (.inr (applyStep (.var false), applyStep (.var true))),
    .pos (.inr (.var false,.var true))],
   [.neg (.inr (applyStep (.var false), .const ()))]]

variable {D : Type*}

def origin (D : Type*) [(language signature).Structure D] : D :=
  FirstOrder.Language.Structure.funMap (L := language signature) (.constant ()) Fin.elim0

def step [(language signature).Structure D] (x : D) : D :=
  FirstOrder.Language.Structure.funMap (L := language signature) (.function ()) (fun _ => x)

theorem models_iff [(language signature).Structure D] :
    Models clauses D ↔ Function.Injective (step (D := D)) ∧ ∀ x : D, step x ≠ origin D := by
  simp [Models, clauses, TrueAt, Holds, realizeTerm, applyStep, step, origin,Function.Injective]
  constructor
  · rintro ⟨eq,miss⟩
    exact ⟨fun x y h => (eq fun b => if b then y else x).resolve_left (fun f => f h),
           fun x => miss (fun _ => x)⟩
  · rintro ⟨inj,miss⟩
    exact ⟨fun ρ => or_iff_not_imp_left.mpr fun h => inj (not_not.mp h), fun ρ => miss _⟩

theorem no_table [Finite D] [(language signature).Structure D] : ¬ Models clauses D := by
  intro m
  obtain ⟨inj,miss⟩ := models_iff.mp m
  exact Mettapedia.Computability.DiscreteRay.no_finite_model step (origin D) inj miss

@[instance_reducible] def interpretation (root : D) (f : D → D) :
    (language signature).Structure D where
  funMap
    | .constant _, _ => root
    | .function _, args => f (args 0)
  RelMap
    | .relation r, _ => r.elim

theorem symbolic {m : ℕ} (hm : 0 < m) :
    @Models signature clauses ℕ (interpretation 0 (Mettapedia.Computability.DiscreteRay.next m)) :=
  (@models_iff ℕ (interpretation 0 (Mettapedia.Computability.DiscreteRay.next m))).mpr ⟨Mettapedia.Computability.DiscreteRay.next_injective hm,
    Mettapedia.Computability.DiscreteRay.missed m⟩

/-- Relabel the carrier, transporting both the root and the operation.
In particular the labels may be states of a running program. -/
theorem relabel {m : ℕ} (hm : 0 < m) (e : ℕ ≃ D) :
    let f := fun x => e (Mettapedia.Computability.DiscreteRay.next m (e.symm x))
    @Models signature clauses D (interpretation (e 0) f) := by
  let f := fun x => e (Mettapedia.Computability.DiscreteRay.next m (e.symm x))
  refine (@models_iff D (interpretation (e 0) f)).mpr ⟨?_, ?_⟩
  · exact e.injective.comp ((Mettapedia.Computability.DiscreteRay.next_injective hm).comp
      e.symm.injective)
  · intro x h
    exact Mettapedia.Computability.DiscreteRay.missed m (e.symm x) (e.injective h)

end Mettapedia.Logic.LP.ClauseModels.Successor
