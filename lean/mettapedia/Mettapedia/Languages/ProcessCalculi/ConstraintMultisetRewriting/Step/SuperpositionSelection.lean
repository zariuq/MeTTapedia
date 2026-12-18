module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionGenerator
public import Mettapedia.GSLT.Core.UnaryBinaryGeneration

/-!
# Queue policies for the ordered ground superposition calculus

The generator and the derivation theorem are those of the existing
calculus. Selection is a parameter. Nothing here certifies an external
prover, its preprocessing, or a program that drops required inferences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Selection

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core WeightedOccurrenceControl GivenClauseLoop Generation

abbrev G (sig : LPSignature) [LinearOrder (GroundTerm sig)] := Clause (GroundTerm sig)

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)]

noncomputable def rules (sig : LPSignature) [LinearOrder (GroundTerm sig)] :
    Rules (G sig) := ⟨unaryConclusions,binaryConclusions⟩

theorem expanded (g : G sig) (old : List (G sig)) :
    expand (rules sig) g old = generator g old := rfl

variable {A : Type*} (read : G sig → List (G sig) → Option A)
  (roots : List (G sig)) {k : ℕ} [NeZero k]
  (lanes : Fin k → QueueDiscipline (Entry (G sig))) (clock : ℕ → Fin k)

/-- Every added clause follows from the actual old set. A policy can
sacrifice fair coverage but cannot invent an inference. -/
theorem derivation : Derivation (clauses (rules sig) read roots lanes clock) where
  sound n c mem new := by
    rcases seen_succ _ _ _ _ _ _ mem with old|⟨a,ma,e⟩|⟨a,ma,b,mb,e⟩
    · exact (new old).elim
    · exact fun I ok => (inference_of_mem_unary e).sound I
        (fun _ h => by cases h) (ok a ma)
    exact fun I ok => (inference_of_mem_binary e).sound I
      (fun _ h => by cases h; exact ok _ ma) (ok b mb)
  removes n c mem gone := by
    apply False.elim
    apply gone
    exact Timed.seen_mono Entry.clause (Timed.follows_run (sys := system (rules sig) read)
      (lanes := lanes) (clock := clock) (start := Snapshot.initial lanes (inputs roots) 0))
      (Nat.le_succ n) mem

theorem sound (n : ℕ) {c : G sig}
    (mem : c ∈ clauses (rules sig) read roots lanes clock n) :
    Entails {a | a ∈ roots} c := by
  have yes := (derivation read roots lanes clock).entails n mem
  rwa [initial] at yes

variable [GroundSimplification sig]

/-- Queue service implies the redundancy-based fairness predicate used
by the superposition completeness proof. This includes self-overlap. -/
theorem fair (safe : Protected lanes clock) :
    Fair (clauses (rules sig) read roots lanes clock) := by
  intro side main concl infer sides principal
  have closed := Generation.saturated (rules sig) read roots lanes clock safe
  have hasMain : main ∈ allClauses (rules sig) read roots lanes clock :=
    limit_subset_union principal
  have generated : concl ∈ allClauses (rules sig) read roots lanes clock := by
    cases side with
    | none => exact closed.1 _ hasMain _ (mem_unary_of_inference infer)
    | some D =>
      have hd : D ∈ allClauses (rules sig) read roots lanes clock :=
        limit_subset_union (sides D rfl)
      exact closed.2 _ hd _ hasMain _ (mem_binary_of_inference infer)
  obtain ⟨i,hi⟩ := generated
  exact ⟨i,RedundantInference.of_mem infer hi⟩

variable [WellFoundedLT (GroundTerm sig)]

theorem refutation_iff (safe : Protected lanes clock) :
    (∃ i, (0 : G sig) ∈ clauses (rules sig) read roots lanes clock i) ↔
      ¬ ∃ I : Congruence sig, ∀ c ∈ roots, Models I.rel c := by
  constructor
  · rintro ⟨i,h⟩ ⟨I,ok⟩
    exact not_models_zero _ (sound read roots lanes clock i h I ok)
  intro h
  apply (derivation read roots lanes clock).complete (fair read roots lanes clock safe)
  rwa [initial]

/-- A fixed deterministic balance with positive age share and an
arbitrary second queue. The secondary score may be incomplete on its own. -/
theorem age_weight {B : Type*} [LinearOrder B] (tie : Entry (G sig) → B)
    (weight : QueueDiscipline (Entry (G sig))) {a : ℕ} (w : ℕ) (pos : 0 < a) :
    (∃ i, (0 : G sig) ∈ clauses (rules sig) read roots (pair tie weight)
      (Clock.Balance.clock a w) i) ↔
      ¬ ∃ I : Congruence sig, ∀ c ∈ roots, Models I.rel c :=
  refutation_iff read roots _ _ (protected_balance tie weight w pos)

theorem block_rotation (p : Clock.Blocks.Plan k) (pos : 0 < Clock.Blocks.period p)
    {i : Fin k} {w : ℕ} (enabled : 0 < w) (member : (i,w) ∈ p)
    (birth : lanes i = fifo (G sig)) :
    (∃ n, (0 : G sig) ∈ clauses (rules sig) read roots lanes (Clock.Blocks.clock p pos) n) ↔
      ¬ ∃ I : Congruence sig, ∀ c ∈ roots, Models I.rel c :=
  refutation_iff read roots _ _ (protected_block lanes p pos enabled member birth)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Selection
