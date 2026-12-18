module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionInstanceCoverage

/-!
# Scheduled given-clause completeness for first-order equality

The actual generator standardizes a binary pair apart once, checks ordered
inferences at the principal substitutions, and returns a finite list.
A single stage suffices for all ground instances of a fixed inference
on persistent premises. No fairness assumption on individual heuristic
queues and no enumeration of groundings is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core WeightedOccurrenceControl GivenClauseLoop Generation

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)]
variable [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
variable (ord : GroundedOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt]
  (r : Renamings sig)
variable {A : Type*} (read : NClause sig → List (NClause sig) → Option A)
  (roots : List (NClause sig)) {k : ℕ} [NeZero k]
  (lanes : Fin k → QueueDiscipline (Entry (NClause sig))) (clock : ℕ → Fin k)

local notation "R" => rules ord.toStableOrder r
local notation "stage" => Generation.clauses R read roots lanes clock
local notation "seenAll" => allClauses R read roots lanes clock

theorem monotone : Monotone stage :=
  fun _ _ le => Timed.seen_mono Entry.clause (Timed.follows_run (sys := system R read)
    (lanes := lanes) (clock := clock) (start := Snapshot.initial lanes (inputs roots) 0)) le

theorem derivation : NDerivation stage where
  sound n c mem new g := by
    rcases seen_succ _ _ _ _ _ _ mem with old|⟨a,ma,e⟩|⟨a,ma,b,mb,e⟩
    · exact (new old).elim
    · obtain ⟨_,_,copy,infer⟩ := unary_from ord.toStableOrder e ma
      exact infer.consequence copy g
    obtain ⟨_,_,_,copy,infer⟩ := binary_from ord.toStableOrder r e ma mb
    exact infer.consequence copy g
  removes n c mem gone := (gone (monotone ord r read roots lanes clock (Nat.le_succ n) mem)).elim

theorem batch_time {xs : List (NClause sig)} (arrive : ∀ c ∈ xs, c ∈ seenAll) :
    ∃ n, ∀ c ∈ xs, c ∈ stage n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons c xs ih =>
    obtain ⟨i,hi⟩ := arrive _ List.mem_cons_self
    obtain ⟨j,hj⟩ := ih (fun x mem => arrive _ (List.mem_cons_of_mem _ mem))
    refine ⟨max i j,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|e
    · exact monotone ord r read roots lanes clock (le_max_left ..) hi
    exact monotone ord r read roots lanes clock (le_max_right ..) (hj _ e)

theorem sound (n : ℕ) {c : NClause sig} (mem : c ∈ stage n) (θ : Grounding sig) :
    Entails (groundInstances {d | d ∈ roots}) (NClause.ground θ c) := by
  intro I valid
  refine (derivation ord r read roots lanes clock).models I ?_ n c mem θ
  rw [initial]
  exact fun _ h _ => valid _ (ground_mem_groundInstances h _)

variable [GroundSimplification sig]

theorem fair (safe : Protected lanes clock) : NFair ord.toStableOrder stage := by
  intro side main μ concl _ copies
  have closed := Generation.saturated R read roots lanes clock safe
  obtain ⟨C,persists,π,_,mainCopy,other⟩ := copies
  have mc : C ∈ seenAll := by
    obtain ⟨i,le⟩ := persists
    exact ⟨i,le i le_rfl⟩
  cases side with
  | none =>
    obtain ⟨n,batch⟩ := batch_time ord r read roots lanes clock (closed.1 _ mc)
    refine ⟨n,?_⟩
    intro ν infer
    simp only [NClause.ground_subst,mainCopy.ground,NClause.ground_rename] at infer ⊢
    exact unary_covers ord batch _ infer
  | some B =>
    obtain ⟨D,survives,ρ,_,_,sideCopy⟩ := other B rfl
    have sd : D ∈ seenAll := by
      obtain ⟨i,le⟩ := survives
      exact ⟨i,le i le_rfl⟩
    obtain ⟨n,full⟩ := batch_time ord r read roots lanes clock
      (xs := D :: C :: (R).binary D C) (by
        intro c mem
        simp only [List.mem_cons] at mem
        rcases mem with rfl|rfl|inBatch
        · exact sd
        · exact mc
        exact closed.2 _ sd _ mc c inBatch)
    refine ⟨n,?_⟩
    intro ν infer
    simp only [Option.map_some,NClause.ground_subst,sideCopy.ground,mainCopy.ground,
      NClause.ground_rename] at infer ⊢
    exact binary_covers r ord (full _ List.mem_cons_self)
      (full _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun c m => full _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) _ _ infer

variable [WellFoundedLT (GroundTerm sig)]

/-- Non-ground completeness for an actual scheduled generator. -/
theorem complete (safe : Protected lanes clock)
    (inconsistent : ¬ ∃ I : Congruence sig, ∀ c ∈ roots, ∀ θ : Grounding sig,
      Models I.rel (NClause.ground θ c)) :
    ∃ n, [] ∈ stage n := by
  apply NDerivation.complete ord r.supply (derivation ord r read roots lanes clock)
    (fair ord r read roots lanes clock safe)
  rwa [initial]

/-- For the reverse direction a grounding is needed: universal
quantification over an empty grounding type tests no clause at all. -/
theorem refutation_iff (witness : Grounding sig) (safe : Protected lanes clock) :
    (∃ n, [] ∈ stage n) ↔ ¬ ∃ I : Congruence sig, ∀ c ∈ roots, ∀ θ : Grounding sig,
      Models I.rel (NClause.ground θ c) := by
  refine ⟨?_,complete ord r read roots lanes clock safe⟩
  rintro ⟨n,h⟩ ⟨I,ok⟩
  apply not_models_zero I.rel
  apply sound ord r read roots lanes clock n h witness I
  rintro _ ⟨c,m,θ,rfl⟩
  exact ok c m θ

theorem age_weight (witness : Grounding sig) {B : Type*} [LinearOrder B]
    (tie : Entry (NClause sig) → B) (weight : QueueDiscipline (Entry (NClause sig)))
    {a : ℕ} (w : ℕ) (pos : 0 < a) :
    (∃ n, [] ∈ Generation.clauses R read roots (pair tie weight) (Clock.Balance.clock a w) n) ↔
      ¬ ∃ I : Congruence sig, ∀ c ∈ roots, ∀ θ : Grounding sig, Models I.rel (NClause.ground θ c) :=
  refutation_iff ord r read roots _ _ witness (protected_balance tie weight w pos)

theorem block_rotation (witness : Grounding sig) (p : Clock.Blocks.Plan k)
    (pos : 0 < Clock.Blocks.period p) {i : Fin k} {w : ℕ} (enabled : 0 < w)
    (member : (i,w) ∈ p) (arrival : lanes i = fifo (NClause sig)) :
    (∃ n, [] ∈ Generation.clauses R read roots lanes (Clock.Blocks.clock p pos) n) ↔
      ¬ ∃ I : Congruence sig, ∀ c ∈ roots, ∀ θ : Grounding sig, Models I.rel (NClause.ground θ c) :=
  refutation_iff ord r read roots _ _ witness (protected_block lanes p pos enabled member arrival)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda
