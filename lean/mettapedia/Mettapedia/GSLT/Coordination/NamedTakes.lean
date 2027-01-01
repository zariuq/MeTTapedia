module

public import Mettapedia.GSLT.Coordination.JointTakes
public import Mettapedia.GSLT.Coordination.OwnerFailover

/-!
# A joint take under one replicated decision

There are two independent sets of indices. A command takes occurrences
at logical locations. Replicas vote on one log of such commands.
The whole initial store is supplied to the admission predicate before
voting. Each prefix of the chosen history has the meaning of an actual
run of the joint and individual transforms of `JointTakes`.

The examples use three acceptors. Either of two different majorities
can choose a joint take, with no event at the third acceptor. A split
by command name admits conflicting choices, even with intersecting
majorities, if the common voter uses independent records for the names.

These are safety and finite possibility statements. The eventual
service assumptions for the replicated log are in `OwnerFailoverLiveness`.
In `JointTakes` each process starts with its own input alone and must
eventually report an outcome even under unbounded asynchronous delays
and a crash. Here agreement on the initial store is a prerequisite.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.NamedTakes

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open InteractionLaws.Interaction (ofRules)
open JointTakes (Thing Transforms)
open OwnerFailover
open MajorityEpochs (IsMajority)

variable {n : ℕ}

inductive Command (n : ℕ) where
  | together
  | localTake (site : Fin n)
  deriving DecidableEq

def inputs (sites : Finset (Fin n)) : Finset (Thing n) :=
  sites.map ⟨Thing.atom, fun _ _ h => by injection h⟩

def actions (sites : Finset (Fin n)) : Command n → Commit (Thing n) (Thing n)
  | .together => ⟨inputs sites, ∅,
      sites.map ⟨Thing.joint, fun _ _ h => by injection h⟩, []⟩
  | .localTake i => ⟨{.atom i}, ∅, {.own i}, []⟩

def initial (has : Fin n → Bool) := inputs (Finset.univ.filter fun i => has i = true)

def rule (sites : Finset (Fin n)) (c : Command n) : Equivalence.Rule (Thing n) :=
  ⟨labels id (actions sites c).taken, 0, labels id (actions sites c).made, fun _ => false⟩

theorem implements (sites : Finset (Fin n)) (c : Command n) :
    Transforms sites (rule sites c) := by
  cases c with
  | together =>
    simp [rule, labels, actions, inputs, Finset.map_val]
    exact Transforms.joint
  | localTake i =>
    simpa [rule, labels, actions] using Transforms.own (homes := sites) i

/-- A command could not have taken a proper subset of the requested
locations. Each committed occurrence has its original identity. -/
theorem project (sites : Finset (Fin n)) (log : List (Command n)) (s : Finset (Thing n))
    (ok : Executable id s (log.map (actions sites))) :
    (ofRules (Transforms sites)).Run (labels id s) (log.map (rule sites))
      (labels id (storeOf s (actions sites) log)) := by
  induction log generalizing s with
  | nil => exact .nil _
  | cons c tail ih =>
    obtain ⟨on, rest⟩ := executable_cons_iff.mp ok
    refine .cons ⟨implements _ _, ⟨?_, fun _ _ => rfl⟩, ?_⟩ (ih _ rest)
    · simpa [Equivalence.Rule.redex, rule] using labels_mono (label := id) on.taken_subset
    · exact labels_fire on

abbrev admits (sites : Finset (Fin n)) (has : Fin n → Bool) :=
  commitValid id (initial has) (actions sites)

/-- Safety does not depend on how many sites each command addresses,
which replica leads, or how the quorum was selected. -/
theorem joint_history {V P : Type*} [DecidableEq V] [DecidableEq P]
    {quorum : Finset V → Prop} [DecidablePred quorum]
    {sites : Finset (Fin n)} {has : Fin n → Bool} {s : State V P (Command n)}
    (system : QuorumSystem quorum) (reach : Reachable quorum true (admits sites has) s)
    {e : ℕ} {log : List (Command n)} (chosen : Chosen quorum s e log) :
    let result := labels id (storeOf (initial has) (actions sites) log)
    (ofRules (Transforms sites)).Run (JointTakes.store has) (log.map (rule sites)) result ∧
    JointTakes.Accounted sites has result ∧
    (log.map fun c => (actions sites c).taken).Pairwise Disjoint := by
  have first : labels id (initial has) = JointTakes.store has := by
    simp [labels, JointTakes.store, initial, inputs, Finset.map_val]
    rfl
  have trace := project sites log _ (chosen_legal rfl system reach chosen)
  rw [first] at trace
  exact ⟨trace, JointTakes.accounts trace, chosen_takes_once rfl system reach chosen⟩

namespace Three

abbrev sites : Finset (Fin 2) := Finset.univ
abbrev present : Fin 2 → Bool := fun _ => true
abbrev majority := IsMajority (V := Fin 3)
abbrev ballot := Event (Fin 3) Bool (Command 2)
abbrev history := State (Fin 3) Bool (Command 2)

/-- A candidate hears from replicas i and j. -/
def vote (i j : Fin 3) (c : Command 2) : List ballot :=
  [.start true 1, .promise i true 1, .promise j true 1, .elect true {i,j} 0 [],
   .propose true c, .accept i true 1 [c], .accept j true 1 [c]]

def decideAt (i j : Fin 3) (c : Command 2) : history :=
  run majority true (admits sites present) State.init (vote i j c)

theorem reached (i j : Fin 3) (c : Command 2) :
    Reachable majority true (admits sites present) (decideAt i j c) :=
  ⟨vote i j c, rfl⟩

/-- Any two of the three can choose either action against the
preloaded store. No step by the remaining acceptor is needed. -/
theorem survives_one (i j : Fin 3) (apart : i ≠ j) (c : Command 2) :
    Chosen majority (decideAt i j c) 1 [c] := by
  have yes :
      majority {i,j} ∧
      Msg.accepted i 1 [c] ∈ (decideAt i j c).sent ∧
      Msg.accepted j 1 [c] ∈ (decideAt i j c).sent := by
    fin_cases i <;> fin_cases j <;> first | exact (apart rfl).elim |
      (cases c with
       | together => decide
       | localTake k => fin_cases k <;> decide)
  refine ⟨{i,j}, yes.1, fun a member => ⟨[c], ?_, List.prefix_refl _⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact yes.2.1
  · exact yes.2.2

/-- Different epochs cannot let the two commands win the same slot. -/
theorem same_record {s : history} (reach : Reachable majority true (admits sites present) s)
    {e f : ℕ} (a : Chosen majority s e [.together]) (b : Chosen majority s f [.localTake 0]) :
    False := by
  have comparable := chosen_comparable majority_quorumSystem (inv_reachable rfl reach) a b
  simp at comparable

/-- These majorities intersect at replica 1. If its decisions are
indexed separately by operation name, both histories are possible
and both take the same occurrence. -/
theorem separate_records :
    Chosen majority (decideAt 0 1 .together) 1 [.together] ∧
    Chosen majority (decideAt 1 2 (.localTake 0)) 1 [.localTake 0] ∧
    Thing.atom 0 ∈ (actions sites .together).taken ∧
    Thing.atom 0 ∈ (actions sites (.localTake 0)).taken :=
  ⟨survives_one _ _ (by decide) _, survives_one _ _ (by decide) _, by decide, by decide⟩

end Three

/-! ## When each action has one decision key

Consider one common snapshot. Different keys can each approve one
enabled action independently. Every order of those approvals must
run and give the same store. A protocol allowed to impose a new
order, retry a failed action or consult two records has more options.
-/

namespace Routing

variable {O R C K : Type*} [DecidableEq O] (label : O → R) (store : Finset O)
    (action : C → Commit O R)

def Conflict (a b : C) : Prop :=
  Enabled label store (action a) ∧ Enabled label store (action b) ∧
  ¬ Independent label (action a) (action b)

def Safe (key : C → K) : Prop :=
  ∀ actions : List C, (∀ a ∈ actions, Enabled label store (action a)) →
    (actions.map key).Nodup →
    Executable label store (actions.map action) ∧
      ∀ other, actions.Perm other →
        fireList store (actions.map action) = fireList store (other.map action)

/-- Exact for arbitrary waves of separately approved actions. Just
two orders of a two-action wave suffice to refute a proposed routing. -/
theorem safe_iff (key : C → K) :
    Safe label store action key ↔ ∀ a b, Conflict label store action a b → key a = key b := by
  constructor
  · intro ok a b clash
    obtain ⟨onA, onB, dependent⟩ := clash
    by_contra apart
    have ab := (ok [a,b] (by simp [onA, onB]) (by simp [apart])).1
    have ba := (ok [b,a] (by simp [onA, onB]) (by simp [Ne.symm apart])).1
    exact dependent ((independent_iff_both_orders onA onB).mpr
      ⟨(executable_cons_iff.mp (executable_cons_iff.mp ab).2).1,
       (executable_cons_iff.mp (executable_cons_iff.mp ba).2).1⟩)
  · intro common xs on distinct
    have enabled : ∀ c ∈ xs.map action, Enabled label store c := by
      intro c member
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
      exact on a ha
    refine ⟨executable_of_pairwise_independent enabled ?_,
      fun ys perm => fireList_perm (MatchedAt.of_enabled enabled) (perm.map _)⟩
    rw [List.pairwise_map]
    unfold List.Nodup at distinct
    rw [List.pairwise_map] at distinct
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.pairwise_cons] at distinct ⊢
      refine ⟨?_, ih (fun c h => on c (List.mem_cons_of_mem _ h)) distinct.2 ?_⟩
      · intro y hy
        by_contra conflict
        exact distinct.1 y hy (common x y
          ⟨on x List.mem_cons_self, on y (List.mem_cons_of_mem _ hy), conflict⟩)
      · exact fun c h => enabled c (List.mem_cons_of_mem _ h)

/-- The finest single-key partition. The quotient joins a chain
of conflicts, even when its endpoints do not themselves conflict. -/
def component : C → Quot (Conflict label store action) :=
  Quot.mk (Conflict label store action)

theorem by_component : Safe label store action (component label store action) :=
  (safe_iff ..).mpr fun _ _ h => Quot.sound h

theorem factors (key : C → K) :
    Safe label store action key ↔
      ∃ name : Quot (Conflict label store action) → K,
        key = name ∘ component label store action := by
  rw [safe_iff]
  constructor
  · intro h
    exact ⟨Quot.lift key (fun {a b} edge => h a b edge), rfl⟩
  · rintro ⟨name, rfl⟩ a b edge
    exact congrArg name (Quot.sound edge)

/-- A fixed assignment used across revisions must identify every
conflict that occurs at any admitted snapshot, including conflicts
between actions that are not enabled today. -/
theorem across (allowed : Set (Finset O)) (key : C → K) :
    (∀ s ∈ allowed, Safe label s action key) ↔
      ∃ name : Quot (fun a b => ∃ s ∈ allowed, Conflict label s action a b) → K,
        key = name ∘ Quot.mk _ := by
  constructor
  · intro every
    refine ⟨Quot.lift key ?_, rfl⟩
    rintro a b ⟨s, legal, together⟩
    exact (safe_iff ..).mp (every s legal) a b together
  · rintro ⟨name, rfl⟩ s legal
    exact (safe_iff ..).mpr fun a b edge => congrArg name (Quot.sound ⟨s, legal, edge⟩)

end Routing

/-- Two local takes can go in either order. Allowing a third
action that takes both forces their keys together in this model. -/
theorem joined_keys {K : Type*} (key : Command 2 → K) :
    let s := initial Three.present
    let a := actions Three.sites
    Independent id (a (.localTake 0)) (a (.localTake 1)) ∧
    (Routing.Safe id s a key ↔
      key .together = key (.localTake 0) ∧ key .together = key (.localTake 1)) := by
  dsimp only
  constructor
  · apply (independent_iff_both_orders (store := initial Three.present) (by decide) (by decide)).mpr
    decide
  · rw [Routing.safe_iff]
    constructor
    · intro ok
      constructor
      · apply ok
        refine ⟨by decide, by decide, fun h => ?_⟩
        exact h.1 (.inl (by decide))
      · apply ok
        refine ⟨by decide, by decide, fun h => ?_⟩
        exact h.1 (.inl (by decide))
    · rintro ⟨left, right⟩ c d _
      have all : ∀ u, key u = key .together := by
        intro u
        cases u with
        | together => rfl
        | localTake k => fin_cases k
                         · exact left.symm
                         · exact right.symm
      exact (all c).trans (all d).symm

/-- Reading a common occurrence does not force key sharing. -/
theorem shared_read (key : Bool → ℕ) :
    Routing.Safe id {0} (fun _ : Bool => Commit.keepOne (R := ℕ) 0) key := by
  apply (Routing.safe_iff ..).mpr
  rintro a b ⟨one, two, no⟩
  apply (no _).elim
  apply (independent_iff_both_orders one two).mpr
  exact ⟨one, two⟩

namespace Absence

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Controls
  (Atom label unlessLocked absence_holds_empty absence_not_framed)

/-- One action produces a lock. Another acts only in its absence.
Neither takes anything. -/
def action : Bool → Commit ℕ Atom
  | false => unlessLocked
  | true => Commit.makeOne 1

/-- Routing solely by taken occurrences would miss this conflict.
One order is executable, so enforcing an order is also an option. -/
theorem conflict :
    (∀ b, (action b).taken = ∅) ∧
    Executable label {0} [action false, action true] ∧
    ¬ Executable label {0} [action true, action false] ∧
    ∀ {K : Type*} (key : Bool → K), Routing.Safe label {0} action key → key false = key true := by
  have lock : Enabled label {0} (action true) := by decide
  have pair : ¬ Independent label (action false) (action true) := by
    intro ok
    have after := ((independent_iff_both_orders absence_holds_empty lock).mp ok).2
    exact absence_not_framed (by simpa [fire, action, Commit.makeOne] using after)
  refine ⟨fun b => by cases b <;> rfl, .cons absence_holds_empty (.cons (by decide) (.nil _)), ?_,
    fun key safe => (Routing.safe_iff ..).mp safe _ _ ⟨absence_holds_empty, lock, pair⟩⟩
  intro both
  have after := (executable_cons_iff.mp (executable_cons_iff.mp both).2).1
  exact absence_not_framed (by simpa [fire, action, Commit.makeOne] using after)

end Absence

#print axioms Absence.conflict
#print axioms Routing.across
#print axioms Routing.by_component
#print axioms Routing.factors
#print axioms joined_keys
#print axioms shared_read

#print axioms joint_history
#print axioms Three.survives_one
#print axioms Three.same_record
#print axioms Three.separate_records

end Mettapedia.GSLT.Coordination.NamedTakes
