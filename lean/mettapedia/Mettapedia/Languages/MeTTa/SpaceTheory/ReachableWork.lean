module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableReads
public import Mettapedia.Machines.ResumableRegion
public import Mathlib.Algebra.Order.Group.Nat

/-!
# An unused extension preserves answers, steps and the residual

Each transition can adapt the next read to the reply to its previous
read. The next transition can use a new head, for instance one obtained
through an operand. All access to the snapshot goes through these reads.
The algorithm and its prices are fixed. Index construction, global cache
maintenance, or scanning an entire store would have to be charged
separately. A reflecting operation can explicitly read the entire store.

The theorem compares every finite prefix, including prefixes of
divergent searches. Only a finished enumeration has a completed bag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines (MachineCore)
open Mettapedia.Machines.ReadOnlyQuery (run)

inductive Stage (S A E : Type) where
  | more (control : S)
  | done (answers : List A)
  | failed (error : E)

structure Evaluator (T S A E : Type) where
  begin : T → S
  step : S → Query (Stage S A E)

variable {T S A E : Type}

/-- One posting lookup and one visit per candidate. An extensional
class lookup counts as one oracle access. -/
def indexedPrice (_ : Request) : Reply → Nat
  | .rows xs => 1 + xs.length
  | .classOf _ => 1

def Stage.bag : Stage S A E → Option (Multiset A)
  | .done xs => some ↑xs
  | .failed _ | .more _ => none

namespace Evaluator

variable (d : Evaluator T S A E) (p a : List Atom) (t : T)

def machine : MachineCore T where
  State := Stage S A E
  load q := .more (d.begin q)
  step
    | .more s => some (run (read p) (d.step s)).answer
    | .done _ | .failed _ => none

def price (bill : Request → Reply → Nat) : Stage S A E → Nat
  | .more s => 1 + charge (d.step s) p bill
  | .done _ | .failed _ => 0

def Reached (stage : Stage S A E) :=
  (d.machine p).Steps (.more (d.begin t)) stage

/-- Exact dynamic reach, even for an absence check or the head
resulting from a computed function. -/
def Reaches (key : Request) :=
  ∃ s, d.Reached p t (.more s) ∧ ∃ reply, (key,reply) ∈ (run (read p) (d.step s)).reads

def Avoids := ∀ key, d.Reaches p t key → Outside p a key

def prefixRun (n : Nat) : Stage S A E × Nat :=
  (d.machine p).runSlice n (.more (d.begin t))

def work (bill : Request → Reply → Nat) (n : Nat) :=
  (d.machine p).sliceCost (d.price p bill) n (.more (d.begin t))

def Ends (answers : Multiset A) :=
  ∃ n, (d.prefixRun p t n).1.bag = some answers

variable {d p a t}

theorem Avoids.local_iff : d.Avoids p a t ↔
    ∀ s, d.Reached p t (.more s) →
      run (read (p++a)) (d.step s) = run (read p) (d.step s) := by
  constructor
  · intro no s reached
    apply (trace_iff ..).mpr
    rintro ⟨key,value⟩ h
    exact no key ⟨s,reached,value,h⟩
  · rintro same key ⟨s,reached,value,h⟩
    exact (trace_iff ..).mp (same s reached) (key,value) h

/-- The same argument applies when a whole contribution is replaced.
Only queries at the original reached states are constrained. -/
def SameSteps (d : Evaluator T S A E) (p nextSpace : List Atom) (t : T) :=
  ∀ s, d.Reached p t (.more s) →
    run (read nextSpace) (d.step s) = run (read p) (d.step s)

variable {nextSpace : List Atom}

theorem SameSteps.moves (no : d.SameSteps p nextSpace t) {s : Stage S A E} (seen : d.Reached p t s)
    (bill : Request → Reply → Nat) :
    (d.machine nextSpace).step s = (d.machine p).step s ∧
    d.price nextSpace bill s = d.price p bill s := by
  cases s with
  | failed | done => exact ⟨rfl,rfl⟩
  | more u =>
    have same := no u seen
    simp only [machine,price,charge,same,and_self]

/-- Every residual reached by the old program is protected, including
one saved before an edit and resumed afterward. -/
theorem SameSteps.resume (no : d.SameSteps p nextSpace t) (bill : Request → Reply → Nat)
    (n : Nat) {s : Stage S A E} (seen : d.Reached p t s) :
    (d.machine nextSpace).runSlice n s = (d.machine p).runSlice n s ∧
    (d.machine nextSpace).sliceCost (d.price nextSpace bill) n s =
      (d.machine p).sliceCost (d.price p bill) n s := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨step,cost⟩ := no.moves seen bill
    erw [MachineCore.runSlice,MachineCore.runSlice,MachineCore.sliceCost_succ,
      MachineCore.sliceCost_succ,step,cost]
    cases hit : (d.machine p).step s with
    | none => exact ⟨rfl,rfl⟩
    | some next =>
      have live : d.Reached p t next := Relation.ReflTransGen.tail seen hit
      obtain ⟨state,spent⟩ := ih live
      simp only [state,spent]
      exact ⟨rfl,trivial⟩

/-- One-sided separation under the original program suffices. -/
theorem SameSteps.exact (no : d.SameSteps p nextSpace t) (bill : Request → Reply → Nat) (n : Nat) :
    d.prefixRun nextSpace t n = d.prefixRun p t n ∧
    d.work nextSpace t bill n = d.work p t bill n :=
  no.resume bill n (s := .more (d.begin t)) Relation.ReflTransGen.refl

theorem SameSteps.ends (no : d.SameSteps p nextSpace t) (b : Multiset A) :
    d.Ends nextSpace t b ↔ d.Ends p t b := by
  unfold Ends
  exact exists_congr fun n => by rw [(no.exact indexedPrice n).1]

/-- The assumptions mention only the original run. Both directions
hold on the set of reached states, hence also the set of reached keys. -/
theorem SameSteps.states (no : d.SameSteps p nextSpace t) (s : Stage S A E) :
    d.Reached nextSpace t s ↔ d.Reached p t s := by
  constructor
  · intro reached
    induction reached with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih =>
      have same := (no.moves ih indexedPrice).1
      unfold MachineCore.StepRel at step
      rw [same] at step
      exact Relation.ReflTransGen.tail ih step
  · intro reached
    have both : d.Reached nextSpace t s ∧ d.Reached p t s := by
      induction reached with
      | refl => exact ⟨.refl,.refl⟩
      | tail _ step ih =>
        refine ⟨Relation.ReflTransGen.tail ih.1 ?_,Relation.ReflTransGen.tail ih.2 step⟩
        unfold MachineCore.StepRel
        rw [(no.moves ih.2 indexedPrice).1]
        exact step
    exact both.1

theorem SameSteps.keys (no : d.SameSteps p nextSpace t) (q : Request) :
    d.Reaches nextSpace t q ↔ d.Reaches p t q := by
  apply exists_congr
  intro s
  rw [no.states]
  exact and_congr_right fun h => by rw [no _ h]

theorem Avoids.stable (no : d.Avoids p a t) : d.SameSteps p (p++a) t :=
  Avoids.local_iff.mp no

theorem Avoids.moves (no : d.Avoids p a t) {s : Stage S A E} (seen : d.Reached p t s)
    (bill : Request → Reply → Nat) :
    (d.machine (p++a)).step s = (d.machine p).step s ∧
    d.price (p++a) bill s = d.price p bill s :=
  no.stable.moves seen bill

theorem Avoids.resume (no : d.Avoids p a t) (bill : Request → Reply → Nat)
    (n : Nat) {s : Stage S A E} (seen : d.Reached p t s) :
    (d.machine (p++a)).runSlice n s = (d.machine p).runSlice n s ∧
    (d.machine (p++a)).sliceCost (d.price (p++a) bill) n s =
      (d.machine p).sliceCost (d.price p bill) n s :=
  no.stable.resume bill n seen

theorem Avoids.exact (no : d.Avoids p a t) (bill : Request → Reply → Nat) (n : Nat) :
    d.prefixRun (p++a) t n = d.prefixRun p t n ∧
    d.work (p++a) t bill n = d.work p t bill n :=
  no.resume bill n (s := .more (d.begin t)) Relation.ReflTransGen.refl

theorem Avoids.ends (no : d.Avoids p a t) (b : Multiset A) :
    d.Ends (p++a) t b ↔ d.Ends p t b :=
  no.stable.ends b

theorem Avoids.states (no : d.Avoids p a t) (s : Stage S A E) :
    d.Reached (p++a) t s ↔ d.Reached p t s :=
  (no.stable).states s

theorem Avoids.keys (no : d.Avoids p a t) (q : Request) :
    d.Reaches (p++a) t q ↔ d.Reaches p t q :=
  no.stable.keys q

end Evaluator

/-- A single statement of separation for an arbitrary term in a fixed
dialect. A consumer that reads the entire space must say so. -/
theorem unchanged (d : Evaluator T S A E) (p a : List Atom) (t : T)
    (untouched : ∀ key, d.Reaches p t key → Outside p a key) :
    (∀ b, d.Ends (p ++ a) t b ↔ d.Ends p t b) ∧
    (∀ n, d.prefixRun (p ++ a) t n = d.prefixRun p t n ∧
      d.work (p ++ a) t indexedPrice n = d.work p t indexedPrice n) ∧
    (∀ key, d.Reaches (p ++ a) t key ↔ d.Reaches p t key) :=
  ⟨Evaluator.Avoids.ends untouched,Evaluator.Avoids.exact untouched indexedPrice,
    Evaluator.Avoids.keys untouched⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable
