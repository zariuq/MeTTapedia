module

public import Mettapedia.Logic.Metaphysics.UltrainfiniteSearch
public import Mettapedia.Logic.Metaphysics.ObserverSynthesis

/-!
# Asking a dependent second question of the same stream

Which semantic reports can an observer use first? With finite programs
as continuations, individual reliability suffices and is necessary.
With all individually reliable continuations, precisely the finite
programs may go first. Both statements concern possible replies after a
shared finite history; neither permits replacing the underlying stream.

The last section uses the existing sparse decision procedure to look for
one common witness. Absence of such a witness is decidable for the finite
trees here, not for arbitrary semantic observers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Sequencing

open JointObservation Set

variable {I W : Type*} {F : I → Type*} {D : Set Tape} {f : Tape → I}

def ask (first : Tape → I) (next : (i : I) → Tape → F i) (x : Tape) : Sigma F :=
  ⟨first x, next (first x) x⟩

theorem post {report : Tape → I} (h : covers report D) (k : I → W) :
    covers (fun x => k (report x)) D := by
  intro n x
  obtain ⟨y,mem,same,agree⟩ := h n x
  exact ⟨y,mem,same,congrArg k agree⟩

theorem finite_second (hf : covers f D) (k : (i : I) → DecisionTree (F i)) :
    covers (ask f (fun i => (k i).run)) D := by
  intro n x
  obtain ⟨t,mem,depths,reply⟩ := hf (max n (k (f x)).reach) x
  have matchAt := depth_eq_depth_iff.mp depths
  refine ⟨t,mem,depth_eq_depth_iff.mpr (fun i hi => matchAt i (lt_of_lt_of_le hi (le_max_left ..))),?_⟩
  have same := (k (f x)).run_eq_of_agree (f := t) (g := x)
    (fun i hi => matchAt i (lt_of_lt_of_le hi (le_max_right ..)))
  exact (congrArg (fun i => Sigma.mk (β := F) i ((k i).run t)) reply).trans
    (congrArg (Sigma.mk (f x)) same)

theorem finite_first (p : DecisionTree I) (k : (i : I) → Tape → F i)
    (ok : ∀ i, covers (k i) D) :
    covers (ask p.run k) D := by
  intro n x
  obtain ⟨t,mem,depths,reply⟩ := ok (p.run x) (max n p.reach) x
  have matchAt := depth_eq_depth_iff.mp depths
  refine ⟨t,mem,depth_eq_depth_iff.mpr (fun i hi => matchAt i (lt_of_lt_of_le hi (le_max_left ..))),?_⟩
  have same := p.run_eq_of_agree (f := t) (g := x)
    (fun i hi => matchAt i (lt_of_lt_of_le hi (le_max_right ..)))
  exact (congrArg (fun i => Sigma.mk (β := F) i (k i t)) same).trans
    (congrArg (Sigma.mk (p.run x)) reply)

theorem finite_clients_iff :
    (∀ (G : I → Type) (k : (i : I) → DecisionTree (G i)),
        reliable (ask f (fun i => (k i).run))) ↔ reliable f := by
  constructor
  · intro test D few rich
    have common := test (fun _ => Bool) (fun _ => .answer false) D few rich
    exact post common Sigma.fst
  exact fun ok _ k D few rich => finite_second (ok D few rich) k

theorem general_clients_iff :
    (∀ (G : I → Type) (k : (i : I) → Tape → G i),
        (∀ i, reliable (k i)) → reliable (ask f k)) ↔
      ∃ t : DecisionTree I, t.run = f := by
  constructor
  · intro test
    let _ : TopologicalSpace I := ⊥
    let _ : DiscreteTopology I := ⟨rfl⟩
    apply finite_query_iff.mp
    intro g good D few rich
    have h := test (fun _ => Bool) (fun _ => g) (fun _ => good) D few rich
    exact post h (fun w => (w.1,w.2))
  rintro ⟨p,rfl⟩ G k ok D few rich
  exact finite_first p k (fun i => ok i D few rich)

/-- A concrete dependent question built only from the original tree
operations. Both queries run on one stream. -/
def program (p : DecisionTree I) (k : (i : I) → DecisionTree (F i)) :=
  p.bind fun i => (k i).bind fun b => .answer (Sigma.mk (β := F) i b)

theorem executes (p : DecisionTree I) (k : (i : I) → DecisionTree (F i)) (x : Tape) :
    (program p k).run x = ask p.run (fun i => (k i).run) x := by
  simp [program,ask,DecisionTree.run]

variable (p : DecisionTree I) (k : (i : I) → DecisionTree (F i)) (accept : Sigma F → Bool)

/-- Sparse search refutes the claim that no joint reply is acceptable. -/
def reject := (program p k).bind fun b => .answer (!accept b)

def witness := Synthesis.counter (reject p k accept)

theorem found {x : Tape} (h : witness p k accept = some x) :
    accept (ask p.run (fun i => (k i).run) x) = true := by
  simpa [reject,executes,DecisionTree.run] using
    (Synthesis.counter_sound (d := reject p k accept) h)

theorem none_iff :
    witness p k accept = none ↔
      ∀ x, accept (ask p.run (fun i => (k i).run) x) = false := by
  simp [witness,Synthesis.counter_none,reject,executes,DecisionTree.run]

theorem complete_panel {scan : ℕ → Tape} (panel : ∀ d, Search.sufficient scan d (2^d)) :
    witness p k accept = none ↔
      ∀ i < 2^(program p k).reach, accept ((program p k).run (scan i)) = false := by
  rw [none_iff]
  constructor
  · intro h i _
    rw [executes,h]
  intro h x
  obtain ⟨i,lt,same⟩ := Search.obtain_reply (program p k) (panel _) x
  rw [← executes,← same,h _ lt]

namespace Example

open Synthesis.Examples (bit)

def Reply : Bool → Type
  | false => PUnit
  | true => Bool

def confirm (j : ℕ) : (ok : Bool) → DecisionTree (Reply ok)
  | false => .answer PUnit.unit
  | true => bit j

def disagrees : Sigma Reply → Bool
  | ⟨false,_⟩ => false
  | ⟨true,b⟩ => !b

theorem replies (i j : ℕ) (x : Tape) :
    disagrees (ask (bit i).run (fun b => (confirm j b).run) x) = (x i && !x j) := by
  change disagrees (Sigma.mk (β := Reply) ((bit i).run x)
    ((confirm j ((bit i).run x)).run x)) = _
  have hx : (bit i).run x = x i := by
    simp only [bit, DecisionTree.run]
    cases x i <;> rfl
  generalize eq : (bit i).run x = b
  rw [← hx,eq]
  cases b
  · rfl
  · simp only [disagrees,confirm,bit,DecisionTree.run]
    cases x j <;> rfl

theorem same_world (i j : ℕ) :
    witness (bit i) (confirm j) disagrees = none ↔ i = j := by
  rw [none_iff]
  simp only [replies]
  constructor
  · intro h
    by_contra diff
    simpa [Ne.symm diff] using h (fun k => decide (k = i))
  rintro rfl x
  simp

theorem separately (i : ℕ) :
    (∃ x, (bit i).run x = true) ∧ (∃ y, (confirm i true).run y = false) ∧
      witness (bit i) (confirm i) disagrees = none :=
  ⟨⟨fun _ => true,rfl⟩,⟨fun _ => false,rfl⟩,(same_world ..).mpr rfl⟩

/-- A known test about a far coordinate requires four visited tree
nodes here, not the reference panel of all prefixes. This counts neither
the cost of a lookup nor the cost of constructing a decision tree. -/
theorem single_query_cost (i : ℕ) :
    (program (bit i) (confirm i)).reach = i+1 ∧
      (Synthesis.Sparse.search (reject (bit i) (confirm i) disagrees)
        (fun _ => none)) = (none,4) := by
  constructor
  · simp [program,bit,confirm,DecisionTree.bind,DecisionTree.reach]
  · change Synthesis.Sparse.search
      (.query i (.answer true) (.query i (.answer false) (.answer true)))
      (fun _ => none) = _
    simp [Synthesis.Sparse.search,Synthesis.Sparse.commit]

theorem finite_only_not_general :
    (∀ (G : Bool → Type) (k : (i : Bool) → DecisionTree (G i)),
        reliable (ask (accepts false) (fun i => (k i).run))) ∧
      ¬ (∀ (G : Bool → Type) (k : (i : Bool) → Tape → G i),
        (∀ i, reliable (k i)) → reliable (ask (accepts false) k)) :=
  ⟨finite_clients_iff.mpr (individual false), fun h => no_tree (general_clients_iff.mp h)⟩

end Example

end Mettapedia.Logic.Metaphysics.Ultrainfinite.Sequencing
