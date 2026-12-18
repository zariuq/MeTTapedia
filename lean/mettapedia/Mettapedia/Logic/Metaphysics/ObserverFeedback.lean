module

public import Mettapedia.Logic.Metaphysics.ObservableTheories
public import Mettapedia.Logic.Metaphysics.ObserverEvents

/-!
# Networks of observers

A coordinate can be a question at an agent and a time. Even input
addresses read the external world; odd ones read proposed answers of
the network. A solution must justify those proposals simultaneously.
This is a semantics of equations, not an instruction to run a cycle.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Feedback

open DecisionTree Presentations

def pair (x y : Stream) : Stream := Reports.pool Prod.fst Prod.snd (x,y)
def outer (s : Stream) (i : ℕ) := s (2*i)
def inner (s : Stream) (i : ℕ) := s (2*i+1)

@[simp] theorem outer_pair (x y : Stream) : outer (pair x y) = x :=
  funext fun _ => Reports.pool_left ..

@[simp] theorem inner_pair (x y : Stream) : inner (pair x y) = y :=
  funext fun _ => Reports.pool_right ..

@[simp] theorem pair_split (s : Stream) : pair (outer s) (inner s) = s := by
  funext i
  obtain ⟨index,rfl⟩ := Equiv.natSumNatEquivNat.surjective i
  rw [Equiv.natSumNatEquivNat_apply]
  cases index <;> simp only [pair, Sum.elim_inl, Sum.elim_inr, Reports.pool_left,
    Reports.pool_right, outer, inner]

def update (network : Tests) (x y : Stream) := reports network (pair x y)

def Solves (network : Tests) (x y : Stream) := update network x y = y

def port (i : ℕ) := Synthesis.Examples.bit (2*i)
def peer (i : ℕ) := Synthesis.Examples.bit (2*i+1)

def law (network : Tests) (i : ℕ) : DecisionTree Bool :=
  (network i).bind fun b => .query (2*i+1) (.answer (!b)) (.answer b)

theorem port_correct (s : Stream) : reports port s = outer s := by
  funext i
  cases h : s (2*i) <;> simp [reports, port, Synthesis.Examples.bit, run, h, outer]

theorem peer_correct (s : Stream) (i : ℕ) : (peer i).run s = inner s i := by
  cases h : s (2*i+1) <;> simp [peer, Synthesis.Examples.bit, run, h, inner]

theorem law_iff (network : Tests) (s : Stream) (i : ℕ) :
    reports (law network) s i = true ↔ reports network s i = inner s i := by
  simp only [reports, law, run_bind, run, inner]
  cases (network i).run s <;> cases s (2*i+1) <;> decide

theorem model_iff (network : Tests) (x y : Stream) :
    Holds (reports (law network)) (pair x y) ↔ Solves network x y := by
  simp only [Holds, law_iff, inner_pair, Solves, update, funext_iff]

theorem discovery_iff (network : Tests) (q : DecisionTree Bool) :
    (∃ n, resolved (law network) port q n = true) ↔
      ∀ x y z, Solves network x y → Solves network x z →
        q.run (pair x y) = q.run (pair x z) := by
  rw [discovery]
  constructor
  · intro h x y z hy hz
    exact h _ _ ((model_iff ..).mpr hy) ((model_iff ..).mpr hz) (by simp [port_correct])
  · intro h s t hs ht same
    have a : Solves network (outer s) (inner s) := (model_iff ..).mp (by simpa)
    have b : Solves network (outer t) (inner t) := (model_iff ..).mp (by simpa)
    rw [port_correct, port_correct] at same
    have eq := h _ _ _ a (show Solves network (outer s) (inner t) by rwa [same])
    rw [pair_split, same, pair_split] at eq
    exact eq

theorem computed {network : Tests} {q : DecisionTree Bool} {n : ℕ}
    (ready : resolved (law network) port q n = true) {x y : Stream}
    (solution : Solves network x y) :
    (exportAnswer (law network) port q n).run x = q.run (pair x y) := by
  have he := exported ready (((model_iff network x y).mpr solution).through n)
  simpa only [port_correct, outer_pair] using he

/-- Only the coordinates a body is permitted to consult can matter.
This is a semantic condition: an unused syntactic read is allowed. -/
def Respects (r : ℕ → ℕ → Prop) (network : Tests) :=
  ∀ x y z i, (∀ j, r j i → y j = z j) → update network x y i = update network x z i

variable {r : ℕ → ℕ → Prop} {network : Tests}

open Classical in
noncomputable def evaluate (wf : WellFounded r) (network : Tests) (x : Stream) : Stream :=
  wf.fix fun i earlier =>
    update network x (fun j => if e : r j i then earlier j e else false) i

theorem solve (wf : WellFounded r) (valid : Respects r network) (x : Stream) :
    ∃! y, Solves network x y := by
  classical
  have actual : Solves network x (evaluate wf network x) := by
    funext i
    conv => rhs; rw [evaluate, WellFounded.fix_eq]
    apply valid
    intro j e
    simp only [dite_eq_left e]
    rfl
  refine ⟨_,actual,fun y eq => ?_⟩
  funext i
  induction i using wf.induction with
  | h i ih =>
    exact (congrFun eq i).symm.trans ((valid x y _ i ih).trans (congrFun actual i))

/-- If accessibility fails, each inaccessible coordinate can copy
another such coordinate. Both uniform false and the inaccessible set
solve these same finite programs. No finite cycle need exist. -/
theorem obstruction (bad : ¬ WellFounded r) :
    ∃ N : Tests, Respects r N ∧ ∃ y z, y ≠ z ∧ ∀ x, Solves N x y ∧ Solves N x z := by
  classical
  have prev (i : ℕ) (h : ¬ Acc r i) : ∃ j, r j i ∧ ¬ Acc r j := by
    by_contra fail
    exact h (.intro _ (fun j e => by_contra fun hj => fail ⟨j,e,hj⟩))
  let N : Tests := fun i =>
    if h : Acc r i then .answer false else peer (prev i h).choose
  let z : Stream := fun i => decide (¬ Acc r i)
  have read (x y : Stream) (i : ℕ) :
      update N x y i = if h : Acc r i then false else y (prev i h).choose := by
    unfold update reports N
    split
    · rfl
    · rw [peer_correct, inner_pair]
  refine ⟨N, ?_, (fun _ => false), z, ?_, ?_⟩
  · intro x y w i agree
    rw [read, read]
    split
    · rfl
    next h => exact agree _ (prev i h).choose_spec.1
  · intro he
    apply bad
    exact ⟨fun i => by_contra fun h => by simpa [z,h] using congrFun he i⟩
  · intro x
    constructor
    · funext i
      rw [read]
      split <;> rfl
    · funext i
      rw [read]
      split
      next h => simp [z,h]
      next h => simp [z,h,(prev i h).choose_spec.2]

theorem universal_unique_iff (r : ℕ → ℕ → Prop) :
    (∀ N : Tests, Respects r N → ∀ x, ∃! y, Solves N x y) ↔ WellFounded r := by
  refine ⟨?_, fun wf _ => solve wf⟩
  intro all
  by_contra fail
  obtain ⟨N, ok, y, z, ne, both⟩ := obstruction fail
  exact ne ((all N ok (fun _ => false)).unique (both _).1 (both _).2)

theorem uniformly_accessible (wf : WellFounded r) (valid : Respects r network)
    (q : DecisionTree Bool) : ∃ n, resolved (law network) port q n = true := by
  apply (discovery_iff network q).mpr
  intro x y z hy hz
  rw [(solve wf valid x).unique hy hz]

/-- Every equation looks at a strictly larger number. There is no
finite cycle, but no chain of dependencies terminates either. -/
theorem acyclic_not_enough :
    let dependency : ℕ → ℕ → Prop := fun j i => i < j
    ¬ ∀ N : Tests, Respects dependency N → ∀ x, ∃! y, Solves N x y := by
  intro r
  rw [universal_unique_iff]
  intro wf
  have fail (i : ℕ) : ¬ Acc r i := by
    intro h
    induction h with
    | intro i _ ih => exact ih (i+1) (Nat.lt_succ_self _)
  exact fail 0 (wf.apply 0)

namespace Swap

/-- Two agents agree to accept the external signal when they agree
with one another, and otherwise swap their proposed answers. Later
coordinates repeat the second coordinate. -/
def system (i : ℕ) : DecisionTree Bool :=
  (peer 0).bind fun a => (peer 1).bind fun b =>
    if a = b then port 0 else .answer (if i = 0 then b else a)

theorem equation (x y : Stream) (i : ℕ) :
    update system x y i =
      if y 0 = y 1 then x 0 else if i = 0 then y 1 else y 0 := by
  have he : (port 0).run (pair x y) = x 0 :=
    congrFun ((port_correct _).trans (outer_pair x y)) 0
  unfold update reports system
  rw [run_bind, run_bind, peer_correct, peer_correct, inner_pair]
  split
  · exact he
  · rfl

theorem unique (x : Stream) : ∃! y, Solves system x y := by
  refine ⟨fun _ => x 0, funext (fun i => by simp [equation]), ?_⟩
  intro y h
  have agree : y 0 = y 1 := by
    have e := congrFun h 0
    by_contra diff
    rw [equation, ite_eq_right diff, ite_eq_left rfl] at e
    exact diff e.symm
  exact h.symm.trans (funext fun i => by rw [equation, ite_eq_left agree])

def opposed (b : Bool) : Stream := fun i => if i = 0 then b else !b

theorem swaps (x : Stream) (b : Bool) :
    update system x (opposed b) = opposed (!b) := by
  funext i
  simp [equation, opposed]

theorem never_settles (x : Stream) (k : ℕ) :
    ¬ Solves system x ((update system x)^[k] (opposed false)) := by
  have oscillates : ∃ b, (update system x)^[k] (opposed false) = opposed b := by
    induction k with
    | zero => exact ⟨false,rfl⟩
    | succ k ih =>
      obtain ⟨b,h⟩ := ih
      exact ⟨!b, by rw [Function.iterate_succ_apply', h, swaps]⟩
  obtain ⟨b,h⟩ := oscillates
  rw [h, Solves, swaps]
  intro eq
  simpa [opposed] using congrFun eq 0

theorem finite_answer : resolved (law system) port (peer 0) 1 = true := by decide

end Swap

namespace Contrast

/-- There are two assignments, each the global complement of the other.
The relation between the two agents is visible without naming either bit. -/
def system (i : ℕ) : DecisionTree Bool :=
  if i = 0 then peer 0 else (peer 0).bind fun b => .answer (!b)

def apart : DecisionTree Bool :=
  (peer 0).bind fun a => (peer 1).bind fun b => .answer (a != b)

theorem both (x : Stream) (b : Bool) : Solves system x (Swap.opposed b) := by
  funext i
  cases i <;> simp only [update, reports, system, Nat.succ_ne_zero, ↓reduceIte,
    run_bind, peer_correct, inner_pair, run]
  rfl

theorem private_bit (n : ℕ) : resolved (law system) port (peer 0) n = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  have eq := (discovery_iff system (peer 0)).mp ⟨n,h⟩ (fun _ => false) _ _
    (both _ false) (both _ true)
  exact Bool.false_ne_true eq

theorem public_relation : resolved (law system) port apart 2 = true := by decide

end Contrast

namespace Latch

/-- Only one bit persists between ticks. At tick i+1, the observer
remembers whether it has seen a signal at any prior tick. -/
def system : Tests
  | 0 => port 0
  | i+1 => (peer i).bind fun seen => if seen then answer true else port (i+1)

theorem at_zero (x y : Stream) : update system x y 0 = x 0 :=
  congrFun ((port_correct _).trans (outer_pair x y)) 0

theorem at_succ (x y : Stream) (i : ℕ) :
    update system x y (i+1) = (y i || x (i+1)) := by
  have he : (port (i+1)).run (pair x y) = x (i+1) :=
    congrFun ((port_correct _).trans (outer_pair x y)) (i+1)
  unfold update reports
  rw [system, run_bind, peer_correct, inner_pair]
  cases y i <;> simp [run, he]

theorem earlier : Respects (· < ·) system := by
  intro x y z i h
  cases i with
  | zero => rw [at_zero, at_zero]
  | succ i => rw [at_succ, at_succ, h i (Nat.lt_succ_self _)]

def horizon : ℕ → DecisionTree Bool
  | 0 => Synthesis.Examples.bit 0
  | k+1 => (horizon k).bind fun seen => if seen then answer true else Synthesis.Examples.bit (k+1)

theorem computes (x : Stream) : Solves system x (reports horizon x) := by
  funext i
  cases i with
  | zero => simp [at_zero, reports, horizon, Synthesis.Examples.bit, run]
  | succ i =>
    rw [at_succ]
    unfold reports
    rw [horizon, run_bind]
    cases (horizon i).run x <;> simp [Synthesis.Examples.bit, run]

theorem meaning (x : Stream) (k : ℕ) :
    reports horizon x k = true ↔ ∃ j ≤ k, x j = true := by
  induction k with
  | zero => simp [reports, horizon, Synthesis.Examples.bit, run]
  | succ k ih =>
    rw [← congrFun (computes x) (k+1), at_succ, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j,le,hit⟩|hit)
      · exact ⟨j,Nat.le_succ_of_le le,hit⟩
      · exact ⟨_,le_rfl,hit⟩
    · rintro ⟨j,le,hit⟩
      rcases lt_or_eq_of_le le with h | rfl
      · exact Or.inl ⟨j,Nat.le_of_lt_succ h,hit⟩
      · exact Or.inr hit

theorem persists {x : Stream} {k n} (lt : k ≤ n) (seen : reports horizon x k = true) :
    reports horizon x n = true := by
  obtain ⟨j,hj,h⟩ := (meaning ..).mp seen
  exact (meaning ..).mpr ⟨j,hj.trans lt,h⟩

theorem unique (x : Stream) {y : Stream} (h : Solves system x y) :
    y = reports horizon x :=
  (solve Nat.lt_wfRel.wf earlier x).unique h (computes x)

/-- A stateless per-tick readout cannot implement the accumulator from
the current input alone. -/
theorem one_bit_needed :
    ¬ ∃ read : ℕ → Bool → Bool, ∀ x i, read i (x i) = reports horizon x i := by
  rintro ⟨read, correct⟩
  have yes := correct (fun i => decide (i = 0)) 1
  have no := correct (fun _ => false) 1
  exact Bool.false_ne_true (no.symm.trans yes)

end Latch

end Mettapedia.Logic.Metaphysics.Ultrainfinite.Feedback
