module

public import Mettapedia.Logic.Metaphysics.ObserverSynthesis

/-!
# Finite answers to open presentations

An infinite list of observable laws may describe many completions of the
same visible reports. A request can be meaningful on that fibre without
recovering the entire completion. Finite support of a conditional answer
is separate from existence of any model at the report.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Presentations

open DecisionTree

variable {X Y : Type*}

def Holds (law : X → ℕ → Bool) (x : X) := ∀ j, law x j = true
def Through (law : X → ℕ → Bool) (n : ℕ) (x : X) := ∀ j < n, law x j = true

variable {law m : X → ℕ → Bool} {x : X}

theorem Through.weaken {k n} (h : Through law n x) (le : k ≤ n) : Through law k x :=
  fun i lt => h i (lt_of_lt_of_le lt le)

theorem Holds.through (h : Holds law x) (n : ℕ) : Through law n x := fun i _ => h i

variable [TopologicalSpace X]

theorem closed (continuous : Continuous law) : IsClosed {x | Holds law x} := by
  have eq : {x | Holds law x} = law ⁻¹' {fun _ => true} :=
    Set.ext fun _ => ⟨fun h => funext h, fun h => congrFun h⟩
  rw [eq]
  exact isClosed_singleton.preimage continuous

variable [CompactSpace X]

/-- Every open consequence already follows from a finite fragment.
The bound may depend on the consequence, never on a completion. -/
theorem finite_support (hl : Continuous law) {U : Set X} (hu : IsOpen U)
    (entails : ∀ x, Holds law x → x ∈ U) :
    ∃ n, ∀ x, Through law n x → x ∈ U := by
  let rejected (j : ℕ) := {x | law x j ≠ true}
  have openBad (j : ℕ) : IsOpen (rejected j) :=
    (isOpen_discrete {b : Bool | b ≠ true}).preimage ((continuous_apply j).comp hl)
  obtain ⟨s, hs⟩ := hu.isClosed_compl.isCompact.elim_finite_subcover rejected openBad
    (by intro x h
        exact Set.mem_iUnion.mpr (not_forall.mp (mt (entails x) h)))
  refine ⟨s.sup Nat.succ, fun x through => ?_⟩
  by_contra fail
  obtain ⟨j,hj,bad⟩ : ∃ j ∈ s, x ∈ rejected j := by
    simpa only [Set.mem_iUnion, exists_prop] using hs fail
  exact bad (through j (Finset.le_sup (f := Nat.succ) hj))

theorem has_model_iff (hl : Continuous law) :
    (∃ x, Holds law x) ↔ ∀ n, ∃ x, Through law n x := by
  constructor
  · rintro ⟨x,h⟩ n
    exact ⟨x,h.through _⟩
  · intro approx
    by_contra no
    obtain ⟨n, force⟩ := finite_support hl isOpen_empty
      (fun x h => (no ⟨x,h⟩).elim)
    obtain ⟨x, hx⟩ := approx n
    exact force x hx

/-- A request with possibly many acceptable responses. Require a common
one only on the solutions in a report class. The finite code works
already on all sufficiently deep approximate solutions. -/
theorem uniform_selection [Nonempty Y] (hl : Continuous law) (hm : Continuous m)
    {R : X → Y → Prop} (localCheck : ∀ a, IsOpen {x | R x a}) :
    (∃ n, ∃ t : DecisionTree Y, ∀ x, Through law n x → R x (t.run (m x))) ↔
      ∀ x, ∃ a, ∀ y, m y = m x → Holds law y → R y a := by
  constructor
  · rintro ⟨n,t,pass⟩ x
    exact ⟨_, fun y e h => e ▸ pass y (h.through n)⟩
  · intro common
    let P (x : X) (a : Y) := Holds law x → R x a
    have op (a : Y) : IsOpen {x | P x a} := by
      have eq : {x | P x a} = {x | Holds law x}ᶜ ∪ {x | R x a} :=
        Set.ext fun _ => imp_iff_not_or
      rw [eq]
      exact (closed hl).isOpen_compl.union (localCheck a)
    obtain ⟨d,hd⟩ := (Reports.selection_open_iff hm op).mpr common
    have good : IsOpen {x | R x (d.run (m x))} := by
      have eq : {x | R x (d.run (m x))} =
          ⋃ a, {x | R x a} ∩ {x | d.run (m x) = a} := by ext; simp
      rw [eq]
      exact isOpen_iUnion fun a => (localCheck a).inter (d.open_test hm (· = a))
    obtain ⟨n,h⟩ := finite_support hl good hd
    exact ⟨n,d,h⟩

theorem determined_iff [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    (hl : Continuous law) (hm : Continuous m) {q : X → Y} (hq : Continuous q) :
    (∃ n, ∃ t : DecisionTree Y, ∀ x, Through law n x → t.run (m x) = q x) ↔
      ∀ x y, Holds law x → Holds law y → m x = m y → q x = q y := by
  have op (a : Y) : IsOpen {x | a = q x} :=
    (isOpen_discrete {b : Y | a = b}).preimage hq
  rw [uniform_selection hl hm op]
  constructor
  · intro common x y hx hy same
    obtain ⟨_, h⟩ := common y
    exact (h x same hx).symm.trans (h y rfl hy)
  · intro invariant x
    by_cases has : ∃ y, m y = m x ∧ Holds law y
    · obtain ⟨y, eq, hy⟩ := has
      exact ⟨q y, fun z e hz => invariant y z hy hz (eq.trans e.symm)⟩
    · exact ⟨q x, fun z e hz => (has ⟨z,e,hz⟩).elim⟩

section Executable

abbrev Stream := ℕ → Bool
abbrev Tests := ℕ → DecisionTree Bool

/-- Check the first n submitted laws on a proposed world. -/
def check (rules : Tests) : ℕ → DecisionTree Bool
  | 0 => answer true
  | n+1 => (check rules n).bind fun pass => if pass then rules n else answer false

theorem check_iff (rules : Tests) (n : ℕ) (x : Stream) :
    (check rules n).run x = true ↔ Through (reports rules) n x := by
  induction n with
  | zero => simp [check, run, Through]
  | succ n ih =>
    rw [check, run_bind, Through, Nat.forall_lt_succ_right]
    change _ ↔ Through (reports rules) n x ∧ (rules n).run x = true
    rw [← ih]
    cases (check rules n).run x <;> simp [run]

def conditional (rules : Tests) (q : DecisionTree Bool) (n : ℕ) (a : Bool) :
    DecisionTree Bool :=
  (check rules n).bind fun pass =>
    if pass then q.bind (fun b => answer (decide (a = b))) else answer true

theorem conditional_iff (rules : Tests) (q : DecisionTree Bool) (n : ℕ)
    (a : Bool) (x : Stream) :
    (conditional rules q n a).run x = true ↔
      (Through (reports rules) n x → a = q.run x) := by
  rw [← check_iff, conditional, run_bind]
  cases (check rules n).run x <;> simp [run]

/-- At each stage use the same cutoff for law checking and report access.
The address cutoff is not a bound on hidden work. -/
def resolved (rules ports : Tests) (q : DecisionTree Bool) (n : ℕ) : Bool :=
  Synthesis.sufficient ports (conditional rules q n) [false,true] n

theorem resolved_iff (rules ports : Tests) (q : DecisionTree Bool) (n : ℕ) :
    resolved rules ports q n = true ↔ ∃ d : DecisionTree Bool, d.reach ≤ n ∧
      ∀ x, Through (reports rules) n x → d.run (reports ports x) = q.run x := by
  rw [resolved, Synthesis.search_iff]
  refine exists_congr fun d => and_congr_right (fun _ => ?_)
  refine forall_congr' fun x => ?_
  have mem : d.run (reports ports x) ∈ [false,true] := by
    cases d.run (reports ports x) <;> simp
  exact (and_iff_right mem).trans (conditional_iff ..)

theorem discovery (rules ports : Tests) (q : DecisionTree Bool) :
    (∃ n, resolved rules ports q n = true) ↔
      ∀ x y, Holds (reports rules) x → Holds (reports rules) y →
        reports ports x = reports ports y → q.run x = q.run y := by
  rw [← determined_iff (continuous_reports _) (continuous_reports _) q.continuous_run]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨d,_,correct⟩ := (resolved_iff ..).mp h
    exact ⟨n,d,correct⟩
  · rintro ⟨n,d,h⟩
    exact ⟨max d.reach n, (resolved_iff ..).mpr
      ⟨d, le_max_left .., fun x enough => h x (enough.weaken (le_max_right ..))⟩⟩

def exportAnswer (rules ports : Tests) (q : DecisionTree Bool) (n : ℕ) :=
  Synthesis.extract false ports (conditional rules q n) [false,true] n

theorem exported {rules ports : Tests} {q : DecisionTree Bool} {n : ℕ}
    (good : resolved rules ports q n = true) {x : Stream} (actual : Through (reports rules) n x) :
    (exportAnswer rules ports q n).run (reports ports x) = q.run x := by
  have solves := Synthesis.extract_solves
    (show Synthesis.sufficient ports (conditional rules q n) [false,true] n = true from good)
    false
  exact (conditional_iff ..).mp (solves x).2 actual

/-- A possible reply has a finite-stage completion. Do not infer this
from successful conditional synthesis. -/
def possible (rules ports : Tests) (q : DecisionTree Bool) (p : Stream)
    (n : ℕ) (b : Bool) : Bool :=
  !(Synthesis.valid ports p n (conditional rules q n (!b)))

theorem possible_iff (rules ports : Tests) (q : DecisionTree Bool) (p : Stream)
    (n : ℕ) (b : Bool) :
    possible rules ports q p n b = true ↔
      ∃ x, depth n (reports ports x) = depth n p ∧ Through (reports rules) n x ∧ q.run x = b := by
  rw [possible, Bool.not_eq_true', ← Bool.not_eq_true]
  simp only [Synthesis.valid_iff, conditional_iff]
  push Not
  cases b <;> simp

/-- At the limit all laws and all reported bits must hold together. -/
def Possible (rules ports : Tests) (q : DecisionTree Bool) (p : Stream) (b : Bool) :=
  ∃ x, reports ports x = p ∧ Holds (reports rules) x ∧ q.run x = b

theorem limit_iff (rules ports : Tests) (q : DecisionTree Bool) (p : Stream) (b : Bool) :
    Possible rules ports q p b ↔ ∀ n, possible rules ports q p n b = true := by
  constructor
  · rintro ⟨x, e, h, v⟩ n
    exact (possible_iff ..).mpr ⟨x,congrArg (depth n) e,h.through n,v⟩
  · intro approx
    let laws : Tests := fun i =>
      (rules i).bind fun pass => (ports i).bind fun obs =>
        q.bind fun out => answer (pass && (obs == p i) && (out == b))
    have step (x : Stream) (j : ℕ) :
        reports laws x j = true ↔
        reports rules x j = true ∧ reports ports x j = p j ∧ q.run x = b := by
      simp [reports, laws, run, and_assoc]
    have finite (n : ℕ) : ∃ x, Through (reports laws) n x := by
      obtain ⟨x, eq, ok, answerEq⟩ := (possible_iff ..).mp (approx n)
      exact ⟨x, fun i h => (step x i).mpr ⟨ok i h, depth_eq_depth_iff.mp eq i h,answerEq⟩⟩
    obtain ⟨x, valid⟩ := (has_model_iff (continuous_reports laws)).mpr finite
    have meet (j) := (step x j).mp (valid j)
    exact ⟨x, funext fun j => (meet j).2.1, fun j => (meet j).1, (meet 0).2.2⟩

theorem possible_antitone {rules ports : Tests} {q : DecisionTree Bool} {p : Stream}
    {k n : ℕ} {b : Bool} (le : k ≤ n) (later : possible rules ports q p n b = true) :
    possible rules ports q p k b = true := by
  obtain ⟨x, e, ok, answerEq⟩ := (possible_iff ..).mp later
  exact (possible_iff ..).mpr ⟨x, congrArg (truncate le) e, ok.weaken le, answerEq⟩

/-- Each report has a stage at which its possible answers have stabilized.
There is no assertion that the observer can detect that stage. -/
theorem pointwise_settles (rules ports : Tests) (q : DecisionTree Bool) (p : Stream) :
    ∃ k, ∀ n ≥ k, ∀ b, possible rules ports q p n b = true ↔ Possible rules ports q p b := by
  have one (b : Bool) : ∃ k, ∀ n ≥ k, possible rules ports q p n b = true →
      Possible rules ports q p b := by
    by_cases h : Possible rules ports q p b
    · exact ⟨0,fun _ _ _ => h⟩
    rw [limit_iff] at h
    obtain ⟨k, no⟩ := not_forall.mp h
    exact ⟨k, fun _ le yes => (no (possible_antitone le yes)).elim⟩
  obtain ⟨f,no⟩ := one false
  obtain ⟨t,yes⟩ := one true
  refine ⟨max f t, fun n le b => ⟨?_, fun h => (limit_iff ..).mp h n⟩⟩
  cases b
  · exact no n (le_trans (le_max_left ..) le)
  · exact yes n (le_trans (le_max_right ..) le)

/-- A successful conditional answer is a verdict for an inhabited report.
Existence here is an independent premise, not supplied by resolution. -/
theorem singleton {rules ports : Tests} {q : DecisionTree Bool} {n : ℕ}
    (good : resolved rules ports q n = true) {p : Stream}
    (inhabited : ∃ x, reports ports x = p ∧ Holds (reports rules) x) :
    ∀ b, Possible rules ports q p b ↔ (exportAnswer rules ports q n).run p = b := by
  intro b
  constructor
  · rintro ⟨x, e, h, rfl⟩
    rw [← e]
    exact exported good (h.through _)
  · intro eq
    obtain ⟨x,e,h⟩ := inhabited
    exact ⟨x,e,h,(exported good (h.through _)).symm.trans ((congrArg _ e).trans eq)⟩

namespace Silence

/-- A hidden flag may remain set only as long as every external bit is
false. The external report is the tail of the proposed stream. -/
def ports (j : ℕ) := Synthesis.Examples.bit (j+1)
def flag := Synthesis.Examples.bit 0
def rules (i : ℕ) : DecisionTree Bool := query 0 (.answer true)
  (.query (i+1) (.answer true) (.answer false))

def extend (p : Stream) (b : Bool) : Stream
  | 0 => b
  | i+1 => p i

theorem report (p : Stream) (b : Bool) : reports ports (extend p b) = p := by
  funext i
  cases h : p i <;> simp [reports, ports, Synthesis.Examples.bit, run, extend, h]

theorem always_possible (p : Stream) : Possible rules ports flag p false :=
  ⟨extend p false, report _ _, fun _ => rfl, rfl⟩

theorem may_be_set (p : Stream) : Possible rules ports flag p true ↔ ∀ i, p i = false := by
  constructor
  · rintro ⟨x, rfl, holds, on⟩ i
    have hi := holds i
    simp [flag, Synthesis.Examples.bit, run] at on
    cases v : x (i+1) <;> simp [reports, ports, Synthesis.Examples.bit, rules, run, on, v] at *
  · intro quiet
    exact ⟨extend p true, report _ _, fun i => by
      simp [reports, rules, run, extend, quiet i], rfl⟩

theorem no_uniform_stage (k : ℕ) :
    ∃ p, possible rules ports flag p k true = true ∧ ¬ Possible rules ports flag p true := by
  let late : Stream := fun i => decide (i = k)
  refine ⟨late, (possible_iff ..).mpr ⟨extend late true, ?_, ?_, rfl⟩, ?_⟩
  · rw [report]
  · intro i lt
    simp [reports, rules, run, extend, late, lt.ne]
  · intro h
    simpa [late] using (may_be_set late).mp h k

theorem no_finite_tester :
    ¬ ∃ d : DecisionTree Bool, ∀ p, d.run p = true ↔ Possible rules ports flag p true := by
  rintro ⟨d,h⟩
  let late : Stream := fun i => decide (i = d.reach)
  have he : d.run late = d.run (fun _ => false) :=
    d.run_eq_of_agree fun i lt => decide_eq_false lt.ne
  have yes := (h _).mpr ((may_be_set _).mpr (fun _ => rfl))
  have lateOn := (h late).mp (he.trans yes)
  simpa [late] using (may_be_set late).mp lateOn d.reach

/-- Two incompatible demands on the same variable give a vacuous
conditional answer, yet neither candidate is possible. -/
theorem vacuity :
    let conflict : Tests := fun i => if i = 0 then flag else query 0 (.answer true) (.answer false)
    let p : Stream := fun _ => false
    resolved conflict ports flag 2 = true ∧
      possible conflict ports flag p 2 false = false ∧
      possible conflict ports flag p 2 true = false := by decide

end Silence

end Executable

end Mettapedia.Logic.Metaphysics.Ultrainfinite.Presentations
