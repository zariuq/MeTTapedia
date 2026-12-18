module

public import Mettapedia.Logic.Metaphysics.ObservableReports
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.MinMax

/-!
# Finite witness synthesis against an infinite hidden state

Reports and acceptance tests are executable finite interrogations. A
candidate must pass in every world compatible with the visible prefix.
Search either supplies the first such candidate or explains why a
candidate fails by producing a compatible counterexample. An impossible
transcript is not a warrant to publish an arbitrary witness.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Synthesis

open DecisionTree

abbrev Stream := ℕ → Bool

/-- One representative per depth class. Repeated queries must see the
same bit: traversing every syntactic branch would be unsound. -/
def samples : ℕ → List Stream
  | 0 => [fun _ => false]
  | k+1 => (samples k).flatMap fun x =>
    [Function.update x k false, Function.update x k true]

theorem covers (k : ℕ) (x : Stream) : ∃ y ∈ samples k, depth k y = depth k x := by
  induction k with
  | zero => exact ⟨_, List.mem_singleton_self _, funext fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨y, mem, he⟩ := ih
    refine ⟨Function.update y k (x k), List.mem_flatMap.mpr ⟨y, mem, ?_⟩, ?_⟩
    · cases x k <;> simp
    · refine depth_eq_depth_iff.mpr fun i hi => ?_
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · rw [Function.update_of_ne lt.ne]
        exact depth_eq_depth_iff.mp he i lt
      · exact Function.update_self _ _ _

theorem sample_count (k : ℕ) : (samples k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step (l : List Stream) :
        (l.flatMap fun x => [Function.update x k false, Function.update x k true]).length =
        l.length * 2 := by
      induction l with
      | nil => rfl
      | cons x xs h => simp [h, Nat.add_mul]
    rw [samples, step, ih, pow_succ]

namespace Sparse

abbrev Context := ℕ → Option Bool
abbrev Attempt := Option Stream × ℕ

def Extends (c : Context) (x : Stream) : Prop := ∀ i b, c i = some b → x i = b

def commit (c : Context) (i : ℕ) (b : Bool) := Function.update c i (some b)

/-- Depth-first search within one partial assignment. The second
component counts inspected tree nodes, not context operations. -/
def search : DecisionTree Bool → Context → Attempt
  | answer true, _ => (none,1)
  | answer false, c => (some (fun i => (c i).getD false),1)
  | query i l r, c =>
    match c i with
    | some b =>
      let v := if b then search r c else search l c
      (v.1,v.2+1)
    | none =>
      let a := search l (commit c i false)
      match a.1 with
      | some x => (some x,a.2+1)
      | none =>
        let b := search r (commit c i true)
        (b.1, a.2 + b.2 + 1)

def nodes : DecisionTree Bool → ℕ
  | answer _ => 1
  | query _ l r => nodes l + nodes r + 1

theorem under_commit {c : Context} {i : ℕ} (fresh : c i = none) (b : Bool) (x : Stream) :
    Extends (commit c i b) x ↔ Extends c x ∧ x i = b := by
  constructor
  · intro h
    refine ⟨fun j v he => h j v ?_, h i b (Function.update_self ..)⟩
    by_cases same : j = i
    · simp [same, fresh] at he
    · exact (Function.update_of_ne same _ _).trans he
  · rintro ⟨kept, yes⟩ j v h
    by_cases same : j = i
    · subst j
      simpa [commit, yes, eq_comm] using h
    · rw [commit, Function.update_of_ne same] at h
      exact kept j v h

theorem bound (d : DecisionTree Bool) (c : Context) :
    (search d c).2 ≤ nodes d := by
  induction d generalizing c with
  | answer b => cases b <;> exact le_rfl
  | query i l r hl hr =>
    rw [search, nodes]
    cases h : c i with
    | some b =>
      have left := hl c
      have right := hr c
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    | none =>
      have left := hl (commit c i false)
      have right := hr (commit c i true)
      cases h' : (search l (commit c i false)).1 <;> simp only [h'] <;> omega

theorem sound (d : DecisionTree Bool) (c : Context) (x : Stream)
    (found : (search d c).1 = some x) : Extends c x ∧ d.run x = false := by
  induction d generalizing c with
  | answer b =>
    cases b
    · rw [search] at found
      cases found
      exact ⟨fun i b h => by simp [h], rfl⟩
    · contradiction
  | query i l r hl hr =>
    rw [search] at found
    cases h : c i with
    | some b =>
      rw [h] at found
      cases b
      · obtain ⟨ok,fail⟩ := hl c found
        exact ⟨ok, by rw [run, ok _ _ h]; exact fail⟩
      · obtain ⟨ok,fail⟩ := hr c found
        exact ⟨ok, by rw [run, ok _ _ h]; exact fail⟩
    | none =>
      rw [h] at found
      cases tried : (search l (commit c i false)).1 with
      | none =>
        simp only [tried] at found
        obtain ⟨ok,fail⟩ := hr _ found
        obtain ⟨ok,yes⟩ := (under_commit h ..).mp ok
        exact ⟨ok, by rw [run, yes]; exact fail⟩
      | some y =>
        simp only [tried, Option.some.injEq] at found
        subst y
        obtain ⟨ok,fail⟩ := hl _ tried
        obtain ⟨ok,no⟩ := (under_commit h ..).mp ok
        exact ⟨ok, by rw [run, no]; exact fail⟩

theorem complete (d : DecisionTree Bool) (c : Context)
    (miss : (search d c).1 = none) (x : Stream) (ok : Extends c x) : d.run x = true := by
  induction d generalizing c with
  | answer b => cases b <;> first | rfl | contradiction
  | query i l r hl hr =>
    rw [search] at miss
    rw [run]
    cases h : c i with
    | some b =>
      rw [h] at miss
      rw [ok _ _ h]
      cases b
      · exact hl c miss ok
      · exact hr c miss ok
    | none =>
      rw [h] at miss
      cases tried : (search l (commit c i false)).1 with
      | some y => simp [tried] at miss
      | none =>
        simp only [tried] at miss
        cases seen : x i
        · exact hl _ tried ((under_commit h ..).mpr ⟨ok,seen⟩)
        · exact hr _ miss ((under_commit h ..).mpr ⟨ok,seen⟩)

end Sparse

/-- Prefix enumeration is a reference for the existence of an objection.
The search procedures may return different valid counterexamples. -/
def enumerated (d : DecisionTree Bool) : Option Stream :=
  (samples d.reach).find? fun x => !(d.run x)

def counter (d : DecisionTree Bool) : Option Stream :=
  (Sparse.search d (fun _ => none)).1

theorem counter_sound {d : DecisionTree Bool} {x : Stream} (h : counter d = some x) :
    d.run x = false :=
  (Sparse.sound d _ x h).2

theorem counter_none (d : DecisionTree Bool) :
    counter d = none ↔ ∀ x, d.run x = true := by
  constructor
  · exact fun h x => Sparse.complete d (fun _ => none) h x (by intro i b he; contradiction)
  · intro always
    cases h : counter d with
    | none => rfl
    | some x => exact (Bool.false_ne_true ((counter_sound h).symm.trans (always x))).elim

theorem search_agrees (d : DecisionTree Bool) :
    enumerated d = none ↔ counter d = none := by
  rw [enumerated, List.find?_eq_none, counter_none]
  constructor
  · intro h x
    obtain ⟨y, hy, eq⟩ := covers d.reach x
    rw [← d.run_eq_of_agree (depth_eq_depth_iff.mp eq)]
    simpa using h y hy
  · intro h y _
    simp [h]

variable {V : Type*}

/-- A false leaf is reached only if the same bit changes during the
test. Static verification skips it; an intervention can reach it. -/
def repeatCheck (i : ℕ) : DecisionTree Bool :=
  .query i (.query i (.answer true) (.answer false)) (.answer true)

theorem sparse_gap (i : ℕ) :
    (samples (repeatCheck i).reach).length = 2^(i+1) ∧
    Sparse.search (repeatCheck i) (fun _ => none) = (none,4) := by
  constructor
  · simp [repeatCheck, reach, sample_count]
  · simp [repeatCheck, Sparse.search, Sparse.commit]

theorem far_address :
    Sparse.search (repeatCheck 1000000) (fun _ => none) = (none,4) := by
  exact (sparse_gap _).2

/-- Test an obligation only in the worlds producing a specified prefix. -/
def under (m : ℕ → DecisionTree Bool) (p : Stream) (d : DecisionTree Bool) :
    ℕ → DecisionTree Bool
  | 0 => d
  | n+1 => (m n).bind fun b => if b = p n then under m p d n else .answer true

theorem under_run (m : ℕ → DecisionTree Bool) (p : Stream) (d : DecisionTree Bool)
    (n : ℕ) (x : Stream) : (under m p d n).run x = true ↔
      (depth n (reports m x) = depth n p → d.run x = true) := by
  induction n with
  | zero =>
    simp [under, depth_eq_depth_iff]
  | succ n ih =>
    rw [under, run_bind]
    split
    next h =>
      have e : reports m x n = p n := h
      rw [ih]
      constructor
      · exact fun f h' => f (congrArg (truncate (Nat.le_succ n)) h')
      · intro f he
        apply f
        refine depth_eq_depth_iff.mpr fun i hi => ?_
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · exact depth_eq_depth_iff.mp he i lt
        · exact e
    next h =>
      exact ⟨fun _ h' => (h (depth_eq_depth_iff.mp h' n (Nat.lt_succ_self _))).elim,
        fun _ => rfl⟩

theorem objection {m : ℕ → DecisionTree Bool} {p x : Stream} {d : DecisionTree Bool} {n : ℕ}
    (found : counter (under m p d n) = some x) :
    depth n (reports m x) = depth n p ∧ d.run x = false := by
  have bad := counter_sound found
  have h := mt (under_run m p d n x).mpr (Bool.eq_false_iff.mp bad)
  simpa using not_imp.mp h

def valid (m : ℕ → DecisionTree Bool) (p : Stream) (n : ℕ) (d : DecisionTree Bool) : Bool :=
  (counter (under m p d n)).isNone

theorem valid_iff (m : ℕ → DecisionTree Bool) (p : Stream) (n : ℕ) (d : DecisionTree Bool) :
    valid m p n d = true ↔
      ∀ x, depth n (reports m x) = depth n p → d.run x = true := by
  simp only [valid, Option.isNone_iff_eq_none, counter_none, under_run]

inductive Verdict (V : Type*)
  | impossible
  | pending
  | answer (value : V)
  deriving DecidableEq

/-- Order is a policy of this synthesizer, not part of acceptance. -/
def trial (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (n : ℕ) (p : Stream) : Verdict V :=
  if valid m p n (.answer false) then .impossible
  else match menu.find? (fun v => valid m p n (test v)) with
    | none => .pending
    | some v => .answer v

def synthesize (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (n : ℕ) : DecisionTree (Verdict V) :=
  build n (trial m test menu n)

variable {m : ℕ → DecisionTree Bool} {test : V → DecisionTree Bool}
  {menu : List V} {n : ℕ} {p x : Stream} {v : V}

theorem run_synthesize (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (n : ℕ) :
    (synthesize m test menu n).run = trial m test menu n := by
  apply run_build
  intro p q eq
  have he : valid m p n = valid m q n := by
    funext d
    rw [Bool.eq_iff_iff, valid_iff, valid_iff, depth_eq_depth_iff.mpr eq]
  unfold trial
  rw [he]

theorem impossible_iff :
    (synthesize m test menu n).run p = .impossible ↔
      ¬ ∃ x, depth n (reports m x) = depth n p := by
  rw [run_synthesize, trial]
  have e : valid m p n (.answer false) = true ↔
      ¬ ∃ x, depth n (reports m x) = depth n p := by
    simp [valid_iff, run]
  rw [← e]
  split
  · simp_all
  · cases menu.find? (fun v => valid m p n (test v)) <;> simp_all

theorem actual (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (n : ℕ) (x : Stream) :
    (synthesize m test menu n).run (reports m x) =
      match menu.find? (fun v => valid m (reports m x) n (test v)) with
      | none => .pending
      | some w => .answer w := by
  rw [run_synthesize, trial, ite_eq_right]
  intro h
  exact Bool.false_ne_true ((valid_iff ..).mp h x rfl)

/-- A proposed witness is valid even in alternative worlds invisible
to the client at this depth. -/
theorem sound (h : (synthesize m test menu n).run p = .answer v) :
    v ∈ menu ∧ ∀ y, depth n (reports m y) = depth n p → (test v).run y = true := by
  rw [run_synthesize, trial] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    next w found =>
      cases h
      have passed := List.find?_some found
      exact ⟨List.mem_of_find?_eq_some found, (valid_iff ..).mp passed⟩

/-- Pending is a constructive obstruction: every nominated value has a
counterexample in the same report class, possibly a different one. -/
theorem pending_iff :
    (synthesize m test menu n).run (reports m x) = .pending ↔
      ∀ a ∈ menu, ∃ y, depth n (reports m y) = depth n (reports m x) ∧
        (test a).run y = false := by
  rw [actual]
  cases h : menu.find? (fun v => valid m (reports m x) n (test v)) with
  | none =>
    refine ⟨fun _ a ha => ?_, fun _ => rfl⟩
    have rejected := List.find?_eq_none.mp h a ha
    cases ex : counter (under m (reports m x) (test a) n) with
    | none => exact (rejected (by simp [valid, ex])).elim
    | some y => exact ⟨y, objection ex⟩
  | some a =>
    refine ⟨by simp, fun every => ?_⟩
    obtain ⟨y, same, fail⟩ := every a (List.mem_of_find?_eq_some h)
    have passed := List.find?_some h
    exact (Bool.false_ne_true (fail.symm.trans ((valid_iff ..).mp passed y same))).elim

theorem answers_iff :
    (∃ v, (synthesize m test menu n).run (reports m x) = .answer v) ↔
      ∃ a ∈ menu, ∀ y, depth n (reports m y) = depth n (reports m x) →
        (test a).run y = true := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, sound h⟩
  · rintro ⟨a, ha, pass⟩
    rw [actual]
    cases h : menu.find? (fun v => valid m (reports m x) n (test v)) with
    | none =>
      exact ((List.find?_eq_none.mp h a ha) ((valid_iff ..).mpr pass)).elim
    | some b => exact ⟨b, rfl⟩

def ready : Verdict V → Bool
  | .answer _ => true
  | _ => false

/-- This outer test certifies all realizable inputs. An inconsistent
synthetic transcript must not count against the program. -/
def sufficient (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (n : ℕ) : Bool :=
  (counter ((relay m (synthesize m test menu n)).bind
    (fun r => .answer (ready r)))).isNone

theorem sufficient_iff :
    sufficient m test menu n = true ↔
      ∀ x, ∃ v, (synthesize m test menu n).run (reports m x) = .answer v := by
  simp only [sufficient, Option.isNone_iff_eq_none, counter_none, run_bind,
    run_relay, run]
  apply forall_congr'
  intro x
  cases (synthesize m test menu n).run (reports m x) <;> simp [ready]

theorem sufficient_mono {j : ℕ} (h : sufficient m test menu n = true) (le : n ≤ j) :
    sufficient m test menu j = true := by
  apply sufficient_iff.mpr
  intro x
  obtain ⟨a, ha, pass⟩ := answers_iff.mp (sufficient_iff.mp h x)
  exact answers_iff.mpr ⟨a, ha, fun y hy => pass y (congrArg (truncate le) hy)⟩

/-- A default is needed for impossible transcripts only when exporting a
total program. On every realizable transcript its value is immaterial. -/
def extract (fallback : V) (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (n : ℕ) : DecisionTree V :=
  (synthesize m test menu n).bind fun r => .answer (match r with
    | .answer v => v
    | _ => fallback)

def Solves (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (d : DecisionTree V) : Prop :=
  ∀ x, let v := d.run (reports m x)
       v ∈ menu ∧ (test v).run x = true

theorem extract_solves (good : sufficient m test menu n = true) (fallback : V) :
    Solves m test menu (extract fallback m test menu n) := by
  intro x
  obtain ⟨v, h⟩ := sufficient_iff.mp good x
  simp only [extract, run_bind, h, run]
  exact ⟨(sound h).1, (sound h).2 x rfl⟩

private theorem reach_table {U : Type*} (f : U → V) (k : ℕ) (g : Stream → U) :
    ((build k g).bind fun u => .answer (f u)).reach = k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp [build, DecisionTree.bind, reach, ih]

theorem extract_reach (fallback : V) :
    (extract fallback m test menu n).reach = n := by
  exact reach_table (fun r : Verdict V => match r with
    | .answer a => a
    | _ => fallback) n _

/-- Exact cutoff, measured by highest accessible report address plus one,
not the number of questions asked along a short-circuiting path. -/
theorem search_iff [Nonempty V] :
    sufficient m test menu n = true ↔
      ∃ d : DecisionTree V, d.reach ≤ n ∧ Solves m test menu d := by
  constructor
  · intro h
    obtain ⟨fallback⟩ := ‹Nonempty V›
    exact ⟨_, (extract_reach fallback).le, extract_solves h fallback⟩
  · rintro ⟨d, le, hd⟩
    apply sufficient_iff.mpr
    intro x
    refine answers_iff.mpr ⟨_, (hd x).1, fun y hy => ?_⟩
    have eq := d.run_eq_of_agree (depth_eq_depth_iff.mp
      (show depth d.reach (reports m y) = depth d.reach (reports m x) from
        congrArg (truncate le) hy))
    rw [← eq]
    exact (hd y).2

/-- Completeness of increasing the observation budget, not a decision
procedure for global failure. This combines the finite search with the
compact witness theorem; only the latter uses compactness. -/
theorem eventual_iff [Nonempty V] :
    (∃ n, sufficient m test menu n = true) ↔
      ∀ x, ∃ a ∈ menu, ∀ y, reports m y = reports m x → (test a).run y = true := by
  let R (x : Stream) (a : V) := a ∈ menu ∧ (test a).run x = true
  have op (a : V) : IsOpen {x | R x a} :=
    (test a).open_test continuous_id (fun b => a ∈ menu ∧ b = true)
  have pick := Reports.selection_open_iff (continuous_reports m) (R := R) op
  constructor
  · rintro ⟨k, hk⟩ x
    obtain ⟨a, ha, pass⟩ := answers_iff.mp (sufficient_iff.mp hk x)
    exact ⟨a, ha, fun y eq => pass y (congrArg (depth k) eq)⟩
  · intro h
    obtain ⟨t, ht⟩ := pick.mpr (fun x => by
      obtain ⟨a, ha, pass⟩ := h x
      exact ⟨a, fun y same => ⟨ha, pass y same⟩⟩)
    exact ⟨t.reach, search_iff.mpr ⟨t, le_rfl, ht⟩⟩

namespace Examples

def bit (i : ℕ) : DecisionTree Bool := .query i (.answer false) (.answer true)

def agrees (b : Bool) : DecisionTree Bool := .query 0 (.answer (!b)) (.answer b)

/-- A question about bit zero. Bit one is available immediately and
can be inspected a second time, but the answer needs report number two. -/
def late (i : ℕ) := bit (if i < 2 then 1 else 0)

theorem least_three :
    sufficient late agrees [false, true] 3 = true ∧
    ∀ k < 3, sufficient late agrees [false, true] k = false := by
  have no : sufficient late agrees [false, true] 2 = false := by decide
  exact ⟨by decide, fun _ lt => Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (no.symm.trans (sufficient_mono h (Nat.le_of_lt_succ lt)))⟩

/-- Impossible, live but insufficient, and answered are distinct. -/
theorem three_cases :
    (synthesize late agrees [false, true] 2).run (fun i => decide (i = 1)) = .impossible ∧
    (synthesize late agrees [false, true] 2).run (fun _ => false) = .pending ∧
    (synthesize late agrees [false, true] 3).run (fun i => decide (i = 2)) =
      .answer true := by decide

/-- Seeing only bit one, each world has an accepted witness, but no
observer can implement this relation. -/
theorem individual_not_joint :
    (∀ x, ∃ a : Bool, (agrees a).run x = true) ∧
    ¬ ∃ n, sufficient (fun _ => bit 1) agrees [false, true] n = true := by
  constructor
  · intro x
    exact ⟨x 0, by cases h : x 0 <;> simp [agrees, run, h]⟩
  · intro h
    obtain ⟨a, _, all⟩ := eventual_iff.mp h (fun _ => false)
    have he := all (fun i => decide (i = 0)) rfl
    have hz := all (fun _ => false) rfl
    cases a
    · exact Bool.false_ne_true he
    · exact Bool.false_ne_true hz

/-- Preference is not persistence: the old witness remains sound, but a
newly available witness moves to the front of the admitted list. -/
theorem preference_switch :
    let test : Bool → DecisionTree Bool := fun b => if b then .answer true else bit 0
    (synthesize bit test [false, true] 0).run (fun _ => true) = .answer true ∧
    (synthesize bit test [false, true] 1).run (fun _ => true) = .answer false ∧
    ∀ x, (test true).run x = true := by
  exact ⟨by decide, by decide, fun _ => rfl⟩

end Examples

section Communication

variable {X : Type*}

/-- Every simultaneous challenge (one rejecting world per candidate)
must be split by at least one of the purchased reports. -/
def Covers (offer : X → Stream) (R : X → V → Prop) (menu : List V) (ports : List ℕ) :=
  ∀ challenge : V → X, (∀ a ∈ menu, ¬ R (challenge a) a) →
    ∃ i ∈ ports, ∃ a ∈ menu, ∃ b ∈ menu, offer (challenge a) i ≠ offer (challenge b) i

theorem covers_iff [Nonempty X] (offer : X → Stream) (R : X → V → Prop)
    (menu : List V) (ports : List ℕ) :
    Covers offer R menu ports ↔ ∀ x, ∃ a ∈ menu, ∀ y,
      (∀ i ∈ ports, offer y i = offer x i) → R y a := by
  classical
  constructor
  · intro covers x
    by_contra absent
    have denied (a : V) : ∃ y, (∀ i ∈ ports, offer y i = offer x i) ∧ (a ∈ menu → ¬ R y a) := by
      by_cases mem : a ∈ menu
      · have h : ¬ ∀ y, (∀ i ∈ ports, offer y i = offer x i) → R y a :=
          fun works => absent ⟨a, mem, works⟩
        obtain ⟨y,hy⟩ := not_forall.mp h
        obtain ⟨same, fail⟩ := not_imp.mp hy
        exact ⟨y,same,fun _ => fail⟩
      · exact ⟨x, fun _ _ => rfl, fun ha => (mem ha).elim⟩
    choose challenge same fail using denied
    obtain ⟨i,hi,a,_,b,_,diff⟩ := covers challenge fail
    exact diff ((same a i hi).trans (same b i hi).symm)
  · intro works challenge denied
    obtain ⟨first, mem, _⟩ := works (Classical.arbitrary X)
    obtain ⟨a, ha, pass⟩ := works (challenge first)
    by_contra miss
    exact denied a ha (pass (challenge a)
      (fun i hi => by_contra fun diff => miss ⟨i,hi,a,ha,first,mem,diff⟩))

/-- Present the selected reports at consecutive addresses. The tail
is blank, so a client cannot query a report outside the service. -/
def install (m : ℕ → DecisionTree Bool) : List ℕ → ℕ → DecisionTree Bool
  | [], _ => .answer false
  | i::_, 0 => m i
  | _::is, j+1 => install m is j

theorem installed_eq (m : ℕ → DecisionTree Bool) (x y : Stream) (ports : List ℕ) :
    depth ports.length (reports (install m ports) x) =
      depth ports.length (reports (install m ports) y) ↔
      ∀ i ∈ ports, reports m x i = reports m y i := by
  simp only [depth_eq_depth_iff]
  induction ports with
  | nil => simp
  | cons i is ih =>
    rw [List.forall_mem_cons, ← ih]
    constructor
    · exact fun h => ⟨h 0 (Nat.zero_lt_succ _),
        fun j hj => h (j+1) (Nat.succ_lt_succ hj)⟩
    · rintro ⟨h,hs⟩ (_|j) hj
      · exact h
      · exact hs j (Nat.lt_of_succ_lt_succ hj)

def enough (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (ports : List ℕ) :=
  sufficient (install m ports) test menu ports.length

theorem enough_iff (ports : List ℕ) :
    enough m test menu ports = true ↔
      Covers (reports m) (fun x a => (test a).run x = true) menu ports := by
  simp only [enough, sufficient_iff, answers_iff, installed_eq, covers_iff]

/-- Search over declared submenus, not an unrestricted space of
instruments. A user-supplied cost may depend on the entire selection. -/
def cheapest (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (cost : List ℕ → ℕ) (ports : List ℕ) : Option (List ℕ) :=
  (ports.sublists.filter (enough m test menu)).argmin cost

theorem cheapest_spec {cost : List ℕ → ℕ} {ports picked : List ℕ}
    (found : cheapest m test menu cost ports = some picked) :
    picked.Sublist ports ∧ Covers (reports m) (fun x a => (test a).run x = true) menu picked ∧
    ∀ q : List ℕ, q.Sublist ports →
      Covers (reports m) (fun x a => (test a).run x = true) menu q → cost picked ≤ cost q := by
  have ok : picked ∈ (ports.sublists.filter (enough m test menu)).argmin cost := found
  obtain ⟨sel, good⟩ := List.mem_filter.mp (List.argmin_mem ok)
  exact ⟨List.mem_sublists.mp sel, (enough_iff _).mp good,
    fun _ sub proof => List.le_of_mem_argmin
      (List.mem_filter.mpr ⟨List.mem_sublists.mpr sub, (enough_iff _).mpr proof⟩) ok⟩

theorem cheapest_none_iff (m : ℕ → DecisionTree Bool) (test : V → DecisionTree Bool)
    (menu : List V) (cost : List ℕ → ℕ) (ports : List ℕ) :
    cheapest m test menu cost ports = none ↔
      ¬ Covers (reports m) (fun x a => (test a).run x = true) menu ports := by
  rw [cheapest, List.argmin_eq_none, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro empty good
    exact empty ports (List.mem_filter.mpr
      ⟨List.mem_sublists.mpr (List.Sublist.refl _), (enough_iff _).mpr good⟩)
  · intro no q mem
    obtain ⟨sel, ok⟩ := List.mem_filter.mp mem
    apply no
    intro challenge bad
    obtain ⟨i,hi,rest⟩ := (enough_iff _).mp ok challenge bad
    exact ⟨i, (List.mem_sublists.mp sel).subset hi, rest⟩

/-- Joint failure cannot in general be reduced to pairwise tests.
Every proper subset has a common response, while a simultaneous
challenge must name every candidate at least once. -/
theorem arbitrary_arity (V : Type*) :
    (∀ K : Set V, K ≠ Set.univ → ∃ a : V, ∀ b ∈ K, b ≠ a) ∧
    (¬ ∃ a : V, ∀ b : V, b ≠ a) ∧
    (∀ challenge : V → V, (∀ a, ¬ challenge a ≠ a) → challenge = id) := by
  refine ⟨?_, ?_, fun c h => funext fun a => not_not.mp (h a)⟩
  · intro K proper
    obtain ⟨v,hv⟩ := not_forall.mp (mt (Set.eq_univ_of_forall (s := K)) proper)
    exact ⟨v, fun x hx e => hv (e ▸ hx)⟩
  · rintro ⟨a, h⟩
    exact h a rfl

namespace Costs

def parity : DecisionTree Bool :=
  .query 0 (Examples.bit 1) (.query 1 (.answer true) (.answer false))

def offer : ℕ → DecisionTree Bool
  | 0 => parity
  | i+1 => Examples.bit i

def correct (b : Bool) : DecisionTree Bool :=
  parity.bind fun a => .answer (a == b)

def price (ports : List ℕ) := (ports.map fun i => if i = 0 then 3 else 1).sum

theorem choice_depends_on_price :
    cheapest offer correct [false,true] List.length [0,1,2] = some [0] ∧
    cheapest offer correct [false,true] price [0,1,2] = some [1,2] ∧
    cheapest offer correct [false,true] price [1] = none ∧
    cheapest offer correct [false,true] price [2] = none := by decide

end Costs

theorem install_unchanged (m : ℕ → DecisionTree Bool) (x y : Stream) (ports : List ℕ)
    (same : ∀ i ∈ ports, reports m x i = reports m y i) :
    reports (install m ports) x = reports (install m ports) y := by
  induction ports with
  | nil => rfl
  | cons i rest ih =>
    rw [List.forall_mem_cons] at same
    funext j
    cases j with
    | zero => exact same.1
    | succ j => exact congrFun (ih same.2) j

end Communication

namespace Reconstruction

abbrev Tests := ℕ → DecisionTree Bool

/-- Fill in one possible world on the basis of its reports. Only the
reports, not the original world, have to be recovered. -/
def SectionOnImage (m fill : Tests) : Prop :=
  ∀ x, reports m (reports fill (reports m x)) = reports m x

def obstruction (m fill : Tests) (d : DecisionTree Bool) : Option Stream :=
  counter (d.bind fun b => (relay m (relay fill d)).bind fun c => answer (b == c))

theorem reuse_iff (m fill : Tests) (d : DecisionTree Bool) :
    obstruction m fill d = none ↔
      ∀ x, d.run x = (relay fill d).run (reports m x) := by
  simp only [obstruction, counter_none, run_bind, run_relay, run, beq_iff_eq]

theorem collision {m fill : Tests} (section_ok : SectionOnImage m fill)
    {d : DecisionTree Bool} {x : Stream} (bad : obstruction m fill d = some x) :
    let y := reports fill (reports m x)
    reports m y = reports m x ∧ d.run x ≠ d.run y := by
  refine ⟨section_ok x, ?_⟩
  have wrong := counter_sound bad
  simp only [run_bind, run_relay, run] at wrong
  exact fun eq => Bool.false_ne_true (wrong.symm.trans (beq_iff_eq.mpr eq))

/-- The fixed reconstruction succeeds wherever *any* reporting client
could, precisely when it preserves the attainable reports. To test
necessity it suffices to try the individual reports themselves. -/
theorem complete_iff (m fill : Tests) :
    (∀ d, obstruction m fill d = none ↔
      ∃ c : DecisionTree Bool, ∀ x, d.run x = c.run (reports m x)) ↔ SectionOnImage m fill := by
  simp only [reuse_iff]
  constructor
  · intro complete x
    funext i
    have e := (complete (m i)).mpr ⟨Examples.bit i, fun y => by
      change (m i).run y = cond ((m i).run y) true false
      cases (m i).run y <;> rfl⟩ x
    rw [run_relay] at e
    exact e.symm
  · intro correct d
    refine ⟨fun h => ⟨_,h⟩, ?_⟩
    rintro ⟨c,h⟩ x
    rw [run_relay, h, h (reports fill _), correct x]

theorem bit_reports (x : Stream) : reports Examples.bit x = x := by
  funext i
  simp only [reports, Examples.bit, run]
  cases x i <;> rfl

/-- A bad reconstruction can reject a perfectly answerable question. -/
theorem wrong_fill :
    obstruction Examples.bit (fun _ => answer false) (Examples.bit 0) ≠ none ∧
    ∃ c : DecisionTree Bool, ∀ x, (Examples.bit 0).run x = c.run (reports Examples.bit x) := by
  refine ⟨fun h => ?_, ⟨Examples.bit 0, fun x => by rw [bit_reports]⟩⟩
  have wrong := (reuse_iff ..).mp h (fun _ => true)
  rw [run_relay] at wrong
  exact Bool.false_ne_true wrong.symm

end Reconstruction

end Mettapedia.Logic.Metaphysics.Ultrainfinite.Synthesis
