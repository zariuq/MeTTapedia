module

public import Mettapedia.GSLT.Compilation.FiniteTemporalQueries

/-! # Temporal queries on maximal finite and infinite executions

A terminal payload is observed once. The following position is a separate
end marker, and all later positions keep that marker. Strong next requires
a further live position; until must be discharged at a live position.
This realizes finite-trace semantics as in De Giacomo and Vardi, IJCAI 2013,
while allowing genuinely infinite executions of the same graph.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteTemporalEnds
open Mettapedia.Logic.FutureLTL

variable {X P : Type}

def FiniteHolds {n : Nat} (read : X → P → Bool) (w : Fin n → X) : Formula P → Fin n → Prop
  | .top,_ => True
  | .atom p,i => read (w i) p = true
  | .neg p,i => ¬ FiniteHolds read w p i
  | .conj p q,i => FiniteHolds read w p i ∧ FiniteHolds read w q i
  | .next p,i => ∃ h : i.val+1 < n, FiniteHolds read w p ⟨i.val+1,h⟩
  | .untilF p q,i => ∃ j : Fin n, i ≤ j ∧ FiniteHolds read w q j ∧
      ∀ k : Fin n, i ≤ k → k < j → FiniteHolds read w p k

variable {n : Nat} (read : X → P → Bool) (w : Fin n → X)

theorem finite_disj (p q : Formula P) (i : Fin n) :
    FiniteHolds read w (.disj p q) i ↔ FiniteHolds read w p i ∨ FiniteHolds read w q i := by
  classical
  change (¬(¬_ ∧ ¬_)) ↔ _
  tauto

theorem finite_eventually (p : Formula P) (i : Fin n) :
    FiniteHolds read w (.eventually p) i ↔ ∃ j ≥ i, FiniteHolds read w p j := by
  simp [Formula.eventually,FiniteHolds]

theorem finite_always (p : Formula P) (i : Fin n) :
    FiniteHolds read w (.always p) i ↔ ∀ j ≥ i, FiniteHolds read w p j := by
  classical
  change (¬FiniteHolds read w (.eventually (.neg p)) i) ↔ _
  simp [finite_eventually,FiniteHolds]

theorem finite_release (p q : Formula P) (i : Fin n) :
    FiniteHolds read w (.release p q) i ↔
      ∀ j ≥ i, (∀ k, i ≤ k → k < j → ¬ FiniteHolds read w p k) → FiniteHolds read w q j := by
  classical
  change (¬ ∃ j, i ≤ j ∧ ¬ FiniteHolds read w q j ∧ ∀ k, i ≤ k → k < j → ¬ FiniteHolds read w p k) ↔ _
  constructor
  · intro yes j later waiting
    exact Classical.byContradiction fun fail => yes ⟨j,later,fail,waiting⟩
  · rintro law ⟨j,later,fail,waiting⟩
    exact fail (law j later waiting)

theorem finite_weakUntil (p q : Formula P) (i : Fin n) :
    FiniteHolds read w (.weakUntil p q) i ↔
      FiniteHolds read w (.untilF p q) i ∨ ∀ j ≥ i, FiniteHolds read w p j := by
  rw [Formula.weakUntil,finite_disj,finite_always]

theorem no_next_at_end {k : Nat} (read : X → P → Bool) (path : Fin (k+1) → X) (f : Formula P) :
    ¬ FiniteHolds read path (.next f) (Fin.last k) := by
  rintro ⟨h,_⟩
  exact (Nat.lt_irrefl (k+1)) h

/-- The additional atomic proposition says that the position contains a real state. -/
def reading (read : X → P → Bool) : Option X → Option P → Bool
  | x,none => x.isSome
  | some x,some p => read x p
  | none,some _ => false

def translate : Formula P → Formula (Option P)
  | .top => .top
  | .atom a => .atom (some a)
  | .neg p => .neg (translate p)
  | .conj p q => .conj (translate p) (translate q)
  | .next p => .next (.conj (.atom none) (translate p))
  | .untilF p q => .untilF (.conj (.atom none) (translate p)) (.conj (.atom none) (translate q))

def pad (w : Fin n → X) (t : Nat) : Option X := if live : t < n then some (w ⟨t,live⟩) else none

private theorem live_pad (t : Nat) : reading read (pad w t) none = true ↔ t < n := by
  by_cases h : t < n <;> simp [pad,reading,h]

theorem finite_translation (f : Formula P) (i : Fin n) :
    Holds (reading read) (pad w) (translate f) i.val ↔ FiniteHolds read w f i := by
  induction f generalizing i with
  | top => rfl
  | atom a => simp [Holds,FiniteHolds,translate,reading,pad,i.isLt]
  | neg a ih => exact not_congr (ih i)
  | conj a b ia ib => exact and_congr (ia i) (ib i)
  | next a ih =>
    change (reading read (pad w (i.val+1)) none = true ∧ _) ↔ _
    rw [live_pad]
    constructor
    · rintro ⟨h,inner⟩
      exact ⟨h,(ih ⟨_,h⟩).mp inner⟩
    · rintro ⟨h,inner⟩
      exact ⟨h,(ih ⟨_,h⟩).mpr inner⟩
  | untilF a b ia ib =>
    constructor
    · rintro ⟨d,⟨live,goal⟩,before⟩
      have bound := (live_pad read w (i.val+d)).mp live
      refine ⟨⟨_,bound⟩,by change i.val ≤ i.val+d; omega,(ib ⟨_,bound⟩).mp goal,?_⟩
      intro k le lt
      have reached := (before (k.val-i.val) (by change i.val ≤ k.val at le; change k.val < i.val+d at lt; omega)).2
      rw [Nat.add_sub_of_le le] at reached
      exact (ia k).mp reached
    · rintro ⟨j,le,goal,before⟩
      have duration : i.val + (j.val-i.val) = j.val := Nat.add_sub_of_le le
      refine ⟨j.val-i.val,?_,?_⟩
      · change reading read (pad w (i.val+(j.val-i.val))) none = true ∧ _
        rw [duration]
        exact ⟨(live_pad read w j.val).mpr j.isLt,(ib j).mpr goal⟩
      · intro k lt
        have smaller : i.val+k < j.val := by change i.val ≤ j.val at le; omega
        let v : Fin n := ⟨_,smaller.trans j.isLt⟩
        exact ⟨(live_pad read w _).mpr v.isLt,(ia v).mpr (before v (by change i.val ≤ i.val+k; omega) smaller)⟩

theorem infinite_translation (read : X → P → Bool) (word : Nat → X) (f : Formula P) (t : Nat) :
    Holds (reading read) (fun n => some (word n)) (translate f) t ↔ Holds read word f t := by
  induction f generalizing t with
  | top | atom => rfl
  | neg p ih => exact not_congr (ih t)
  | conj p q ih jh => exact and_congr (ih t) (jh t)
  | next p ih => exact (and_iff_right rfl).trans (ih (t+1))
  | untilF p q ih jh =>
    constructor
    · rintro ⟨d,goal,holds⟩
      exact ⟨d,(jh _).mp goal.2,fun k lt => (ih _).mp (holds k lt).2⟩
    · rintro ⟨d,goal,holds⟩
      exact ⟨d,⟨rfl,(jh _).mpr goal⟩,fun k lt => ⟨rfl,(ih _).mpr (holds k lt)⟩⟩

inductive Execution (X : Type) where
  | finite (steps : Nat) (state : Fin (steps+1) → X)
  | infinite (state : Nat → X)

namespace Execution
def encode : Execution X → Nat → Option X
  | .finite _ path => pad path
  | .infinite path => fun t => some (path t)

def satisfies (read : X → P → Bool) (f : Formula P) : Execution X → Prop
  | .finite _ path => FiniteHolds read path f 0
  | .infinite path => Holds read path f 0

theorem observes (read : X → P → Bool) (f : Formula P) (path : Execution X) :
    Holds (reading read) path.encode (translate f) 0 ↔ path.satisfies read f := by
  cases path with
  | finite _ p => exact finite_translation read p f 0
  | infinite p => exact infinite_translation read p f 0
end Execution

variable [DecidableEq X]

def starts (initial : Finset X) : Finset (Option X) := initial.image some

def next (graph : X → Finset X) : Option X → Finset (Option X)
  | none => {none}
  | some x => if (graph x).Nonempty then (graph x).image some else {none}

theorem next_some {graph : X → Finset X} {x y : X} : some y ∈ next graph (some x) ↔ y ∈ graph x := by
  by_cases live : (graph x).Nonempty <;> simp_all [next,Finset.not_nonempty_iff_eq_empty]

theorem next_end {graph : X → Finset X} {x : X} : none ∈ next graph (some x) ↔ graph x = ∅ := by
  by_cases empty : graph x = ∅
  · simp [next,empty]
  · simp [next,Finset.nonempty_iff_ne_empty.mpr empty,empty]

theorem mem_start {initial : Finset X} {v : Option X} : v ∈ starts initial ↔ ∃ x ∈ initial, some x = v :=
  Finset.mem_image

/-- A finite execution is maximal precisely when its *real* last state
has no outgoing transition. Every infinite path is maximal here. -/
def Maximal (graph : X → Finset X) (initial : Finset X) : Execution X → Prop
  | .finite n p => p 0 ∈ initial ∧ (∀ i : Fin n, p i.succ ∈ graph (p i.castSucc)) ∧ graph (p (Fin.last n)) = ∅
  | .infinite p => p 0 ∈ initial ∧ ∀ i, p (i+1) ∈ graph (p i)

def Run (graph : X → Finset X) (initial : Finset X) (w : Nat → Option X) : Prop :=
  w 0 ∈ starts initial ∧ ∀ t, w (t+1) ∈ next graph (w t)

omit [DecidableEq X] in
private theorem live_at (w : Fin n → X) (i : Fin n) : pad w i.val = some (w i) := by simp [pad,i.isLt]

theorem encode_run (graph : X → Finset X) (initial : Finset X) (p : Execution X) (maximal : Maximal graph initial p) :
    Run graph initial p.encode := by
  cases p with
  | infinite p =>
    obtain ⟨start,step⟩ := maximal
    exact ⟨mem_start.mpr ⟨_,start,rfl⟩,fun n => next_some.mpr (step n)⟩
  | finite n p =>
    obtain ⟨start,steps,dead⟩ := maximal
    change pad p 0 ∈ starts initial ∧ ∀ t, pad p (t+1) ∈ next graph (pad p t)
    constructor
    · exact mem_start.mpr ⟨_,start,(live_at p 0).symm⟩
    · intro t
      by_cases before : t < n
      · let j : Fin n := ⟨t,before⟩
        rw [show pad p t = some (p j.castSucc) from live_at p j.castSucc,
          show pad p (t+1) = some (p j.succ) from live_at p j.succ]
        exact next_some.mpr (steps j)
      · by_cases last : t = n
        · subst t
          rw [show pad p n = some (p (Fin.last n)) from live_at p (Fin.last n),
            show pad p (n+1) = none by simp [pad],next_end]
          exact dead
        · have passed : n+1 ≤ t := by omega
          simp [pad,Nat.not_lt.mpr passed,Nat.not_lt.mpr (passed.trans (Nat.le_succ _)),next]

/-- Every path of the completed graph decodes to an actual maximal path.
Finite termination is witnessed by a first end position and an empty
original successor row. The theorem uses no search-depth bound. -/
theorem decode_run (graph : X → Finset X) (initial : Finset X) (w : Nat → Option X) (run : Run graph initial w) :
    ∃ p : Execution X, Maximal graph initial p ∧ p.encode = w := by
  classical
  obtain ⟨x,start,startEq⟩ := mem_start.mp run.1
  have moves := run.2
  by_cases ended : ∃ t, w t = none
  · let cut := Nat.find ended
    have atCut : w cut = none := Nat.find_spec ended
    have positive : cut ≠ 0 := by
      rintro eq
      rw [eq,←startEq] at atCut
      cases atCut
    obtain ⟨n,first⟩ := Nat.exists_eq_succ_of_ne_zero positive
    have live (i : Fin (n+1)) : (w i.val).isSome := Option.isSome_iff_ne_none.mpr
      (Nat.find_min ended (show i.val < cut by rw [first]; exact i.isLt))
    let p := fun i : Fin (n+1) => (w i.val).get (live i)
    have represents (i : Fin (n+1)) : some (p i) = w i.val := Option.some_get _
    have ends : w (n+1) = none := (congrArg w first.symm).trans atCut
    have remains (d : Nat) : w (n+1+d) = none := by
      induction d with
      | zero => exact ends
      | succ d ih =>
        have step := moves (n+1+d)
        rw [ih] at step
        exact Finset.mem_singleton.mp step
    refine ⟨.finite n p,⟨?_,?_,?_⟩,?_⟩
    · obtain rfl : p 0 = x := Option.some.inj ((represents 0).trans startEq.symm)
      exact start
    · intro i
      apply next_some.mp
      rw [represents i.succ,represents i.castSucc]
      exact moves i.val
    · apply next_end.mp
      rw [represents (Fin.last n),← ends]
      exact moves n
    · funext t
      change pad p t = w t
      by_cases ht : t < n+1
      · exact (live_at p ⟨t,ht⟩).trans (represents ⟨t,ht⟩)
      · rw [pad,dite_eq_right ht]
        symm
        simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt ht)] using remains (t-(n+1))
  · have live (t : Nat) : (w t).isSome := Option.isSome_iff_ne_none.mpr (fun bad => ended ⟨t,bad⟩)
    let p := fun t => (w t).get (live t)
    have represents (t : Nat) : some (p t) = w t := Option.some_get _
    refine ⟨.infinite p,⟨?_,?_⟩,funext represents⟩
    · obtain rfl : p 0 = x := Option.some.inj ((represents 0).trans startEq.symm)
      exact start
    · intro t
      exact next_some.mp (show some (p (t+1)) ∈ next graph (some (p t)) by rw [represents,represents]; exact moves t)

variable [Fintype X] [DecidableEq P]

def may (graph : X → Finset X) (initial : Finset X) (read : X → P → Bool) (f : Formula P) : Bool :=
  FiniteTemporalQueries.may (next graph) (starts initial) (reading read) (translate f)

def must (graph : X → Finset X) (initial : Finset X) (read : X → P → Bool) (f : Formula P) : Bool :=
  FiniteTemporalQueries.must (next graph) (starts initial) (reading read) (translate f)

theorem may_iff (graph : X → Finset X) (initial : Finset X) (read : X → P → Bool) (f : Formula P) :
    may graph initial read f = true ↔ ∃ p : Execution X, Maximal graph initial p ∧ p.satisfies read f := by
  rw [may,FiniteTemporalQueries.may_iff]
  constructor
  · rintro ⟨w,start,moves,truth⟩
    obtain ⟨p,ok,rfl⟩ := decode_run _ initial w ⟨start,moves⟩
    exact ⟨p,ok,(p.observes read f).mp truth⟩
  · rintro ⟨p,ok,truth⟩
    have run := encode_run _ _ p ok
    exact ⟨p.encode,run.1,run.2,(p.observes read f).mpr truth⟩

theorem must_iff (graph : X → Finset X) (initial : Finset X) (read : X → P → Bool) (f : Formula P) :
    must graph initial read f = true ↔ ∀ p : Execution X, Maximal graph initial p → p.satisfies read f := by
  rw [must,FiniteTemporalQueries.must_iff]
  constructor
  · intro yes p ok
    have run := encode_run _ _ p ok
    exact (p.observes read f).mp (yes p.encode run.1 run.2)
  · intro yes w start moves
    obtain ⟨p,ok,rfl⟩ := decode_run _ initial w ⟨start,moves⟩
    exact (p.observes read f).mpr (yes p ok)

/-- With no initial payload there is no maximal execution, even a
zero-transition one. Existential and universal queries reflect this. -/
theorem no_initial (graph : X → Finset X) (read : X → P → Bool) (f : Formula P) :
    may graph ∅ read f = false ∧ must graph ∅ read f = true := by
  have noPath (p : Execution X) : ¬ Maximal graph ∅ p := by
    cases p <;> intro path <;> exact Finset.notMem_empty _ path.1
  constructor
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨p,ok,_⟩ := (may_iff _ _ _ _).mp yes
    exact noPath p ok
  · exact (must_iff _ _ _ _).mpr (fun p ok => (noPath p ok).elim)

namespace Controls
def terminal (_ : Unit) : Finset Unit := ∅
def loop (_ : Unit) : Finset Unit := {()}
def observed (_ _ : Unit) : Bool := true

private theorem terminal_maximal : Maximal terminal {()} (.finite 0 (fun _ => ())) :=
  ⟨by simp,fun i => i.elim0,rfl⟩

/-- On the single terminal graph, strong next fails even though the initial
state satisfies top. Stuttering at deadlock makes strong next true. -/
theorem terminal_vs_stutter :
    may terminal {()} observed (.next .top) = false ∧
    must terminal {()} observed (.next .top) = false ∧
    FiniteTemporalQueries.may (FiniteTemporalQueries.stutter terminal) {()} observed (.next .top) = true ∧
    FiniteTemporalQueries.must (FiniteTemporalQueries.stutter terminal) {()} observed (.next .top) = true := by
  refine ⟨Bool.eq_false_iff.mpr ?_,Bool.eq_false_iff.mpr ?_,?_,?_⟩
  · intro h
    obtain ⟨p,ok,truth⟩ := (may_iff _ _ _ _).mp h
    cases p with
    | finite n p =>
      cases n with
      | zero => exact no_next_at_end observed p .top truth
      | succ n => exact Finset.notMem_empty _ (ok.2.1 0)
    | infinite p => exact Finset.notMem_empty _ (ok.2 0)
  · intro h
    exact no_next_at_end observed (fun _ : Fin 1 => ()) .top ((must_iff _ _ _ _).mp h _ terminal_maximal)
  · exact (FiniteTemporalQueries.may_iff _ _ _ _).mpr
      ⟨fun _ => (),by simp,fun _ => by simp [FiniteTemporalQueries.stutter,terminal],True.intro⟩
  · exact (FiniteTemporalQueries.must_iff _ _ _ _).mpr (fun _ _ _ => True.intro)

/-- A genuine self-edge supplies a second live observation, while an
initial hit on a terminal state requires zero transitions. -/
theorem self_loop_and_initial_hit :
    may loop {()} observed (.next .top) = true ∧
    may terminal {()} observed (.eventually (.atom ())) = true := by
  constructor
  · exact (may_iff _ _ _ _).mpr
      ⟨.infinite (fun _ => ()),⟨by simp,fun _ => by simp [loop]⟩,True.intro⟩
  · exact (may_iff _ _ _ _).mpr
      ⟨.finite 0 (fun _ => ()),terminal_maximal,
        (finite_eventually observed _ _ 0).mpr ⟨0,le_rfl,rfl⟩⟩

end Controls
end Mettapedia.GSLT.Compilation.FiniteTemporalEnds
