module

public import Mettapedia.Logic.ModalMuCalculusBuchi

/-!
# Distinguishing two state-labelled processes

A state prints a report before it moves. Two processes are ambiguous if
some infinite runs produce the same reports. An optional recurrence test
selects which paired runs count. This is the synchronous, state-labelled
case of the twin-plant method for discrete event systems; it has neither
silent transitions nor an assumed scheduler.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ModalMuCalculus.Diagnosis

open Mettapedia.Logic.Arithmetic.BuchiAutomaton
open Mettapedia.Logic.ModalQuantaleSemantics.Boolean
open Buchi

structure Monitor (S O : Type) where
  step : S → S → Bool
  report : S → O

variable {S T O : Type} (L : Monitor S O) (R : Monitor T O)

/-- Each side chooses its own run. No coupling of nondeterministic
choices is assumed, only equality of the observed word. -/
def CommonRun (start : S × T) (visit : S → T → Bool) : Prop :=
  ∃ (l : ℕ → S) (r : ℕ → T), l 0 = start.1 ∧ r 0 = start.2 ∧
    (∀ n, L.step (l n) (l (n+1)) = true) ∧ (∀ n, R.step (r n) (r (n+1)) = true) ∧
    (∀ n, L.report (l n) = R.report (r n)) ∧
    ∀ k, ∃ n ≥ k, visit (l n) (r n) = true

section

variable [DecidableEq O]

/-- Every transition checks the source report. A dead end is not a loop. -/
def twin (visit : S → T → Bool) : NBA Unit (S × T) where
  start p := decide (L.report p.1 = R.report p.2)
  step p _ q := decide (L.report p.1 = R.report p.2) &&
    (L.step p.1 q.1 && R.step p.2 q.2)
  accept p := visit p.1 p.2

theorem commonRun_iff_buchi (start : S × T) (visit : S → T → Bool) :
    CommonRun L R start visit ↔
      satisfies (nbaLTS (twin L R visit))
        (fun _ => {p | (twin L R visit).accept p = true}) (Formula.buchi ()) start := by
  rw [satisfies_buchi_iff_path]
  constructor
  · rintro ⟨l,r,hl,hr,sl,sr,h,progress⟩
    refine ⟨fun n => (l n, r n), Prod.ext hl hr, ?_, progress⟩
    intro n
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h n),
      Bool.and_eq_true_iff.mpr ⟨sl n, sr n⟩⟩
  · rintro ⟨p,hp,e,progress⟩
    have edges (n : ℕ) :
        L.report (p n).1 = R.report (p n).2 ∧ L.step (p n).1 (p (n+1)).1 = true ∧
          R.step (p n).2 (p (n+1)).2 = true := by
      simpa only [nbaLTS, twin, Bool.and_eq_true, decide_eq_true_eq] using e n
    exact ⟨fun n => (p n).1, fun n => (p n).2, congrArg Prod.fst hp, congrArg Prod.snd hp,
      fun n => (edges n).2.1, fun n => (edges n).2.2, fun n => (edges n).1, progress⟩

/-- Finite machines admit finite positive witnesses even for a recurring
test. Existence of a certificate does not say that every attempt succeeds. -/
theorem commonRun_iff_lasso [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (start : S × T) (visit : S → T → Bool) :
    CommonRun L R start visit ↔
      ∃ cert : Lasso Unit (S × T),
        (lassoChecker.run (lassoBudget cert.stem cert.loop)
          (Lasso.checkpoint (atRoot (twin L R visit) start) cert)).2 = .finished true :=
  (commonRun_iff_buchi L R start visit).trans (buchi_iff_lassoChecker _ _)

end

/-- A word may stop immediately after its last report. -/
def Emits {X : Type} (M : Monitor X O) (x : X) : List O → Prop
  | [] => True
  | o :: w => o = M.report x ∧ (w = [] ∨ ∃ y, M.step x y = true ∧ Emits M y w)

/-- Two independently generated languages, intersected at length n. -/
def CommonWord (p : S × T) (n : ℕ) : Prop :=
  ∃ w : List O, w.length = n ∧ Emits L p.1 w ∧ Emits R p.2 w

def Move (p q : S × T) : Prop :=
  L.step p.1 q.1 = true ∧ R.step p.2 q.2 = true

theorem word_zero (p : S × T) : CommonWord L R p 0 :=
  ⟨[], rfl, by simp [Emits], by simp [Emits]⟩

theorem word_one (p : S × T) :
    CommonWord L R p 1 ↔ L.report p.1 = R.report p.2 := by
  constructor
  · rintro ⟨_ | ⟨o,w⟩, hw, hl, hr⟩
    · contradiction
    rw [Emits] at hl hr
    exact hl.1.symm.trans hr.1
  · intro h
    exact ⟨[L.report p.1], rfl, by simp [Emits], by simp [Emits, h]⟩

theorem word_step (p : S × T) (n : ℕ) :
    CommonWord L R p (n+2) ↔ L.report p.1 = R.report p.2 ∧
      ∃ q, Move L R p q ∧ CommonWord L R q (n+1) := by
  constructor
  · rintro ⟨_ | ⟨o,w⟩, hw, hl, hr⟩
    · contradiction
    have len : w.length = n+1 := Nat.succ.inj hw
    have ne : w ≠ [] := by intro nil; simp [nil] at len
    rw [Emits] at hl hr
    obtain ⟨x, hx, ex⟩ := hl.2.resolve_left ne
    obtain ⟨y, hy, ey⟩ := hr.2.resolve_left ne
    exact ⟨hl.1.symm.trans hr.1, (x,y), ⟨hx,hy⟩, w, len, ex, ey⟩
  · rintro ⟨h, q, ⟨hx, hy⟩, w, hw, hl, hr⟩
    refine ⟨L.report p.1 :: w, congrArg Nat.succ hw, ?_, ?_⟩
    · rw [Emits]; exact ⟨rfl, Or.inr ⟨_, hx, hl⟩⟩
    · rw [Emits]; exact ⟨h, Or.inr ⟨_, hy, hr⟩⟩

/-- Zero marks an omitted pair. For every listed pair, all matching
successors are listed strictly below it. A rank above one is attained
by at least one successor, not merely an overestimate. -/
structure ExactRanks (height : S × T → ℕ) : Prop where
  agree : ∀ p, 0 < height p → L.report p.1 = R.report p.2
  drop : ∀ p, 0 < height p → ∀ q, Move L R p q → L.report q.1 = R.report q.2 →
    0 < height q ∧ height q < height p
  attained : ∀ p, 1 < height p → ∃ q, Move L R p q ∧ height q + 1 = height p

theorem ranked_iff {height : S × T → ℕ} (h : ExactRanks L R height)
    (p : S × T) (hp : 0 < height p) (n : ℕ) :
    CommonWord L R p n ↔ n ≤ height p := by
  induction n generalizing p with
  | zero =>
    exact ⟨fun _ => Nat.zero_le _, fun _ => word_zero L R p⟩
  | succ k ih =>
    cases k with
    | zero => exact (word_one L R p).trans ⟨fun _ => hp, fun _ => h.agree p hp⟩
    | succ k =>
      rw [word_step]
      constructor
      · rintro ⟨_, q, move, w⟩
        have agree : L.report q.1 = R.report q.2 := by
          cases k
          · exact (word_one L R q).mp w
          · exact ((word_step L R q _).mp w).1
        obtain ⟨hq, smaller⟩ := h.drop p hp q move agree
        have enough := (ih q hq).mp w
        omega
      · intro le
        obtain ⟨q, move, eq⟩ := h.attained p (by omega)
        exact ⟨h.agree p hp, q, move, (ih q (by omega)).mpr (by omega)⟩

theorem first_separation {height : S × T → ℕ} (h : ExactRanks L R height)
    (p : S × T) (hp : 0 < height p) :
    IsLeast {n | ¬ CommonWord L R p n} (height p + 1) := by
  constructor
  · exact fun hw => Nat.not_succ_le_self _ ((ranked_iff L R h p hp _).mp hw)
  · intro n hn
    exact Nat.lt_of_not_ge (fun le => hn ((ranked_iff L R h p hp n).mpr le))

theorem run_has_words (p : S × T) {visit : S → T → Bool}
    (h : CommonRun L R p visit) (n : ℕ) : CommonWord L R p n := by
  obtain ⟨l,r,hl,hr,sl,sr,hrep,_⟩ := h
  suffices ∀ k, CommonWord L R (l k, r k) n by
    simpa [hl, hr] using this 0
  induction n with
  | zero => exact fun _ => word_zero L R _
  | succ n ih =>
    intro k
    cases n
    · exact (word_one L R _).mpr (hrep k)
    · exact (word_step L R _ _).mpr ⟨hrep k, _, ⟨sl k, sr k⟩, ih (k+1)⟩

theorem ranks_exclude_run {height : S × T → ℕ} (h : ExactRanks L R height)
    (p : S × T) (hp : 0 < height p) (visit : S → T → Bool) :
    ¬ CommonRun L R p visit :=
  fun run => (first_separation L R h p hp).1 (run_has_words L R p run _)

theorem shorter (p : S × T) (n : ℕ) :
    CommonWord L R p (n+1) → CommonWord L R p n := by
  induction n generalizing p with
  | zero => exact fun _ => word_zero L R p
  | succ n ih =>
    intro hw
    obtain ⟨h, q, m, w⟩ := (word_step L R p n).mp hw
    cases n
    · exact (word_one L R _).mpr h
    · exact (word_step L R _ _).mpr ⟨h, q, m, ih q w⟩

theorem take_word (p : S × T) {m n : ℕ} (le : m ≤ n) :
    CommonWord L R p n → CommonWord L R p m := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun w => ih (shorter L R p _ w)

/-- No imposed recurrence condition. Finite branching suffices; the
state spaces themselves can be infinite. -/
theorem arbitrary_prefixes (start : S × T)
    (branch : ∀ p, {q | Move L R p q}.Finite) :
    (∀ n, CommonWord L R start n) ↔
      CommonRun L R start (fun _ _ => true) := by
  classical
  refine ⟨?_, fun run n => run_has_words L R start run n⟩
  let Good := {p : S × T // ∀ n, CommonWord L R p n}
  have next (p : Good) : ∃ q : Good, Move L R p.val q.val := by
    by_contra bad
    have cutoff (q : {q | Move L R p.val q}) : ∃ n, ¬ CommonWord L R q.val n := by
      by_contra! h
      exact bad ⟨⟨q.val,h⟩, q.property⟩
    let := (branch p.val).fintype
    let bound := Finset.univ.sup (fun q => (cutoff q).choose)
    obtain ⟨_,q,e,w⟩ := (word_step L R p.val bound).mp (p.property _)
    let t : {q | Move L R p.val q} := ⟨q,e⟩
    have le : (cutoff t).choose ≤ bound :=
      Finset.le_sup (f := fun q => (cutoff q).choose) (Finset.mem_univ t)
    exact (cutoff t).choose_spec (take_word L R q (le.trans (Nat.le_succ bound)) w)
  intro h
  let path : ℕ → Good := Nat.rec ⟨start, h⟩ fun _ p => (next p).choose
  have move (n : ℕ) : Move L R (path n).val (path (n+1)).val := (next (path n)).choose_spec
  exact ⟨fun n => (path n).val.1, fun n => (path n).val.2, rfl, rfl,
    fun n => (move n).1, fun n => (move n).2,
    fun n => (word_one L R _).mp ((path n).property _), fun k => ⟨k,le_rfl,rfl⟩⟩

/-- A rank is the length of a longest common word. Pairs with unbounded
lengths have no entry. This definition supplies a mathematical witness,
not an algorithm for finding a cutoff in an arbitrary infinite system. -/
noncomputable def longest (p : S × T) : ℕ := by
  classical
  exact if h : ∃ n, ¬ CommonWord L R p (n+1) then Nat.find h else 0

theorem longest_spec (p : S × T) (h : ∃ n, ¬ CommonWord L R p (n+1)) (n : ℕ) :
    CommonWord L R p n ↔ n ≤ longest L R p := by
  classical
  rw [longest, dite_eq_left h]
  constructor
  · intro hn
    by_contra! hlt
    exact Nat.find_spec h (take_word L R p hlt hn)
  · intro le
    cases n
    · exact word_zero L R _
    · exact not_not.mp (Nat.find_min h le)

theorem bounded_of_positive (p : S × T) (hp : 0 < longest L R p) :
    ∃ n, ¬ CommonWord L R p (n+1) := by
  by_contra h
  simp [longest, h] at hp

theorem longest_exact : ExactRanks L R (longest L R) := by
  have one (p : S × T) (hp : 0 < longest L R p) : L.report p.1 = R.report p.2 :=
    (word_one L R _).mp ((longest_spec L R p (bounded_of_positive L R p hp) 1).mpr hp)
  have cut (p q : S × T) (hp : 0 < longest L R p) (e : Move L R p q) :
      ¬ CommonWord L R q (longest L R p) := by
    intro w
    have root := longest_spec L R p (bounded_of_positive L R p hp) (longest L R p + 1)
    have h : CommonWord L R p (longest L R p + 1) := by
      cases eq : longest L R p with
      | zero => omega
      | succ k =>
        rw [eq] at w
        exact (word_step L R p k).mpr ⟨one p hp,q,e,w⟩
    exact Nat.not_succ_le_self _ (root.mp h)
  have child (p q : S × T) (hp : 0 < longest L R p) (e : Move L R p q) :
      ∃ n, ¬ CommonWord L R q (n+1) :=
    ⟨longest L R p, fun w => cut p q hp e (shorter L R _ _ w)⟩
  refine ⟨one, ?_, ?_⟩
  · intro p hp q e same
    have b := child p q hp e
    exact ⟨(longest_spec L R q b 1).mp ((word_one L R _).mpr same),
      Nat.lt_of_not_ge (fun ge => cut p q hp e ((longest_spec L R q b _).mpr ge))⟩
  · intro p hp
    have pos : 0 < longest L R p := by omega
    have w := (longest_spec L R p (bounded_of_positive L R p pos) _).mpr le_rfl
    obtain ⟨k, eq⟩ : ∃ k, longest L R p = k + 2 := ⟨longest L R p - 2, by omega⟩
    rw [eq] at w
    obtain ⟨_,q,e,wq⟩ := (word_step L R p k).mp w
    have b := child p q pos e
    have low := (longest_spec L R q b _).mp wq
    have high := (longest_spec L R q b _).not.mp (cut p q pos e)
    exact ⟨q,e,by omega⟩

/-- Exact alternatives for a matching start. Without finite branching
the forward implication can fail: different finite runs may witness
arbitrarily long prefixes without a common infinite run. -/
theorem diagnostic_iff (p : S × T) (same : L.report p.1 = R.report p.2)
    (branch : ∀ s, {t | Move L R s t}.Finite) :
    ¬ CommonRun L R p (fun _ _ => true) ↔
      ∃ rank, ExactRanks L R rank ∧ 0 < rank p := by
  constructor
  · intro none
    have cutoff : ∃ n, ¬ CommonWord L R p (n+1) := by
      by_contra! h
      apply none
      apply (arbitrary_prefixes L R p branch).mp
      rintro (_|n)
      · exact word_zero L R _
      · exact h n
    exact ⟨_, longest_exact L R, (longest_spec L R p cutoff 1).mp
      ((word_one L R _).mpr same)⟩
  · rintro ⟨_, ranks, pos⟩
    exact ranks_exclude_run L R ranks p pos _

namespace Controls

/-- Two states, pending and done. The scheduler may postpone completion. -/
def worker : Monitor Bool Bool where
  step x y := !x || y
  report x := x

/-- The lost worker never prints 'done'. -/
def lost : Monitor Bool Bool where
  step x y := decide (x = y)
  report x := x

theorem retry_forever :
    CommonRun worker lost (false, false) (fun _ _ => true) :=
  ⟨fun _ => false, fun _ => false, rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun k => ⟨k, le_rfl, rfl⟩⟩

/-- Requiring infinitely many 'done' reports on the first side changes
the verdict. It does not impose a uniform deadline. -/
theorem no_retry_with_progress :
    ¬ CommonRun worker lost (false, false) (fun x _ => x) := by
  rintro ⟨l,r,_,hr,_,sr,h,progress⟩
  have lock (n : ℕ) : r n = false := by
    induction n with
    | zero => exact hr
    | succ n ih => exact (of_decide_eq_true (sr n)).symm.trans ih
  obtain ⟨n,_,hn⟩ := progress 0
  have same : l n = r n := h n
  exact Bool.false_ne_true ((lock n).symm.trans (same.symm.trans hn))

/-- Each finite deadline still has a completing run that misses it. -/
theorem arbitrary_delay (n : ℕ) :
    ∃ path : ℕ → Bool, path 0 = false ∧
      (∀ k, worker.step (path k) (path (k+1)) = true) ∧
      (∀ k ≤ n, worker.report (path k) = lost.report false) ∧
      (∀ k > n, path k = true) := by
  refine ⟨fun k => decide (n < k), by simp, ?_, ?_, ?_⟩
  · intro k
    by_cases h : n < k
    · simp [worker, Nat.lt_succ_of_lt h]
    · simp [worker,h]
  · intro k hk
    simp [worker, lost, Nat.not_lt_of_ge hk]
  · intro k hk
    exact decide_eq_true hk

/-- At boot choose an arbitrary finite countdown. At one emit 'done'
forever. The only infinitely branching state is boot. -/
def countdown : Monitor ℕ Bool where
  step x y := decide (if x = 0 then 0 < y else y = max 1 (x-1))
  report x := decide (x = 1)

theorem countdown_words (n : ℕ) :
    CommonWord countdown lost (0,false) n := by
  have wait (k : ℕ) : CommonWord countdown lost (k+2,false) (k+1) := by
    induction k with
    | zero => exact (word_one _ _ _).mpr rfl
    | succ k ih =>
      apply (word_step _ _ _ _).mpr
      exact ⟨by simp [countdown,lost], (k+2,false),
        ⟨by simp [countdown], rfl⟩, ih⟩
  match n with
  | 0 => exact word_zero _ _ _
  | 1 => exact (word_one _ _ _).mpr rfl
  | k+2 => exact (word_step _ _ _ _).mpr ⟨rfl, (k+2,false),
      ⟨by simp [countdown], rfl⟩, wait k⟩

theorem countdown_no_run :
    ¬ CommonRun countdown lost (0,false) (fun _ _ => true) := by
  rintro ⟨l,r,hl,hr,sl,sr,h,_⟩
  have lock (n : ℕ) : r n = false := by
    induction n with
    | zero => exact hr
    | succ n ih => exact (of_decide_eq_true (sr n)).symm.trans ih
  have ht (n : ℕ) : if l n = 0 then 0 < l (n+1) else l (n+1) = max 1 (l n-1) :=
    of_decide_eq_true (sl n)
  have decrease (n : ℕ) : 0 < l (n+1) ∧ l (n+1) + n ≤ l 1 := by
    induction n with
    | zero => exact ⟨by simpa [show l 0 = 0 from hl] using ht 0, Nat.le_refl _⟩
    | succ n ih =>
      have ne : l (n+1) ≠ 1 := by simpa [countdown,lost,lock] using h (n+1)
      have step := ht (n+1)
      split at step <;> omega
  have := decrease (l 1)
  omega

end Controls

end Mettapedia.Logic.ModalMuCalculus.Diagnosis
