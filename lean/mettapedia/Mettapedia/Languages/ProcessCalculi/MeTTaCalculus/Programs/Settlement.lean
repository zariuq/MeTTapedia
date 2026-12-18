module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.SearchScheduling
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Success

/-!
# Possible and inevitable settled outcomes

A terminal store has no enabled commit. It is not just a store at which a
scheduler has paused or which a particular transition leaves unchanged.

On an arbitrary system every finite maximal execution extends by idle
steps to a strongly fair run. For conflict-free commits the existence of
one such execution forces every schedule that avoids permanent stalling
to settle. The bound counts commits, not the elapsed time between them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement

open OccurrenceCommits OccurrenceCommits.Liveness

variable {O R A : Type*} [DecidableEq O] {label : O → R} {sys : Commit O R → Prop}
    {s : Finset O} {l : List (Commit O R)}

theorem no_tail {w : Finset O} {l : List (Commit O R)} (endAt : Terminal label sys w)
    (legal : IsRun label sys w l) : l = [] := by
  cases l with
  | nil => rfl
  | cons c rest =>
    obtain ⟨h,ok,_⟩ := isRun_cons_iff.mp legal
    exact (endAt _ h ok).elim

theorem completion (free : ConflictFree label sys s) (done : Maximal label sys s l)
    {p : List (Commit O R)} (part : IsRun label sys s p) :
    ∃ tail, Maximal label sys s (p ++ tail) ∧ (p ++ tail).Perm l ∧
      fireList s (p ++ tail) = fireList s l := by
  obtain ⟨tail,rest,h,k,perm,same⟩ := free.reconcile part done.1
  obtain rfl := no_tail done.2 (isRun_append_iff.mp k).2
  rw [List.append_nil] at perm same
  exact ⟨tail,⟨h,same.symm ▸ done.2⟩,perm,same⟩

/-- Record only actual commits. Waiting is measured by the other clock. -/
def commits (r : Run (commitSystem label sys).withIdle) : ℕ → List (Commit O R)
  | 0 => []
  | n+1 => commits r n ++ (r.label n).toList

variable (r : Run (commitSystem label sys).withIdle)

theorem history (n : ℕ) :
    IsRun label sys (r.state 0) (commits r n) ∧ fireList (r.state 0) (commits r n) = r.state n := by
  induction n with
  | zero => exact ⟨IsRun.nil _,rfl⟩
  | succ n ih =>
    rw [commits,isRun_append_iff,fireList_append,ih.2,r.step]
    have h := r.allowed n
    cases lab : r.label n with
    | none => exact ⟨⟨ih.1,IsRun.nil _⟩,rfl⟩
    | some c =>
      rw [lab] at h
      exact ⟨⟨ih.1,isRun_cons_iff.mpr ⟨h.1,h.2,IsRun.nil _⟩⟩,rfl⟩

theorem growing : Monotone (fun n => (commits r n).length) :=
  monotone_nat_of_le_succ fun i => by simp [commits]

def progressing :=
  ∀ n, ¬ Terminal label sys (r.state n) → ∃ t ≥ n, r.label t ≠ none

def fair := ∀ c, sys c → r.WeaklyFair (LTS.liftTask (· = c))

def stronglyFair := ∀ c, sys c → r.StronglyFair (LTS.liftTask (· = c))

theorem weak (h : stronglyFair r) : fair r :=
  fun c hc => (h c hc).weaklyFair

theorem later {n : ℕ} (stops : ∀ t ≥ n, r.label t = none) (j : ℕ) (le : n ≤ j) :
    r.state j = r.state n := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    rw [r.step,stops j le]
    exact ih

theorem progress_of_fair (h : fair r) : progressing r := by
  intro n live
  by_contra stuck
  push Not at stuck
  apply live
  intro c hc enabled
  obtain ⟨t,le,atTime⟩ := h c hc ⟨n,by
    intro k hk
    rw [later r stuck k hk]
    exact ⟨some c,rfl,hc,enabled⟩⟩ n
  rw [stuck t le] at atTime
  exact atTime

theorem bounded_iff (work : progressing r) :
    (∃ n, Terminal label sys (r.state n)) ↔ ∃ k, ∀ n, (commits r n).length ≤ k := by
  constructor
  · rintro ⟨n,done⟩
    refine ⟨(commits r n).length,?_⟩
    intro m
    rcases le_total m n with le|le
    · exact growing r le
    suffices h : r.state m = r.state n ∧ commits r m = commits r n by rw [h.2]
    induction m,le using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ m _ ih =>
      have silent : r.label m = none := by
        have h := r.allowed m
        rw [ih.1] at h
        cases e : r.label m with
        | none => rfl
        | some c =>
          rw [e] at h
          exact (done c h.1 h.2).elim
      rw [r.step,commits,silent]
      exact ⟨ih.1,by simpa using ih.2⟩
  rintro ⟨k,bound⟩
  by_contra endless
  push Not at endless
  have large (j : ℕ) : ∃ t, j ≤ (commits r t).length := by
    induction j with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨n,seen⟩ := ih
      obtain ⟨m,le,active⟩ := work n (endless n)
      have up := seen.trans (growing r le)
      obtain ⟨c,fire⟩ := Option.ne_none_iff_exists'.mp active
      exact ⟨m+1,by simpa [commits,fire] using up⟩
  obtain ⟨n,hn⟩ := large (k+1)
  exact Nat.not_succ_le_self _ (hn.trans (bound n))

/-- A single normalizing execution bounds all genuine work and forces
the same terminal store and the same multiset of commits under progress. -/
theorem inevitable (start : r.state 0 = s) (work : progressing r)
    (free : ConflictFree label sys s) (done : Maximal label sys s l) :
    (∀ n, (commits r n).length ≤ l.length) ∧
    ∃ n, Terminal label sys (r.state n) ∧ (commits r n).Perm l ∧
      r.state n = fireList s l := by
  subst s
  have bound (n : ℕ) : (commits r n).length ≤ l.length := by
    obtain ⟨tail,_,same,_⟩ := completion free done (history r n).1
    rw [← same.length_eq,List.length_append]
    exact Nat.le_add_right ..
  obtain ⟨n,finished⟩ := (bounded_iff r work).mpr ⟨_,bound⟩
  obtain ⟨ok,endAt⟩ := history r n
  have stop : Maximal label sys (r.state 0) (commits r n) :=
    ⟨ok,by rw [endAt]; exact finished⟩
  obtain ⟨perm,eq⟩ := free.maximal_agree stop done
  exact ⟨bound,n,finished,perm,endAt.symm.trans eq⟩

/-- The extension does not require the system or its action type to be
finite. After settlement all non-idle tasks are permanently disabled. -/
theorem extend (done : Maximal label sys s l) :
    ∃ f : Run (commitSystem label sys).withIdle,
      f.state 0 = s ∧ stronglyFair f ∧ f.window 0 l.length = l.map some ∧
      ∀ n ≥ l.length, f.state n = fireList s l := by
  induction l generalizing s with
  | nil =>
    let f : Run (commitSystem label sys).withIdle :=
      ⟨fun _ => s,fun _ => none,fun _ => trivial,fun _ => rfl⟩
    refine ⟨f,rfl,?_,rfl,fun _ _ => rfl⟩
    intro c member forever
    obtain ⟨_,_,a,h,ok⟩ := forever 0
    rw [liftTask_eq_iff.mp h] at ok
    exact (done.2 c member ok.2).elim
  | cons c tail ih =>
    obtain ⟨member,enabled,rest⟩ := isRun_cons_iff.mp done.1
    have last : Maximal label sys (fire s c) tail := ⟨rest,done.2⟩
    obtain ⟨f,start,live,used,endAt⟩ := ih last
    let more : Run (commitSystem label sys).withIdle :=
      Run.cons s (some c) ⟨member,enabled⟩ f start
    refine ⟨more,rfl,fun d hd => Run.cons_stronglyFair_iff.mpr (live d hd),?_,?_⟩
    · change some c :: more.window 1 tail.length = some c :: tail.map some
      congr 1
      rw [← used]
      suffices h : ∀ i j, more.window (j+1) i = f.window j i from h _ _
      intro i
      induction i with
      | zero => intro j; rfl
      | succ i ind =>
        intro j
        rw [Run.window,Run.window,ind]
        rfl
    · intro n hn
      cases n with
      | zero => simp at hn
      | succ n => exact endAt n (Nat.le_of_succ_le_succ hn)

theorem real_commits (n : ℕ) :
    commits r n = (r.window 0 n).filterMap id := by
  have more (i j : ℕ) :
      r.window j (i+1) = r.window j i ++ [r.label (j+i)] := by
    induction i generalizing j with
    | zero => rfl
    | succ i ih =>
      change r.label j :: r.window (j+1) (i+1) =
        (r.label j :: r.window (j+1) i) ++ [r.label (j+(i+1))]
      rw [ih,List.cons_append,Nat.add_right_comm j 1]
      rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [commits,ih,more,List.filterMap_append,zero_add]
    cases r.label n <;> rfl

/-- Fairness does not rule out a terminal choice: every finite maximal
outcome can occur even under strong fairness. -/
theorem possible (answer : Commit O R → A) (bag : Multiset A) (t : Finset O) :
    Outcome label sys answer s bag t ↔
      ∃ (f : Run (commitSystem label sys).withIdle) (n : ℕ),
        f.state 0 = s ∧ stronglyFair f ∧ Terminal label sys t ∧ f.state n = t ∧
        bag = ((commits f n).map answer : List A) := by
  constructor
  · rintro ⟨run,done,rfl,rfl⟩
    obtain ⟨f,start,fairness,used,final⟩ := extend done
    refine ⟨f,run.length,start,fairness,done.2,final _ le_rfl,?_⟩
    rw [real_commits f run.length,used]
    simp
  rintro ⟨f,n,rfl,_,term,rfl,rfl⟩
  obtain ⟨ok,eq⟩ := history f n
  exact ⟨commits f n,⟨ok,by rw [eq]; exact term⟩,rfl,eq.symm⟩

/-- Exactly the same question can be asked of any one progressive run
under the conflict-free assumption. Both sides can be false. -/
theorem one_run (start : r.state 0 = s) (work : progressing r)
    (free : ConflictFree label sys s) (answer : Commit O R → A)
    (bag : Multiset A) (t : Finset O) :
    Outcome label sys answer s bag t ↔
      ∃ n, Terminal label sys t ∧ r.state n = t ∧
        bag = ((commits r n).map answer : List A) := by
  constructor
  · rintro ⟨run,done,rfl,rfl⟩
    obtain ⟨_,n,_,same,eq⟩ := inevitable r start work free done
    exact ⟨n,done.2,eq,Quot.sound (same.symm.map answer)⟩
  rintro ⟨n,term,rfl,rfl⟩
  subst s
  obtain ⟨ok,eq⟩ := history r n
  exact ⟨commits r n,⟨ok,by rw [eq]; exact term⟩,rfl,eq.symm⟩

namespace Examples

open Controls

def competition (c : Commit ℕ Cell) := c = workerA ∨ c = workerB

theorem two_possible :
    (∃ (f : Run (commitSystem Controls.label competition).withIdle),
      f.state 0 = {1} ∧ stronglyFair f ∧ ∀ n ≥ 1, f.state n = {40}) ∧
    (∃ (f : Run (commitSystem Controls.label competition).withIdle),
      f.state 0 = {1} ∧ stronglyFair f ∧ ∀ n ≥ 1, f.state n = {50}) := by
  obtain ⟨x,y,_⟩ := competing_consumers
  obtain ⟨r,h,u,_,t⟩ := extend x
  obtain ⟨v,k,w,_,z⟩ := extend y
  have a : fireList {1} [workerA] = {40} := by decide
  have b : fireList {1} [workerB] = {50} := by decide
  rw [a] at t
  rw [b] at z
  exact ⟨⟨r,h,u,t⟩,⟨v,k,w,z⟩⟩

theorem three_steps (f : Run (commitSystem Controls.label closure).withIdle)
    (start : f.state 0 = {1,2}) (ok : progressing f) :
    ∃ n, (commits f n).length = 3 ∧ f.state n = {1,2,41,42,43} := by
  have result : Maximal Controls.label closure {1,2} [deriveA,deriveB,deriveC] := by
    refine ⟨⟨.cons (by decide) (.cons (by decide) (.cons (by decide) (.nil _))),
      by simp [Controls.closure]⟩, ?_⟩
    rintro c (rfl | rfl | rfl) <;> decide
  obtain ⟨_,n,_,ordered,final⟩ := inevitable f start ok calm_closure result
  exact ⟨n,ordered.length_eq,final.trans (by decide)⟩

/-- The extra alternative keeps passing the job between two sites. -/
def enter : Commit ℕ Cell := ⟨{1},∅,{2},[]⟩
def tick : Commit ℕ Cell := ⟨{2},∅,{3},[]⟩
def tock : Commit ℕ Cell := ⟨{3},∅,{2},[]⟩

def extended (c : Commit ℕ Cell) := competition c ∨ c = enter ∨ c = tick ∨ c = tock

def cycle : Run (commitSystem Controls.label extended).withIdle where
  state
    | 0 => {1}
    | n+1 => if n % 2 = 0 then {2} else {3}
  label
    | 0 => some enter
    | n+1 => some (if n % 2 = 0 then tick else tock)
  allowed n := by
    cases n with
    | zero => exact ⟨.inr (.inl rfl),by decide⟩
    | succ n =>
      by_cases even : n % 2 = 0
      · simp only [even,ite_true]
        exact ⟨.inr (.inr (.inl rfl)),by decide⟩
      · simp only [even,ite_false]
        exact ⟨.inr (.inr (.inr rfl)),by decide⟩
  step n := by
    cases n with
    | zero => decide
    | succ n =>
      by_cases even : n % 2 = 0
      · simp only [even,ite_true,show (n+1)%2 ≠ 0 by omega,ite_false]
        decide
      · simp only [even,ite_false,show (n+1)%2 = 0 by omega,ite_true]
        decide

theorem cycle_fair : stronglyFair cycle := by
  intro c member frequent
  rcases member with win|rfl|rfl|rfl
  · obtain ⟨n,after,a,hit,enabled⟩ := frequent 1
    rw [liftTask_eq_iff.mp hit] at enabled
    have e : Enabled Controls.label (cycle.state n) c := enabled.2
    cases n with
    | zero => omega
    | succ n =>
      simp only [cycle] at e
      rcases win with rfl|rfl <;> split at e <;> exact absurd e (by decide)
  · obtain ⟨n,after,a,hit,enabled⟩ := frequent 1
    rw [liftTask_eq_iff.mp hit] at enabled
    have e : Enabled Controls.label (cycle.state n) enter := enabled.2
    cases n with
    | zero => omega
    | succ n =>
      simp only [cycle] at e
      split at e <;> exact absurd e (by decide)
  · intro n
    exact ⟨2*n+1,by omega, liftTask_eq_iff.mpr (by simp [cycle])⟩
  · intro n
    exact ⟨2*n+1+1,by omega,liftTask_eq_iff.mpr (by simp [cycle])⟩

theorem cycle_never_settles (n : ℕ) :
    ¬ Terminal Controls.label extended (cycle.state n) := by
  have work := cycle.allowed n
  cases e : cycle.label n with
  | none => cases n <;> simp [cycle] at e
  | some c =>
    rw [e] at work
    exact fun stopped => stopped c work.1 work.2

theorem cycle_no_finish {w : Finset ℕ} (inside : w = {2} ∨ w = {3})
    (run : List (Commit ℕ Cell)) : ¬ Maximal Controls.label extended w run := by
  induction run generalizing w with
  | nil =>
    intro h
    rcases inside with rfl|rfl
    · exact h.2 tick (.inr (.inr (.inl rfl))) (by decide)
    · exact h.2 tock (.inr (.inr (.inr rfl))) (by decide)
  | cons c rest ih =>
    rintro ⟨step,finish⟩
    obtain ⟨member,ok,more⟩ := isRun_cons_iff.mp step
    refine ih (w := fire w c) ?_ ⟨more,finish⟩
    rcases inside with rfl|rfl <;>
      rcases member with (rfl|rfl)|rfl|rfl|rfl <;>
      first | exact absurd ok (by decide) | decide

theorem worker_terminal {c : Commit ℕ Cell} (wc : competition c) :
    Terminal Controls.label extended (fire {1} c) := by
  rcases wc with rfl|rfl <;> rintro _ ((rfl|rfl)|rfl|rfl|rfl) <;> decide

theorem same_endings (run : List (Commit ℕ Cell)) :
    Maximal Controls.label competition {1} run ↔ Maximal Controls.label extended {1} run := by
  cases run with
  | nil =>
    exact iff_of_false (fun h => h.2 workerA (.inl rfl) (by decide))
      (fun h => h.2 workerA (.inl (.inl rfl)) (by decide))
  | cons c rest =>
    constructor
    · rintro ⟨step,finish⟩
      obtain ⟨member,ok,more⟩ := isRun_cons_iff.mp step
      have term := worker_terminal member
      have restricted : Terminal Controls.label competition (fire {1} c) :=
        fun d hd => term d (.inl hd)
      obtain rfl := no_tail restricted more
      exact ⟨isRun_cons_iff.mpr ⟨.inl member,ok,IsRun.nil _⟩,term⟩
    rintro ⟨step,finish⟩
    obtain ⟨member,ok,more⟩ := isRun_cons_iff.mp step
    rcases member with won|rfl|rfl|rfl
    · have term := worker_terminal won
      obtain rfl := no_tail term more
      exact ⟨isRun_cons_iff.mpr ⟨won,ok,IsRun.nil _⟩,fun d hd => term d (.inl hd)⟩
    · exact (cycle_no_finish (w := fire {1} enter) (by decide) rest ⟨more,finish⟩).elim
    · exact absurd ok (by decide)
    · exact absurd ok (by decide)

theorem same_outcomes (answer : Commit ℕ Cell → A) (bag : Multiset A) (final : Finset ℕ) :
    Outcome Controls.label competition answer {1} bag final ↔
      Outcome Controls.label extended answer {1} bag final := by
  simp only [Outcome,same_endings]

theorem competition_settles (f : Run (commitSystem Controls.label competition).withIdle)
    (start : f.state 0 = {1}) (ok : progressing f) :
    ∃ n, Terminal Controls.label competition (f.state n) := by
  apply (bounded_iff f ok).mpr
  refine ⟨1,fun n => ?_⟩
  have work := (history f n).1
  rw [start] at work
  cases h : commits f n with
  | nil => exact Nat.zero_le _
  | cons c tail =>
    rw [h] at work
    obtain ⟨member,_,more⟩ := isRun_cons_iff.mp work
    have ready : Terminal Controls.label competition (fire {1} c) :=
      fun d hd => worker_terminal member d (.inl hd)
    rw [no_tail ready more]
    exact le_rfl

/-- Even the set of whole completed executions misses this difference. -/
theorem settlement_differs :
    (∀ f : Run (commitSystem Controls.label competition).withIdle, f.state 0 = {1} →
      fair f → ∃ n, Terminal Controls.label competition (f.state n)) ∧
    ∃ f : Run (commitSystem Controls.label extended).withIdle, f.state 0 = {1} ∧
      stronglyFair f ∧ ∀ n, ¬ Terminal Controls.label extended (f.state n) :=
  ⟨fun f start live => competition_settles f start (progress_of_fair f live),
    cycle,rfl,cycle_fair,cycle_never_settles⟩

end Examples

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement
