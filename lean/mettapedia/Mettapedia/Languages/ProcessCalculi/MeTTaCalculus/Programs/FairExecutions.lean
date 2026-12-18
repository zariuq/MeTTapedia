module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement

/-!
# What a fair execution must eventually show

For a conflict-free commit system a weakly fair execution covers every
finite execution up to swaps of independent neighbours. Equivalently it
covers their finite multiplicity requests. In particular every reachable
single success signal will appear, even if it can later be consumed.
No global termination or finite program assumption is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairExecutions

open OccurrenceCommits OccurrenceCommits.Liveness Settlement

variable {O R : Type*} [DecidableEq O] {label : O → R} {sys : Commit O R → Prop}
    {s : Finset O} {p q : List (Commit O R)} {c : Commit O R}

theorem suffix (h : TraceEq label p q) (l : List (Commit O R)) :
    TraceEq label (p ++ l) (q ++ l) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | swap pre post a b good =>
      exact ih.tail (by simpa using SwapStep.swap pre (post ++ l) a b good)

theorem prepend (h : TraceEq label p q) (l : List (Commit O R)) :
    TraceEq label (l ++ p) (l ++ q) := by
  induction l with
  | nil => exact h
  | cons c _ ih => exact TraceEq.cons ih c

theorem away {d : Commit O R} (here : Enabled label s c) (other : Enabled label s d) :
    Disjoint c.made d.uses := by
  apply here.fresh.mono_right
  intro o h
  exact (Commit.mem_uses.mp h).elim (fun got => other.taken_subset got) (fun got => other.kept_subset got)

/-- Move a requested commit forward across independent neighbours.
A mere permutation would not suffice to move an effect past its cause. -/
theorem move (free : ConflictFree label sys s) (ready : Enabled label s c)
    (legal : IsRun label sys s (p ++ c :: q)) (early : c ∉ p) :
    TraceEq label (p ++ c :: q) (c :: (p ++ q)) := by
  induction p generalizing s with
  | nil => exact .refl
  | cons d p ih =>
    obtain ⟨hd,on,rest⟩ := isRun_cons_iff.mp legal
    have hc : sys c := rest.2 c (by simp)
    have ne : c ≠ d := fun h => early (h ▸ List.mem_cons_self)
    have indep := free _ (Reaches.refl _) c d hc hd ne ready on
    have survives := ((independent_iff_both_orders ready on).mp indep).2
    have trace : TraceIndependent label d c := ⟨indep.symm,away on ready,away ready on⟩
    have lifted := ih (free.after hd on) survives rest (fun h => early (.tail _ h))
    exact (TraceEq.cons lifted d).tail (SwapStep.swap [] (p ++ q) d c trace)

variable (r : Run (commitSystem label sys).withIdle)

/-- The prefix already executed can be rearranged to begin with the
entire requested run. -/
def covers (p : List (Commit O R)) (n : ℕ) :=
  ∃ tail, TraceEq label (commits r n) (p ++ tail)

theorem later_cut (n : ℕ) (p : List (Commit O R)) (covered : covers r p n)
    (k : ℕ) (le : n ≤ k) : covers r p k := by
  induction k, le using Nat.le_induction with
  | base => exact covered
  | succ k le ih =>
    obtain ⟨tail,e⟩ := ih
    refine ⟨tail ++ (r.label k).toList,?_⟩
    rw [commits,← List.append_assoc]
    exact suffix e _

theorem remainder (n : ℕ) (e : TraceEq label (commits r n) (p ++ q)) :
    IsRun label sys (fireList (r.state 0) p) q ∧
      fireList (fireList (r.state 0) p) q = r.state n := by
  obtain ⟨h,now⟩ := history r n
  obtain ⟨ok,same⟩ := TraceEq.executable e h.1
  have work : IsRun label sys (r.state 0) (p ++ q) :=
    ⟨ok,fun d hd => h.2 d ((TraceEq.perm e).symm.subset hd)⟩
  exact ⟨(isRun_append_iff.mp work).2,by rw [← fireList_append,same,now]⟩

def cofinal := ∀ p, IsRun label sys (r.state 0) p → ∃ n, covers r p n

theorem covers_more (free : ConflictFree label sys (r.state 0)) (live : fair r)
    (legal : IsRun label sys (r.state 0) (p ++ [c])) (n : ℕ) (h : covers r p n) :
    ∃ k, covers r (p ++ [c]) k := by
  obtain ⟨prior,last⟩ := isRun_append_iff.mp legal
  obtain ⟨hc,ready,_⟩ := isRun_cons_iff.mp last
  have stable := free.of_run prior
  by_contra fail
  have absent (k : ℕ) {l : List (Commit O R)} (e : TraceEq label (commits r k) (p ++ l)) :
      c ∉ l := by
    intro member
    obtain ⟨first,rest,rfl,early⟩ := exists_first_split member
    have commute := move stable ready (remainder r k e).1 early
    apply fail
    refine ⟨k,first ++ rest,?_⟩
    rw [List.append_assoc,List.singleton_append]
    exact TraceEq.trans e (prepend commute p)
  obtain ⟨k,le,atTime⟩ := (live c hc).fires n (by
    intro k le _
    obtain ⟨l,e⟩ := later_cut r n p h k le
    obtain ⟨ok,same⟩ := remainder r k e
    refine ⟨some c,rfl,hc,?_⟩
    rw [← same]
    exact stable.persists hc ready ok (absent k e))
  obtain ⟨l,e⟩ := later_cut r n p h k le
  have eq : TraceEq label (commits r (k+1)) (p ++ (l ++ [c])) := by
    rw [commits,liftTask_eq_iff.mp atTime,← List.append_assoc]
    exact suffix e _
  exact absent (k+1) eq (by simp)

theorem cofinal_of_fair (free : ConflictFree label sys (r.state 0)) (live : fair r) :
    cofinal r := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => ⟨0,[],.refl⟩
  | append_singleton p c ih =>
    intro h
    obtain ⟨n,ok⟩ := ih (isRun_append_iff.mp h).1
    exact covers_more r free live h n ok

/-- Ignore all ordering, but not how many times a commit fires. -/
def enough := ∀ p, IsRun label sys (r.state 0) p →
  ∃ n, (p : Multiset (Commit O R)) ≤ commits r n

theorem enough_of_cofinal (full : cofinal r) : enough r := by
  intro l ok
  obtain ⟨n,t,h⟩ := full _ ok
  refine ⟨n,?_⟩
  have same : (commits r n : Multiset (Commit O R)) = l ++ t := Quot.sound (TraceEq.perm h)
  rw [same,← Multiset.coe_add]
  exact le_self_add

theorem serves_enabled (enoughWork : enough r) (hc : sys c) (n : ℕ)
    (ready : Enabled label (r.state n) c) : ∃ t ≥ n, r.label t = some c := by
  classical
  by_contra miss
  push Not at miss
  obtain ⟨legal,now⟩ := history r n
  have next : IsRun label sys (r.state 0) (commits r n ++ [c]) := by
    rw [isRun_append_iff,now,isRun_cons_iff]
    exact ⟨legal,hc,ready,IsRun.nil _⟩
  have growing : Monotone (fun k => (commits r k).count c) :=
    monotone_nat_of_le_succ fun i => by simp [commits]
  obtain ⟨k,dominates⟩ := enoughWork _ next
  have high := Multiset.count_le_of_le c dominates
  simp [Multiset.coe_count] at high
  have stuck (j : ℕ) (le : n ≤ j) : (commits r j).count c = (commits r n).count c := by
    induction j,le using Nat.le_induction with
    | base => rfl
    | succ j order ih =>
      rw [commits,List.count_append,ih]
      have ne := miss j order
      cases eq : r.label j with
      | none => simp
      | some d =>
        have diff : d ≠ c := fun h => ne (by rw [eq,h])
        simp [diff]
  have low := growing (le_max_left k n)
  dsimp only at low
  rw [stuck _ (le_max_right k n)] at low
  exact Nat.not_lt_of_le low high

theorem strong_of_enough (h : enough r) : stronglyFair r := by
  intro d hd often n
  obtain ⟨j,le,a,yes,ready⟩ := often n
  rw [liftTask_eq_iff.mp yes] at ready
  obtain ⟨t,after,fires⟩ := serves_enabled r h hd j ready.2
  exact ⟨t,le.trans after,liftTask_eq_iff.mpr fires⟩

theorem fair_iff (free : ConflictFree label sys (r.state 0)) :
    fair r ↔ cofinal r :=
  ⟨cofinal_of_fair r free,fun h => weak r (strong_of_enough r (enough_of_cofinal r h))⟩

theorem trace_iff_counts (free : ConflictFree label sys (r.state 0)) :
    cofinal r ↔ enough r :=
  ⟨enough_of_cofinal r,fun h => (fair_iff r free).mp (weak r (strong_of_enough r h))⟩

theorem weak_iff_strong (free : ConflictFree label sys (r.state 0)) :
    fair r ↔ stronglyFair r :=
  ⟨fun h => strong_of_enough r (enough_of_cofinal r (cofinal_of_fair r free h)),weak r⟩

theorem follows (full : cofinal r) (ok : IsRun label sys (r.state 0) p) :
    ∃ n, Reaches label sys (fireList (r.state 0) p) (r.state n) := by
  obtain ⟨n,t,trace⟩ := full _ ok
  have rest := remainder r n trace
  exact ⟨n,t,rest⟩

theorem appears (h : enough r) (ok : IsRun label sys (r.state 0) p) (hc : c ∈ p) :
    ∃ n, r.label n = some c := by
  obtain ⟨n,count⟩ := h p ok
  have seen : c ∈ commits r n := Multiset.subset_of_le count hc
  rw [real_commits] at seen
  obtain ⟨a,yes,v⟩ := List.mem_filterMap.mp seen
  obtain ⟨k,_,atTime⟩ := r.mem_window yes
  exact ⟨0+k,atTime.trans v⟩

/-- A reachable signal need not persist. It is initial or is present
immediately after the commit that creates it. -/
theorem occurrence (h : enough r) {w : Finset O}
    (can : Reaches label sys (r.state 0) w) {o : O} (atEnd : o ∈ w) :
    ∃ n, o ∈ r.state n := by
  obtain ⟨l,ok,rfl⟩ := can
  rcases Finset.mem_union.mp (fireList_subset_union_madeOf _ _ atEnd) with present|made
  · exact ⟨0,present⟩
  obtain ⟨d,mem,created⟩ := mem_madeOf.mp made
  obtain ⟨n,selected⟩ := appears r h ok mem
  refine ⟨n+1,?_⟩
  rw [r.step,selected]
  exact made_subset_fire created

theorem must_of_may (free : ConflictFree label sys s) {test : R → Bool}
    (h : MayPass label sys test s) : MustPass label sys test s := by
  rintro f rfl fairRun
  obtain ⟨w,ok,o,mem,accepts⟩ := h
  have all := enough_of_cofinal f (cofinal_of_fair f free fairRun)
  obtain ⟨n,seen⟩ := occurrence f all ok mem
  exact ⟨n,o,seen,accepts⟩

namespace Examples

open Controls (workerA workerB Cell)

def second : Commit ℕ Cell := ⟨{2},∅,{50},[]⟩
def disjointJobs (d : Commit ℕ Cell) := d = workerA ∨ d = second

theorem separate : ConflictFree Controls.label disjointJobs {1,2} := by
  have one : Enabled Controls.label {1,2} workerA := by decide
  have two : Enabled Controls.label {1,2} second := by decide
  have independent := (independent_iff_both_orders one two).mpr ⟨by decide,by decide⟩
  rintro t _ a b (rfl|rfl) (rfl|rfl) diff _ _
  · contradiction
  · exact independent
  · exact independent.symm
  · contradiction

/-- All fair runs see the first receipt. -/
theorem one_signal :
    MustPass Controls.label disjointJobs (· == Controls.label 40) {1,2} := by
  apply must_of_may separate
  refine ⟨_,⟨[workerA],?_,rfl⟩,40,by decide,by decide⟩
  exact isRun_cons_iff.mpr ⟨.inl rfl,by decide,IsRun.nil _⟩

/-- A receipt for job one and the pending token for job two can
coexist. A strongly fair schedule need never exhibit that conjunction. -/
theorem not_simultaneous :
    (∃ w, Reaches Controls.label disjointJobs {1,2} w ∧ 40 ∈ w ∧ 2 ∈ w) ∧
    ∃ f : Run (commitSystem Controls.label disjointJobs).withIdle,
      f.state 0 = {1,2} ∧ stronglyFair f ∧ ∀ n, ¬ (40 ∈ f.state n ∧ 2 ∈ f.state n) := by
  have done : Maximal Controls.label disjointJobs {1,2} [second,workerA] := by
    refine ⟨⟨.cons (by decide) (.cons (by decide) (.nil _)),by simp [disjointJobs]⟩,?_⟩
    rintro d (rfl|rfl) <;> decide
  obtain ⟨f,start,live,used,endAt⟩ := extend done
  refine ⟨⟨_,⟨[workerA],?_,rfl⟩,by decide,by decide⟩,f,start,live,?_⟩
  · exact isRun_cons_iff.mpr ⟨.inl rfl,by decide,IsRun.nil _⟩
  intro n
  cases n with
  | zero => rw [start]; decide
  | succ n =>
    cases n with
    | zero =>
      have first : f.label 0 = some second :=
        (List.cons.inj used).1
      rw [f.step,first,start]
      decide
    | succ n => rw [endAt _ (by simp)]; decide

/-- With competing consumers the result about a single signal fails. -/
theorem one_may_not_must :
    MayPass Controls.label Settlement.Examples.competition (· == Controls.label 40) {1} ∧
      ¬ MustPass Controls.label Settlement.Examples.competition (· == Controls.label 40) {1} := by
  obtain ⟨_,f,start,live,after⟩ := Settlement.Examples.two_possible
  refine ⟨⟨_,⟨[workerA],Controls.competing_consumers.1.1,rfl⟩,40,by decide,by decide⟩,?_⟩
  intro all
  obtain ⟨n,o,member,yes⟩ := all f start (weak f live)
  cases n with
  | zero =>
    rw [start,Finset.mem_singleton] at member
    subst o
    contradiction
  | succ n =>
    rw [after _ (by omega),Finset.mem_singleton] at member
    subst o
    contradiction

end Examples

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.FairExecutions
