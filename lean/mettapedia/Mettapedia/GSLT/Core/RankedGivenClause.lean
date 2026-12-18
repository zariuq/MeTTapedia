module

public import Mettapedia.GSLT.Core.GivenClauseLoop

/-!
# Queue selection for generated work

A clock chooses a queue, not a clause. All queues view the same pending
occurrences. Generation can inspect the whole processed history. Age here
is an arbitrary natural rank: it need not be insertion time. When every
child ranks above its given parent, recurring least-rank turns clear
every finite rank bound. No fairness is required of other queues.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.GivenClauseLoop

open Mettapedia.GSLT.Core WeightedOccurrenceControl

universe u v
variable {N : Type u} {A : Type v} {k : ℕ} [NeZero k] [DecidableEq N]

namespace Timed

/-- External clocks are indexed by successful selections until the
passive set empties. After that, no new work appears. -/
def run (sys : System N A) (lanes : Fin k → QueueDiscipline N) (clock : ℕ → Fin k)
    (start : Snapshot N A k) : ℕ → Snapshot N A k
  | 0 => start
  | n+1 =>
      Snapshot.tick sys lanes {run sys lanes clock start n with cursor := clock n}

/-- The chosen occurrence, if there is one. -/
def pick (clock : ℕ → Fin k) (t : ℕ → Snapshot N A k) (n : ℕ) :=
  (t n).passive.selected (clock n)

/-- Evidence retained from a run. It does not expose a queue layout. -/
def Follows (sys : System N A) (clock : ℕ → Fin k) (t : ℕ → Snapshot N A k) :=
  ∀ n, match pick clock t n with
  | none => (t n).passive.live = [] ∧ (t (n+1)).processed = (t n).processed ∧
      (t (n+1)).passive.live = []
  | some g =>
      (t (n+1)).processed = (t n).processed ++ [g] ∧
      (t (n+1)).passive.live = (t n).passive.live.erase g ++ sys.generate g (t n).processed

variable {sys : System N A} {clock : ℕ → Fin k} {t : ℕ → Snapshot N A k}
  {lanes : Fin k → QueueDiscipline N} {start : Snapshot N A k}

omit [NeZero k] [DecidableEq N] in
theorem empty_of_none {n : ℕ} (h : pick clock t n = none) : (t n).passive.live = [] := by
  have empty : (t n).passive.queues (clock n) = [] :=
    List.head?_eq_none_iff.mp h
  have perm := (t n).passive.queue_complete (clock n)
  rw [empty] at perm
  exact perm.symm.eq_nil

omit [NeZero k] [DecidableEq N] in
theorem chosen {n : ℕ} {g : N} (h : pick clock t n = some g) : g ∈ (t n).passive.live :=
  PortfolioFrontier.selected_mem (lane := clock n) h

theorem follows_run : Follows sys clock (run sys lanes clock start) := by
  intro n
  cases h : pick clock (run sys lanes clock start) n with
  | none =>
    have empty := empty_of_none h
    simp only [pick] at h
    simp only [run,Snapshot.tick,h,empty,and_self]
  | some g =>
    simp only [pick] at h
    simp only [run,Snapshot.tick,h,PortfolioFrontier.advance,and_self]

omit [NeZero k] in
theorem activates (path : Follows sys clock t) {n : ℕ} {g : N}
    (h : pick clock t n = some g) :
    (t (n+1)).processed = (t n).processed ++ [g] ∧
    (t (n+1)).passive.live = (t n).passive.live.erase g ++ sys.generate g (t n).processed := by
  have atN := path n
  rwa [h] at atN

omit [NeZero k] in
theorem idle (path : Follows sys clock t) {n : ℕ} (h : pick clock t n = none) :
    (t n).passive.live = [] ∧ (t (n+1)).processed = (t n).processed ∧
      (t (n+1)).passive.live = [] := by
  have atN := path n
  rwa [h] at atN

section Path

omit [NeZero k]

theorem processed_mono (path : Follows sys clock t) {i j : ℕ} (le : i ≤ j) :
    (t i).processed ⊆ (t j).processed := by
  induction le with
  | refl => exact List.Subset.refl _
  | @step n _ ih =>
    cases h : pick clock t n with
    | none => rwa [(idle path h).2.1]
    | some g =>
      rw [(activates path h).1]
      exact fun _ h => List.mem_append_left _ (ih h)

theorem remains (path : Follows sys clock t) {i j : ℕ} (le : i ≤ j)
    {p : N} (present : p ∈ (t i).passive.live)
    (miss : ∀ n, i ≤ n → n < j → pick clock t n ≠ some p) :
    p ∈ (t j).passive.live := by
  induction le with
  | refl => exact present
  | @step n base ih =>
    have here := ih fun l lo hi => miss l lo (by omega)
    cases h : pick clock t n with
    | none => rw [(idle path h).1] at here; contradiction
    | some g =>
      have ne : p ≠ g := by rintro rfl; exact miss n base (by omega) h
      rw [(activates path h).2]
      exact List.mem_append_left _ ((List.mem_erase_of_ne ne).mpr here)

def Serves (clock : ℕ → Fin k) (t : ℕ → Snapshot N A k) :=
  ∀ i p, p ∈ (t i).passive.live → ∃ j ≥ i, pick clock t j = some p

/-- A rank can have infinitely many values of the same or smaller rank.
What matters is how many can be *generated* before the rank is served. -/
def Grows (sys : System N A) (rank : N → ℕ) :=
  ∀ g history, ∀ c ∈ sys.generate g history, rank g < rank c

def Protects (clock : ℕ → Fin k) (t : ℕ → Snapshot N A k) (rank : N → ℕ) :=
  ∀ i, ∃ n ≥ i, ∀ g, pick clock t n = some g →
    ∀ x ∈ (t n).passive.live, rank g ≤ rank x

variable {rank : N → ℕ}

/-- If an activation introduces no new work up to rank r, the number of
such tasks drops exactly when the selected clause was in that band. -/
theorem debt_step (path : Follows sys clock t) (grow : Grows sys rank)
    (r n : ℕ) (large : ∀ g ∈ (t n).passive.live, r ≤ rank g) :
    let debt := fun m => (t m).passive.live.countP (fun x => decide (rank x ≤ r))
    debt (n+1) ≤ debt n ∧
      (∀ g, pick clock t n = some g → rank g ≤ r → debt (n+1) < debt n) := by
  let f := fun x => decide (rank x ≤ r)
  cases e : pick clock t n with
  | none => simp [(idle path e).1,(idle path e).2.2]
  | some g =>
    have perm := (List.perm_cons_erase (chosen e)).countP_eq f
    have low := large g (chosen e)
    have more : (sys.generate g (t n).processed).countP f = 0 := by
      apply List.countP_eq_zero.mpr
      intro c hc
      have := grow g _ c hc
      simp only [f,decide_eq_true_eq]
      omega
    dsimp only
    rw [(activates path e).2, List.countP_append, more, perm, List.countP_cons]
    simp only [f,Option.some.injEq,forall_eq']
    split <;> simp_all

private theorem stabilizes (f : ℕ → ℕ) (i : ℕ)
    (decreasing : ∀ n ≥ i, f (n+1) ≤ f n) :
    ∃ j ≥ i, ∀ n ≥ j, f n = f j := by
  classical
  have someValue : ∃ v, ∃ n ≥ i, f n = v := ⟨_,i,le_rfl,rfl⟩
  obtain ⟨j,hj,e⟩ := Nat.find_spec someValue
  refine ⟨j,hj,?_⟩
  intro n hn
  apply Nat.le_antisymm
  · induction hn with
    | refl => exact le_rfl
    | step le ih => exact (decreasing _ (hj.trans le)).trans ih
  rw [e]
  exact Nat.find_min' someValue ⟨n,hj.trans hn,rfl⟩

theorem clear_ranks (path : Follows sys clock t) (grow : Grows sys rank)
    (protection : Protects clock t rank) (r : ℕ) :
    ∃ j, ∀ n ≥ j, ∀ x ∈ (t n).passive.live, r ≤ rank x := by
  induction r with
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨i,large⟩ := ih
    let debt := fun m => (t m).passive.live.countP (fun x => decide (rank x ≤ r))
    obtain ⟨j,ij,stable⟩ := stabilizes debt i
      (fun n le => (debt_step path grow r n (large n le)).1)
    obtain ⟨l,jl,best⟩ := protection j
    refine ⟨j,?_⟩
    intro n le x mem
    by_contra! low
    have pos : 0 < debt n := List.countP_pos_iff.mpr ⟨x,mem,decide_eq_true (by omega)⟩
    rw [stable n le, ← stable l jl] at pos
    obtain ⟨w,hw,small⟩ := List.countP_pos_iff.mp pos
    cases h : pick clock t l with
    | none => rw [empty_of_none h] at hw; contradiction
    | some g =>
      have lt : debt (l+1) < debt l :=
        (debt_step path grow r l (large l (ij.trans jl))).2 g h
          ((best _ h w hw).trans (of_decide_eq_true small))
      rw [stable (l+1) (by omega),stable l jl] at lt
      exact lt_irrefl _ lt

theorem serves (path : Follows sys clock t) (grow : Grows sys rank)
    (protection : Protects clock t rank) : Serves clock t := by
  intro i x hx
  by_contra! never
  obtain ⟨j,done⟩ := clear_ranks path grow protection (rank x+1)
  exact (Nat.not_succ_le_self _) (done (max i j) (le_max_right ..) x
    (remains path (le_max_left ..) hx (fun n le _ => never n le)))

end Path

/-- A scheduling discipline can use any ties as long as it selects a
minimum when acting as the protected lane. -/
def Least (rank : N → ℕ) (q : QueueDiscipline N) :=
  ∀ old fresh x, (q.integrate old fresh).head? = some x →
    ∀ y ∈ q.integrate old fresh, rank x ≤ rank y

def Recurs (clock : ℕ → Fin k) (p : Fin k → Prop) :=
  ∀ i, ∃ n ≥ i, p (clock n)

variable {roots : List N} {phase : Fin k}

/-- Queue contents before every choice have actually been integrated. -/
theorem integrated (sys : System N A) (lanes : Fin k → QueueDiscipline N)
    (clock : ℕ → Fin k) (roots : List N) (phase : Fin k) (i : Fin k) (n : ℕ) :
    ∃ old fresh, (run sys lanes clock (Snapshot.initial lanes roots phase) n).passive.queues i =
      (lanes i).integrate old fresh := by
  induction n with
  | zero => exact ⟨[],roots,rfl⟩
  | succ n ih =>
    rw [run,Snapshot.tick]
    split
    · exact ih
    · exact ⟨_,_,rfl⟩

theorem selected_le {n : ℕ} {rank : N → ℕ} {g : N}
    (least : Least rank (lanes (clock n)))
    (h : pick clock (run sys lanes clock (Snapshot.initial lanes roots phase)) n = some g) :
    ∀ x ∈ (run sys lanes clock (Snapshot.initial lanes roots phase) n).passive.live,
      rank g ≤ rank x := by
  intro x live
  have inside := ((run sys lanes clock (Snapshot.initial lanes roots phase) n).passive.queue_complete
    (clock n)).mem_iff.mpr live
  obtain ⟨old,fresh,same⟩ := integrated sys lanes clock roots phase (clock n) n
  unfold pick PortfolioFrontier.selected at h
  rw [same] at h inside
  exact least old fresh g h x inside

theorem protected_run (sys : System N A) (lanes : Fin k → QueueDiscipline N)
    (clock : ℕ → Fin k) (roots : List N) (phase : Fin k) {rank : N → ℕ}
    (turns : Recurs clock fun i => Least rank (lanes i)) :
    Protects clock (run sys lanes clock (Snapshot.initial lanes roots phase)) rank := by
  intro i
  obtain ⟨n,large,least⟩ := turns i
  refine ⟨n,large,?_⟩
  exact fun _ h => selected_le least h

/-- Re-sorting is the reference semantics, not an implementation
requirement on priority queues. -/
def sorted {B : Type*} [LinearOrder B] (key : N → B) : QueueDiscipline N where
  integrate old fresh := (old ++ fresh).mergeSort (fun a b => decide (key a ≤ key b))
  integrate_complete _ _ := List.mergeSort_perm ..

omit [NeZero k] [DecidableEq N] in
theorem sorted_least {B : Type*} [LinearOrder B] (key : N → B) (rank : N → ℕ)
    (refines : ∀ a b, key a ≤ key b → rank a ≤ rank b) : Least rank (sorted key) := by
  intro old fresh x h y hy
  let le := fun a b => decide (key a ≤ key b)
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ a b => a.trans b
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total ..
  have good : List.Pairwise (fun a b => le a b = true) ((sorted key).integrate old fresh) :=
    List.pairwise_mergeSort trans total _
  cases hx : (sorted key).integrate old fresh with
  | nil => rw [hx] at hy; contradiction
  | cons a rest =>
    rw [hx,List.head?_cons,Option.some.injEq] at h
    subst a
    rw [hx,List.pairwise_cons] at good
    rw [hx,List.mem_cons] at hy
    rcases hy with rfl|inside
    · exact le_rfl
    exact refines x y (of_decide_eq_true (good.1 _ inside))

theorem service (sys : System N A) (lanes : Fin k → QueueDiscipline N)
    (clock : ℕ → Fin k) (roots : List N) (phase : Fin k) {rank : N → ℕ}
    (grow : Grows sys rank) (visits : Recurs clock fun i => Least rank (lanes i)) :
    Serves clock (run sys lanes clock (Snapshot.initial lanes roots phase)) :=
  serves follows_run grow (protected_run sys lanes clock roots phase visits)

theorem select_minimum {n : ℕ} {rank : N → ℕ}
    (least : Least rank (lanes (clock n))) {x : N}
    (live : x ∈ (run sys lanes clock (Snapshot.initial lanes roots phase) n).passive.live)
    (best : ∀ y ∈ (run sys lanes clock (Snapshot.initial lanes roots phase) n).passive.live,
      rank y ≤ rank x → y = x) :
    pick clock (run sys lanes clock (Snapshot.initial lanes roots phase)) n = some x := by
  cases h : pick clock (run sys lanes clock (Snapshot.initial lanes roots phase)) n with
  | none => rw [empty_of_none h] at live; contradiction
  | some g =>
    apply congrArg some
    apply best g (chosen h)
    exact selected_le least h x live

namespace Stream

/-- At stage b the stream releases a job alongside its next task.
Every later cheap task can then overtake the job. -/
abbrev Item := ℕ × Bool

def work (b : ℕ) : System Item Item where
  observe g _ := some g
  generate g _ :=
    if g.2 then [] else
    (if g.1 = b then [(b+1,true)] else []) ++ [(g.1+1,false)]

theorem growth (b : ℕ) : Grows (work b) Prod.fst := by
  intro g _ c mem
  simp only [work] at mem
  split at mem
  · contradiction
  split at mem <;> simp at mem <;> grind

def cost (x : Item) := x.2.toNat

def views : Fin 2 → QueueDiscipline Item :=
  fun i => if i = 0 then sorted Prod.fst else sorted cost

def trace (b : ℕ) (c : ℕ → Fin 2) :=
  run (work b) views c (Snapshot.initial views [(0,false)] 0)

def waiting (b n : ℕ) := if b < n then [(b+1,true)] else []

theorem picked {b n : ℕ} {c : ℕ → Fin 2} (none : ∀ i ≥ b, c i ≠ 0)
    (queue : (trace b c n).passive.live = waiting b n ++ [(n,false)]) :
    pick c (trace b c) n = some (n,false) := by
  have ready : (n,false) ∈ (trace b c n).passive.live := by simp [queue]
  by_cases zero : c n = 0
  · have le : n < b := lt_of_not_ge (fun h => none n h zero)
    refine select_minimum (lanes := views) (sys := work b)
      (rank := Prod.fst) ?_ ready ?_
    · rw [views,ite_eq_left zero]
      exact sorted_least _ _ (fun _ _ h => h)
    intro y mem _
    change y ∈ (trace b c n).passive.live at mem
    simpa [queue,waiting,not_lt.mpr le.le] using mem
  refine select_minimum (lanes := views) (sys := work b) (rank := cost) ?_ ready ?_
  · rw [views,ite_eq_right zero]
    exact sorted_least _ _ (fun _ _ h => h)
  intro y mem le
  change y ∈ (trace b c n).passive.live at mem
  simp only [queue,waiting] at mem
  split at mem <;> simp [cost] at mem le <;> grind

theorem queue {b : ℕ} {c : ℕ → Fin 2} (none : ∀ i ≥ b, c i ≠ 0) (n : ℕ) :
    (trace b c n).passive.live = waiting b n ++ [(n,false)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have moving := (activates (sys := work b) (t := trace b c) follows_run (picked none ih)).2
    rw [moving,ih]
    simp only [waiting,work,Bool.false_eq_true,↓reduceIte]
    rcases lt_trichotomy b n with lt | eq | gt
    · simp [lt,lt.trans (Nat.lt_succ_self _),ne_of_gt lt]
    · subst n; simp
    · simp [not_lt.mpr gt.le,ne_of_lt gt,gt]

theorem starves {b : ℕ} {c : ℕ → Fin 2} (none : ∀ i ≥ b, c i ≠ 0) :
    ¬ Serves c (trace b c) := by
  intro served
  obtain ⟨j,_,chosen⟩ := served (b+1) (b+1,true) (by simp [queue none,waiting])
  rw [picked none (queue none j)] at chosen
  simp at chosen

theorem recurs_iff (c : ℕ → Fin 2) :
    (∀ b, Serves c (trace b c)) ↔ Recurs c (· = 0) := by
  constructor
  · intro all
    by_contra fail
    unfold Recurs at fail
    push Not at fail
    obtain ⟨b,none⟩ := fail
    exact starves none (all b)
  intro h b
  apply service (work b) views c [(0,false)] 0 (growth b)
  intro i
  obtain ⟨j,le,zero⟩ := h i
  refine ⟨j,le,?_⟩
  rw [zero]
  exact sorted_least Prod.fst Prod.fst (fun _ _ h => h)

/-- Least-rank service alone is insufficient if a transition may
regenerate the same low rank. The cost lane itself always selects
a minimum, but the cheap stream outruns the released job. -/
theorem regeneration :
    Protects (fun _ => 1) (trace 0 (fun _ => 1)) cost ∧
    ¬ Grows (work 0) cost ∧ ¬ Serves (fun _ => 1) (trace 0 (fun _ => 1)) := by
  refine ⟨protected_run (work 0) views _ _ _ ?_,?_,starves (fun _ _ => by decide)⟩
  · intro i
    exact ⟨i,le_rfl,sorted_least cost cost (fun _ _ h => h)⟩
  · intro h
    exact (lt_irrefl 0) (h (0,false) [] (1,false) (by simp [work]))

end Stream

end Timed

end Mettapedia.GSLT.Core.GivenClauseLoop
