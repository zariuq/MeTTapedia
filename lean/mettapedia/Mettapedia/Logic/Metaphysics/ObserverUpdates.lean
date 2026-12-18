module

public import Mettapedia.Logic.Metaphysics.ObserverFeedback

/-!
# Updating a network of finite observers

A policy chooses which equations to evaluate together. Each read of a
peer can use a saved version no newer than the beginning of that step.
The external input stays fixed. Solving the simultaneous equations is
not the same task as simulating this particular update policy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Feedback

open DecisionTree Presentations

structure Schedule where
  active : ℕ → ℕ → Bool
  read : (n : ℕ) → ℕ → ℕ → Fin (n+1)

namespace Schedule

def current (active : ℕ → ℕ → Bool) : Schedule :=
  ⟨active,fun n _ _ => ⟨n,Nat.lt_succ_self _⟩⟩

def synchronous := current (fun _ _ => true)

variable (s : Schedule)

def evolve {A : ℕ → Type*} (F : (∀ i, A i) → ∀ i, A i) (seed : ∀ i, A i) : ℕ → ∀ i, A i
  | 0 => seed
  | n+1 => fun i =>
    if s.active n i then
      F (fun j => evolve F seed (s.read n i j).val j) i
    else evolve F seed n i
termination_by n => n
decreasing_by all_goals first | exact (s.read _ _ _).isLt | omega

def run (N : Tests) (x seed : Stream) : ℕ → Stream := s.evolve (update N x) seed

theorem run_zero (N : Tests) (x seed : Stream) : s.run N x seed 0 = seed := by
  rw [run,evolve]

theorem run_next (N : Tests) (x seed : Stream) (n : ℕ) :
    s.run N x seed (n+1) = fun i => if s.active n i then
      update N x (fun j => s.run N x seed (s.read n i j) j) i
    else s.run N x seed n i := by
  unfold run
  rw [evolve]

def Fair := ∀ i n, ∃ t ≥ n, s.active t i = true

def Fresh := ∀ i j n, ∃ t, ∀ k ≥ t, s.active k i = true → n ≤ (s.read k i j).val

variable {N : Tests} {x y : Stream}

theorem current_round (p : ℕ → ℕ → Bool) (N : Tests) (x y : Stream) (n i : ℕ) :
    (current p).run N x y (n+1) i =
      if p n i then update N x ((current p).run N x y n) i
      else (current p).run N x y n i := by
  rw [run_next]
  rfl

theorem simultaneous (N : Tests) (x y : Stream) (n : ℕ) :
    synchronous.run N x y n = (update N x)^[n] y := by
  induction n with
  | zero => rw [run_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    ext i
    exact current_round _ _ _ _ _ _ |>.trans (ite_eq_left rfl)

theorem sync_fair : synchronous.Fair := fun _ n => ⟨n,le_rfl,rfl⟩

theorem current_fresh (p : ℕ → ℕ → Bool) : (current p).Fresh :=
  fun _ _ n => ⟨n,fun _ le _ => le⟩

theorem fixed (eq : Solves N x y) (n : ℕ) : s.run N x y n = y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [run_zero]
    | succ n =>
      funext i
      have same : (fun j => s.run N x y (s.read n i j).val j) = y :=
        funext fun j => congrFun (ih _ (s.read n i j).isLt) j
      rw [run_next]
      dsimp only
      rw [same,ih n (by omega),show update N x y = y from eq,ite_self]

def Tends {A : ℕ → Type*} (p : ℕ → ∀ i, A i) (limit : ∀ i, A i) :=
  ∀ i, ∃ n, ∀ t ≥ n, p t i = limit i

theorem finite_reads (i : ℕ) (u v : Stream)
    (same : ∀ j < (N i).reach, u j = v j) :
    update N x u i = update N x v i := by
  have paired : depth (2 * (N i).reach) (pair x u) = depth (2 * (N i).reach) (pair x v) :=
    (Reports.pool_prefix_iff Prod.fst Prod.snd (x,u) (x,v) _).mpr
      ⟨rfl,depth_eq_depth_iff.mpr same⟩
  exact (N i).run_eq_of_agree fun k hk => depth_eq_depth_iff.mp paired k (by omega)

/-- Finitely many eventually valid requirements have a common stage. -/
theorem together {P : ℕ → ℕ → Prop} (d : ℕ)
    (each : ∀ i < d, ∃ n, ∀ k ≥ n, P i k) :
    ∃ n, ∀ k ≥ n, ∀ i < d, P i k := by
  induction d with
  | zero => exact ⟨0,fun _ _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ d ih =>
    obtain ⟨a,h⟩ := ih (fun i l => each i (by omega))
    obtain ⟨b,last⟩ := each d (by omega)
    refine ⟨max a b,?_⟩
    intro k le i li
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ li) with earlier|rfl
    · exact h k (by omega) i earlier
    exact last k (by omega)

/-- Answers can have different types. The schedule still fixes the
publication times and the versions read. -/
def Follows {A : ℕ → Type*} (F : (∀ i, A i) → ∀ i, A i) (h : ℕ → ∀ i, A i) :=
  ∀ n i, h (n+1) i = if s.active n i then
    F (fun j => h (s.read n i j) j) i else h n i

theorem follows_evolve {A : ℕ → Type*} (F : (∀ i, A i) → ∀ i, A i) (seed : ∀ i, A i) :
    s.Follows F (s.evolve F seed) := by
  intro n i
  rw [evolve]

theorem follows_iff {A : ℕ → Type*} {F : (∀ i, A i) → ∀ i, A i}
    {h : ℕ → ∀ i, A i} {seed : ∀ i, A i} :
    h 0 = seed ∧ s.Follows F h ↔ h = s.evolve F seed := by
  constructor
  · rintro ⟨start,moves⟩
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [evolve]; exact start
      | succ n =>
        funext i
        have same : (fun j => h (s.read n i j) j) =
            (fun j => s.evolve F seed (s.read n i j) j) :=
          funext fun j => congrFun (ih _ (s.read n i j).isLt) j
        rw [moves, s.follows_evolve, same, ih n (by omega)]
  rintro rfl
  exact ⟨by rw [evolve],s.follows_evolve F seed⟩

theorem follows_run (N : Tests) (x seed : Stream) :
    s.Follows (update N x) (s.run N x seed) := by
  intro n i
  rw [run_next]

/-- The finite set of sufficient reads may depend on the limit itself. -/
theorem limit_fixed {A : ℕ → Type*} {F : (∀ i, A i) → ∀ i, A i}
    {h : ℕ → ∀ i, A i} {limit : ∀ i, A i}
    (live : s.Fair) (fresh : s.Fresh) (moves : s.Follows F h) (settled : Tends h limit)
    (reads : ∀ i, ∃ d : ℕ, ∀ v, (∀ j < d, v j = limit j) → F v i = F limit i) :
    F limit = limit := by
  funext i
  obtain ⟨d,locality⟩ := reads i
  have ready (j : ℕ) : ∃ t, ∀ n ≥ t, s.active n i = true →
      h (s.read n i j) j = limit j := by
    obtain ⟨u,ok⟩ := settled j
    obtain ⟨v,recent⟩ := fresh i j u
    exact ⟨v,fun n le acts => ok _ (recent n le acts)⟩
  obtain ⟨t,ready'⟩ := together (P := fun j n => s.active n i = true →
    h (s.read n i j) j = limit j) d (fun j _ => ready j)
  obtain ⟨k,done⟩ := settled i
  obtain ⟨n,large,active⟩ := live i (max k t)
  have last := done (n+1) (by omega)
  rw [moves,ite_eq_left active] at last
  exact (locality (fun j => h (s.read n i j) j)
    (fun j lt => ready' n (by omega) j lt active)).symm.trans last

theorem limit_solves (live : s.Fair) (fresh : s.Fresh) {seed : Stream}
    (settled : Tends (s.run N x seed) y) : Solves N x y :=
  s.limit_fixed live fresh (s.follows_run N x seed) settled (fun i =>
    ⟨(N i).reach,fun z same => finite_reads i z y same⟩)

namespace Copy

/-- Two agents copy each other. All other coordinates are inactive data
with the constant equation false. -/
def system : Tests
  | 0 => peer 1
  | 1 => peer 0
  | _ => .answer false

def duo (a b : Bool) : Stream
  | 0 => a
  | 1 => b
  | _ => false

theorem swaps (x y : Stream) : update system x y = duo (y 1) (y 0) := by
  funext i
  match i with
  | 0 | 1 => simp [update,reports,system,peer_correct,duo]
  | _ + 2 => rfl

theorem solutions (x y : Stream) :
    Solves system x y ↔ y = duo false false ∨ y = duo true true := by
  constructor
  · intro h
    rw [Solves,swaps] at h
    have e : y 1 = y 0 := congrFun h 0
    rw [← h,e]
    cases y 0 <;> simp
  rintro (rfl|rfl) <;> rw [Solves,swaps] <;> rfl

def alternating (offset : ℕ) := current fun t i => decide (i % 2 = (t + offset) % 2)

theorem fair (offset : ℕ) : (alternating offset).Fair := by
  intro i n
  by_cases same : i % 2 = (n + offset) % 2
  · exact ⟨n,le_rfl,decide_eq_true same⟩
  exact ⟨n+1,by omega,decide_eq_true (by omega)⟩

def initial := duo false true

theorem either_wins (b : Bool) (x : Stream) (k : ℕ) :
    (alternating b.toNat).run system x initial (k+1) = duo (!b) (!b) := by
  induction k with
  | zero =>
    funext i
    rw [alternating,current_round,run_zero,swaps]
    match i with
    | 0 | 1 => cases b <;> rfl
    | _ + 2 => simp [initial,duo]
  | succ k ih =>
    funext i
    unfold alternating at ih ⊢
    rw [current_round,ih,swaps]
    simp [duo]

theorem alternating_answers (x : Stream) (n : ℕ) :
    synchronous.run system x initial (2*n) = initial ∧
    synchronous.run system x initial (2*n+1) = duo true false := by
  have swap (k : ℕ) : synchronous.run system x initial (k+1) =
      duo (synchronous.run system x initial k 1)
        (synchronous.run system x initial k 0) := by
    rw [simultaneous,Function.iterate_succ_apply',← simultaneous,swaps]
  induction n with
  | zero => rw [show 2*0 = 0 by rfl,swap,run_zero]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,swap (2*n+2),swap (2*n+1),ih.2]
    exact ⟨rfl,rfl⟩

theorem does_not_converge (x y : Stream) : ¬ Tends (synchronous.run system x initial) y := by
  intro converges
  obtain ⟨n,h⟩ := converges 0
  have wrong := (h (2*n) (by omega)).trans (h (2*n+1) (by omega)).symm
  rw [(alternating_answers x n).1,(alternating_answers x n).2] at wrong
  exact Bool.false_ne_true wrong

/-- Both solutions are attainable from the very same initial condition,
and every pointwise limit with fresh enough reads is one of them. -/
theorem reachable_limits (x y : Stream) :
    (∃ p : Schedule, p.Fair ∧ p.Fresh ∧ Tends (p.run system x initial) y) ↔
      Solves system x y := by
  refine ⟨fun ⟨p,h,g,v⟩ => limit_solves p h g v,?_⟩
  have reaches (b : Bool) :
      ∃ p : Schedule, p.Fair ∧ p.Fresh ∧ Tends (p.run system x initial) (duo (!b) (!b)) := by
    refine ⟨alternating b.toNat,fair _,current_fresh _,?_⟩
    intro i
    refine ⟨1,?_⟩
    rintro (_|n) h
    · omega
    exact congrFun (either_wins b x n) i
  rw [solutions]
  rintro (rfl|rfl)
  · exact reaches true
  · exact reaches false

/-- All agents run, but their inboxes never refresh. -/
def frozen : Schedule :=
  ⟨fun _ _ => true,fun n _ _ => ⟨0,Nat.zero_lt_succ n⟩⟩

theorem wrong_limit (x : Stream) :
    frozen.Fair ∧ ¬ frozen.Fresh ∧
      Tends (frozen.run system x initial) (duo true false) ∧
      ¬ Solves system x (duo true false) := by
  refine ⟨fun _ n => ⟨n,le_rfl,rfl⟩,?_,?_,?_⟩
  · intro fresh
    obtain ⟨j,h⟩ := fresh 0 1 1
    exact Nat.not_succ_le_zero _ (h j le_rfl rfl)
  · intro i
    refine ⟨1,?_⟩
    rintro (_|n) h
    · omega
    rw [run_next]
    change update system x (frozen.run system x initial 0) i = _
    rw [run_zero,swaps]
    rfl
  · intro e
    rw [Solves,swaps] at e
    exact Bool.false_ne_true (congrFun e 0)

end Copy

end Schedule

end Mettapedia.Logic.Metaphysics.Ultrainfinite.Feedback
