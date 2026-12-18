module

public import Mettapedia.Logic.Metaphysics.ObserverUpdates

/-!
# When the update order can forget every starting guess

Read an update history backwards. An untouched cell keeps its earlier
sources; an update goes to the *version read*, not the present version.
The resulting paths are possible influences across all Boolean rules
with the given dependencies. A single disjunction program realizes all
of them on each locally finite restriction. An individual rule may
ignore an input even when a path exists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Feedback.Schedule

open DecisionTree Presentations

variable (s : Schedule) (r : ℕ → ℕ → Prop)

/-- A possible path back from coordinate `i` at stage `n` to seed bit `k`. -/
def depends : ℕ → ℕ → ℕ → Prop
  | 0 => fun i k => i = k
  | n+1 => fun i k =>
    if s.active n i then
      ∃ j, r j i ∧ depends (s.read n i j).val j k
    else depends n i k
termination_by n => n
decreasing_by all_goals first | exact (s.read _ _ _).isLt | omega

def below (d : ℕ → ℕ) (j i : ℕ) := r j i ∧ j < d i

variable {r} {N : Tests} {x a b : Stream}

/-- A program need only be followed back along paths on which it can read. -/
theorem seed_agreement (ok : Respects r N) (n i : ℕ)
    (same : ∀ k, s.depends r n i k → a k = b k) :
    s.run N x a n i = s.run N x b n i := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      rw [run_zero,run_zero]
      exact same i (by rw [depends])
    | succ n =>
      rw [run_next,run_next]
      rw [depends] at same
      cases active : s.active n i <;> simp only [active, Bool.false_eq_true,
        ↓reduceIte] at same ⊢
      · exact ih n (by omega) i same
      apply ok
      intro j edge
      exact ih _ (s.read n i j).isLt j fun k h => same k ⟨j,edge,h⟩

theorem finite_dependencies (ok : Respects r N) :
    Respects (below r fun i => (N i).reach) N := by
  classical
  intro u y z i agree
  let w : Stream := fun j => if r j i then y j else z j
  refine (ok u y w i (fun j e => by simp [w,e])).trans (finite_reads _ _ _ ?_)
  intro j hj
  by_cases e : r j i
  · simpa only [w, e, ↓reduceIte] using agree j ⟨e,hj⟩
  simp [w,e]

section OrProgram

variable (r) [DecidableRel r] (d : ℕ → ℕ)

def anyBelow (i : ℕ) : ℕ → DecisionTree Bool
  | 0 => .answer false
  | k+1 =>
    if r k i then
      (peer k).bind fun b => if b then .answer true else anyBelow i k
    else anyBelow i k

def propagate (i : ℕ) : DecisionTree Bool := anyBelow r i (d i)

theorem anyBelow_true (x y : Stream) (i n : ℕ) :
    (anyBelow r i n).run (pair x y) = true ↔ ∃ j, (r j i ∧ j < n) ∧ y j = true := by
  induction n with
  | zero => simp [anyBelow,DecisionTree.run]
  | succ n ih =>
    rw [anyBelow]
    by_cases edge : r n i
    · simp only [edge,↓reduceIte,run_bind,peer_correct,inner_pair]
      cases h : y n
      · simp only [Bool.false_eq_true,↓reduceIte,ih]
        refine ⟨fun ⟨j,⟨e,l⟩,v⟩ => ⟨j,⟨e,by omega⟩,v⟩,?_⟩
        rintro ⟨j,⟨e,l⟩,v⟩
        have ne : j ≠ n := by rintro rfl; simp [h] at v
        exact ⟨j,⟨e,by omega⟩,v⟩
      · exact iff_of_true rfl ⟨n,⟨edge,by omega⟩,h⟩
    simp only [edge,↓reduceIte,ih]
    refine ⟨fun ⟨j,⟨e,l⟩,v⟩ => ⟨j,⟨e,by omega⟩,v⟩,?_⟩
    rintro ⟨j,⟨e,l⟩,v⟩
    have ne : j ≠ n := fun eq => edge (eq ▸ e)
    exact ⟨j,⟨e,by omega⟩,v⟩

theorem update_propagate (x y : Stream) (i : ℕ) :
    update (propagate r d) x y i = true ↔ ∃ j, below r d j i ∧ y j = true :=
  anyBelow_true r x y i (d i)

theorem propagate_respects : Respects r (propagate r d) := by
  intro u y z i agree
  apply Bool.eq_iff_iff.mpr
  rw [update_propagate,update_propagate]
  exact ⟨fun ⟨j,e,v⟩ => ⟨j,e,(agree _ e.1).symm.trans v⟩,
    fun ⟨j,e,v⟩ => ⟨j,e,(agree _ e.1).trans v⟩⟩

/-- No overapproximation for the disjunction program. -/
theorem carries (x seed : Stream) (n i : ℕ) :
    s.run (propagate r d) x seed n i = true ↔
      ∃ k, s.depends (below r d) n i k ∧ seed k = true := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => simp [run_zero,depends]
    | succ n =>
      rw [run_next,depends]
      cases active : s.active n i <;> simp only [active, Bool.false_eq_true,
        ↓reduceIte]
      · exact ih n (by omega) i
      rw [update_propagate]
      constructor
      · rintro ⟨j,e,h⟩
        obtain ⟨k,path,yes⟩ := (ih _ (s.read n i j).isLt j).mp h
        exact ⟨k,⟨j,e,path⟩,yes⟩
      rintro ⟨k,⟨j,e,path⟩,yes⟩
      exact ⟨j,e,(ih _ (s.read n i j).isLt j).mpr ⟨k,path,yes⟩⟩

end OrProgram

theorem depends_mono {r q : ℕ → ℕ → Prop} (sub : ∀ j i, r j i → q j i)
    {n i k : ℕ} (p : s.depends r n i k) : s.depends q n i k := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => rw [depends] at p ⊢; exact p
    | succ n =>
      rw [depends] at p ⊢
      split at p
      next active =>
        obtain ⟨j,e,path⟩ := p
        rw [ite_eq_left active]
        exact ⟨j,sub _ _ e,ih _ (s.read n i j).isLt path⟩
      next inactive =>
        rw [ite_eq_right inactive]
        exact ih n (by omega) p

/-- Each particular finite chain of reads requires only a finite bound. -/
theorem path_bound {n i k : ℕ} (p : s.depends r n i k) :
    ∃ b : ℕ, s.depends (below r (fun _ => b)) n i k := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => exact ⟨0,by rw [depends] at p ⊢; exact p⟩
    | succ n =>
      rw [depends] at p
      split at p
      next active =>
        obtain ⟨j,e,path⟩ := p
        obtain ⟨b,h⟩ := ih _ (s.read n i j).isLt path
        refine ⟨max b (j+1),?_⟩
        simp only [depends,ite_eq_left active]
        refine ⟨j,⟨e,by dsimp; omega⟩,s.depends_mono ?_ h⟩
        exact fun _ _ h' => ⟨h'.1,lt_of_lt_of_le h'.2 (le_max_left _ _)⟩
      next inactive =>
        obtain ⟨b,h⟩ := ih n (by omega) p
        exact ⟨b,by simp only [depends,ite_eq_right inactive]; exact h⟩

/-- Exactly the bits one could detect, even if they must be tested
against the all-false baseline with the external input fixed. -/
theorem influence_iff (r : ℕ → ℕ → Prop) (x : Stream) (n i k : ℕ) :
    s.depends r n i k ↔ ∃ N, Respects r N ∧
      s.run N x (fun j => decide (j = k)) n i ≠ s.run N x (fun _ => false) n i := by
  classical
  constructor
  · intro h
    obtain ⟨b,path⟩ := s.path_bound h
    refine ⟨propagate r (fun _ => b),propagate_respects _ _,fun eq => ?_⟩
    have yes := (s.carries r (fun _ => b) x (fun j => decide (j = k)) n i).mpr
      ⟨k,path,by simp⟩
    rw [eq,s.carries] at yes
    simp at yes
  rintro ⟨N,ok,ne⟩
  by_contra fail
  apply ne
  refine s.seed_agreement ok n i ?_
  intro j hp
  have diff : j ≠ k := fun he => fail (he ▸ hp)
  simp [diff]

/-- No one cut-off on the entire infinite dependency graph is assumed.
Each cell of each program has a finite bound on the indices it uses. -/
def Forgets (r : ℕ → ℕ → Prop) : Prop :=
  ∀ (d : ℕ → ℕ) i, ∃ t, ∀ n ≥ t, ∀ k, ¬ s.depends (below r d) n i k

theorem Forgets.sound {s : Schedule} (h : s.Forgets r) (ok : Respects r N) (i : ℕ) :
    ∃ t, ∀ n ≥ t, ∀ x a b, s.run N x a n i = s.run N x b n i := by
  obtain ⟨t,zero⟩ := h (fun j => (N j).reach) i
  exact ⟨t,fun n le _ _ _ =>
    s.seed_agreement (finite_dependencies ok) n i fun k p => (zero n le k p).elim⟩

theorem Forgets.wellFounded {s : Schedule} (h : s.Forgets r) : WellFounded r := by
  by_contra fail
  obtain ⟨T,ok,y,z,ne,both⟩ := obstruction fail
  apply ne
  funext i
  obtain ⟨t,same⟩ := h.sound ok i
  obtain ⟨f,g⟩ := both (fun _ => false)
  simpa only [s.fixed f,s.fixed g] using same t le_rfl (fun _ => false) y z

/-- An equivalence for one *specified* policy. No progress or freshness
axiom is needed. A single forward pass can suffice. -/
theorem forgets_iff (r : ℕ → ℕ → Prop) :
    s.Forgets r ↔ ∀ N, Respects r N → ∀ x, ∃ y, Solves N x y ∧
      ∀ seed, Tends (s.run N x seed) y := by
  classical
  constructor
  · intro h T ok u
    obtain ⟨y,sol,_⟩ := solve h.wellFounded ok u
    refine ⟨y,sol,?_⟩
    intro seed i
    obtain ⟨t,same⟩ := h.sound ok i
    exact ⟨t,fun n le => (same n le u seed y).trans (congrFun (s.fixed sol n) i)⟩
  intro all d i
  let u : Stream := fun _ => false
  let v : Stream := fun _ => true
  obtain ⟨y,_,converge⟩ := all _ (propagate_respects r d) u
  obtain ⟨t,yes⟩ := converge v i
  obtain ⟨k,no⟩ := converge u i
  refine ⟨max t k,?_⟩
  intro n le j path
  have eq := (yes n (by omega)).trans (no n (by omega)).symm
  have value := (s.carries r d u v n i).mpr ⟨j,path,rfl⟩
  rw [eq,s.carries] at value
  simp [u] at value

theorem forgets_of_fair_fresh (live : s.Fair) (fresh : s.Fresh)
    (wf : WellFounded r) : s.Forgets r := by
  intro d i
  induction i using wf.induction with
  | h i ih =>
    let P (j n : ℕ) := s.active n i = true → r j i →
      ∀ k, ¬ s.depends (below r d) (s.read n i j) j k
    have ready (j : ℕ) : ∃ t, ∀ n ≥ t, P j n := by
      by_cases edge : r j i
      · obtain ⟨u,h⟩ := ih j edge
        obtain ⟨t,recent⟩ := fresh i j u
        exact ⟨t,fun n le act _ => h _ (recent n le act)⟩
      exact ⟨0,fun _ _ _ e => (edge e).elim⟩
    obtain ⟨t,valid⟩ := together (P := P) (d i) (fun j _ => ready j)
    obtain ⟨u,late,active⟩ := live i t
    have good (n : ℕ) (large : n ≥ t) (step : s.active n i = true) :
        ∀ k, ¬ s.depends (below r d) (n+1) i k := by
      intro k path
      simp only [depends, step, ↓reduceIte] at path
      obtain ⟨j,⟨e,lt⟩,p⟩ := path
      exact valid n large j lt step e k p
    refine ⟨u+1,?_⟩
    intro n le
    induction n, le using Nat.le_induction with
    | base => exact good u late active
    | succ n le h =>
      by_cases acts : s.active n i = true
      · exact good n (by omega) acts
      simpa only [depends, acts, Bool.false_eq_true, ↓reduceIte] using h

theorem fair_fresh_iff (live : s.Fair) (fresh : s.Fresh) (r : ℕ → ℕ → Prop) :
    (∀ N, Respects r N → ∀ x, ∃ y, Solves N x y ∧
      ∀ seed, Tends (s.run N x seed) y) ↔ WellFounded r :=
  (s.forgets_iff r).symm.trans ⟨Forgets.wellFounded,s.forgets_of_fair_fresh live fresh⟩

/-- A schedule can settle every finite question without one global
cut-off. The stage is independent of the external input and seed. -/
theorem Forgets.query {s : Schedule} (h : s.Forgets r) (ok : Respects r N)
    {A : Type} (q : DecisionTree A) :
    ∃ t, ∀ n ≥ t, ∀ x seed y, Solves N x y →
      q.run (pair x (s.run N x seed n)) = q.run (pair x y) := by
  obtain ⟨t,same⟩ := together (P := fun i n => ∀ x a b, s.run N x a n i =
    s.run N x b n i) q.reach (fun i _ => h.sound ok i)
  refine ⟨t,?_⟩
  intro n le u seed y sol
  have paired : depth (2 * q.reach) (pair u (s.run N u seed n)) =
      depth (2 * q.reach) (pair u y) :=
    (Reports.pool_prefix_iff Prod.fst Prod.snd (u,s.run N u seed n) (u,y) _).mpr
      ⟨rfl,depth_eq_depth_iff.mpr fun j lt =>
        (same n le j lt u seed y).trans (congrFun (s.fixed sol n) j)⟩
  exact q.run_eq_of_agree fun k hk => depth_eq_depth_iff.mp paired k (by omega)

namespace Once

/-- Compute coordinate n at step n, reading only already computed cells. -/
def forward := current fun n i => decide (i = n)

theorem not_fair : ¬ forward.Fair := by
  intro h
  obtain ⟨t,le,acts⟩ := h 0 1
  have : 0 = t := of_decide_eq_true acts
  omega

theorem sufficient : forward.Forgets (· < ·) := by
  intro d i
  suffices ∀ n, i < n → ∀ k, ¬ forward.depends (below (· < ·) d) n i k from
    ⟨i+1,fun n le => this n le⟩
  intro n
  induction n generalizing i with
  | zero => intro lt; omega
  | succ n ih =>
    intro lt k path
    rw [depends] at path
    split at path
    next =>
      obtain ⟨j,⟨e,_⟩,p⟩ := path
      exact ih j (by omega) k p
    next no =>
      have : i ≠ n := fun he => no (decide_eq_true he)
      exact ih i (by omega) k path

/-- The diagonal cell has not yet been updated. Each finite question
eventually settles, although no stage settles the entire infinite vector. -/
theorem unfinished (N : Tests) (x seed : Stream) (n i : ℕ) (le : n ≤ i) :
    forward.run N x seed n i = seed i := by
  induction n with
  | zero => rw [run_zero]
  | succ n ih =>
    have ne : i ≠ n := by omega
    rw [forward,current_round]
    simpa only [forward,ne,decide_false,Bool.false_eq_true,↓reduceIte] using ih (by omega)

theorem no_uniform_stage (x : Stream) (n : ℕ) :
    forward.run Latch.system x (fun _ => false) n ≠ forward.run Latch.system x (fun _ => true) n := by
  intro h
  have wrong := congrFun h n
  rw [unfinished _ _ _ _ _ le_rfl,unfinished _ _ _ _ _ le_rfl] at wrong
  exact Bool.false_ne_true wrong

end Once

end Mettapedia.Logic.Metaphysics.Ultrainfinite.Feedback.Schedule
