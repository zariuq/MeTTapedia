module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# What a coalition can guarantee

`HabitCircles` treats people who lead while all others keep their habits.  Here the others may do whatever is open to
them.  People act at the same time; each has some acts to choose from, and waiting may be one of them (`Arena`).  So in
every state something can happen, and nobody knows what the others do in the same round.

* `Forces G C T s`: from the state `s` the coalition `C` can bring about a state in `T`, whatever the others do.  This is
  a least fixed point.  It fails exactly if the others can keep the coalition in a region without `T`
  (`not_forces_iff`), a greatest fixed point.
* `ForcesAgain G C T s`: the coalition can come back to `T` again and again: a greatest fixed point over a least one.
* If there are finitely many states, both hold exactly if there is a strategy that ensures it
  (`forces_iff_exists_strategy`, `forcesAgain_iff_exists_strategy`).  It needs no memory (`exists_memoryless`,
  `exists_memoryless_again`), and memory would not help.
* More members can guarantee more (`Forces.mono`).  More acts for the others can take guarantees away
  (`Forces.of_fewer_acts`): what makes a group stronger can make one of its members less free.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Cybernetics.Guarantees

open Set Filter

universe u v w

variable {I : Type u} {State : Type v}

/-- In every state each person chooses an act, all at the same time, and these acts lead to the next state. -/
structure Arena (I : Type u) (State : Type v) where
  Act : I → State → Type w
  some : ∀ i s, Nonempty (Act i s)
  next : ∀ s, (∀ i, Act i s) → State

namespace Arena

variable (G : Arena.{u, v, w} I State) (C : Set I)

/-- What can come out if the members of the coalition act as in `a` and the others as they like. -/
def outcomes (s : State) (a : ∀ i, G.Act i s) : Set State := {t | ∃ b, (∀ i ∈ C, b i = a i) ∧ G.next s b = t}

/-- The states from which the coalition can get into `X` in one round, whatever the others do. -/
def can (X : Set State) : Set State := {s | ∃ a, G.outcomes C s a ⊆ X}

/-- **What a coalition can bring about**, whatever the others do. -/
inductive Forces (T : Set State) : State → Prop
  | here {s} : s ∈ T → Forces T s
  | step {s} (a : ∀ i, G.Act i s) : (∀ t ∈ G.outcomes C s a, Forces T t) → Forces T s

/-- **What a coalition can bring about again and again**: there is a region from which it can always force a state of
`T` from which it can stay in the region. -/
def ForcesAgain (T : Set State) (s : State) : Prop := ∃ Y : Set State, s ∈ Y ∧ ∀ y ∈ Y, G.Forces C (T ∩ G.can C Y) y

variable {G C} {D : Set I} {T T' X X' : Set State} {s : State}

theorem outcomes_nonempty (a : ∀ i, G.Act i s) : (G.outcomes C s a).Nonempty := ⟨_, a, fun _ _ => rfl, rfl⟩

theorem outcomes_anti (sub : C ⊆ D) (a : ∀ i, G.Act i s) : G.outcomes D s a ⊆ G.outcomes C s a :=
  fun _ ⟨b, same, here⟩ => ⟨b, fun i inside => same i (sub inside), here⟩

theorem can_mono (sub : X ⊆ X') : G.can C X ⊆ G.can C X' := fun _ ⟨a, all⟩ => ⟨a, all.trans sub⟩

theorem can_mono_coalition (sub : C ⊆ D) : G.can C X ⊆ G.can D X :=
  fun _ ⟨a, all⟩ => ⟨a, (outcomes_anti sub a).trans all⟩

/-- **More members can guarantee more.** -/
theorem Forces.mono (sub : C ⊆ D) (more : T ⊆ T') (forces : G.Forces C T s) : G.Forces D T' s := by
  induction forces with
  | here inside => exact .here (more inside)
  | step a _ ih => exact .step a fun t out => ih t (outcomes_anti sub a out)

/-- To force something from which one can force the goal is to force the goal. -/
theorem Forces.trans (forces : G.Forces C T s) (further : ∀ t ∈ T, G.Forces C T' t) : G.Forces C T' s := by
  induction forces with
  | here inside => exact further _ inside
  | step a _ ih => exact .step a ih

theorem forces_iff_step : G.Forces C T s ↔ s ∈ T ∨ s ∈ G.can C {t | G.Forces C T t} := by
  constructor
  · rintro (inside | ⟨a, all⟩)
    · exact Or.inl inside
    · exact Or.inr ⟨a, all⟩
  · rintro (inside | ⟨a, all⟩)
    · exact .here inside
    · exact .step a all

/-- **A guarantee fails exactly if the others can keep the coalition in a region without the goal.** -/
theorem not_forces_iff : ¬ G.Forces C T s ↔
    ∃ K : Set State, s ∈ K ∧ Disjoint K T ∧ ∀ k ∈ K, ∀ a, (G.outcomes C k a ∩ K).Nonempty := by
  constructor
  · intro none
    refine ⟨{t | ¬ G.Forces C T t}, none, Set.disjoint_left.mpr fun t no inside => no (.here inside), fun k no a => ?_⟩
    by_contra empty
    refine no (.step a fun t out => ?_)
    by_contra failed
    exact empty ⟨t, out, failed⟩
  · rintro ⟨K, inside, disjoint, kept⟩ forces
    induction forces with
    | here goal => exact Set.disjoint_left.mp disjoint inside goal
    | step a _ ih =>
      obtain ⟨t, out, still⟩ := kept _ inside a
      exact ih t out still

/-- What a coalition can bring about again and again, it can bring about. -/
theorem ForcesAgain.forces (again : G.ForcesAgain C T s) : G.Forces C T s := by
  obtain ⟨Y, inside, all⟩ := again
  exact (all s inside).mono Subset.rfl inter_subset_left

/-- The largest region from which a coalition can come back again and again is one. -/
theorem ForcesAgain.region (again : G.ForcesAgain C T s) :
    G.Forces C (T ∩ G.can C {t | G.ForcesAgain C T t}) s := by
  obtain ⟨Y, inside, all⟩ := again
  exact (all s inside).mono Subset.rfl (inter_subset_inter_right _ (can_mono fun y member => ⟨Y, member, all⟩))

/-! ## Strategies -/

/-- A strategy of a coalition may depend on all states so far, the present one last; only the acts of the members
count. -/
abbrev Strategy (G : Arena.{u, v, w} I State) : Type (max u v w) := List State → ∀ s, ∀ i, G.Act i s

/-- A sequence of states that can come out of a strategy. -/
structure IsPlay (G : Arena.{u, v, w} I State) (C : Set I) (σ : G.Strategy) (s : State) (p : ℕ → State) : Prop where
  start : p 0 = s
  follows : ∀ n, p (n + 1) ∈ G.outcomes C (p n) (σ ((List.range (n + 1)).map p) (p n))

/-- **A guarantee is a guarantee against every play.**  If some strategy, with any memory, reaches the goal in all its
plays, the goal can be forced. -/
theorem forces_of_strategy {σ : G.Strategy} (wins : ∀ p, G.IsPlay C σ s p → ∃ n, p n ∈ T) : G.Forces C T s := by
  classical
  by_contra none
  -- the others answer so that the goal can never be forced
  have answer (t : State) (no : ¬ G.Forces C T t) (a : ∀ i, G.Act i t) : ∃ t' ∈ G.outcomes C t a, ¬ G.Forces C T t' := by
    by_contra all
    push Not at all
    exact no (.step a all)
  let Bad := {t : State // ¬ G.Forces C T t}
  let turn (h : List State) (t : Bad) : Bad :=
    ⟨(answer t.1 t.2 (σ h t.1)).choose, (answer t.1 t.2 (σ h t.1)).choose_spec.2⟩
  -- the history and the present state
  let run : ℕ → List State × Bad := fun n => n.rec ([s], ⟨s, none⟩) fun _ now =>
    (now.1 ++ [(turn now.1 now.2).1], turn now.1 now.2)
  let p (n : ℕ) : State := (run n).2.1
  have record (n : ℕ) : (run n).1 = (List.range (n + 1)).map p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  obtain ⟨n, goal⟩ := wins p ⟨rfl, fun n => by
    rw [← record n]
    exact (answer _ (run n).2.2 _).choose_spec.1⟩
  exact (run n).2.2 (.here goal)

/-- The states from which the goal can be forced within `n` rounds. -/
def within (G : Arena.{u, v, w} I State) (C : Set I) (T : Set State) : ℕ → Set State
  | 0 => T
  | n + 1 => within G C T n ∪ G.can C (within G C T n)

theorem within_mono {m n : ℕ} (le : m ≤ n) : G.within C T m ⊆ G.within C T n := by
  induction n, le using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact ih.trans subset_union_left

theorem forces_of_within {n : ℕ} : ∀ {s}, s ∈ G.within C T n → G.Forces C T s := by
  induction n with
  | zero => exact fun inside => .here inside
  | succ n ih =>
    rintro s (old | ⟨a, all⟩)
    · exact ih old
    · exact .step a fun t out => ih (all out)

/-- If there are finitely many states, there is a bound for the number of rounds. -/
theorem Forces.exists_within [Finite State] (forces : G.Forces C T s) : ∃ n, s ∈ G.within C T n := by
  classical
  have := Fintype.ofFinite State
  induction forces with
  | here inside => exact ⟨0, inside⟩
  | @step s a _ ih =>
    choose! n inside using ih
    exact ⟨Finset.univ.sup n + 1, Or.inr ⟨a, fun t out => within_mono (Finset.le_sup (Finset.mem_univ t)) (inside t out)⟩⟩

/-- **Who can force a goal can do it without memory.** -/
theorem exists_memoryless [Finite State] (G : Arena.{u, v, w} I State) (C : Set I) (T : Set State) :
    ∃ act : ∀ s, ∀ i, G.Act i s,
      (∀ p : ℕ → State, G.Forces C T (p 0) → (∀ n, p (n + 1) ∈ G.outcomes C (p n) (act (p n))) → ∃ n, p n ∈ T) ∧
        ∀ s, G.Forces C T s → s ∉ T → G.outcomes C s (act s) ⊆ {t | G.Forces C T t} := by
  classical
  -- get one round closer
  have closer (s : State) : ∃ a : ∀ i, G.Act i s, ∀ n, s ∈ G.within C T (n + 1) → s ∉ G.within C T n →
      G.outcomes C s a ⊆ G.within C T n := by
    by_cases some : ∃ n, s ∈ G.within C T (n + 1) ∧ s ∉ G.within C T n
    · obtain ⟨n, inside, new⟩ := some
      obtain ⟨a, all⟩ := inside.resolve_left new
      refine ⟨a, fun m inside' new' => ?_⟩
      have : m = n := by
        rcases lt_trichotomy m n with less | same | more
        · exact absurd (within_mono less inside') new
        · exact same
        · exact absurd (within_mono more inside) new'
      exact this ▸ all
    · exact ⟨fun i => (G.some i s).some, fun n inside new => absurd ⟨n, inside, new⟩ some⟩
  choose act good using closer
  refine ⟨act, fun p forces follows => ?_, fun s forces new t out => ?_⟩
  swap
  · -- somewhere the goal comes one round nearer
    obtain ⟨n, inside⟩ := forces.exists_within
    induction n with
    | zero => exact absurd inside new
    | succ n ih =>
      by_cases old : s ∈ G.within C T n
      · exact ih old
      · exact forces_of_within (good s n inside old out)
  obtain ⟨n, inside⟩ := forces.exists_within
  -- after each round the goal is one round nearer
  have near (k : ℕ) : ∀ m, p m ∈ G.within C T k → ∃ n, p n ∈ T := by
    induction k with
    | zero => exact fun m goal => ⟨m, goal⟩
    | succ k ih =>
      intro m inside
      by_cases old : p m ∈ G.within C T k
      · exact ih m old
      · exact ih (m + 1) (good (p m) k inside old (follows m))
  exact near n 0 inside

/-- **To force a goal is to have a strategy that reaches it in every play**, with memory or without. -/
theorem forces_iff_exists_strategy [Finite State] :
    G.Forces C T s ↔ ∃ σ : G.Strategy, ∀ p, G.IsPlay C σ s p → ∃ n, p n ∈ T := by
  constructor
  · intro forces
    obtain ⟨act, wins, _⟩ := exists_memoryless G C T
    exact ⟨fun _ => act, fun p play => wins p (play.start ▸ forces) play.follows⟩
  · exact fun ⟨_, wins⟩ => forces_of_strategy wins

/-- From where a coalition can force the goal and stay in the region, it can come back again and again. -/
theorem forcesAgain_of_forces (forces : G.Forces C (T ∩ G.can C {t | G.ForcesAgain C T t}) s) : G.ForcesAgain C T s := by
  have sub : {t | G.ForcesAgain C T t} ⊆ {t | G.Forces C (T ∩ G.can C {t | G.ForcesAgain C T t}) t} :=
    fun _ again => ForcesAgain.region again
  exact ⟨{t | G.Forces C (T ∩ G.can C {t | G.ForcesAgain C T t}) t}, forces,
    fun y member => Forces.mono Subset.rfl (inter_subset_inter_right _ (can_mono sub)) member⟩

/-- The strategy that remains after some history. -/
def Strategy.after (σ : G.Strategy) (before : List State) : G.Strategy := fun h => σ (before ++ h)

/-- Every strategy has plays: somebody can always act. -/
theorem exists_play (σ : G.Strategy) (s : State) : ∃ p, G.IsPlay C σ s p := by
  let run : ℕ → List State × State := fun n => n.rec ([s], s) fun _ now =>
    let t := (outcomes_nonempty (C := C) (σ now.1 now.2)).some
    (now.1 ++ [t], t)
  let p (n : ℕ) : State := (run n).2
  have record (n : ℕ) : (run n).1 = (List.range (n + 1)).map p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  refine ⟨p, rfl, fun n => ?_⟩
  rw [← record n]
  exact (outcomes_nonempty (C := C) (σ (run n).1 (run n).2)).some_mem

/-- One play up to stage `n`, and after that another one, which begins with something that can come out then. -/
theorem IsPlay.append {σ : G.Strategy} {p q : ℕ → State} (play : G.IsPlay C σ s p) (n : ℕ)
    (next : q 0 ∈ G.outcomes C (p n) (σ ((List.range (n + 1)).map p) (p n)))
    (rest : G.IsPlay C (Strategy.after σ ((List.range (n + 1)).map p)) (q 0) q) :
    G.IsPlay C σ s fun k => if k ≤ n then p k else q (k - (n + 1)) := by
  set r : ℕ → State := fun k => if k ≤ n then p k else q (k - (n + 1))
  have early {k : ℕ} (le : k ≤ n) : r k = p k := ite_eq_left le
  have late (k : ℕ) : r (n + 1 + k) = q k := by
    change (if n + 1 + k ≤ n then _ else _) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have first {k : ℕ} (le : k ≤ n) : (List.range (k + 1)).map r = (List.range (k + 1)).map p :=
    List.map_congr_left fun j member => early (by have := List.mem_range.mp member; omega)
  refine ⟨(early (Nat.zero_le n)).trans play.start, fun k => ?_⟩
  rcases lt_trichotomy k n with less | rfl | more
  · rw [early less, early less.le, first less.le]
    exact play.follows k
  · have shift := late 0
    rw [add_zero] at shift
    rw [shift, early le_rfl, first le_rfl]
    exact next
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt more)
    have history : (List.range (n + 1 + k + 1)).map r = (List.range (n + 1)).map p ++ (List.range (k + 1)).map q := by
      rw [Nat.add_assoc, List.range_add, List.map_append, first le_rfl, List.map_map]
      congr 1
      exact List.map_congr_left fun j _ => late j
    change r (n + 1 + (k + 1)) ∈
      G.outcomes C (r (n + 1 + k)) (σ ((List.range (n + 1 + k + 1)).map r) (r (n + 1 + k)))
    rw [history, late, late]
    exact rest.follows k

/-- **Who can come back to a goal again and again can do it without memory.** -/
theorem exists_memoryless_again [Finite State] (G : Arena.{u, v, w} I State) (C : Set I) (T : Set State) :
    ∃ act : ∀ s, ∀ i, G.Act i s, ∀ p : ℕ → State, G.ForcesAgain C T (p 0) →
      (∀ n, p (n + 1) ∈ G.outcomes C (p n) (act (p n))) → ∃ᶠ n in atTop, p n ∈ T := by
  classical
  let W : Set State := {t | G.ForcesAgain C T t}
  let Good : Set State := T ∩ G.can C W
  obtain ⟨act, wins, nearer⟩ := exists_memoryless G C Good
  -- at a good state stay in the region, otherwise go to the next good state
  let act' (t : State) : ∀ i, G.Act i t := if good : t ∈ Good then good.2.choose else act t
  refine ⟨act', fun p again follows => ?_⟩
  have region (n : ℕ) : p n ∈ W := by
    induction n with
    | zero => exact again
    | succ n ih =>
      have next := follows n
      by_cases good : p n ∈ Good
      · rw [show act' (p n) = good.2.choose from dite_eq_left good] at next
        exact good.2.choose_spec next
      · rw [show act' (p n) = act (p n) from dite_eq_right good] at next
        exact forcesAgain_of_forces (nearer _ (ForcesAgain.region ih) good next)
  refine frequently_atTop.mpr fun n => ?_
  by_contra never
  push Not at never
  have bad (k : ℕ) : p (n + k) ∉ Good := fun good => never (n + k) (Nat.le_add_right n k) good.1
  obtain ⟨k, good⟩ := wins (fun k => p (n + k)) (region n).region fun k => by
    have next := follows (n + k)
    rwa [show act' (p (n + k)) = act (p (n + k)) from dite_eq_right (bad k)] at next
  exact bad k good

/-- **To force a goal again and again is to have a strategy that comes back to it in every play**, with memory or
without. -/
theorem forcesAgain_iff_exists_strategy [Finite State] :
    G.ForcesAgain C T s ↔ ∃ σ : G.Strategy, ∀ p, G.IsPlay C σ s p → ∃ᶠ n in atTop, p n ∈ T := by
  classical
  constructor
  · intro again
    obtain ⟨act, wins⟩ := exists_memoryless_again G C T
    exact ⟨fun _ => act, fun p play => wins p (play.start ▸ again) play.follows⟩
  · rintro ⟨σ, wins⟩
    -- the states that occur in some play of the strategy
    let R : Set State := {t | ∃ p n, G.IsPlay C σ s p ∧ p n = t}
    have stays {p : ℕ → State} (play : G.IsPlay C σ s p) (n : ℕ) : p n ∈ G.can C R := by
      refine ⟨σ ((List.range (n + 1)).map p) (p n), fun t out => ?_⟩
      obtain ⟨q, rest⟩ := exists_play (C := C) (Strategy.after σ ((List.range (n + 1)).map p)) t
      have start := rest.start
      subst start
      exact ⟨_, n + 1, play.append n out rest, by simp⟩
    obtain ⟨p₀, play₀⟩ := exists_play (C := C) σ s
    refine ⟨R, ⟨p₀, 0, play₀, play₀.start⟩, ?_⟩
    rintro _ ⟨p, n, play, rfl⟩
    -- go on with the strategy from this history
    cases n with
    | zero =>
      refine forces_of_strategy (σ := σ) fun q playq => ?_
      rw [play.start] at playq
      obtain ⟨k, goal⟩ := (wins q playq).exists
      exact ⟨k, goal, stays playq k⟩
    | succ n =>
      refine forces_of_strategy (σ := Strategy.after σ ((List.range (n + 1)).map p)) fun q playq => ?_
      have whole := play.append (q := q) n (by rw [playq.start]; exact play.follows n) (by rw [playq.start]; exact playq)
      obtain ⟨k, le, goal⟩ := (frequently_atTop.mp (wins _ whole)) (n + 1)
      have same : (if k ≤ n then p k else q (k - (n + 1))) = q (k - (n + 1)) := ite_eq_right (by omega)
      refine ⟨k - (n + 1), same ▸ goal, ?_⟩
      have := stays whole k
      change (if k ≤ n then p k else q (k - (n + 1))) ∈ _ at this
      rwa [same] at this

/-! ## Comparing what is open to people -/

/-- What a coalition can guarantee in a state: all goals that it can force. -/
def power (G : Arena.{u, v, w} I State) (C : Set I) (s : State) : Set (Set State) := {T | G.Forces C T s}

theorem power_mono (sub : C ⊆ D) : G.power C s ⊆ G.power D s := fun _ forces => forces.mono sub Subset.rfl

/-- **What the others gain a coalition can lose.**  Let two arenas have the same states, let the members of the coalition
have at least the acts `lift` in the second one, and let everything that the others can do there answer to something
that they can do in the first one.  Then what the coalition can force in the first arena it can force in the second one.
Read the other way: new acts for the others never add a guarantee, and new acts for the members never take one
away. -/
theorem Forces.of_fewer_acts {G' : Arena.{u, v, w} I State} (lift : ∀ i ∈ C, ∀ s, G.Act i s → G'.Act i s)
    (answers : ∀ (s : State) (a : ∀ i, G.Act i s) (b' : ∀ i, G'.Act i s), (∀ i (inside : i ∈ C), b' i = lift i inside s (a i)) →
      ∃ b : ∀ i, G.Act i s, (∀ i ∈ C, b i = a i) ∧ G.next s b = G'.next s b') (forces : G.Forces C T s) :
    G'.Forces C T s := by
  classical
  induction forces with
  | here inside => exact .here inside
  | @step s a _ ih =>
    refine .step (fun i => if inside : i ∈ C then lift i inside s (a i) else (G'.some i s).some) fun t out => ?_
    obtain ⟨b', same, rfl⟩ := out
    obtain ⟨b, agree, here⟩ := answers s a b' fun i inside => (same i inside).trans (dite_eq_left inside)
    exact ih _ ⟨b, agree, here⟩

end Arena

/-! ## What has to be told -/

section Telling

variable {Hidden : Type u} {Act : Type v} {n M k : ℕ}

/-- **How much truth is enough.**  Something is hidden, and different acts are right in different cases.  Somebody who
knows it may tell one of `M` messages to somebody who acts and knows nothing else.  They can agree on messages that
always lead to a right act exactly if `M` acts cover all cases. -/
theorem telling_suffices_iff (right : Hidden → Set Act) [Nonempty Act] :
    (∃ (tell : Hidden → Fin M) (act : Fin M → Act), ∀ h, act (tell h) ∈ right h) ↔
      ∃ act : Fin M → Act, ∀ h, ∃ message, act message ∈ right h := by
  constructor
  · exact fun ⟨tell, act, all⟩ => ⟨act, fun h => ⟨tell h, all h⟩⟩
  · rintro ⟨act, cover⟩
    choose tell all using cover
    exact ⟨tell, act, all⟩

/-- **Telling or trying.**  One of `n` doors is the right one.  Who knows it may tell one of `M` messages, and who looks
for it may try `k` doors.  Together they can always find it exactly if `n ≤ M * k`. -/
theorem doors_iff (some : 0 < n) :
    (∃ (tell : Fin n → Fin M) (try_ : Fin M → Fin k → Fin n), ∀ door, ∃ turn, try_ (tell door) turn = door) ↔
      n ≤ M * k := by
  constructor
  · rintro ⟨tell, try_, found⟩
    have onto : Function.Surjective fun x : Fin M × Fin k => try_ x.1 x.2 := fun door =>
      (found door).elim fun turn here => ⟨(tell door, turn), here⟩
    simpa using Fintype.card_le_of_surjective _ onto
  · intro enough
    have positive : 0 < k := Nat.pos_of_ne_zero fun zero => by simp [zero] at enough; omega
    have small (door : Fin n) : (door : ℕ) / k < M := by
      rw [Nat.div_lt_iff_lt_mul positive]
      exact door.isLt.trans_le enough
    refine ⟨fun door => ⟨door / k, small door⟩,
      fun message turn => if less : message * k + turn < n then ⟨message * k + turn, less⟩ else ⟨0, some⟩, fun door => ?_⟩
    refine ⟨⟨door % k, Nat.mod_lt _ positive⟩, ?_⟩
    have same : (door : ℕ) / k * k + door % k = door := Nat.div_add_mod' _ _
    simp only [same, door.isLt, dite_true]

end Telling

end Mettapedia.Cybernetics.Guarantees
