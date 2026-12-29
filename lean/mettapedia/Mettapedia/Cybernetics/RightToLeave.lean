module

public import Mettapedia.Cybernetics.Guarantees
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The right to leave

A bond is a state in which somebody is with others.  To leave is to come to a state in which one is out.  "One can
leave" may mean several things, and each of them is less than the next one.

* **Possible**: all together can bring it about (`CanPart`).
* **Guaranteed**: one person can bring it about, whatever the others do (`CanLeave`).  This is what a right to leave
  is.  If the others have to agree, it is not guaranteed (`by_consent`).
* **Affordable**: one person can bring it about with what it has (`CanAffordToLeave`).

Whether somebody *wants* to leave is another question, and so is whether it would be good for all of them
(`wanting_is_another_question`): none of these follows from the others.

* **What is seen does not show it** (`same_history_other_freedom`): two bonds in which everybody stays look the same for
  ever, and in one of them nobody could leave.
* **A stronger group can make its members less free** (`holding_takes_the_right`): one new act of the other person takes
  the guarantee away.
* **Growing together** (`practice_opens`): a bond in which more is open to each person after every round, also after
  leaving, and everybody can leave at any time.  **Draining** (`drain_traps`): a bond that nobody can leave alone, and
  in which every round takes something from both.

**When to leave.**  Let staying be worth `u` in every round, let being out be worth `v`, let leaving cost `c`, and let
the future count `δ < 1` per round.  If nothing changes, the best is to leave now or never (`now_or_never`).  To leave
roughly now or gracefully later is a real choice (`rough_or_graceful`), and if costs fall or something can still be
learned, it can be best to wait (`waiting_for_a_better_moment`, `waiting_to_learn`).  What is spent already does not
matter (`sunk_costs_cancel`), what would be lost by leaving does.

**Who can leave can be trusted to be treated well.**  If a partner who is betrayed leaves, honesty pays exactly if the
future counts enough (`honesty_pays_iff`).  If the partner cannot leave, betrayal always pays
(`betrayal_pays_if_locked`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Cybernetics.Guarantees

open Set

universe u v w

namespace Arena

/-! ## Three meanings of "can leave" -/

section Meanings

variable {I : Type u} {State : Type v} (G : Arena.{u, v, w} I State) (out : I → Set State)

/-- All together can bring it about that `i` is out. -/
def CanPart (i : I) (s : State) : Prop := G.Forces univ (out i) s

/-- `i` can bring it about alone, whatever the others do. -/
def CanLeave (i : I) (s : State) : Prop := G.Forces {i} (out i) s

/-- `i` can bring it about alone, whatever the others do, and pay for all own acts with `b`. -/
inductive CanAffordToLeave (i : I) (price : ∀ s, G.Act i s → ℕ) : ℕ → State → Prop
  | here {b s} : s ∈ out i → CanAffordToLeave i price b s
  | step {b s} (a : ∀ j, G.Act j s) : price s (a i) ≤ b →
      (∀ t ∈ G.outcomes {i} s a, CanAffordToLeave i price (b - price s (a i)) t) → CanAffordToLeave i price b s

variable {G out}

theorem CanLeave.canPart {i : I} {s : State} (can : G.CanLeave out i s) : G.CanPart out i s :=
  can.mono (subset_univ _) Subset.rfl

theorem CanAffordToLeave.canLeave {i : I} {price : ∀ s, G.Act i s → ℕ} {b : ℕ} {s : State}
    (can : G.CanAffordToLeave out i price b s) : G.CanLeave out i s := by
  induction can with
  | here inside => exact .here inside
  | step a _ _ ih => exact .step a ih

end Meanings

/-! ## Bonds of two people -/

section Bonds

/-- Two people are together, or they have parted. -/
inductive Bond
  | together
  | apart
  deriving DecidableEq

/-- In every round each stays or goes. -/
inductive Move
  | stay
  | go
  deriving DecidableEq

instance : Nonempty Move := ⟨.stay⟩

/-- Both are out when the bond is over. -/
def parted (_ : Bool) : Set Bond := {.apart}

/-- **A free bond**: if one of the two goes, it is over. -/
def free : Arena Bool Bond where
  Act _ _ := Move
  some _ _ := inferInstance
  next s a := if s = .apart ∨ a false = .go ∨ a true = .go then .apart else .together

/-- **A bond that ends only by consent**: it is over if both go in the same round. -/
def byConsent : Arena Bool Bond where
  Act _ _ := Move
  some _ _ := inferInstance
  next s a := if s = .apart ∨ (a false = .go ∧ a true = .go) then .apart else .together

theorem canLeave_free (i : Bool) (s : Bond) : free.CanLeave parted i s := by
  refine .step (fun _ => Move.go) fun t ⟨b, same, here⟩ => .here ?_
  have mine : b i = .go := same i rfl
  rw [← here]
  cases i <;> simp [free, parted, mine]

/-- **A right that needs the agreement of the other one is no guarantee.** -/
theorem by_consent (i : Bool) : byConsent.CanPart parted i .together ∧ ¬ byConsent.CanLeave parted i .together := by
  constructor
  · refine .step (fun _ => Move.go) fun t ⟨b, same, here⟩ => .here ?_
    rw [← here]
    simp [byConsent, parted, same false (mem_univ _), same true (mem_univ _)]
  · refine not_forces_iff.mpr ⟨{.together}, rfl, by simp [parted], ?_⟩
    rintro _ rfl a
    refine ⟨.together, ⟨fun j => if j = i then a j else Move.stay, fun j member => ite_eq_left (mem_singleton_iff.mp member),
      ?_⟩, rfl⟩
    cases i <;> simp [byConsent]

/-- What happens if both always stay. -/
def staying (G : Arena Bool Bond) (stay : ∀ i s, G.Act i s) : ℕ → Bond
  | 0 => .together
  | n + 1 => G.next (staying G stay n) fun i => stay i _

/-- **What is seen does not show whether one could leave.**  As long as both stay, the free bond and the bond by consent
look the same in every round.  In one of them each could have left at any time, in the other one nobody could. -/
theorem same_history_other_freedom : (∀ n, staying free (fun _ _ => Move.stay) n = staying byConsent (fun _ _ => Move.stay) n) ∧
    (∀ i n, free.CanLeave parted i (staying free (fun _ _ => Move.stay) n)) ∧
      ∀ i n, ¬ byConsent.CanLeave parted i (staying byConsent (fun _ _ => Move.stay) n) := by
  have goOn : (∀ s, s = .together → free.next s (fun _ => Move.stay) = .together) ∧
      ∀ s, s = .together → byConsent.next s (fun _ => Move.stay) = .together := by
    constructor <;> (rintro _ rfl; rfl)
  have one (n : ℕ) : staying free (fun _ _ => Move.stay) n = .together := by
    induction n with
    | zero => rfl
    | succ n ih => exact goOn.1 _ ih
  have two (n : ℕ) : staying byConsent (fun _ _ => Move.stay) n = .together := by
    induction n with
    | zero => rfl
    | succ n ih => exact goOn.2 _ ih
  refine ⟨fun n => (one n).trans (two n).symm, fun i n => canLeave_free i _, fun i n => ?_⟩
  rw [two]
  exact (by_consent i).2

/-- To hold somebody is a new act of the other one. -/
inductive Grip
  | stay
  | go
  | hold
  deriving DecidableEq

instance : Nonempty Grip := ⟨.stay⟩

/-- The free bond, but the second person can also hold the first one. -/
def holding : Arena Bool Bond where
  Act _ _ := Grip
  some _ _ := inferInstance
  next s a := if s = .apart ∨ (a false = .go ∧ a true ≠ .hold) ∨ a true = .go then .apart else .together

/-- **What makes the other one stronger can take a right away.**  Everything that could be done in the free bond can
still be done, and yet the first person cannot leave any more. -/
theorem holding_takes_the_right : free.CanLeave parted false .together ∧ ¬ holding.CanLeave parted false .together ∧
    ∃ lift : Move → Grip, Function.Injective lift ∧ ∀ s a, holding.next s (fun i => lift (a i)) = free.next s a := by
  refine ⟨canLeave_free _ _, ?_, fun m => match m with | .stay => .stay | .go => .go, ?_, ?_⟩
  · refine not_forces_iff.mpr ⟨{.together}, rfl, by simp [parted], ?_⟩
    rintro _ rfl a
    refine ⟨.together, ⟨fun j => if j = false then a j else Grip.hold,
      fun j member => ite_eq_left (mem_singleton_iff.mp member), ?_⟩, rfl⟩
    simp [holding]
  · intro m m' same
    cases m <;> cases m' <;> simp_all
  · intro s a
    cases s <;> cases one : a false <;> cases two : a true <;> simp [holding, free, one, two]

/-- What a move costs: to go costs 2. -/
def toll : Move → ℕ
  | .stay => 0
  | .go => 2

/-- **A right that one cannot pay for.**  To go costs 2.  With 2 the first person can leave the free bond, with 1 not,
although the right is guaranteed. -/
theorem right_without_means : free.CanAffordToLeave parted false (fun _ a => toll a) 2 .together ∧
    ¬ free.CanAffordToLeave parted false (fun _ a => toll a) 1 .together := by
  constructor
  · refine .step (fun _ => Move.go) le_rfl fun t ⟨b, same, here⟩ => .here ?_
    have mine : b false = .go := same false rfl
    rw [← here]
    simp [free, parted, mine]
  · have stuck : ∀ b s, free.CanAffordToLeave parted false (fun _ a => toll a) b s →
        b ≤ 1 → s ≠ .together := by
      intro b s can
      induction can with
      | here inside => exact fun _ same => by simp [parted, same] at inside
      | @step b s a paid _ ih =>
        rintro few rfl
        have stays : a false = Move.stay := by
          cases own : a false with
          | stay => rfl
          | go =>
            have : toll (a false) = 2 := by rw [own]; rfl
            omega
        refine ih .together ⟨fun j => if j = false then a j else Move.stay,
          fun j member => ite_eq_left (mem_singleton_iff.mp member), ?_⟩ (by omega) rfl
        simp [free, stays]
    exact fun can => stuck 1 _ can le_rfl rfl

end Bonds

/-! ## Wanting is another question -/

section Wanting

variable {I : Type u} {State : Type v}

/-- By its own measure `i` would rather be in the second state. -/
def Prefers (worth : I → State → ℝ) (i : I) (s t : State) : Prop := worth i s < worth i t

/-- Everybody finds the second state as good as the first one, and somebody finds it better.  Each uses its own measure,
and nothing is added up over people. -/
def Improves (worth : I → State → ℝ) (s t : State) : Prop := (∀ i, worth i s ≤ worth i t) ∧ ∃ i, Prefers worth i s t

/-- **None of these follows from the others.**  Two people are together.
* The first can leave and pay for it, and does not want to.
* To say "go" is allowed, and alone it brings nothing about: the first wants to leave and cannot.
* The first wants to leave and can, and the other one loses by it.
* Both would be better off apart, together they can bring it about, and neither can do it alone. -/
theorem wanting_is_another_question :
    (∃ worth : Bool → Bond → ℝ, free.CanAffordToLeave parted false (fun _ a => toll a) 2 .together ∧
      ¬ Prefers worth false .together .apart) ∧
    (∃ worth : Bool → Bond → ℝ, Prefers worth false .together .apart ∧
      .together ∈ byConsent.outcomes {false} .together (fun _ => Move.go) ∧ ¬ byConsent.CanLeave parted false .together) ∧
    (∃ worth : Bool → Bond → ℝ, Prefers worth false .together .apart ∧ free.CanLeave parted false .together ∧
      ¬ Improves worth .together .apart) ∧
    (∃ worth : Bool → Bond → ℝ, Improves worth .together .apart ∧ (∀ i, Prefers worth i .together .apart) ∧
      ∀ i, byConsent.CanPart parted i .together ∧ ¬ byConsent.CanLeave parted i .together) := by
  -- who is better off apart
  let gains (who : Bool → ℝ) : Bool → Bond → ℝ := fun i s => if s = .apart then who i else 0
  refine ⟨⟨gains fun _ => -1, right_without_means.1, by norm_num [gains, Prefers]⟩,
    ⟨gains fun _ => 1, by norm_num [gains, Prefers], ?_, (by_consent false).2⟩,
    ⟨gains fun i => if i then -1 else 1, by norm_num [gains, Prefers], canLeave_free _ _, ?_⟩,
    ⟨gains fun _ => 1, ⟨fun _ => by norm_num [gains], false, by norm_num [gains, Prefers]⟩,
      fun _ => by norm_num [gains, Prefers], by_consent⟩⟩
  · refine ⟨fun j => if j = false then Move.go else Move.stay, fun j member => ite_eq_left (mem_singleton_iff.mp member), ?_⟩
    simp [byConsent]
  · rintro ⟨all, _⟩
    have := all true
    norm_num [gains] at this

end Wanting

/-! ## Growing together -/

section Growing

/-- Two people practise together: a state is how much each of them can do, and whether they are still together. -/
def practice : Arena Bool (ℕ × Bond) where
  Act _ _ := Move
  some _ _ := inferInstance
  next s a := if s.2 = .apart ∨ a false = .go ∨ a true = .go then (s.1, .apart) else (s.1 + 1, .together)

/-- Being out with at least `k` abilities. -/
def outWith (k : ℕ) : Set (ℕ × Bond) := {s | s.2 = .apart ∧ k ≤ s.1}

/-- **A bond that makes each more free.**  As long as both practise, what each can do alone grows in every round, also
what it can do after leaving; and each can leave at any time and keep it.  Nobody could have forced this growth
alone. -/
theorem power_grows (i : Bool) (k : ℕ) :
    practice.CanLeave (fun _ => outWith k) i (k, .together) ∧
      ¬ practice.CanLeave (fun _ => outWith (k + 1)) i (k, .together) ∧
        practice.next (k, .together) (fun _ => Move.stay) = (k + 1, .together) := by
  refine ⟨?_, ?_, by simp [practice]⟩
  · refine .step (fun _ => Move.go) fun t ⟨b, same, here⟩ => .here ?_
    have mine : b i = .go := same i rfl
    rw [← here]
    cases i <;> simp [practice, outWith, mine]
  · -- the other one goes at once
    refine not_forces_iff.mpr ⟨{(k, .together), (k, .apart)}, Or.inl rfl, ?_, ?_⟩
    · refine Set.disjoint_left.mpr ?_
      rintro _ (rfl | rfl) ⟨_, more⟩ <;> simp at more
    · rintro s inside a
      refine ⟨(k, .apart), ⟨fun j => if j = i then a j else Move.go,
        fun j member => ite_eq_left (mem_singleton_iff.mp member), ?_⟩, Or.inr rfl⟩
      rcases inside with rfl | rfl <;> cases i <;> simp [practice]

/-- Alone one can leave with what one has, and with no more. -/
theorem canLeave_practice_iff (i : Bool) (j k : ℕ) :
    practice.CanLeave (fun _ => outWith j) i (k, .together) ↔ j ≤ k := by
  constructor
  · intro can
    by_contra more
    have farther : outWith j ⊆ outWith (k + 1) := fun _ ⟨out, enough⟩ => ⟨out, by omega⟩
    exact (power_grows i k).2.1 (can.mono Subset.rfl farther)
  · intro le
    have nearer : outWith k ⊆ outWith j := fun _ ⟨out, enough⟩ => ⟨out, le.trans enough⟩
    exact (power_grows i k).1.mono Subset.rfl nearer

/-- **More is open to `i`** in the second state than in the first one, as far as these goals are concerned: whatever goal
`i` can reach alone from the first state, whatever the others do, `i` can reach alone from the second one.  This is a
comparison for one person; it says nothing about how much somebody values a goal, and it does not add up what is open
to different people. -/
def MoreOpen {I : Type u} {State : Type v} (G : Arena.{u, v, w} I State) (goals : Set (Set State)) (i : I)
    (s t : State) : Prop := ∀ T ∈ goals, G.Forces {i} T s → G.Forces {i} T t

theorem MoreOpen.refl {I : Type u} {State : Type v} (G : Arena.{u, v, w} I State) (goals : Set (Set State)) (i : I)
    (s : State) : G.MoreOpen goals i s s := fun _ _ => id

theorem MoreOpen.trans {I : Type u} {State : Type v} {G : Arena.{u, v, w} I State} {goals : Set (Set State)} {i : I}
    {r s t : State} (first : G.MoreOpen goals i r s) (second : G.MoreOpen goals i s t) : G.MoreOpen goals i r t :=
  fun T goal can => second T goal (first T goal can)

/-- **A virtuous circle**: every round in which both practise leaves more open to each of them than before, and strictly
more, and each can leave at any time. -/
theorem practice_opens (i : Bool) (k : ℕ) :
    practice.MoreOpen (range outWith) i (k, .together) (k + 1, .together) ∧
      ¬ practice.MoreOpen (range outWith) i (k + 1, .together) (k, .together) := by
  constructor
  · rintro _ ⟨j, rfl⟩ can
    exact (canLeave_practice_iff i j (k + 1)).mpr (((canLeave_practice_iff i j k).mp can).trans k.le_succ)
  · intro back
    have := back _ ⟨k + 1, rfl⟩ ((canLeave_practice_iff i (k + 1) (k + 1)).mpr le_rfl)
    exact absurd ((canLeave_practice_iff i (k + 1) k).mp this) (by omega)

/-- **A draining bond**: every round together costs both one ability, and it is over only if both go. -/
def drain : Arena Bool (ℕ × Bond) where
  Act _ _ := Move
  some _ _ := inferInstance
  next s a := if s.2 = .apart ∨ (a false = .go ∧ a true = .go) then (s.1, .apart) else (s.1 - 1, .together)

/-- **A trap that closes**: nobody can leave the draining bond alone, with any abilities, and if one of the two always
stays, both lose what they had. -/
theorem drain_traps (i : Bool) (k : ℕ) : ¬ drain.CanLeave (fun _ => outWith 0) i (k, .together) ∧
    ∀ a : Move, drain.next (k, .together) (fun j => if j = i then a else .stay) = (k - 1, .together) := by
  constructor
  · refine not_forces_iff.mpr ⟨{s | s.2 = .together}, rfl, Set.disjoint_left.mpr ?_, ?_⟩
    · rintro s together ⟨apart, _⟩
      rw [mem_ofPred_eq, apart] at together
      exact absurd together (by decide)
    · rintro ⟨n, bond⟩ together a
      change bond = .together at together
      subst together
      refine ⟨(n - 1, .together), ⟨fun j => if j = i then a j else Move.stay,
        fun j member => ite_eq_left (mem_singleton_iff.mp member), ?_⟩, rfl⟩
      cases i <;> simp [drain]
  · intro a
    cases i <;> simp [drain]

end Growing

end Arena

/-! ## When to leave -/

section Leaving

variable {δ : ℝ}

/-- What it is worth to get `u` in each of the first `T` rounds and then `x`, if every round later counts `δ` times as
much. -/
noncomputable def stopAt (δ u x : ℝ) (T : ℕ) : ℝ := ∑ n ∈ Finset.range T, δ ^ n * u + δ ^ T * x

/-- What it is worth to get `u` for ever. -/
noncomputable def always (δ u : ℝ) : ℝ := u / (1 - δ)

theorem always_eq_tsum (nonneg : 0 ≤ δ) (less : δ < 1) (u : ℝ) : ∑' n : ℕ, δ ^ n * u = always δ u := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one nonneg less, always, div_eq_inv_mul]

/-- **The identity of stopping.**  What is gained by stopping at time `T` instead of going on is the gain of stopping
now, seen from a distance. -/
theorem stopAt_sub_always (less : δ < 1) (u x : ℝ) (T : ℕ) :
    stopAt δ u x T - always δ u = δ ^ T * (x - always δ u) := by
  have ne : (1 : ℝ) - δ ≠ 0 := by linarith
  rw [stopAt, always, ← Finset.sum_mul, geom_sum_eq (by linarith)]
  have : δ - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Now or never.**  If nothing changes and it is better to stop than to go on, it is best to stop at once; if it is
worse, each delay is an improvement, and it is best never to stop. -/
theorem now_or_never (positive : 0 < δ) (less : δ < 1) (u x : ℝ) :
    (always δ u < x → ∀ T, 0 < T → stopAt δ u x T < stopAt δ u x 0 ∧ always δ u < stopAt δ u x T) ∧
      (x < always δ u → ∀ T, stopAt δ u x T < stopAt δ u x (T + 1) ∧ stopAt δ u x T < always δ u) := by
  have at_ (T : ℕ) := stopAt_sub_always less u x T
  have small (T : ℕ) (later : 0 < T) : δ ^ T < 1 := pow_lt_one₀ positive.le less later.ne'
  constructor
  · intro better T later
    have := at_ T
    have now := at_ 0
    rw [pow_zero, one_mul] at now
    have gain : 0 < x - always δ u := by linarith
    have := mul_lt_mul_of_pos_right (small T later) gain
    have := mul_pos (pow_pos positive T) gain
    constructor <;> linarith
  · intro worse T
    have := at_ T
    have next := at_ (T + 1)
    have loss : 0 < always δ u - x := by linarith
    have term := mul_pos (pow_pos positive T) loss
    have shrink : δ ^ (T + 1) * (always δ u - x) < δ ^ T * (always δ u - x) := by
      rw [pow_succ, mul_assoc]
      exact mul_lt_mul_of_pos_left (by nlinarith) (pow_pos positive T)
    constructor <;> nlinarith

/-- **Roughly now or gracefully later.**  To leave at once costs `e` more than to leave after `T` rounds.  It is better
exactly if this is less than what the waiting costs. -/
theorem rough_or_graceful (less : δ < 1) (u x e : ℝ) (T : ℕ) :
    stopAt δ u x T < x - e ↔ e < (1 - δ ^ T) * (x - always δ u) := by
  have := stopAt_sub_always less u x T
  constructor <;> intro h <;> nlinarith

/-- **It can be best to wait for a better moment.**  To be out is worth 1 per round and to stay 0, and the future counts
one half.  To leave now costs 2, next round nothing.  Then it is best neither now nor never. -/
theorem waiting_for_a_better_moment :
    let leave (cost : ℕ → ℝ) (T : ℕ) : ℝ := stopAt (1 / 2) 0 (always (1 / 2) 1 - cost T) T
    let cost (T : ℕ) : ℝ := if T = 0 then 2 else 0
    leave cost 0 < leave cost 1 ∧ always (1 / 2) 0 < leave cost 1 := by
  simp only [stopAt, always]
  norm_num

/-- **It can be best to learn first.**  The partner may change: after one round it is known whether to stay is worth 4 or
0 per round from then on, with equal chances.  Now it is worth 0, to be out is worth 1, to leave costs nothing, and the
future counts one half.  To leave now is worth 2, never to leave 2 as well, but to wait and see `5/2`. -/
theorem waiting_to_learn :
    let δ : ℝ := 1 / 2
    let good := always δ 4
    let bad := always δ 0
    let out := always δ 1
    let wait := 0 + δ * ((max good out + max bad out) / 2)
    let never := 0 + δ * ((good + bad) / 2)
    out = 2 ∧ never = 2 ∧ wait = 5 / 2 := by
  simp only [always]
  norm_num

/-- **What is spent already cancels.**  It lowers everything that can still be reached by the same amount. -/
theorem sunk_costs_cancel (spent x y : ℝ) : x - spent < y - spent ↔ x < y := by
  constructor <;> intro h <;> linarith

/-- **What would be lost by leaving does not cancel**: it lowers only one side, and can turn the choice. -/
theorem lost_assets_count : ∃ stay out asset : ℝ, stay < out ∧ out - asset < stay := ⟨1, 2, 3, by norm_num, by norm_num⟩

/-! ### Who can leave is treated well -/

/-- **Honesty pays if the partner can leave and the future counts enough.**  Together each round is worth `c`.  Who
betrays gets `d` once; then the partner leaves, and each round is worth `o`.  Never to betray is at least as good as to
betray at any time exactly if `(1 - δ) * (d - c) ≤ δ * (c - o)`. -/
theorem honesty_pays_iff (positive : 0 < δ) (less : δ < 1) (c d o : ℝ) :
    (∀ T, stopAt δ c (d + δ * always δ o) T ≤ always δ c) ↔ (1 - δ) * (d - c) ≤ δ * (c - o) := by
  have rest : 0 < 1 - δ := by linarith
  have key : d + δ * always δ o - always δ c = ((1 - δ) * (d - c) - δ * (c - o)) / (1 - δ) := by
    rw [always, always]
    field_simp
    ring
  constructor
  · intro all
    have := all 0
    simp only [stopAt, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add] at this
    have below : ((1 - δ) * (d - c) - δ * (c - o)) / (1 - δ) ≤ 0 := by rw [← key]; linarith
    have := (div_le_iff₀ rest).mp below
    linarith
  · intro enough T
    have identity := stopAt_sub_always less c (d + δ * always δ o) T
    have below : d + δ * always δ o - always δ c ≤ 0 := by
      rw [key]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) rest.le
    have := mul_nonpos_of_nonneg_of_nonpos (pow_pos positive T).le below
    linarith

/-- **If the partner cannot leave, betrayal pays**, however much the future counts: nothing ends it. -/
theorem betrayal_pays_if_locked (less : δ < 1) {c d : ℝ} (tempting : c < d) : always δ c < always δ d :=
  div_lt_div_of_pos_right tempting (by linarith)

end Leaving

end Mettapedia.Cybernetics.Guarantees
