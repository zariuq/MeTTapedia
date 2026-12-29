module

public import Mettapedia.Logic.NonPerception
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Circles of habit, and who can end them

Several people share a state: what each of them does.  Each has a habit, a function that gives the next act from what
all did last.  If all follow their habits, the state moves by itself and may go round in a circle.  The members of a
coalition, which stays the same, may act otherwise for as long as they like while the others keep their habits
(`Step`, `Reach`).  Nobody can leave the situation here, and the others do not learn.

* **A trap is a region that every step of the coalition keeps.**  A coalition cannot bring about a state exactly when
  such a region contains the present state and not the other one (`not_reach_iff`).  This is how absence is proved on
  a map (`Logic.NonPerception`), with the possible steps as roads.
* **Vicious** (`Vicious`): nobody can leave the region alone, and everybody is worse off in each of its states, by the
  own standard, than in each state of another region that the habits would keep.  Inside, the habits may go round or
  come to rest.  If nobody finds a state worse than itself, nobody can lead from there to the better region alone
  (`Vicious.not_reach`).
* **Whatever settles rests** (`rest_of_settles`), if everybody has a turn again and again.  If every single change
  lowers a common measure, the state settles (`exists_rest_of_measure`).  If from each of finitely many states some
  order of turns leads to some state of rest, one order does so from all of them (`exists_order_for_all`); for
  Boolean networks see Aracena, Gadouleau, Richard and Salinas, *Fixing monotone Boolean networks asynchronously*,
  arXiv:1802.02068.

Three circles look alike from outside and differ in what ends them.

* **Timing** (`corridor`): two people step aside for each other.  At once, they go on for ever
  (`corridor_at_once`); in turns one step is enough (`corridor_in_turns`).
* **Grudge** (`distrust_ends_iff`): nobody is moved from outside (`mem_of_reach`), so distrust ends exactly by a
  coalition that contains everybody who does not forgive, and somebody at all.  If neither of two people forgives, the circle is vicious (`grudge_vicious`); if both do, each can end
  it alone.
* **Chase** (`chase_never_settles`): one seeks closeness and the other distance.  There is no state of rest, so no
  timing helps.

**Repair and harm** (`effort_repair_add_effort_harm`).  Among `n` people let everybody trust as soon as `k` others do.
Then `k` people are needed to lead from general distrust to trust, and `n - k` to destroy trust.  The two numbers add up
to `n`: what is easy to repair is hard to destroy.  Both states last by habit only if `0 < k < n`.  Rules of this kind
are studied as dynamic monopolies; see Dreyer and Roberts, *Discrete Applied Mathematics* 157 (2009) 1615-1627.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Cybernetics.HabitCircles

open Set Filter

universe u v

variable {I : Type u} {X : I → Type v}

/-- What everybody will do next, given what all did last. -/
abbrev Habits (X : I → Type v) : Type (max u v) := ∀ i, (∀ j, X j) → X i

/-- One round in which the members of the coalition `C` do what they like and the others follow their habits. -/
def Step (h : Habits X) (C : Set I) (s t : ∀ i, X i) : Prop := ∀ i ∉ C, t i = h i s

/-- What the coalition can bring about while the others keep their habits. -/
def Reach (h : Habits X) (C : Set I) : (∀ i, X i) → (∀ i, X i) → Prop := Relation.ReflTransGen (Step h C)

/-- The region is a trap for the coalition: no step of it leads out. -/
def Traps (h : Habits X) (C : Set I) (K : Set (∀ i, X i)) : Prop := ∀ s ∈ K, ∀ t, Step h C s t → t ∈ K

section General

variable {h : Habits X} {C D : Set I} {s t : ∀ i, X i} {K : Set (∀ i, X i)}

theorem Step.mono (sub : C ⊆ D) (step : Step h C s t) : Step h D s t :=
  fun i outside => step i fun inside => outside (sub inside)

/-- A larger coalition can do more. -/
theorem Reach.mono (sub : C ⊆ D) (reach : Reach h C s t) : Reach h D s t := by
  induction reach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail (step.mono sub)

/-- What traps a coalition traps every part of it. -/
theorem Traps.anti (sub : C ⊆ D) (trap : Traps h D K) : Traps h C K :=
  fun s inside t step => trap s inside t (step.mono sub)

theorem Traps.reach (trap : Traps h C K) (inside : s ∈ K) (reach : Reach h C s t) : t ∈ K := by
  induction reach with
  | refl => exact inside
  | tail _ step ih => exact trap _ ih _ step

/-- **A trap proves that there is no way out, and if there is none there is a trap.** -/
theorem not_reach_iff : ¬ Reach h C s t ↔ ∃ K, s ∈ K ∧ Traps h C K ∧ t ∉ K := by
  constructor
  · exact fun none => ⟨{x | Reach h C s x}, Relation.ReflTransGen.refl, fun _ inside _ step => inside.tail step, none⟩
  · rintro ⟨K, inside, trap, outside⟩ reach
    exact outside (trap.reach inside reach)

/-- **Nobody is moved from outside.**  If somebody keeps doing `x` once they do it, whatever the others do, then a
coalition that ends this contains that person. -/
theorem mem_of_reach {i : I} {x : X i} (unyielding : ∀ s : ∀ i, X i, s i = x → h i s = x) (before : s i = x)
    (after : t i ≠ x) (reach : Reach h C s t) : i ∈ C := by
  by_contra outside
  exact after ((show Traps h C {s | s i = x} from fun s inside _ step =>
    (step i outside).trans (unyielding s inside)).reach before reach)

/-- All together can do everything. -/
theorem reach_univ (h : Habits X) (s t : ∀ i, X i) : Reach h univ s t :=
  Relation.ReflTransGen.single fun i outside => absurd (mem_univ i) outside

/-- **A vicious circle**, judged by the participants' own standards.  Nobody can leave `K` alone, whatever they do and
however long, while the others keep their habits.  In `G`, which the habits would keep, everybody is better off. -/
structure Vicious (h : Habits X) (worse : ∀ _ : I, (∀ j, X j) → (∀ j, X j) → Prop) (K G : Set (∀ i, X i)) : Prop where
  someone : K.Nonempty
  somewhere : G.Nonempty
  alone : ∀ i, Traps h {i} K
  kept : Traps h ∅ G
  better : ∀ i, ∀ s ∈ K, ∀ g ∈ G, worse i s g

/-- If someone takes part, a vicious circle keeps itself going. -/
theorem Vicious.goes_on [Nonempty I] {worse : ∀ _ : I, (∀ j, X j) → (∀ j, X j) → Prop} {G : Set (∀ i, X i)}
    (vicious : Vicious h worse K G) : Traps h ∅ K :=
  (vicious.alone (Classical.arbitrary I)).anti (empty_subset _)

/-- Nobody leads from a vicious circle to the better region alone. -/
theorem Vicious.not_reach [Nonempty I] {worse : ∀ _ : I, (∀ j, X j) → (∀ j, X j) → Prop} {G : Set (∀ i, X i)}
    (irreflexive : ∀ i s, ¬ worse i s s) (vicious : Vicious h worse K G) (i : I) (inside : s ∈ K) (good : t ∈ G) :
    ¬ Reach h {i} s t := fun reach =>
  irreflexive i t (vicious.better i t ((vicious.alone i).reach inside reach) t good)

end General

/-! ## Turns -/

section Turns

variable [DecidableEq I]

/-- One person acts, by habit; the others wait. -/
def turn (h : Habits X) (i : I) (s : ∀ i, X i) : ∀ i, X i := Function.update s i (h i s)

/-- Everybody already does what the habit says. -/
def Rest (h : Habits X) (s : ∀ i, X i) : Prop := ∀ i, h i s = s i

theorem turn_eq_self_iff {h : Habits X} {i : I} {s : ∀ i, X i} : turn h i s = s ↔ h i s = s i := by
  rw [turn, Function.update_eq_self_iff]

/-- The state after `n` turns, taken in the order of a schedule. -/
def inTurns (h : Habits X) (schedule : ℕ → I) (s : ∀ i, X i) : ℕ → ∀ i, X i
  | 0 => s
  | n + 1 => turn h (schedule n) (inTurns h schedule s n)

/-- **Whatever settles rests**, if everybody has a turn again and again. -/
theorem rest_of_settles {h : Habits X} {schedule : ℕ → I} (fair : ∀ i n, ∃ m ≥ n, schedule m = i) {s t : ∀ i, X i}
    (settles : ∀ᶠ n in atTop, inTurns h schedule s n = t) : Rest h t := by
  obtain ⟨start, constant⟩ := eventually_atTop.mp settles
  intro i
  obtain ⟨m, late, rfl⟩ := fair i start
  have next : turn h (schedule m) (inTurns h schedule s m) = t := constant (m + 1) (late.le.trans m.le_succ)
  rw [constant m late] at next
  exact turn_eq_self_iff.mp next

/-- If there is no state of rest, turns never settle. -/
theorem not_settles_of_no_rest {h : Habits X} (none : ∀ t, ¬ Rest h t) {schedule : ℕ → I}
    (fair : ∀ i n, ∃ m ≥ n, schedule m = i) (s t : ∀ i, X i) :
    ¬ ∀ᶠ n in atTop, inTurns h schedule s n = t := fun settles => none t (rest_of_settles fair settles)

/-- **A common measure and turns end every circle.**  If every change by a single person lowers a common measure, the
state settles, at a state of rest. -/
theorem exists_rest_of_measure {h : Habits X} (measure : (∀ i, X i) → ℕ)
    (lowers : ∀ i s, h i s ≠ s i → measure (turn h i s) < measure s) {schedule : ℕ → I}
    (fair : ∀ i n, ∃ m ≥ n, schedule m = i) (s : ∀ i, X i) :
    ∃ t, Rest h t ∧ ∀ᶠ n in atTop, inTurns h schedule s n = t := by
  let f (n : ℕ) : ℕ := measure (inTurns h schedule s n)
  have step (n : ℕ) : inTurns h schedule s (n + 1) = inTurns h schedule s n ∨ f (n + 1) < f n := by
    by_cases same : h (schedule n) (inTurns h schedule s n) = inTurns h schedule s n (schedule n)
    · exact Or.inl (turn_eq_self_iff.mpr same)
    · exact Or.inr (lowers _ _ same)
  -- take a stage at which the measure is least
  obtain ⟨start, least⟩ : ∃ start, ∀ n, f start ≤ f n := by
    obtain ⟨start, same⟩ := Nat.sInf_mem (range_nonempty f)
    exact ⟨start, fun n => same ▸ Nat.sInf_le ⟨n, rfl⟩⟩
  have constant (n : ℕ) (late : start ≤ n) : inTurns h schedule s n = inTurns h schedule s start := by
    induction n, late using Nat.le_induction with
    | base => rfl
    | succ n late ih =>
      rcases step n with same | less
      · exact same.trans ih
      · have here : f n = f start := congrArg measure ih
        exact absurd (least (n + 1)) (by omega)
  have settles : ∀ᶠ n in atTop, inTurns h schedule s n = inTurns h schedule s start :=
    eventually_atTop.mpr ⟨start, constant⟩
  exact ⟨_, rest_of_settles fair settles, settles⟩

/-- The state after a finite list of turns. -/
def afterTurns (h : Habits X) (order : List I) (s : ∀ i, X i) : ∀ i, X i := order.foldl (fun s i => turn h i s) s

theorem afterTurns_append (h : Habits X) (first second : List I) (s : ∀ i, X i) :
    afterTurns h (first ++ second) s = afterTurns h second (afterTurns h first s) := List.foldl_append ..

theorem Rest.afterTurns_eq {h : Habits X} {s : ∀ i, X i} (rest : Rest h s) (order : List I) :
    afterTurns h order s = s := by
  induction order with
  | nil => rfl
  | cons i order ih =>
    change afterTurns h order (turn h i s) = s
    rw [turn_eq_self_iff.mpr (rest i), ih]

/-- **One order of turns for all.**  Let there be finitely many states, and let from each of them some order of turns
lead to rest.  Then one finite order leads to rest from every state. -/
theorem exists_order_for_all [Finite (∀ i, X i)] {h : Habits X}
    (each : ∀ s, ∃ order : List I, Rest h (afterTurns h order s)) :
    ∃ order : List I, ∀ s, Rest h (afterTurns h order s) := by
  classical
  have := Fintype.ofFinite (∀ i, X i)
  suffices some : ∀ F : Finset (∀ i, X i), ∃ order : List I, ∀ s ∈ F, Rest h (afterTurns h order s) by
    obtain ⟨order, rests⟩ := some Finset.univ
    exact ⟨order, fun s => rests s (Finset.mem_univ s)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert s F _ ih =>
    obtain ⟨before, rests⟩ := ih
    obtain ⟨after, rest⟩ := each (afterTurns h before s)
    refine ⟨before ++ after, fun t member => ?_⟩
    rw [afterTurns_append]
    rcases Finset.mem_insert.mp member with rfl | member
    · exact rest
    · rw [(rests t member).afterTurns_eq]
      exact rests t member

end Turns

/-! ## Three circles of two people -/

section Three

/-- **Timing.**  Two people meet in a corridor; who stands on the same side as the other steps aside. -/
def corridor : Habits fun _ : Bool => Bool := fun i s => if s i = s (!i) then !(s i) else s i

theorem corridor_rest_iff {s : Bool → Bool} : Rest corridor s ↔ s false ≠ s true := by
  constructor
  · intro rest same
    have := rest false
    simp [corridor, same] at this
  · intro differ i
    cases i <;> simp [corridor, differ, differ.symm]

/-- Whoever has the first turn ends it. -/
theorem corridor_in_turns (i : Bool) (s : Bool → Bool) : Rest corridor (turn corridor i s) := by
  rw [corridor_rest_iff]
  cases i <;> cases first : s false <;> cases second : s true <;> simp [turn, corridor, first, second]

/-- If both act at once they stand in each other's way for ever. -/
theorem corridor_at_once {s : Bool → Bool} (blocked : s false = s true) (n : ℕ) :
    ¬ Rest corridor ((fun s i => corridor i s)^[n] s) := by
  have stays (n : ℕ) : ((fun s i => corridor i s)^[n] s) false = ((fun s i => corridor i s)^[n] s) true := by
    induction n with
    | zero => exact blocked
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize (fun s i => corridor i s)^[n] s = u at ih
      change (if u false = u true then !(u false) else u false) = if u true = u false then !(u true) else u true
      simp [ih]
  exact fun rest => corridor_rest_iff.mp rest (stays n)

/-- And each can end it alone, by standing still. -/
theorem corridor_alone {s : Bool → Bool} (blocked : s false = s true) (i : Bool) :
    ∃ t, Rest corridor t ∧ Reach corridor {i} s t := by
  refine ⟨fun j => if j = i then s i else !(s i), ?_, Relation.ReflTransGen.single fun j other => ?_⟩
  · rw [corridor_rest_iff]
    cases i <;> simp
  · have : j = !i := by cases i <;> cases j <;> simp_all
    subst this
    have : s (!i) = s i := by cases i <;> simp [blocked]
    cases i <;> simp_all [corridor]

/-- **Trust between two people.**  Who forgives does what the other did.  Who does not forgive trusts only as long as
both have trusted. -/
def trusting (forgives : Bool → Bool) : Habits fun _ : Bool => Bool :=
  fun i s => if forgives i then s (!i) else s i && s (!i)

/-- **Distrust ends exactly by a coalition that contains everybody who does not forgive**, and at least one person. -/
theorem distrust_ends_iff (forgives : Bool → Bool) (C : Set Bool) :
    Reach (trusting forgives) C (fun _ => false) (fun _ => true) ↔ C.Nonempty ∧ ∀ i ∉ C, forgives i = true := by
  constructor
  · intro reach
    constructor
    · by_contra none
      rw [not_nonempty_iff_eq_empty] at none
      subst none
      have trap : Traps (trusting forgives) ∅ {fun _ => false} := by
        rintro _ rfl t step
        exact funext fun i => (step i (notMem_empty i)).trans (by simp [trusting])
      exact absurd (congrFun (trap.reach rfl reach) true) (by decide)
    · intro i outside
      by_contra hard
      exact outside (mem_of_reach (x := false) (fun s no => by simp [trusting, hard, no]) rfl (by simp) reach)
  · rintro ⟨⟨i, inside⟩, soft⟩
    -- the coalition trusts; the others follow
    by_cases both : (!i) ∈ C
    · refine Relation.ReflTransGen.single fun j outside => absurd ?_ outside
      rcases Bool.eq_or_eq_not j i with rfl | rfl
      · exact inside
      · exact both
    · have first : Step (trusting forgives) C (fun _ => false) fun j => decide (j = i) := by
        intro j outside
        have : j ≠ i := fun same => outside (same ▸ inside)
        simp [trusting, this]
      have second : Step (trusting forgives) C (fun j => decide (j = i)) fun _ => true := by
        intro j outside
        have other : j = !i := (Bool.eq_or_eq_not j i).resolve_left fun same => outside (same ▸ inside)
        subst other
        simp [trusting, soft _ outside]
      exact (Relation.ReflTransGen.single first).tail second

/-- What each has from a state: trust that is returned is best, then unreturned distrust, then mutual distrust, and
last trust that is not returned. -/
def good (i : Bool) (s : Bool → Bool) : ℕ :=
  match s i, s (!i) with
  | true, true => 3
  | false, true => 2
  | false, false => 1
  | true, false => 0

/-- **Grudge.**  If neither forgives, distrust is a vicious circle: trust would be better for both, by their own
standard, and would last, but neither can bring it about alone. -/
theorem grudge_vicious : Vicious (trusting fun _ => false) (fun i s t => good i s < good i t)
    {s | s = (fun _ => false) ∨ ∃ i, s = fun j => decide (j = i)} {fun _ => true} where
  someone := ⟨_, Or.inl rfl⟩
  somewhere := ⟨_, rfl⟩
  alone i := by
    intro s inside t step
    have other : t (!i) = false := by
      rw [step (!i) (by cases i <;> simp), trusting]
      rcases inside with rfl | ⟨j, rfl⟩
      · simp
      · cases i <;> cases j <;> simp
    cases own : t i with
    | false => exact Or.inl (funext fun j => by rcases Bool.eq_or_eq_not j i with rfl | rfl <;> assumption)
    | true => exact Or.inr ⟨i, funext fun j => by
        rcases Bool.eq_or_eq_not j i with rfl | rfl
        · simpa using own
        · rw [other]; cases i <;> rfl⟩
  kept := by
    rintro _ rfl t step
    exact funext fun i => (step i (notMem_empty i)).trans (by simp [trusting])
  better i s inside g member := by
    subst member
    rcases inside with rfl | ⟨j, rfl⟩
    · simp [good]
    · cases i <;> cases j <;> simp [good]

/-- **Chase.**  One person wants to do what the other does, and the other wants to do the opposite. -/
def chase : Habits fun _ : Bool => Bool := fun i s => if i then !(s false) else s true

theorem chase_no_rest (s : Bool → Bool) : ¬ Rest chase s := by
  intro rest
  have one := rest false
  have two := rest true
  simp only [chase, Bool.false_eq_true, ite_false, ite_true] at one two
  rw [one] at two
  exact absurd two (by simp)

/-- No timing helps: whoever has the turns, the state never settles. -/
theorem chase_never_settles {schedule : ℕ → Bool} (fair : ∀ i n, ∃ m ≥ n, schedule m = i) (s t : Bool → Bool) :
    ¬ ∀ᶠ n in atTop, inTurns chase schedule s n = t := not_settles_of_no_rest chase_no_rest fair s t

end Three

/-! ## Repair and harm among many -/

section Many

variable [DecidableEq I]

open Classical in
/-- The least number of people who can lead from one state to another together, while the others keep their
habits. -/
noncomputable def effort [Fintype I] (h : Habits X) (s t : ∀ i, X i) : ℕ :=
  sInf {m | ∃ C : Finset I, C.card = m ∧ Reach h C s t}

omit [DecidableEq I] in
theorem effort_eq [Fintype I] {h : Habits X} {s t : ∀ i, X i} {k : ℕ} (enough : k ≤ Fintype.card I)
    (exactly : ∀ C : Finset I, Reach h C s t ↔ k ≤ C.card) : effort h s t = k := by
  obtain ⟨C, _, size⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I)) (n := k)
    (by simpa using enough)
  refine le_antisymm (Nat.sInf_le ⟨C, size, (exactly C).mpr size.ge⟩) ?_
  obtain ⟨D, same, reach⟩ := Nat.sInf_mem (s := {m | ∃ C : Finset I, C.card = m ∧ Reach h C s t})
    ⟨k, C, size, (exactly C).mpr size.ge⟩
  exact ((exactly D).mp reach).trans same.le

variable [Fintype I]

/-- Everybody trusts as soon as `k` of the others have trusted.  The smaller `k`, the more people forgive. -/
def threshold (k : ℕ) : Habits fun _ : I => Bool :=
  fun i s => decide (k ≤ ((Finset.univ.erase i).filter fun j => s j = true).card)

omit [DecidableEq I] in
/-- In a state in which just the coalition differs from the others, everybody outside sees all of it. -/
theorem erase_filter_mem [DecidableEq I] {C : Finset I} {i : I} (outside : i ∉ C) :
    ((Finset.univ.erase i).filter fun j => decide (j ∈ C) = true) = C := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, decide_eq_true_eq]
  exact ⟨And.right, fun inside => ⟨fun same => outside (same ▸ inside), inside⟩⟩

theorem erase_filter_notMem {C : Finset I} {i : I} (outside : i ∉ C) :
    ((Finset.univ.erase i).filter fun j => decide (j ∉ C) = true).card + C.card + 1 = Fintype.card I := by
  have parts : ((Finset.univ.erase i).filter fun j => decide (j ∉ C) = true) = (Finset.univ \ C).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, decide_eq_true_eq, Finset.mem_sdiff,
      true_and]
  have here : i ∈ Finset.univ \ C := by simp [outside]
  rw [parts, Finset.card_erase_of_mem here, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
  have less : C.card < Fintype.card I := Finset.card_lt_univ_of_notMem outside
  omega

/-- **Repair.**  From general distrust a coalition can lead to general trust exactly when it has `k` members. -/
theorem repair_iff {k : ℕ} (few : k ≤ Fintype.card I) (C : Finset I) :
    Reach (threshold k) C (fun _ : I => false) (fun _ => true) ↔ k ≤ C.card := by
  constructor
  · intro reach
    by_contra small
    rw [not_le] at small
    -- there is somebody outside, and nobody outside will ever trust
    obtain ⟨i, outside⟩ : ∃ i, i ∉ C := by
      by_contra all
      push Not at all
      rw [show C = Finset.univ from Finset.eq_univ_of_forall all, Finset.card_univ] at small
      omega
    have trap : Traps (threshold k) C {s : I → Bool | ∀ j ∉ C, s j = false} := fun s inside t step j absent => by
      rw [step j absent, threshold, decide_eq_false_iff_not, not_le]
      refine (Finset.card_le_card fun x member => ?_).trans_lt small
      rw [Finset.mem_filter] at member
      by_contra absent'
      exact absurd member.2 (by simp [inside x absent'])
    exact absurd (trap.reach (fun _ _ => rfl) reach i outside) (by decide)
  · intro many
    have first : Step (threshold k) C (fun _ : I => false) fun j => decide (j ∈ C ∨ k = 0) := fun j outside => by
      simp only [threshold, Bool.false_eq_true, Finset.filter_false, Finset.card_empty, Nat.le_zero]
      simp [show j ∉ C from outside]
    refine (Relation.ReflTransGen.single first).tail fun j outside => ?_
    refine (decide_eq_true ?_).symm
    refine many.trans (Finset.card_le_card fun x member => ?_)
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, decide_eq_true_eq]
    exact ⟨fun same => outside (same ▸ member), Or.inl member⟩

/-- **Harm.**  A coalition can destroy general trust exactly when it leaves everybody else fewer than `k` to trust. -/
theorem harm_iff {k : ℕ} (few : k ≤ Fintype.card I) (C : Finset I) :
    Reach (threshold k) C (fun _ : I => true) (fun _ => false) ↔ Fintype.card I - k ≤ C.card := by
  constructor
  · intro reach
    by_contra small
    rw [not_le] at small
    obtain ⟨i, outside⟩ : ∃ i, i ∉ C := by
      by_contra all
      push Not at all
      rw [show C = Finset.univ from Finset.eq_univ_of_forall all, Finset.card_univ] at small
      omega
    have trap : Traps (threshold k) C {s : I → Bool | ∀ j ∉ C, s j = true} := fun s inside t step j absent => by
      rw [step j absent, threshold, decide_eq_true_eq]
      have count := erase_filter_notMem absent
      refine le_trans (by omega) (Finset.card_le_card (s := (Finset.univ.erase j).filter fun x => decide (x ∉ C) = true)
        fun x member => ?_)
      rw [Finset.mem_filter] at member ⊢
      exact ⟨member.1, inside x (by simpa using member.2)⟩
    exact absurd (trap.reach (fun _ _ => rfl) reach i outside) (by decide)
  · intro many
    by_cases all : C = Finset.univ
    · subst all
      exact Relation.ReflTransGen.single fun j outside => absurd (Finset.mem_coe.mpr (Finset.mem_univ j)) outside
    -- first the coalition alone stops trusting; then the others see too few
    have first : Step (threshold k) C (fun _ : I => true) fun j => decide (j ∉ C ∧ k + 1 ≤ Fintype.card I) := by
      intro j outside
      have outside' : j ∉ C := outside
      simp only [threshold, Finset.filter_true, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        outside', not_false_eq_true, true_and]
      congr 1
      have : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
      exact propext (by omega)
    refine (Relation.ReflTransGen.single first).tail fun j outside => ?_
    refine (decide_eq_false ?_).symm
    rw [not_le]
    by_cases top : k + 1 ≤ Fintype.card I
    · have count := erase_filter_notMem (show j ∉ C from outside)
      simp only [top, and_true]
      omega
    · simp only [top, and_false, decide_false, Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
      have : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
      omega

/-- **What is easy to repair is hard to destroy.**  The least number of people who can lead from general distrust to
trust, and the least number who can destroy general trust, add up to the number of all. -/
theorem effort_repair_add_effort_harm {k : ℕ} (few : k ≤ Fintype.card I) :
    effort (threshold k) (fun _ : I => false) (fun _ => true) = k ∧
      effort (threshold k) (fun _ : I => true) (fun _ => false) = Fintype.card I - k ∧
      effort (threshold k) (fun _ : I => false) (fun _ => true) +
        effort (threshold k) (fun _ : I => true) (fun _ => false) = Fintype.card I := by
  have repair := effort_eq few (repair_iff few)
  have harm := effort_eq (Nat.sub_le _ _) (harm_iff few)
  exact ⟨repair, harm, by rw [repair, harm]; omega⟩

end Many

end Mettapedia.Cybernetics.HabitCircles
