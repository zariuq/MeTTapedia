module

public import Mettapedia.Algebra.RuleAlgebra.MultiSpecies

/-!
# Two rules in turn are one rule

`compose r₂ r₁` is the formal sum of all ways in which a second rule can use what a first one made
or read. One of its summands is the rule of the two steps taken in turn on a bag. There the second
step is served as far as possible from what the first made, then from what the first read, and only
the rest is asked of the bag (`Overlap1.largest`). This summand is `Rule.andThen r₁ r₂`:

    take    =  t₁ + (t₂ - m₁)
    keep    =  max (k₁ - (t₂ - m₁)) (k₂ - (m₁ - t₂))
    make    =  (m₁ - t₂) + m₂
    exhaust =  e₁ ∪ e₂

It is partial. A zero-residual guard of the first step leaves the second nothing but what the first
made and read, and a zero-residual guard of the second wants all of that to be used. Where the
guards contradict each other there is no composite, and no bag on which the steps run in turn
(`Rule.andThen_eq_none_iff`).

## Results

* **Exactness.** `Rule.step r` is the partial function on bags that a rule gives. The composite's
  partial function is the composition of the two partial functions (`Rule.step_andThen`): it is
  defined exactly where the steps can be taken in turn, and has the same result.
* **Associativity and unit**, as equations between rules (`Rule.andThen_assoc`, `Rule.id_andThen`,
  `Rule.andThen_id`).
* **It is a summand of `compose`, and asks the least of all of them** (`Rule.mem_support_compose`,
  `Rule.andThen_least`): on every bag on which some summand has a match, this one has one.
* **Rules can be led back.** `Rule.reverse` exchanges `take` and `make`. A bag is the result of a
  rule exactly when the reverse has a match there, and then of one bag only
  (`Rule.step_eq_some_iff_reverse`). Composition and reversal satisfy the laws of an inverse
  semigroup with a zero for "no composite" (`Rule.reverse_andThen`,
  `Rule.andThen_reverse_andThen`, `Rule.idempotent_iff`, `Rule.idempotents_comm`).
* **Readers.** A rule that neither takes nor makes is its own square, and two of them can be
  exchanged (`Rule.Reads.andThen_self`, `Rule.Reads.comm`).
* **Paths.** `Rule.composite` composes a list of rules. It has a match exactly on the bags on which
  the path can be run, and the same result (`Rule.step_composite`).

The composite forgets how the second step was served. The other summands keep that information, and
their multiplicities count the ways; the formal sum is needed to count matches, this summand to
decide whether there is one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algebra.RuleAlgebra

/-! ## One species -/

namespace Overlap1

/-- The overlap that serves the second rule from what the first made, then from what it read. -/
def largest (r₂ r₁ : SingleRule) : Overlap1 where
  u := min r₁.make r₂.take
  v := min r₁.keep (r₂.take - r₁.make)
  w := min (r₁.make - r₂.take) r₂.keep
  z := min (r₁.keep - (r₂.take - r₁.make)) (r₂.keep - (r₁.make - r₂.take))

end Overlap1

namespace SingleRule

/-- There is a match exactly when the count covers the rule, and is the rule's count under a
zero-residual guard. -/
theorem matchesCount_pos_iff (r : SingleRule) (x : ℕ) :
    0 < r.matchesCount x ↔
      r.take + r.keep ≤ x ∧ (r.exhaust = true → x = r.take + r.keep) := by
  unfold matchesCount
  cases r.exhaust
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, false_implies, and_true]
    rw [Nat.pos_iff_ne_zero, Nat.mul_ne_zero_iff, Ne, Ne, Nat.choose_eq_zero_iff,
      Nat.choose_eq_zero_iff]
    omega
  · simp only [Bool.true_and, decide_eq_true_eq, forall_const]
    split_ifs with h
    · omega
    · rw [Nat.pos_iff_ne_zero, Nat.mul_ne_zero_iff, Ne, Ne, Nat.choose_eq_zero_iff,
        Nat.choose_eq_zero_iff]
      omega

/-- The partial function of a rule on counts. -/
def step (r : SingleRule) (x : ℕ) : Option ℕ :=
  if 0 < r.matchesCount x then some (x - r.take + r.make) else none

theorem step_eq_some_iff {r : SingleRule} {x y : ℕ} :
    r.step x = some y ↔ r.take + r.keep ≤ x ∧ (r.exhaust = true → x = r.take + r.keep) ∧
      y + r.take = x + r.make := by
  unfold step
  rw [Option.ite_none_right_eq_some, matchesCount_pos_iff, Option.some_inj, and_assoc]
  refine and_congr_right fun covers => and_congr_right fun _ => ?_
  omega

/-- The largest overlap satisfies the zero-residual guards exactly when the counts of the two
steps allow it. -/
theorem valid_largest_iff (r₁ r₂ : SingleRule) :
    Overlap1.Valid r₂ r₁ (Overlap1.largest r₂ r₁) ↔
      (r₁.exhaust = true → r₂.take + r₂.keep ≤ r₁.make + r₁.keep) ∧
      (r₂.exhaust = true → r₁.make + r₁.keep ≤ r₂.take + r₂.keep) := by
  unfold Overlap1.Valid Overlap1.largest
  constructor
  · rintro ⟨_, _, _, _, first, second⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := first h; dsimp only at this; omega
    · have := second h; dsimp only at this; omega
  · rintro ⟨first, second⟩
    refine ⟨?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · have := first h; dsimp only; omega
    · have := second h; dsimp only; omega

/-- **`r₁` and then `r₂`, as one rule**: the summand of `compose1 r₂ r₁` at the largest overlap.
There is none when the zero-residual guard of one step contradicts the counts of the other. -/
def andThen (r₁ r₂ : SingleRule) : Option SingleRule :=
  if Overlap1.Valid r₂ r₁ (Overlap1.largest r₂ r₁) then
    some (Overlap1.composedRule r₂ r₁ (Overlap1.largest r₂ r₁)) else none

/-- The composite in closed form. -/
theorem andThen_eq_some_iff {r₁ r₂ r : SingleRule} :
    r₁.andThen r₂ = some r ↔
      ((r₁.exhaust = true → r₂.take + r₂.keep ≤ r₁.make + r₁.keep) ∧
        (r₂.exhaust = true → r₁.make + r₁.keep ≤ r₂.take + r₂.keep)) ∧
      r = ⟨r₁.take + (r₂.take - r₁.make),
        max (r₁.keep - (r₂.take - r₁.make)) (r₂.keep - (r₁.make - r₂.take)),
        r₁.make - r₂.take + r₂.make, r₁.exhaust || r₂.exhaust⟩ := by
  have closed : Overlap1.composedRule r₂ r₁ (Overlap1.largest r₂ r₁) =
      ⟨r₁.take + (r₂.take - r₁.make),
        max (r₁.keep - (r₂.take - r₁.make)) (r₂.keep - (r₁.make - r₂.take)),
        r₁.make - r₂.take + r₂.make, r₁.exhaust || r₂.exhaust⟩ := by
    simp only [Overlap1.composedRule, Overlap1.largest, SingleRule.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  unfold andThen
  rw [Option.ite_none_right_eq_some, valid_largest_iff, Option.some_inj, closed]
  exact and_congr_right fun _ => eq_comm

/-- **The partial function of the composite is the composition of the partial functions.** -/
theorem step_andThen (r₁ r₂ : SingleRule) (x : ℕ) :
    (r₁.andThen r₂).bind (·.step x) = (r₁.step x).bind r₂.step := by
  ext y
  simp only [Option.bind_eq_some_iff, andThen_eq_some_iff, step_eq_some_iff]
  constructor
  · rintro ⟨r, ⟨⟨first, second⟩, rfl⟩, covers, exact, result⟩
    dsimp only at covers exact result
    refine ⟨x - r₁.take + r₁.make, ⟨by omega, fun h => ?_, by omega⟩, by omega, fun h => ?_,
      by omega⟩
    · have := first h
      have := exact (by rw [h]; rfl)
      omega
    · have := second h
      have := exact (by rw [h, Bool.or_true])
      omega
  · rintro ⟨y, ⟨covers₁, exact₁, result₁⟩, covers₂, exact₂, result₂⟩
    refine ⟨_, ⟨⟨fun h => ?_, fun h => ?_⟩, rfl⟩, ?_, fun h => ?_, ?_⟩
    · have := exact₁ h; omega
    · have := exact₂ h; omega
    · dsimp only; omega
    · dsimp only at h ⊢
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have := exact₁ h; omega
      · have := exact₂ h; omega
    · dsimp only; omega

@[simp] theorem id_andThen (r : SingleRule) : id.andThen r = some r := by
  obtain ⟨t, k, m, e⟩ := r
  rw [andThen_eq_some_iff]
  simp [id]

@[simp] theorem andThen_id (r : SingleRule) : r.andThen id = some r := by
  obtain ⟨t, k, m, e⟩ := r
  rw [andThen_eq_some_iff]
  simp [id]

/-- The guards of three steps, whichever two are composed first. Here `n₁` and `n₁₂` are what is
known to be there after the first step and after the first two, `d₃` and `d₂₃` what the third step
and the last two ask for. -/
private theorem guards_assoc (e₁ e₂ e₃ : Bool) {t₂ k₂ m₂ n₁ d₃ n₁₂ d₂₃ : ℕ}
    (left : n₁₂ + t₂ = m₂ + max n₁ (t₂ + k₂)) (right : d₂₃ + m₂ = t₂ + max d₃ (m₂ + k₂)) :
    (((e₁ = true → t₂ + k₂ ≤ n₁) ∧ (e₂ = true → n₁ ≤ t₂ + k₂)) ∧
        ((e₁ || e₂) = true → d₃ ≤ n₁₂) ∧ (e₃ = true → n₁₂ ≤ d₃)) ↔
      (((e₂ = true → d₃ ≤ m₂ + k₂) ∧ (e₃ = true → m₂ + k₂ ≤ d₃)) ∧
        (e₁ = true → d₂₃ ≤ n₁) ∧ ((e₂ || e₃) = true → n₁ ≤ d₂₃)) := by
  cases e₁ <;> cases e₂ <;> cases e₃ <;>
  simp only [Bool.false_eq_true, Bool.or_true, Bool.or_false, Bool.or_self, false_implies,
    forall_const, true_and, and_true] <;>
  omega

/-- **Associativity**, with the composites that do not exist on either side the same. -/
theorem andThen_assoc (r₁ r₂ r₃ : SingleRule) :
    (r₁.andThen r₂).bind (·.andThen r₃) = (r₂.andThen r₃).bind r₁.andThen := by
  obtain ⟨t₁, k₁, m₁, e₁⟩ := r₁
  obtain ⟨t₂, k₂, m₂, e₂⟩ := r₂
  obtain ⟨t₃, k₃, m₃, e₃⟩ := r₃
  have known : m₁ - t₂ + m₂ + max (k₁ - (t₂ - m₁)) (k₂ - (m₁ - t₂)) + t₂ =
      m₂ + max (m₁ + k₁) (t₂ + k₂) := by omega
  have asked : t₂ + (t₃ - m₂) + max (k₂ - (t₃ - m₂)) (k₃ - (m₂ - t₃)) + m₂ =
      t₂ + max (t₃ + k₃) (m₂ + k₂) := by clear * -; omega
  have taken : t₂ - m₁ + (t₃ - (m₁ - t₂ + m₂)) = t₂ + (t₃ - m₂) - m₁ := by clear * -; omega
  have between : m₁ - t₂ + (t₃ - (m₁ - t₂ + m₂)) = t₃ - m₂ + (m₁ - (t₂ + (t₃ - m₂))) := by
    clear * -; omega
  have left : m₁ - t₂ + m₂ - t₃ = m₂ - t₃ + (m₁ - (t₂ + (t₃ - m₂))) := by clear * -; omega
  have take : t₁ + (t₂ - m₁) + (t₃ - (m₁ - t₂ + m₂)) = t₁ + (t₂ + (t₃ - m₂) - m₁) := by
    rw [Nat.add_assoc, taken]
  have make : m₁ - t₂ + m₂ - t₃ + m₃ = m₁ - (t₂ + (t₃ - m₂)) + (m₂ - t₃ + m₃) := by
    rw [left, Nat.add_comm (m₂ - t₃), Nat.add_assoc]
  have keep : max (max (k₁ - (t₂ - m₁)) (k₂ - (m₁ - t₂)) - (t₃ - (m₁ - t₂ + m₂)))
        (k₃ - (m₁ - t₂ + m₂ - t₃)) =
      max (k₁ - (t₂ + (t₃ - m₂) - m₁))
        (max (k₂ - (t₃ - m₂)) (k₃ - (m₂ - t₃)) - (m₁ - (t₂ + (t₃ - m₂)))) := by
    rw [left, ← taken, ← Nat.sub_max_sub_right, ← Nat.sub_max_sub_right, Nat.sub_sub, Nat.sub_sub,
      Nat.sub_sub, Nat.sub_sub, between, max_assoc]
  have guards := guards_assoc e₁ e₂ e₃ known asked
  ext r
  simp only [Option.bind_eq_some_iff, andThen_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨first, rfl⟩, second, rfl⟩
    obtain ⟨first', second'⟩ := guards.mp ⟨first, second⟩
    exact ⟨_, ⟨first', rfl⟩, second', by rw [take, keep, make, Bool.or_assoc]⟩
  · rintro ⟨_, ⟨first, rfl⟩, second, rfl⟩
    obtain ⟨first', second'⟩ := guards.mpr ⟨first, second⟩
    exact ⟨_, ⟨first', rfl⟩, second', by rw [take, keep, make, Bool.or_assoc]⟩

/-! ### The least of the summands -/

/-- Every overlap that the two rules allow has a positive multiplicity. -/
theorem mult_pos {r₂ r₁ : SingleRule} {ov : Overlap1} (valid : Overlap1.Valid r₂ r₁ ov) :
    0 < Overlap1.mult r₂ r₁ ov := by
  obtain ⟨_, _, _, _, _, _⟩ := valid
  unfold Overlap1.mult
  dsimp only
  refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_) ?_ <;>
  exact Nat.choose_pos (by omega)

/-- **The summands of the formal sum are the rules of the overlaps.** -/
theorem mem_support_compose1_iff {r₂ r₁ r : SingleRule} :
    r ∈ (compose1 r₂ r₁).support ↔
      ∃ ov, Overlap1.Valid r₂ r₁ ov ∧ r = Overlap1.composedRule r₂ r₁ ov := by
  constructor
  · intro member
    obtain ⟨ov, candidate, inSingle⟩ :=
      Finset.mem_biUnion.mp (Finsupp.support_finsetSum member)
    exact ⟨ov, (Overlap1.mem_candidates_iff _ _ _).mp candidate,
      Finset.mem_singleton.mp (Finsupp.support_single_subset inSingle)⟩
  · rintro ⟨ov, valid, rfl⟩
    rw [Finsupp.mem_support_iff, compose1, Finsupp.finsetSum_apply]
    refine (Nat.pos_iff_ne_zero.mp ?_)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      ((Overlap1.mem_candidates_iff _ _ _).mpr valid))
    rw [Finsupp.single_eq_same]
    exact mult_pos valid

/-- **The composite is a summand of the formal sum.** -/
theorem mem_support_compose1 {r₁ r₂ r : SingleRule} (h : r₁.andThen r₂ = some r) :
    r ∈ (compose1 r₂ r₁).support := by
  unfold andThen at h
  rw [Option.ite_none_right_eq_some] at h
  exact mem_support_compose1_iff.mpr ⟨_, h.1, (Option.some_inj.mp h.2).symm⟩

/-- **It asks the least of all summands**: whenever another summand has a match, the composite
exists and has one, and it takes no more. -/
theorem andThen_least {r₁ r₂ r : SingleRule} (member : r ∈ (compose1 r₂ r₁).support) :
    ∃ least, r₁.andThen r₂ = some least ∧ least.take ≤ r.take ∧
      ∀ x, 0 < r.matchesCount x → 0 < least.matchesCount x := by
  obtain ⟨ov, ⟨a, b, c, d, first, second⟩, rfl⟩ := mem_support_compose1_iff.mp member
  refine ⟨_, andThen_eq_some_iff.mpr ⟨⟨fun h => ?_, fun h => ?_⟩, rfl⟩, ?_, fun x => ?_⟩
  · have := first h; omega
  · have := second h; omega
  · dsimp only [Overlap1.composedRule]; omega
  · rw [matchesCount_pos_iff, matchesCount_pos_iff]
    dsimp only [Overlap1.composedRule]
    rintro ⟨covers, exact⟩
    refine ⟨by omega, fun h => ?_⟩
    have total := exact h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have := first h; omega
    · have := second h; omega

/-! ### Leading a rule back -/

/-- The rule that leads back: it takes what `r` makes and makes what `r` takes. -/
def reverse (r : SingleRule) : SingleRule := ⟨r.make, r.keep, r.take, r.exhaust⟩

@[simp] theorem reverse_reverse (r : SingleRule) : r.reverse.reverse = r := rfl

/-- **A count is the result of a rule exactly when the reverse leads back from it.** So it is the
result of at most one count. -/
theorem step_eq_some_iff_reverse {r : SingleRule} {x y : ℕ} :
    r.step x = some y ↔ r.reverse.step y = some x := by
  simp only [step_eq_some_iff, reverse]
  constructor <;> rintro ⟨covers, exact, result⟩ <;>
  exact ⟨by omega, fun h => by have := exact h; omega, by omega⟩

/-- The composite is led back by the reverses in the opposite order. -/
theorem reverse_andThen (r₁ r₂ : SingleRule) :
    (r₁.andThen r₂).map reverse = r₂.reverse.andThen r₁.reverse := by
  ext r
  simp only [Option.map_eq_some_iff, andThen_eq_some_iff, reverse]
  constructor
  · rintro ⟨_, ⟨⟨first, second⟩, rfl⟩, rfl⟩
    exact ⟨⟨second, first⟩, by
      rw [Nat.add_comm (r₁.make - r₂.take), Nat.add_comm r₁.take, max_comm, Bool.or_comm]⟩
  · rintro ⟨⟨second, first⟩, rfl⟩
    exact ⟨_, ⟨⟨first, second⟩, rfl⟩, by
      rw [Nat.add_comm (r₁.make - r₂.take), Nat.add_comm r₁.take, max_comm, Bool.or_comm]⟩

/-- Forth, back and forth again is forth. -/
theorem andThen_reverse_andThen (r : SingleRule) :
    (r.andThen r.reverse).bind (·.andThen r) = some r := by
  obtain ⟨t, k, m, e⟩ := r
  rw [Option.bind_eq_some_iff]
  refine ⟨⟨t, k, t, e⟩, andThen_eq_some_iff.mpr ⟨⟨by simp [reverse], by simp [reverse]⟩, ?_⟩,
    andThen_eq_some_iff.mpr ⟨⟨by simp, by simp⟩, ?_⟩⟩ <;> simp [reverse]

/-- A rule is its own square exactly when it makes as much as it takes. -/
theorem idempotent_iff {r : SingleRule} : r.andThen r = some r ↔ r.take = r.make := by
  obtain ⟨t, k, m, e⟩ := r
  rw [andThen_eq_some_iff]
  simp only [SingleRule.mk.injEq, Bool.or_self, and_true]
  constructor
  · rintro ⟨_, _, _, _⟩; omega
  · rintro rfl; exact ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩, by omega, by omega, by omega⟩

/-- Two rules that are their own squares can be exchanged. -/
theorem idempotents_comm {r₁ r₂ : SingleRule} (h₁ : r₁.take = r₁.make) (h₂ : r₂.take = r₂.make) :
    r₁.andThen r₂ = r₂.andThen r₁ := by
  obtain ⟨t₁, k₁, m₁, e₁⟩ := r₁
  obtain ⟨t₂, k₂, m₂, e₂⟩ := r₂
  dsimp only at h₁ h₂
  subst h₁ h₂
  ext r
  rw [andThen_eq_some_iff, andThen_eq_some_iff]
  dsimp only
  rw [and_comm (a := e₁ = true → _), Bool.or_comm, max_comm,
    show t₁ + (t₂ - t₁) = t₂ + (t₁ - t₂) by omega,
    show t₁ - t₂ + t₂ = t₂ - t₁ + t₁ by omega]

end SingleRule

/-! ## Many species -/

namespace Rule

variable {R : Type*} [DecidableEq R]

/-- A rule has a match on a bag exactly when it has one for every species. -/
theorem matchesBag_pos_iff (r : Rule R) (X : R →₀ ℕ) :
    0 < r.matchesBag X ↔ ∀ a, 0 < (r.atSpecies a).matchesCount (X a) := by
  constructor
  · intro h a
    by_cases member : a ∈ r.support
    · exact Nat.pos_of_ne_zero fun zero => h.ne' (Finset.prod_eq_zero member zero)
    · rw [atSpecies_eq_id_of_notMem_support member, SingleRule.id_matchesCount]
      exact Nat.one_pos
  · exact fun h => Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => (h a).ne')

/-- The partial function of a rule on bags. -/
noncomputable def step (r : Rule R) (X : R →₀ ℕ) : Option (R →₀ ℕ) :=
  if 0 < r.matchesBag X then some (r.nextBag X) else none

theorem step_eq_some_iff {r : Rule R} {X Y : R →₀ ℕ} :
    r.step X = some Y ↔ ∀ a, (r.atSpecies a).step (X a) = some (Y a) := by
  unfold step SingleRule.step
  simp only [Option.ite_none_right_eq_some, Option.some_inj, matchesBag_pos_iff, Finsupp.ext_iff,
    nextBag_apply, forall_and]
  exact Iff.rfl

/-- **`r₁` and then `r₂`, as one rule**, species by species. There is none when the zero-residual
guard of one step contradicts the counts of the other. -/
noncomputable def andThen (r₁ r₂ : Rule R) : Option (Rule R) :=
  if (∀ a ∈ r₁.exhaust, r₂.take a + r₂.keep a ≤ r₁.make a + r₁.keep a) ∧
      ∀ a ∈ r₂.exhaust, r₁.make a + r₁.keep a ≤ r₂.take a + r₂.keep a then
    some {
      take := r₁.take + (r₂.take - r₁.make)
      keep := (r₁.keep - (r₂.take - r₁.make)) ⊔ (r₂.keep - (r₁.make - r₂.take))
      make := r₁.make - r₂.take + r₂.make
      exhaust := r₁.exhaust ∪ r₂.exhaust }
  else none

/-- The composite is the composite of each species. -/
theorem andThen_eq_some_iff {r₁ r₂ r : Rule R} :
    r₁.andThen r₂ = some r ↔
      ∀ a, (r₁.atSpecies a).andThen (r₂.atSpecies a) = some (r.atSpecies a) := by
  unfold andThen
  simp only [Option.ite_none_right_eq_some, Option.some_inj, SingleRule.andThen_eq_some_iff,
    atSpecies, decide_eq_true_eq, forall_and]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro rfl a
    simp [Bool.decide_or]
  · refine Rule.ext_atSpecies fun a => ?_
    rw [show r.atSpecies a = _ from h a]
    simp [atSpecies, Bool.decide_or]

/-- Where every species has a composite, the rules have one. -/
theorem exists_andThen {r₁ r₂ : Rule R}
    (h : ∀ a, ∃ s, (r₁.atSpecies a).andThen (r₂.atSpecies a) = some s) :
    ∃ r, r₁.andThen r₂ = some r := by
  unfold andThen
  rw [ite_eq_left]
  · exact ⟨_, rfl⟩
  · refine ⟨fun a member => ?_, fun a member => ?_⟩ <;>
    obtain ⟨_, h⟩ := h a <;>
    have := (SingleRule.andThen_eq_some_iff.mp h).1
    · exact this.1 (decide_eq_true member)
    · exact this.2 (decide_eq_true member)

/-- **The partial function of the composite is the composition of the partial functions**: the
composite has a match exactly where the two steps can be taken in turn, and has their result. -/
theorem step_andThen (r₁ r₂ : Rule R) (X : R →₀ ℕ) :
    (r₁.andThen r₂).bind (·.step X) = (r₁.step X).bind r₂.step := by
  ext Z
  have single (a : R) := SingleRule.step_andThen (r₁.atSpecies a) (r₂.atSpecies a) (X a)
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨r, composite, result⟩
    have each (a : R) : ((r₁.atSpecies a).step (X a)).bind (r₂.atSpecies a).step = some (Z a) := by
      rw [← single a, Option.bind_eq_some_iff]
      exact ⟨_, andThen_eq_some_iff.mp composite a, step_eq_some_iff.mp result a⟩
    simp only [Option.bind_eq_some_iff] at each
    have first : r₁.step X = some (r₁.nextBag X) := by
      unfold step
      refine ite_eq_left ((matchesBag_pos_iff r₁ X).mpr fun a => ?_)
      obtain ⟨_, h, _⟩ := each a
      exact (Option.ite_none_right_eq_some.mp h).1
    refine ⟨_, first, step_eq_some_iff.mpr fun a => ?_⟩
    obtain ⟨y, h, h'⟩ := each a
    rw [step_eq_some_iff.mp first a, Option.some_inj] at h
    rw [h]
    exact h'
  · rintro ⟨Y, first, second⟩
    have each (a : R) : ((r₁.atSpecies a).andThen (r₂.atSpecies a)).bind (·.step (X a)) =
        some (Z a) := by
      rw [single a, Option.bind_eq_some_iff]
      exact ⟨_, step_eq_some_iff.mp first a, step_eq_some_iff.mp second a⟩
    simp only [Option.bind_eq_some_iff] at each
    obtain ⟨r, composite⟩ := exists_andThen fun a => (each a).imp fun _ h => h.1
    refine ⟨r, composite, step_eq_some_iff.mpr fun a => ?_⟩
    obtain ⟨s, h, h'⟩ := each a
    rw [andThen_eq_some_iff.mp composite a, Option.some_inj] at h
    rw [h]
    exact h'

/-- Every rule has a match on the bag of what it takes and keeps. -/
theorem step_take_add_keep (r : Rule R) : r.step (r.take + r.keep) = some (r.keep + r.make) := by
  refine step_eq_some_iff.mpr fun a => SingleRule.step_eq_some_iff.mpr ?_
  have asked : (r.take + r.keep) a = r.take a + r.keep a := Finsupp.add_apply ..
  have result : (r.keep + r.make) a = r.keep a + r.make a := Finsupp.add_apply ..
  exact ⟨asked.ge, fun _ => asked, by rw [asked, result]; dsimp only [atSpecies]; omega⟩

/-- **There is no composite exactly when there is no bag on which the steps run in turn.** -/
theorem andThen_eq_none_iff {r₁ r₂ : Rule R} :
    r₁.andThen r₂ = none ↔ ∀ X, (r₁.step X).bind r₂.step = none := by
  constructor
  · intro h X
    rw [← step_andThen, h]
    rfl
  · intro h
    rw [Option.eq_none_iff_forall_ne_some]
    intro r composite
    have := h (r.take + r.keep)
    rw [← step_andThen, composite, Option.bind_some, step_take_add_keep] at this
    cases this

@[simp] theorem id_andThen (r : Rule R) : id.andThen r = some r :=
  andThen_eq_some_iff.mpr fun a => by rw [id_atSpecies, SingleRule.id_andThen]

@[simp] theorem andThen_id (r : Rule R) : r.andThen id = some r :=
  andThen_eq_some_iff.mpr fun a => by rw [id_atSpecies, SingleRule.andThen_id]

/-- **Associativity**, with the composites that do not exist on either side the same. -/
theorem andThen_assoc (r₁ r₂ r₃ : Rule R) :
    (r₁.andThen r₂).bind (·.andThen r₃) = (r₂.andThen r₃).bind r₁.andThen := by
  have single (a : R) :=
    SingleRule.andThen_assoc (r₁.atSpecies a) (r₂.atSpecies a) (r₃.atSpecies a)
  ext r
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s, first, second⟩
    have each (a : R) : ((r₂.atSpecies a).andThen (r₃.atSpecies a)).bind
        (r₁.atSpecies a).andThen = some (r.atSpecies a) := by
      rw [← single a, Option.bind_eq_some_iff]
      exact ⟨_, andThen_eq_some_iff.mp first a, andThen_eq_some_iff.mp second a⟩
    simp only [Option.bind_eq_some_iff] at each
    obtain ⟨s', composite⟩ := exists_andThen fun a => (each a).imp fun _ h => h.1
    refine ⟨s', composite, andThen_eq_some_iff.mpr fun a => ?_⟩
    obtain ⟨_, h, h'⟩ := each a
    rw [andThen_eq_some_iff.mp composite a, Option.some_inj] at h
    rw [h]
    exact h'
  · rintro ⟨s, first, second⟩
    have each (a : R) : ((r₁.atSpecies a).andThen (r₂.atSpecies a)).bind
        (·.andThen (r₃.atSpecies a)) = some (r.atSpecies a) := by
      rw [single a, Option.bind_eq_some_iff]
      exact ⟨_, andThen_eq_some_iff.mp first a, andThen_eq_some_iff.mp second a⟩
    simp only [Option.bind_eq_some_iff] at each
    obtain ⟨s', composite⟩ := exists_andThen fun a => (each a).imp fun _ h => h.1
    refine ⟨s', composite, andThen_eq_some_iff.mpr fun a => ?_⟩
    obtain ⟨_, h, h'⟩ := each a
    rw [andThen_eq_some_iff.mp composite a, Option.some_inj] at h
    rw [h]
    exact h'

/-! ### The least of the summands -/

/-- The support of the formal sum, species by species. -/
theorem mem_support_compose_iff {r₁ r₂ r : Rule R} :
    r ∈ (compose r₂ r₁).support ↔
      ∀ a, r.atSpecies a ∈ (compose1 (r₂.atSpecies a) (r₁.atSpecies a)).support := by
  rw [Finsupp.mem_support_iff, compose_apply r₂ r₁ r (Finset.Subset.refl _), Finset.prod_ne_zero_iff]
  simp only [Finsupp.mem_support_iff]
  refine ⟨fun h a => ?_, fun h a _ => h a⟩
  by_cases member : a ∈ r₂.support ∪ r₁.support ∪ r.support
  · exact h a member
  · simp only [Finset.mem_union, not_or] at member
    rw [atSpecies_eq_id_of_notMem_support member.1.1, atSpecies_eq_id_of_notMem_support member.1.2,
      atSpecies_eq_id_of_notMem_support member.2, compose1_id_left, Finsupp.single_eq_same]
    exact Nat.one_ne_zero

/-- **The composite is a summand of the formal sum.** -/
theorem mem_support_compose {r₁ r₂ r : Rule R} (h : r₁.andThen r₂ = some r) :
    r ∈ (compose r₂ r₁).support :=
  mem_support_compose_iff.mpr fun a => SingleRule.mem_support_compose1 (andThen_eq_some_iff.mp h a)

/-- **It asks the least of all summands**: on a bag on which some summand has a match, the
composite exists and has one; and it takes no more than the summand does. -/
theorem andThen_least {r₁ r₂ r : Rule R} (member : r ∈ (compose r₂ r₁).support) :
    ∃ least, r₁.andThen r₂ = some least ∧ least.take ≤ r.take ∧
      ∀ X, 0 < r.matchesBag X → 0 < least.matchesBag X := by
  have each (a : R) := SingleRule.andThen_least (mem_support_compose_iff.mp member a)
  obtain ⟨least, composite⟩ := exists_andThen fun a => (each a).imp fun _ h => h.1
  have least_eq (a : R) : least.take a ≤ r.take a ∧
      ∀ x, 0 < (r.atSpecies a).matchesCount x → 0 < (least.atSpecies a).matchesCount x := by
    obtain ⟨s, h, taken, asks⟩ := each a
    rw [andThen_eq_some_iff.mp composite a, Option.some_inj] at h
    subst h
    exact ⟨taken, asks⟩
  refine ⟨least, composite, fun a => (least_eq a).1, fun X => ?_⟩
  rw [matchesBag_pos_iff, matchesBag_pos_iff]
  exact fun h a => (least_eq a).2 _ (h a)

/-! ### Leading a rule back -/

/-- The rule that leads back: it takes what `r` makes and makes what `r` takes. -/
def reverse (r : Rule R) : Rule R := ⟨r.make, r.keep, r.take, r.exhaust⟩

omit [DecidableEq R] in
@[simp] theorem reverse_reverse (r : Rule R) : r.reverse.reverse = r := rfl

@[simp] theorem reverse_atSpecies (r : Rule R) (a : R) :
    r.reverse.atSpecies a = (r.atSpecies a).reverse := rfl

/-- **A bag is the result of a rule exactly when the reverse leads back from it.** So it is the
result of at most one bag: what the rule kept and made is there, its zero-residual guards agree,
and what it took can be put back. -/
theorem step_eq_some_iff_reverse {r : Rule R} {X Y : R →₀ ℕ} :
    r.step X = some Y ↔ r.reverse.step Y = some X := by
  rw [step_eq_some_iff, step_eq_some_iff]
  exact forall_congr' fun a => SingleRule.step_eq_some_iff_reverse

/-- The composite is led back by the reverses in the opposite order. -/
theorem reverse_andThen (r₁ r₂ : Rule R) :
    (r₁.andThen r₂).map reverse = r₂.reverse.andThen r₁.reverse := by
  have single (a : R) := SingleRule.reverse_andThen (r₁.atSpecies a) (r₂.atSpecies a)
  ext r
  rw [Option.map_eq_some_iff, andThen_eq_some_iff]
  simp only [reverse_atSpecies, ← single, Option.map_eq_some_iff, andThen_eq_some_iff]
  constructor
  · rintro ⟨s, h, rfl⟩ a
    exact ⟨_, h a, rfl⟩
  · intro h
    refine ⟨r.reverse, fun a => ?_, rfl⟩
    obtain ⟨s, h, same⟩ := h a
    rw [reverse_atSpecies, ← same, SingleRule.reverse_reverse]
    exact h

/-- A rule is its own square exactly when it makes what it takes. -/
theorem idempotent_iff {r : Rule R} : r.andThen r = some r ↔ r.take = r.make := by
  simp only [andThen_eq_some_iff, SingleRule.idempotent_iff, Finsupp.ext_iff]
  rfl

/-- Two rules that are their own squares can be exchanged. -/
theorem idempotents_comm {r₁ r₂ : Rule R} (h₁ : r₁.take = r₁.make) (h₂ : r₂.take = r₂.make) :
    r₁.andThen r₂ = r₂.andThen r₁ := by
  have single (a : R) := SingleRule.idempotents_comm (r₁ := r₁.atSpecies a)
    (r₂ := r₂.atSpecies a) (DFunLike.congr_fun h₁ a) (DFunLike.congr_fun h₂ a)
  ext r
  simp only [andThen_eq_some_iff, single]

/-- Forth, back and forth again is forth. -/
theorem andThen_reverse_andThen (r : Rule R) :
    (r.andThen r.reverse).bind (·.andThen r) = some r := by
  have single (a : R) := SingleRule.andThen_reverse_andThen (r.atSpecies a)
  simp only [Option.bind_eq_some_iff] at single ⊢
  obtain ⟨s, composite⟩ := exists_andThen (r₁ := r) (r₂ := r.reverse) fun a =>
    (single a).imp fun _ h => h.1
  refine ⟨s, composite, andThen_eq_some_iff.mpr fun a => ?_⟩
  obtain ⟨_, h, h'⟩ := single a
  rw [← reverse_atSpecies, andThen_eq_some_iff.mp composite a, Option.some_inj] at h
  rw [h]
  exact h'

/-! ### Readers -/

omit [DecidableEq R] in
/-- A rule that neither takes nor makes. -/
structure Reads (r : Rule R) : Prop where
  take : r.take = 0
  make : r.make = 0

namespace Reads

variable {r₁ r₂ r : Rule R}

/-- A reader is its own square: what it saw may be asked again. -/
theorem andThen_self (h : r.Reads) : r.andThen r = some r :=
  idempotent_iff.mpr (h.take.trans h.make.symm)

/-- Two readers can be exchanged. -/
theorem comm (h₁ : r₁.Reads) (h₂ : r₂.Reads) : r₁.andThen r₂ = r₂.andThen r₁ :=
  idempotents_comm (h₁.take.trans h₁.make.symm) (h₂.take.trans h₂.make.symm)

/-- Two readers make a reader. It needs as many copies as the one that needs more. -/
theorem andThen (h₁ : r₁.Reads) (h₂ : r₂.Reads) (h : r₁.andThen r₂ = some r) :
    r.Reads ∧ r.keep = r₁.keep ⊔ r₂.keep ∧ r.exhaust = r₁.exhaust ∪ r₂.exhaust := by
  unfold Rule.andThen at h
  obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.mp h
  obtain rfl := Option.some_inj.mp h
  refine ⟨⟨?_, ?_⟩, ?_, rfl⟩ <;> simp [h₁.take, h₁.make, h₂.take, h₂.make]

/-- A reader leaves the bag as it is. -/
theorem step_eq_some_iff (h : r.Reads) {X Y : R →₀ ℕ} :
    r.step X = some Y ↔ 0 < r.matchesBag X ∧ Y = X := by
  unfold Rule.step nextBag
  rw [Option.ite_none_right_eq_some, Option.some_inj, h.take, h.make, tsub_zero, add_zero, eq_comm]

end Reads

/-! ### Paths of rules -/

/-- The composite of rules taken one after the other, where there is one. -/
noncomputable def composite : List (Rule R) → Option (Rule R)
  | [] => some id
  | r :: rest => (composite rest).bind r.andThen

/-- Rules applied one after the other to a bag. -/
noncomputable def steps : List (Rule R) → (R →₀ ℕ) → Option (R →₀ ℕ)
  | [], X => some X
  | r :: rest, X => (r.step X).bind (steps rest)

@[simp] theorem step_id (X : R →₀ ℕ) : id.step X = some X := by
  simp [step]

/-- **The partial function of the composite of a path is the path run on the bag.** -/
theorem step_composite (rules : List (Rule R)) (X : R →₀ ℕ) :
    (composite rules).bind (·.step X) = steps rules X := by
  induction rules generalizing X with
  | nil => exact step_id X
  | cons r rest ih =>
    rw [composite, steps, Option.bind_assoc]
    simp only [step_andThen]
    rw [Option.bind_comm]
    simp only [ih]

/-- The composite of two paths in turn is the composite of their composites. -/
theorem composite_append (first second : List (Rule R)) :
    composite (first ++ second) =
      (composite first).bind fun r => (composite second).bind r.andThen := by
  induction first with
  | nil => simp [composite]
  | cons r rest ih =>
    rw [List.cons_append, composite, composite, ih, Option.bind_assoc, Option.bind_assoc]
    refine congrArg _ (funext fun s => ?_)
    rw [Option.bind_assoc]
    simp only [← andThen_assoc]
    rw [Option.bind_comm]

end Rule

end Mettapedia.Algebra.RuleAlgebra
