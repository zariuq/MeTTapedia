module

public import Mettapedia.Logic.WorldModel.DefiniteViews.VisibleClasses

/-!
# The price of being reconstructible

A mind shows the class of its picture.  Who knows the class and a private tag of `b` bits is to be able to say which
picture it is.  So no class may contain more than `B = 2 ^ b` pictures.  How cheap can a division into such classes be,
and how much does the mind itself have to remember?

* `packed_le_classPrice`: no division of `N` pictures into classes of at most `B` is worth less than
  `N / B * H B + H (N % B)`: fill as many classes as possible.  `exists_packed` attains it.
* `exists_classes_iff`: with `r` labels it is possible exactly if `N ≤ r * B`; more labels do not make it cheaper.
* `classPrice_of_rotation`: if the visible class has to follow a rotation of all pictures, all classes are equally large.
  So for a prime number of pictures either nothing is shown or everything (`all_or_nothing`), and packing is no option.
* `anonymous_redraw`: the mind need not remember a hidden order.  It is enough to remember the present picture, that is,
  its tag, and to draw afresh when the picture is lost.  What is drawn has to be unknown to others only from then on.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uW uL uP uK

/-! ## Filling the classes -/

section Packing

/-- What `N` pictures are worth in classes of size `B`, as many as can be filled, and one with the rest. -/
noncomputable def packed (B N : ℕ) : ℝ≥0∞ := (N / B : ℕ) * harmonicSum B + harmonicSum (N % B)

@[simp] theorem packed_zero (B : ℕ) : packed B 0 = 0 := by simp [packed]

/-- One more class of at most `B` pictures adds at least what it adds to filled classes. -/
theorem packed_add_le {B : ℕ} (positive : 0 < B) (N : ℕ) {n : ℕ} (small : n ≤ B) :
    packed B (N + n) ≤ packed B N + harmonicSum n := by
  have split := Nat.div_add_mod N B
  have rest := Nat.mod_lt N positive
  set q := N / B
  set r := N % B
  have total : N + n = r + n + B * q := by omega
  unfold packed
  rw [total, Nat.add_mul_div_left _ _ positive, Nat.add_mul_mod_self_left]
  change _ ≤ (q : ℝ≥0∞) * harmonicSum B + harmonicSum r + harmonicSum n
  rcases Nat.lt_or_ge (r + n) B with less | more
  · rw [Nat.div_eq_of_lt less, Nat.mod_eq_of_lt less, zero_add, add_assoc]
    exact add_le_add le_rfl (harmonicSum_add_le r n)
  · obtain ⟨s, equal⟩ := Nat.exists_eq_add_of_le more
    have small : s < B := by omega
    have one : (r + n) / B = 1 := by
      rw [equal, Nat.add_comm, Nat.add_div_right _ positive, Nat.div_eq_of_lt small]
    have two : (r + n) % B = s := by rw [equal, Nat.add_mod_left, Nat.mod_eq_of_lt small]
    rw [one, two]
    -- a full class and `s` are worth no more than `r` and `n`
    have trade : harmonicSum B + harmonicSum s ≤ harmonicSum r + harmonicSum n := by
      have := harmonicSum_exchange (s := s) (n := n) (by omega) (B - n)
      rwa [show n + (B - n) = B by omega, show s + (B - n) = r by omega, add_comm (harmonicSum n)] at this
    calc ((1 + q : ℕ) : ℝ≥0∞) * harmonicSum B + harmonicSum s
        = q * harmonicSum B + (harmonicSum B + harmonicSum s) := by push_cast; ring
      _ ≤ q * harmonicSum B + (harmonicSum r + harmonicSum n) := add_le_add le_rfl trade
      _ = _ := by ring

theorem packed_sum_le {κ : Type uK} {B : ℕ} (positive : 0 < B) (J : Finset κ) (size : κ → ℕ) (small : ∀ c, size c ≤ B) :
    packed B (∑ c ∈ J, size c) ≤ ∑ c ∈ J, harmonicSum (size c) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert c J new ih =>
    rw [Finset.sum_insert new, Finset.sum_insert new, add_comm (size c), add_comm (harmonicSum (size c))]
    exact (packed_add_le positive _ (small c)).trans (add_le_add ih le_rfl)

variable {α : Type uP} {κ : Type uK} [Fintype κ]

open Classical in
/-- **No division into classes of at most `B` pictures is cheaper than to fill the classes.** -/
theorem packed_le_classPrice {B : ℕ} (positive : 0 < B) (cls : α → κ) (S : Finset α)
    (small : ∀ c, (S.filter fun p => cls p = c).card ≤ B) : packed B S.card ≤ classPrice cls S := by
  have total : S.card = ∑ c, (S.filter fun p => cls p = c).card :=
    Finset.card_eq_sum_card_fiberwise fun p _ => Finset.mem_coe.mpr (Finset.mem_univ (cls p))
  rw [total]
  exact packed_sum_le positive Finset.univ _ small

/-- **To fill the classes is possible**: number the pictures, and let the class be the number divided by `B`.  The tag
is the rest. -/
theorem exists_packed {B : ℕ} (positive : 0 < B) {N r : ℕ} (enough : N ≤ r * B) :
    ∃ cls : Fin N → Fin r, (∀ p q, cls p = cls q → (p : ℕ) % B = q % B → p = q) ∧
      classPrice cls Finset.univ = packed B N := by
  have small (p : Fin N) : (p : ℕ) / B < r := by
    rw [Nat.div_lt_iff_lt_mul positive]
    exact p.isLt.trans_le enough
  refine ⟨fun p => ⟨p / B, small p⟩, fun p q same rest => ?_, ?_⟩
  · have := congrArg Fin.val same
    simp only at this
    refine Fin.ext ?_
    rw [← Nat.div_add_mod p B, ← Nat.div_add_mod q B, this, rest]
  · -- class `c` consists of the numbers from `c * B` on
    have size (c : Fin r) : (Finset.univ.filter fun p : Fin N => (⟨p / B, small p⟩ : Fin r) = c).card =
        if (c : ℕ) < N / B then B else if (c : ℕ) = N / B then N % B else 0 := by
      have image : (Finset.univ.filter fun p : Fin N => (⟨p / B, small p⟩ : Fin r) = c).map Fin.valEmbedding =
          Finset.Ico (c * B) (min N (c * B + B)) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico,
          lt_min_iff]
        constructor
        · rintro ⟨p, same, rfl⟩
          have := congrArg Fin.val same
          simp only at this
          have one := Nat.div_add_mod (p : ℕ) B
          have two := Nat.mod_lt (p : ℕ) positive
          rw [this, mul_comm] at one
          exact ⟨by omega, p.isLt, by omega⟩
        · rintro ⟨low, less, high⟩
          refine ⟨⟨x, less⟩, Fin.ext ?_, rfl⟩
          exact Nat.div_eq_of_lt_le low (by rw [Nat.succ_mul]; exact high)
      rw [← Finset.card_map Fin.valEmbedding, image, Nat.card_Ico]
      have split := Nat.div_add_mod N B
      have rest := Nat.mod_lt N positive
      rw [mul_comm] at split
      split
      · next less =>
        have : (c + 1) * B ≤ N / B * B := Nat.mul_le_mul_right B less
        rw [Nat.succ_mul] at this
        rw [min_eq_right (by omega)]
        omega
      · next notLess =>
        split
        · next equal => rw [equal, min_eq_left (by omega)]; omega
        · next other =>
          have : (N / B + 1) * B ≤ c * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.succ_mul] at this
          have := min_le_left N (c * B + B)
          omega
    have le : N / B ≤ r := by
      rw [Nat.div_le_iff_le_mul_add_pred positive, mul_comm]
      omega
    calc classPrice (fun p : Fin N => (⟨p / B, small p⟩ : Fin r)) Finset.univ
        = ∑ c : Fin r, harmonicSum (if (c : ℕ) < N / B then B else if (c : ℕ) = N / B then N % B else 0) := by
          rw [classPrice_eq]
          exact Finset.sum_congr rfl fun c _ => by rw [size c]
      _ = ∑ c ∈ Finset.range r, harmonicSum (if c < N / B then B else if c = N / B then N % B else 0) :=
          (Finset.sum_range fun c => harmonicSum (if c < N / B then B else if c = N / B then N % B else 0)).symm
      _ = packed B N := by
          obtain ⟨d, equal⟩ := Nat.exists_eq_add_of_le le
          have full : ∑ c ∈ Finset.range (N / B),
              harmonicSum (if c < N / B then B else if c = N / B then N % B else 0) = (N / B : ℕ) * harmonicSum B := by
            rw [Finset.sum_congr rfl fun c member => by rw [ite_eq_left (Finset.mem_range.mp member)], Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
          rw [equal, Finset.sum_range_add, full, packed]
          congr 1
          cases d with
          | zero =>
            have none : N % B = 0 := by
              have split := Nat.div_add_mod N B
              have : r * B = B * (N / B) := by rw [equal, add_zero, mul_comm]
              omega
            simp [none]
          | succ d =>
            rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => ?_, zero_add]
            · simp
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), harmonicSum_zero]

omit [Fintype κ] in
open Classical in
/-- If the class and a tag with `B` values determine the picture, no class has more than `B` pictures. -/
theorem card_class_le {B : ℕ} {cls : α → κ} {S : Finset α} (tag : α → Fin B)
    (reads : ∀ p ∈ S, ∀ q ∈ S, cls p = cls q → tag p = tag q → p = q) (c : κ) :
    (S.filter fun p => cls p = c).card ≤ B := by
  have fits := Finset.card_le_card_of_injOn (s := S.filter fun p => cls p = c) (t := Finset.univ) tag
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) fun p hp q hq same => by
      obtain ⟨insideP, classP⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨insideQ, classQ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact reads p insideP q insideQ (classP.trans classQ.symm) same
  simpa using fits

/-- **The least price of a picture that can be reconstructed** from its class and a tag with `B` values, over all
divisions into classes, is `N / B * H B + H (N % B)`, minus one. -/
theorem least_reconstructible {B : ℕ} (positive : 0 < B) {N r : ℕ} (enough : N ≤ r * B) :
    IsLeast {x | ∃ (cls : Fin N → Fin r) (tag : Fin N → Fin B),
      (∀ p q, cls p = cls q → tag p = tag q → p = q) ∧ classPrice cls Finset.univ = x} (packed B N) := by
  constructor
  · obtain ⟨cls, reads, price⟩ := exists_packed positive enough
    exact ⟨cls, fun p => ⟨p % B, Nat.mod_lt _ positive⟩, fun p q same tags =>
      reads p q same (congrArg Fin.val tags), price⟩
  · rintro _ ⟨cls, tag, reads, rfl⟩
    have := packed_le_classPrice positive cls Finset.univ (card_class_le tag fun p _ q _ => reads p q)
    rwa [Finset.card_univ, Fintype.card_fin] at this

/-- **When it is possible at all**: `N` pictures can be told by one of `r` labels and one of `B` tags exactly if
`N ≤ r * B`. -/
theorem exists_classes_iff {N r B : ℕ} : (∃ (cls : Fin N → Fin r) (tag : Fin N → Fin B),
    ∀ p q, cls p = cls q → tag p = tag q → p = q) ↔ N ≤ r * B := by
  constructor
  · rintro ⟨cls, tag, reads⟩
    have := Fintype.card_le_of_injective (fun p => (cls p, tag p)) fun p q same =>
      reads p q (congrArg Prod.fst same) (congrArg Prod.snd same)
    simpa using this
  · intro enough
    rcases Nat.eq_zero_or_pos B with rfl | positive
    · obtain rfl : N = 0 := by omega
      exact ⟨fun p => p.elim0, fun p => p.elim0, fun p => p.elim0⟩
    · obtain ⟨cls, reads, _⟩ := exists_packed positive enough
      exact ⟨cls, fun p => ⟨p % B, Nat.mod_lt _ positive⟩, fun p q same tags =>
        reads p q same (congrArg Fin.val tags)⟩

/-- **What has to be public is divided piece by piece.**  If the class must show at least `must`, the least price adds up
over its values. -/
theorem packed_le_classPrice_of_mandatory {ν : Type*} [Fintype ν] {B : ℕ} (positive : 0 < B) (must : α → ν) (cls : α → κ)
    (tells : κ → ν) (same : ∀ p, must p = tells (cls p)) (S : Finset α) [DecidableEq ν] [DecidableEq κ]
    (small : ∀ c, (S.filter fun p => cls p = c).card ≤ B) :
    ∑ v, packed B (S.filter fun p => must p = v).card ≤ classPrice cls S := by
  classical
  have parts (v : ν) : (S.filter fun p => must p = v).card =
      ∑ c ∈ Finset.univ.filter (fun c => tells c = v), (S.filter fun p => cls p = c).card := by
    rw [← Finset.card_biUnion fun a _ b _ different => Finset.disjoint_left.mpr fun p ha hb =>
      different ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, same]
    exact ⟨fun ⟨inside, equal⟩ => ⟨_, equal, inside, rfl⟩, fun ⟨_, equal, inside, here⟩ => ⟨inside, here ▸ equal⟩⟩
  calc ∑ v, packed B (S.filter fun p => must p = v).card
      ≤ ∑ v, ∑ c ∈ Finset.univ.filter (fun c => tells c = v), harmonicSum (S.filter fun p => cls p = c).card :=
        Finset.sum_le_sum fun v _ => by rw [parts]; exact packed_sum_le positive _ _ small
    _ = ∑ c, harmonicSum (S.filter fun p => cls p = c).card := Finset.sum_fiberwise _ _ _
    _ = classPrice cls S := (classPrice_eq cls S).symm

end Packing

/-! ## Classes that have to follow a symmetry -/

section Rotation

variable {α : Type uP} {κ : Type uK} [Fintype α] {next : Equiv.Perm α} {cls : α → κ}

open Classical in
/-- If the class of a picture determines the class of the next one, and every picture is reached from every other one,
then all classes are equally large. -/
theorem card_class_of_rotation (follows : ∀ x y, cls x = cls y → cls (next x) = cls (next y))
    (around : ∀ x y, ∃ n : ℕ, (next ^ n) x = y) (x y : α) :
    (Finset.univ.filter fun z => cls z = cls x).card = (Finset.univ.filter fun z => cls z = cls y).card := by
  have grows (n : ℕ) (x : α) : (Finset.univ.filter fun z => cls z = cls x).card ≤
      (Finset.univ.filter fun z => cls z = cls ((next ^ n) x)).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (Finset.card_le_card_of_injOn next (fun z member => ?_) next.injective.injOn)
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        follows _ _ (Finset.mem_filter.mp (Finset.mem_coe.mp member)).2⟩)
  obtain ⟨n, there⟩ := around x y
  obtain ⟨k, back⟩ := around y x
  refine le_antisymm (by simpa [there] using grows n x) (by simpa [back] using grows k y)

variable [Fintype κ]

open Classical in
/-- **The price of classes that follow a rotation**: if the class of `x` has `d` pictures, then `d` divides the number `N`
of pictures, and the price is `N / d * H d`. -/
theorem classPrice_of_rotation (follows : ∀ x y, cls x = cls y → cls (next x) = cls (next y))
    (around : ∀ x y, ∃ n : ℕ, (next ^ n) x = y) (x : α) :
    let d := (Finset.univ.filter fun z => cls z = cls x).card
    d ∣ Fintype.card α ∧ classPrice cls Finset.univ = (Fintype.card α / d : ℕ) * harmonicSum d := by
  intro d
  have positive : 0 < d := Finset.card_pos.mpr ⟨x, by simp⟩
  let shown : Finset κ := Finset.univ.image cls
  have size (c : κ) (member : c ∈ shown) : (Finset.univ.filter fun z => cls z = c).card = d := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp member
    exact card_class_of_rotation follows around y x
  have empty (c : κ) (out : c ∉ shown) : (Finset.univ.filter fun z => cls z = c).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ here =>
      out (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, here⟩))
  have count : Fintype.card α = shown.card * d := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image cls Finset.univ]
    exact Finset.sum_const_nat size
  refine ⟨⟨shown.card, by rw [count, mul_comm]⟩, ?_⟩
  rw [classPrice_eq, count, Nat.mul_div_cancel _ positive,
    ← Finset.sum_subset (Finset.subset_univ shown) fun c _ out => by rw [empty c out, harmonicSum_zero],
    Finset.sum_congr rfl fun c member => by rw [size c member], Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- **All or nothing.**  For a prime number of pictures, a visible class that follows a rotation shows nothing, or it
shows the picture and coins are useless. -/
theorem all_or_nothing (prime : (Fintype.card α).Prime) (follows : ∀ x y, cls x = cls y → cls (next x) = cls (next y))
    (around : ∀ x y, ∃ n : ℕ, (next ^ n) x = y) :
    (∀ x y, cls x = cls y) ∨ Function.Injective cls ∧ classPrice cls Finset.univ = Fintype.card α := by
  obtain ⟨x⟩ : Nonempty α := Fintype.card_pos_iff.mp prime.pos
  obtain ⟨divides, price⟩ := classPrice_of_rotation follows around x
  rcases (Nat.dvd_prime prime).mp divides with single | whole
  · refine Or.inr ⟨fun y z same => ?_, by rw [price, single]; simp [harmonicSum]⟩
    have one := (card_class_of_rotation follows around y x).trans single
    obtain ⟨u, only⟩ := Finset.card_eq_one.mp one
    have hy : y ∈ ({u} : Finset α) := only ▸ by simp
    have hz : z ∈ ({u} : Finset α) := only ▸ by simp [same]
    rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz]
  · refine Or.inl fun y z => ?_
    have all : (Finset.univ.filter fun u => cls u = cls x) = Finset.univ :=
      Finset.eq_univ_of_card _ whole
    have member (u : α) : cls u = cls x := (Finset.mem_filter.mp (all.symm.subset (Finset.mem_univ u))).2
    rw [member y, member z]

end Rotation

/-! ## Drawing afresh -/

section Redraw

variable {World : Type uW} {Law : Type uL} {α : Type uP} {κ : Type uK} [Fintype α] [Nonempty α]
  {Sat : World → Law → Prop} {picture : World → α} {place : κ → ℕ} {cls : α → κ}

/-- New coins for each set of pictures that may be left when the present one is lost. -/
abbrev FreshDraws (α : Type uP) [Fintype α] : Type uP := Finset α → Numberings α

instance : MeasurableSpace (FreshDraws α) := ⊤

instance : DiscreteMeasurableSpace (FreshDraws α) := ⟨fun _ => trivial⟩

/-- All draws are equally likely, and those for different sets are independent. -/
noncomputable def uniformFreshDraws (α : Type uP) [Fintype α] : Measure (FreshDraws α) := uniformOn univ

instance : IsProbabilityMeasure (uniformFreshDraws α) := by
  have : Nonempty (FreshDraws α) := ⟨fun _ => Fintype.equivFin α⟩
  exact isProbabilityMeasure_uniformOn finite_univ univ_nonempty

open Classical in
/-- **Keep the picture as long as it is possible, and otherwise draw a new one.**  The draw uses coins that have not been
used before: the set of pictures that are left has just become smaller. -/
noncomputable def redraw (Sat : World → Law → Prop) (picture : World → α) (place : κ → ℕ) (cls : α → κ) (draws : FreshDraws α)
    (laws : List Law) : α :=
  laws.reverseRecOn (leader place cls (draws (remaining Sat picture [])) (remaining Sat picture []))
    fun before law held => if held ∈ remaining Sat picture (before ++ [law]) then held else
      leader place cls (draws (remaining Sat picture (before ++ [law]))) (remaining Sat picture (before ++ [law]))

open Classical in
theorem redraw_concat (draws : FreshDraws α) (laws : List Law) (law : Law) :
    redraw Sat picture place cls draws (laws ++ [law]) =
      if redraw Sat picture place cls draws laws ∈ remaining Sat picture (laws ++ [law]) then
        redraw Sat picture place cls draws laws else
          leader place cls (draws (remaining Sat picture (laws ++ [law]))) (remaining Sat picture (laws ++ [law])) := by
  rw [redraw, List.reverseRecOn_concat]
  rfl

theorem redraw_nil (draws : FreshDraws α) : redraw Sat picture place cls draws [] =
    leader place cls (draws (remaining Sat picture [])) (remaining Sat picture []) := by
  rw [redraw, List.reverseRecOn_nil]

/-- **Fresh draws are as good as a hidden order.**  Whoever remembers only the present picture, and draws again when it
is lost, is as anonymous as whoever hides an order of all pictures, and so pays the same. -/
theorem anonymous_redraw (Sat : World → Law → Prop) (picture : World → α) {place : κ → ℕ}
    (injective : Function.Injective place) (cls : α → κ) :
    Anonymous Sat picture cls (uniformFreshDraws α) (redraw Sat picture place cls) := by
  classical
  have honest (draws : FreshDraws α) (laws : List Law) (some : (remaining Sat picture laws).Nonempty) :
      redraw Sat picture place cls draws laws ∈ remaining Sat picture laws := by
    induction laws using List.reverseRecOn with
    | nil => rw [redraw_nil]; exact (leader_spec some).1
    | append_singleton laws law ih =>
      rw [redraw_concat]
      split
      · assumption
      · exact (leader_spec some).1
  -- the class is always the first one that has something left
  have first (draws : FreshDraws α) (laws : List Law) (q : α) (inside : q ∈ remaining Sat picture laws) :
      place (cls (redraw Sat picture place cls draws laws)) ≤ place (cls q) := by
    induction laws using List.reverseRecOn with
    | nil => rw [redraw_nil]; exact place_le_of_rank_le ((leader_spec ⟨q, inside⟩).2 q inside)
    | append_singleton laws law ih =>
      rw [redraw_concat]
      split
      · exact ih (remaining_append_subset Sat picture laws [law] inside)
      · exact place_le_of_rank_le ((leader_spec ⟨q, inside⟩).2 q inside)
  refine ⟨honest, fun draws laws law still => by rw [redraw_concat, ite_eq_left still], fun draws draws' laws some => ?_,
    fun x y same => ?_⟩
  · exact injective (le_antisymm (first draws laws _ (honest draws' laws some)) (first draws' laws _ (honest draws laws some)))
  · let s : FreshDraws α ≃ FreshDraws α := Equiv.arrowCongr (Equiv.refl _) (tradeOrder x y)
    refine ⟨s, ⟨Measurable.of_discrete, Measure.ext fun A _ => ?_⟩, fun draws laws hx hy => ?_⟩
    · have : Fintype (FreshDraws α) := Fintype.ofFinite _
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, uniformFreshDraws, uniformOn_univ, uniformOn_univ,
        ← Equiv.image_symm_eq_preimage, Measure.count_injective_image s.symm.injective]
    · have value (S : Finset α) : s draws S = tradeOrder x y (draws S) := by simp [s]
      have stays {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) (z : α) : exchange x y z ∈ S ↔ z ∈ S := by
        by_cases isX : z = x
        · rw [isX, exchange_left]; exact iff_of_true hy hx
        · by_cases isY : z = y
          · rw [isY, exchange_right]; exact iff_of_true hx hy
          · rw [exchange_of_ne isX isY]
      induction laws using List.reverseRecOn with
      | nil => rw [redraw_nil, redraw_nil, value, leader_tradeOrder same hx hy]
      | append_singleton laws law ih =>
        have before := ih (remaining_append_subset Sat picture laws [law] hx)
          (remaining_append_subset Sat picture laws [law] hy)
        rw [redraw_concat, redraw_concat, before, value]
        by_cases still : redraw Sat picture place cls draws laws ∈ remaining Sat picture (laws ++ [law])
        · rw [ite_eq_left still, ite_eq_left ((stays hx hy _).mpr still)]
        · rw [ite_eq_right still, ite_eq_right fun h => still ((stays hx hy _).mp h), leader_tradeOrder same hx hy]

/-- **A mind that remembers only the class and the tag of its picture pays no more than its classes cost** (`classPrice`),
whatever a source does that sees the class, at once or late, and everything that has been given up.  If the classes are
filled as far as possible (`exists_packed`), this is the least price of a reconstructible picture. -/
theorem redraw_pays [Fintype κ] {τ : Type*} (injective : Function.Injective place) {see : List α → τ} (blind : Blind see cls)
    (source : List Law → List τ → Law)
    (soFar : ∀ draws, SatisfiableSoFar Sat (watched see source (redraw Sat picture place cls draws))) :
    averageWatched (uniformFreshDraws α) see source (redraw Sat picture place cls) + 1 ≤
      classPrice cls (remaining Sat picture []) :=
  (anonymous_redraw Sat picture injective cls).averageWatched_add_one_le blind source soFar

end Redraw

end Mettapedia.Logic.WorldModel.DefiniteViews
