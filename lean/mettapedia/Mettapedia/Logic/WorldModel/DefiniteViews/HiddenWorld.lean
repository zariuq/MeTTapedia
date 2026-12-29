module

public import Mettapedia.Logic.WorldModel.DefiniteViews.VisibleClasses

/-!
# A source that has one world in mind

The source of `Watched` may exclude whatever it likes, as long as something is left.  Let the source now be bound to
one world, which is fixed before anything happens and which the agent does not know: it never excludes the picture of
this world.  How much does it cost then to be watched?

The world hides in one of the visible classes, and the agent looks for it.  To go through a class of size `n` costs
`H n`.  So this is the search for an object that is hidden in one of several boxes, where to open box `c` costs `h c`.
The best that the source can do is to hide the world in class `c` with probability proportional to `h c`; then every
order of the search costs the same.  The price is

  `(s + q / s) / 2 - 1`, with `s = ∑ h c` and `q = ∑ h c ^ 2`.

The value of that search game is known: Condon, Deshpande, Hellerstein and Wu, *ACM Transactions on Algorithms* 5 (2009)
24; Lidbetter, *SIAM Journal on Control and Optimization* 51 (2013) 3056-3074; see also his review, arXiv:2502.10551.
What is shown here is that to be watched by a source with a world in mind is such a search, where to open a box costs a
harmonic number.

For one class this is `H N - 1`, as if the source saw nothing.  If every picture is seen, it is `(N - 1) / 2`, half of
what a source without a world can force.

* `exists_world_and_source`: every agent meets a world and a source bound to it that make it pay so much.
* `exists_fair_search`: an order of the classes can be drawn so that each hiding place costs the same.  The class `c`
  comes first with a probability proportional to one over the cost of the search among the others.
* `exact_price_against_a_world`: with this order, and hidden orders within the classes, one agent pays no more in any
  world.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped ENNReal

universe uW uL uP uK uT uO

variable {World : Type uW} {Law : Type uL} {α : Type uP} {κ : Type uK} {τ : Type uT}

/-! ## The value of a search -/

section Search

variable [Fintype κ]

/-- Twice the least cost of a search, plus twice the weight: `n c` pictures are left in class `c`, and the world hides
in class `c` with the weight `p c`. -/
noncomputable def searchSum (p : κ → ℝ≥0∞) (n : κ → ℕ) : ℝ≥0∞ :=
  ∑ c, p c * harmonicSum (n c) + ∑ c, ∑ d, min (p c * harmonicSum (n d)) (p d * harmonicSum (n c))

/-- The weight of the classes that are not empty. -/
noncomputable def openWeight (p : κ → ℝ≥0∞) (n : κ → ℕ) : ℝ≥0∞ := ∑ c, if n c = 0 then 0 else p c

/-- One picture less in class `c₀`. -/
def lessOne [DecidableEq κ] (n : κ → ℕ) (c₀ : κ) (c : κ) : ℕ := if c = c₀ then n c - 1 else n c

variable [DecidableEq κ]

/-- **What one picture is worth.**  To exclude one of `k` pictures in a class lowers the value by at most the open
weight times `1/k`: this is what the agent pays on average for it. -/
theorem searchSum_le_lessOne (p : κ → ℝ≥0∞) (n : κ → ℕ) (c₀ : κ) (some : n c₀ ≠ 0) :
    searchSum p n ≤ searchSum p (lessOne n c₀) + 2 * ((n c₀ : ℝ≥0∞)⁻¹ * openWeight p n) := by
  set t : ℝ≥0∞ := (n c₀ : ℝ≥0∞)⁻¹
  let h (c : κ) : ℝ≥0∞ := harmonicSum (n c)
  let h' (c : κ) : ℝ≥0∞ := harmonicSum (lessOne n c₀ c)
  let w (c : κ) : ℝ≥0∞ := if n c = 0 then 0 else p c
  have here : h c₀ = h' c₀ + t := by
    obtain ⟨k, size⟩ := Nat.exists_eq_succ_of_ne_zero some
    simp only [h, h', lessOne, ite_true, t, size, Nat.succ_sub_one, harmonicSum_succ]
  have there (c : κ) (other : c ≠ c₀) : h c = h' c := by simp only [h, h', lessOne, other, ite_false]
  have wc : w c₀ = p c₀ := by simp only [w, some, ite_false]
  -- each class
  have single (c : κ) : p c * h c ≤ p c * h' c + if c = c₀ then t * w c₀ else 0 := by
    by_cases equal : c = c₀
    · subst equal
      rw [here, mul_add, ite_eq_left rfl, wc, mul_comm t]
    · rw [there c equal, ite_eq_right equal, add_zero]
  -- each pair of classes
  have pair (c d : κ) : min (p c * h d) (p d * h c) ≤ min (p c * h' d) (p d * h' c) +
      ((if d = c₀ then t * w c else 0) + if c = c₀ then (if d = c₀ then 0 else t * w d) else 0) := by
    have dead {c : κ} (zero : n c = 0) : h c = 0 := by simp [h, zero]
    have grow {a b x : ℝ≥0∞} : min a (b + x) ≤ min a b + x := by
      rcases le_total a b with le | le
      · rw [min_eq_left le]
        exact (min_le_left _ _).trans le_self_add
      · rw [min_eq_right le]
        exact min_le_right _ _
    by_cases hd : d = c₀
    · by_cases hc : c = c₀
      · subst hd hc
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, add_zero, min_self, min_self, here, mul_add, wc,
          mul_comm t]
      · subst hd
        rw [ite_eq_left rfl, ite_eq_right hc, add_zero, there c hc]
        by_cases zero : n c = 0
        · have : h' c = 0 := (there c hc).symm.trans (dead zero)
          simp [this]
        · rw [here, mul_add, min_comm, min_comm (p c * h' d)]
          refine grow.trans (le_of_eq ?_)
          simp only [w, zero, ite_false, mul_comm t]
    · by_cases hc : c = c₀
      · subst hc
        rw [ite_eq_right hd, ite_eq_left rfl, ite_eq_right hd, zero_add, there d hd]
        by_cases zero : n d = 0
        · have : h' d = 0 := (there d hd).symm.trans (dead zero)
          simp [this]
        · rw [here, mul_add]
          refine grow.trans (le_of_eq ?_)
          simp only [w, zero, ite_false, mul_comm t]
      · rw [ite_eq_right hd, ite_eq_right hc, add_zero, add_zero, there c hc, there d hd]
  have first : ∑ c, p c * h c ≤ ∑ c, p c * h' c + t * w c₀ := by
    refine (Finset.sum_le_sum fun c _ => single c).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c₀, ite_eq_left (Finset.mem_univ _)]
  have second : ∑ c, ∑ d, min (p c * h d) (p d * h c) ≤ ∑ c, ∑ d, min (p c * h' d) (p d * h' c) +
      (∑ c, t * w c + ∑ d ∈ Finset.univ.erase c₀, t * w d) := by
    refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => pair c d).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ c₀, ite_eq_left (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single c₀ (fun c _ other => by simp [other]) fun none => absurd (Finset.mem_univ _) none]
      simp only [ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), ite_eq_left rfl, zero_add]
      exact Finset.sum_congr rfl fun d member => ite_eq_right (Finset.ne_of_mem_erase member)
  have total : ∑ c, t * w c = t * openWeight p n := by rw [← Finset.mul_sum]; rfl
  have split : t * w c₀ + ∑ d ∈ Finset.univ.erase c₀, t * w d = t * openWeight p n := by
    rw [Finset.add_sum_erase Finset.univ (fun c => t * w c) (Finset.mem_univ c₀), total]
  calc searchSum p n = ∑ c, p c * h c + ∑ c, ∑ d, min (p c * h d) (p d * h c) := rfl
    _ ≤ (∑ c, p c * h' c + t * w c₀) + (∑ c, ∑ d, min (p c * h' d) (p d * h' c) +
          (∑ c, t * w c + ∑ d ∈ Finset.univ.erase c₀, t * w d)) := add_le_add first second
    _ = searchSum p (lessOne n c₀) + (t * w c₀ + ∑ d ∈ Finset.univ.erase c₀, t * w d + ∑ c, t * w c) := by
        rw [show searchSum p (lessOne n c₀) = ∑ c, p c * h' c + ∑ c, ∑ d, min (p c * h' d) (p d * h' c) from rfl]
        ring
    _ = _ := by rw [split, total, two_mul]

/-- An empty class loses its whole weight, and any other one keeps it. -/
theorem openWeight_lessOne_le (p : κ → ℝ≥0∞) (n : κ → ℕ) (c₀ : κ) : openWeight p (lessOne n c₀) ≤ openWeight p n := by
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases zero : n c = 0
  · have : lessOne n c₀ c = 0 := by
      unfold lessOne
      split <;> omega
    rw [ite_eq_left this, ite_eq_left zero]
  · rw [ite_eq_right zero]
    split
    · exact zero_le
    · exact le_rfl

end Search

/-! ## Hiding a world -/

section Hiding

variable {cls : α → κ}

open Classical in
/-- How many pictures of `S` lie in a class. -/
noncomputable def sizeIn (cls : α → κ) (S : Finset α) (c : κ) : ℕ := (S.filter fun p => cls p = c).card

open Classical in
theorem sizeIn_erase {S : Finset α} {p : α} (member : p ∈ S) :
    sizeIn cls (S.erase p) = lessOne (sizeIn cls S) (cls p) := by
  funext c
  unfold lessOne sizeIn
  split
  · next equal =>
    subst equal
    have : (S.erase p).filter (fun q => cls q = cls p) = (S.filter fun q => cls q = cls p).erase p := by
      ext q
      simp [and_assoc]
    rw [this]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨member, rfl⟩)
  · next other =>
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, inside⟩, same⟩ => ⟨inside, same⟩,
      fun ⟨inside, same⟩ => ⟨⟨fun equal => other (by rw [← same, equal]), inside⟩, same⟩⟩

/-- The weight of one picture: the weight of its class is divided equally. -/
noncomputable def share (cls : α → κ) (p : κ → ℝ≥0∞) (S : Finset α) (w : α) : ℝ≥0∞ :=
  p (cls w) * (sizeIn cls S (cls w) : ℝ≥0∞)⁻¹

theorem sum_share [Fintype κ] (p : κ → ℝ≥0∞) (S : Finset α) :
    ∑ w ∈ S, share cls p S w = openWeight p (sizeIn cls S) := by
  classical
  rw [← Finset.sum_fiberwise S cls, openWeight]
  refine Finset.sum_congr rfl fun c _ => ?_
  have same (w : α) (member : w ∈ S.filter fun w => cls w = c) :
      share cls p S w = p c * (sizeIn cls S c : ℝ≥0∞)⁻¹ := by
    rw [share, (Finset.mem_filter.mp member).2]
  rw [Finset.sum_congr rfl same, Finset.sum_const, nsmul_eq_mul]
  have size : (S.filter fun w => cls w = c).card = sizeIn cls S c := by
    unfold sizeIn
    congr!
  rw [size]
  split
  · next zero => rw [zero]; simp
  · next some =>
    rw [mul_left_comm, ENNReal.mul_inv_cancel (by exact_mod_cast some) (ENNReal.natCast_ne_top _), mul_one]

open Classical in
/-- If one of the other pictures of a class is chosen at random, the weights of what is left look as before. -/
theorem share_mul_inv {S : Finset α} {p : κ → ℝ≥0∞} {y w : α} (hy : y ∈ S) (hw : w ∈ S.erase y) :
    share cls p S w * (((S.filter fun q => cls q = cls y).erase w).card : ℝ≥0∞)⁻¹ =
      (sizeIn cls S (cls y) : ℝ≥0∞)⁻¹ * share cls p (S.erase y) w := by
  obtain ⟨other, member⟩ := Finset.mem_erase.mp hw
  rw [share, share, sizeIn_erase hy]
  by_cases same : cls w = cls y
  · have inside : w ∈ S.filter fun q => cls q = cls y := Finset.mem_filter.mpr ⟨member, same⟩
    rw [Finset.card_erase_of_mem inside, same]
    simp only [lessOne, ite_true]
    change _ * ((sizeIn cls S (cls y) - 1 : ℕ) : ℝ≥0∞)⁻¹ = _
    ring
  · have outside : w ∉ S.filter fun q => cls q = cls y := fun h => same (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem outside]
    simp only [lessOne, same, ite_false]
    change _ * (sizeIn cls S (cls y) : ℝ≥0∞)⁻¹ = _
    ring

/-- A source that never excludes the picture `w`. -/
def Spares (exclude : α → Law) (nothing : Law) (w : α) (source : List Law → List τ → Law) : Prop :=
  ∀ laws seen, source laws seen = nothing ∨ ∃ p, p ≠ w ∧ source laws seen = exclude p

/-- Whatever such a source says is true in every world with this picture. -/
theorem Spares.holds {Sat : World → Law → Prop} {picture : World → α} {exclude : α → Law} {nothing : Law}
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing) {w : World}
    {source : List Law → List τ → Law} (spares : Spares exclude nothing (picture w) source) (see : List α → τ)
    (hold : List Law → α) (n : ℕ) : Sat w (watched see source hold n) := by
  change Sat w (source _ _)
  rcases spares (play (fun laws => source laws (seenDuring see hold laws)) n)
    (seenDuring see hold (play (fun laws => source laws (seenDuring see hold laws)) n)) with quiet | ⟨p, other, law⟩
  · rw [quiet]
    exact idle w
  · rw [law]
    exact (excludes w p).mpr other.symm

end Hiding

section LowerBound

variable [Fintype α] [Fintype κ] {Ω : Type uO} [MeasurableSpace Ω] {Sat : World → Law → Prop} {picture : World → α}
  {exclude : α → Law} {nothing : Law} {cls : α → κ} {see : List α → τ} {μ : Measure Ω}

/-- **Hiding the world.**  Let weights for the classes be given, and let the weight of a class be divided equally among
its pictures.  Then there is for every picture a source that spares it, so that the costs of an agent against these
sources, weighted and added up, reach the value of the search. -/
theorem exists_sources_from (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing)
    (finds : FindsOut see cls) {hold : Ω → List Law → α}
    (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty →
      ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws) (p : κ → ℝ≥0∞) (n : ℕ) :
    ∀ before : List Law, (remaining Sat picture before).card = n + 1 → ∀ E, MeasurableSet E →
      ∃ source : α → List Law → List τ → Law,
        (∀ w ∈ remaining Sat picture before, Spares exclude nothing w (source w)) ∧
        μ E * searchSum p (sizeIn cls (remaining Sat picture before)) ≤
          2 * ∑ w ∈ remaining Sat picture before, share cls p (remaining Sat picture before) w *
            ∫⁻ ω in E, ((changesFrom (hold ω) (fun laws => source w laws (seenDuring see (hold ω) laws)) before).encard :
              ℝ≥0∞) ∂μ + 2 * (μ E * openWeight p (sizeIn cls (remaining Sat picture before))) := by
  classical
  induction n with
  | zero =>
    intro before one E _
    refine ⟨fun _ _ _ => nothing, fun _ _ _ _ => Or.inl rfl, ?_⟩
    refine le_trans ?_ le_add_self
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ (μ E)
    -- one picture is left, in one class
    obtain ⟨x, only⟩ := Finset.card_eq_one.mp one
    have size (c : κ) : sizeIn cls (remaining Sat picture before) c = if c = cls x then 1 else 0 := by
      rw [only, sizeIn]
      split
      · next equal =>
        rw [Finset.card_eq_one]
        exact ⟨x, by ext q; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨And.left, fun h => ⟨h, h ▸ equal.symm⟩⟩⟩
      · next other =>
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q member equal
        exact other (by rw [← equal, Finset.mem_singleton.mp member])
    have value (c : κ) : harmonicSum (sizeIn cls (remaining Sat picture before) c) = if c = cls x then 1 else 0 := by
      rw [size]
      split <;> simp
    have weight : openWeight p (sizeIn cls (remaining Sat picture before)) = p (cls x) := by
      rw [openWeight, Finset.sum_eq_single (cls x)]
      · rw [size]; simp
      · intro c _ other
        rw [size]; simp [other]
      · exact fun none => absurd (Finset.mem_univ _) none
    rw [weight, searchSum, two_mul]
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · simp only [value, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single (cls x), Finset.sum_eq_single (cls x)]
      · simp [value]
      · intro d _ other
        simp [value, other]
      · exact fun none => absurd (Finset.mem_univ _) none
      · intro c _ other
        exact Finset.sum_eq_zero fun d _ => by simp [value, other]
      · exact fun none => absurd (Finset.mem_univ _) none
  | succ n ih =>
    intro before size E mE
    set S := remaining Sat picture before with hS
    have some : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, found⟩ := finds before.length
    let told (y : α) : List Law := before ++ List.replicate e nothing ++ [exclude y]
    have left : remaining Sat picture (before ++ List.replicate e nothing) = S := remaining_append_nothing idle before e
    have after (y : α) : remaining Sat picture (told y) = S.erase y := by
      rw [remaining_append_exclude excludes, left]
    let F (C : Finset α) : Set Ω := E ∩ {ω | suspects see cls before.length e S
      (seenDuring see (hold ω) (before ++ List.replicate e nothing)) = C}
    have mS (C : Finset α) : MeasurableSet {ω | suspects see cls before.length e S
        (seenDuring see (hold ω) (before ++ List.replicate e nothing)) = C} :=
      measurableSet_seenDuring see measurable _ fun known => suspects see cls before.length e S known = C
    have mF (C : Finset α) : MeasurableSet (F C) := mE.inter (mS C)
    let later (C : Finset α) (y : α) (source : List Law → List τ → Law) : ℝ≥0∞ :=
      ∫⁻ ω in F C, ((changesFrom (hold ω) (fun laws => source laws (seenDuring see (hold ω) laws)) (told y)).encard :
        ℝ≥0∞) ∂μ
    let hit (C : Finset α) (y : α) : ℝ≥0∞ := μ (F C ∩ {ω | hold ω before ∉ C ∨ hold ω before = y})
    -- for each set of suspects and each world: whom to exclude, and how to go on
    have each (C : Finset α) : ∃ (victim : α → α) (next : α → List Law → List τ → Law),
        (∀ w ∈ S, victim w ∈ S ∧ victim w ≠ w ∧ Spares exclude nothing w (next w)) ∧
          μ (F C) * searchSum p (sizeIn cls S) ≤
            2 * ∑ w ∈ S, share cls p S w * (hit C (victim w) + later C (victim w) (next w)) +
              2 * (μ (F C) * openWeight p (sizeIn cls S)) := by
      have another (w : α) : ∃ y ∈ S, y ≠ w := Finset.exists_mem_ne (by omega) w
      choose spare spareIn spareNe using another
      by_cases occurs : ∃ ω, suspects see cls before.length e S
          (seenDuring see (hold ω) (before ++ List.replicate e nothing)) = C
      swap
      · have empty : F C = ∅ := eq_empty_of_forall_notMem fun ω member => occurs ⟨ω, member.2⟩
        exact ⟨spare, fun _ _ _ => nothing, fun w _ => ⟨spareIn w, spareNe w, fun _ _ => Or.inl rfl⟩, by simp [empty]⟩
      obtain ⟨ω₀, here⟩ := occurs
      obtain ⟨y₀, inside₀, same₀⟩ := suspects_eq see cls before.length e some
        (seenDuring see (hold ω₀) (before ++ List.replicate e nothing))
      have shape : C = S.filter fun q => cls q = cls y₀ := here.symm.trans same₀
      have nonempty : C.Nonempty := ⟨y₀, by rw [shape]; exact Finset.mem_filter.mpr ⟨inside₀, rfl⟩⟩
      have inC {y : α} : y ∈ C ↔ y ∈ S ∧ cls y = cls y₀ := by rw [shape, Finset.mem_filter]
      have sizeC : sizeIn cls S (cls y₀) = C.card := by rw [shape]; rfl
      have positive : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr nonempty).ne'
      set t : ℝ≥0∞ := (C.card : ℝ≥0∞)⁻¹
      have inverse : (C.card : ℝ≥0∞) * t = 1 := ENNReal.mul_inv_cancel positive (ENNReal.natCast_ne_top _)
      set m := μ (F C)
      set a := openWeight p (sizeIn cls S)
      set a' := openWeight p (lessOne (sizeIn cls S) (cls y₀))
      -- the sources for what is left after each exclusion
      have go (y : α) : ∃ source : α → List Law → List τ → Law, y ∈ C →
          (∀ w ∈ S.erase y, Spares exclude nothing w (source w)) ∧
            m * searchSum p (lessOne (sizeIn cls S) (cls y₀)) ≤
              2 * ∑ w ∈ S.erase y, share cls p (S.erase y) w * later C y (source w) + 2 * (m * a') := by
        by_cases member : y ∈ C
        · obtain ⟨inS, same⟩ := inC.mp member
          obtain ⟨source, spares, bound⟩ := ih (told y) (by rw [after, Finset.card_erase_of_mem inS, size]; rfl) (F C) (mF C)
          rw [after] at spares bound
          rw [sizeIn_erase inS, same] at bound
          exact ⟨source, fun _ => ⟨spares, bound⟩⟩
        · exact ⟨fun _ _ _ => nothing, fun h => absurd h member⟩
      choose source good using go
      let G (w y : α) : ℝ≥0∞ := hit C y + later C y (source y w)
      -- for each world the best of the other suspects
      have best (w : α) (inS : w ∈ S) : ∃ (victim : α) (next : List Law → List τ → Law),
          (victim ∈ S ∧ victim ≠ w ∧ Spares exclude nothing w next) ∧
            ∑ y ∈ C.erase w, ((C.erase w).card : ℝ≥0∞)⁻¹ * G w y ≤ hit C victim + later C victim next := by
        by_cases others : (C.erase w).Nonempty
        · have positive' : ((C.erase w).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr others).ne'
          obtain ⟨y, member, most⟩ : ∃ y ∈ C.erase w, ∑ y ∈ C.erase w, ((C.erase w).card : ℝ≥0∞)⁻¹ * G w y ≤ G w y := by
            obtain ⟨y, member, most⟩ := (C.erase w).exists_max_image (G w) others
            refine ⟨y, member, ?_⟩
            calc ∑ y ∈ C.erase w, ((C.erase w).card : ℝ≥0∞)⁻¹ * G w y
                ≤ ∑ _y ∈ C.erase w, ((C.erase w).card : ℝ≥0∞)⁻¹ * G w y :=
                  Finset.sum_le_sum fun z inside => mul_le_mul_right (most z inside) _
              _ = G w y := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
                    ENNReal.mul_inv_cancel positive' (ENNReal.natCast_ne_top _), one_mul]
          obtain ⟨other, inside⟩ := Finset.mem_erase.mp member
          exact ⟨y, source y w, ⟨(inC.mp inside).1, other,
            (good y inside).1 w (Finset.mem_erase.mpr ⟨other.symm, inS⟩)⟩, most⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at others
          exact ⟨spare w, fun _ _ => nothing, ⟨spareIn w, spareNe w, fun _ _ => Or.inl rfl⟩, by simp [others]⟩
      have pick (w : α) : ∃ (victim : α) (next : List Law → List τ → Law), w ∈ S →
          (victim ∈ S ∧ victim ≠ w ∧ Spares exclude nothing w next) ∧
            ∑ y ∈ C.erase w, ((C.erase w).card : ℝ≥0∞)⁻¹ * G w y ≤ hit C victim + later C victim next := by
        by_cases inS : w ∈ S
        · obtain ⟨victim, next, rest⟩ := best w inS
          exact ⟨victim, next, fun _ => rest⟩
        · exact ⟨w, fun _ _ => nothing, fun h => absurd h inS⟩
      choose victim next chosen using pick
      refine ⟨victim, next, fun w inS => (chosen w inS).1, ?_⟩
      set D := searchSum p (sizeIn cls S)
      let V (y : α) : ℝ≥0∞ := ∑ w ∈ S.erase y, share cls p (S.erase y) w * later C y (source y w)
      -- what the chosen exclusions cost is at least the average over the suspects
      have average : t * ∑ y ∈ C, (a' * hit C y + V y) ≤
          ∑ w ∈ S, share cls p S w * (hit C (victim w) + later C (victim w) (next w)) := by
        have inner (y : α) (member : y ∈ C) : ∑ w ∈ S.erase y, share cls p (S.erase y) w * G w y = a' * hit C y + V y := by
          obtain ⟨inS, same⟩ := inC.mp member
          have weight : ∑ w ∈ S.erase y, share cls p (S.erase y) w = a' := by
            rw [sum_share, sizeIn_erase inS, same]
          simp only [G, mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, weight]
        calc t * ∑ y ∈ C, (a' * hit C y + V y)
            = ∑ y ∈ C, ∑ w ∈ S.erase y, share cls p S w * (((C.erase w).card : ℝ≥0∞)⁻¹ * G w y) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y member => ?_
              obtain ⟨inS, same⟩ := inC.mp member
              rw [← inner y member, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w inside => ?_
              have exchange := share_mul_inv (cls := cls) (p := p) inS inside
              rw [same, ← shape, sizeC] at exchange
              rw [← mul_assoc, ← mul_assoc, exchange]
          _ = ∑ w ∈ S, ∑ y ∈ C.erase w, share cls p S w * (((C.erase w).card : ℝ≥0∞)⁻¹ * G w y) := by
              refine Finset.sum_comm' fun y w => ?_
              simp only [Finset.mem_erase]
              tauto
          _ ≤ _ := by
              refine Finset.sum_le_sum fun w inS => ?_
              rw [← Finset.mul_sum]
              exact mul_le_mul_right (chosen w inS).2 _
      have covered : m ≤ ∑ y ∈ C, hit C y := by
        refine (measure_mono fun ω member => ?_).trans (measure_biUnion_finset_le C _)
        by_cases suspect : hold ω before ∈ C
        · exact mem_biUnion (Finset.mem_coe.mpr suspect) ⟨member, Or.inr rfl⟩
        · exact mem_biUnion (Finset.mem_coe.mpr nonempty.choose_spec) ⟨member, Or.inl suspect⟩
      have drop : D ≤ searchSum p (lessOne (sizeIn cls S) (cls y₀)) + 2 * (t * a) := by
        have := searchSum_le_lessOne p (sizeIn cls S) (cls y₀) (by
          rw [sizeC]; exact (Finset.card_pos.mpr nonempty).ne')
        rwa [sizeC] at this
      have single (y : α) (member : y ∈ C) : m * D ≤ 2 * V y + (2 * (m * a') + 2 * (m * (t * a))) := by
        calc m * D ≤ m * (searchSum p (lessOne (sizeIn cls S) (cls y₀)) + 2 * (t * a)) := mul_le_mul_right drop _
          _ = m * searchSum p (lessOne (sizeIn cls S) (cls y₀)) + 2 * (m * (t * a)) := by ring
          _ ≤ (2 * V y + 2 * (m * a')) + 2 * (m * (t * a)) := add_le_add (good y member).2 le_rfl
          _ = _ := by ring
      have mean : m * D ≤ 2 * (t * ∑ y ∈ C, V y) + (2 * (m * a') + 2 * (m * (t * a))) := by
        calc m * D = t * ∑ _y ∈ C, m * D := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm t, inverse, one_mul]
          _ ≤ t * ∑ y ∈ C, (2 * V y + (2 * (m * a') + 2 * (m * (t * a)))) :=
              mul_le_mul_right (Finset.sum_le_sum single) _
          _ = 2 * (t * ∑ y ∈ C, V y) + ((C.card : ℝ≥0∞) * t) * (2 * (m * a') + 2 * (m * (t * a))) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
              ring
          _ = _ := by rw [inverse, one_mul]
      have trade : t * a + a' ≤ t * a' + a := by
        obtain ⟨z, equal⟩ := exists_add_of_le (openWeight_lessOne_le p (sizeIn cls S) (cls y₀))
        have small : t ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast Finset.card_pos.mpr nonempty)
        change a = a' + z at equal
        rw [equal]
        calc t * (a' + z) + a' = t * a' + (a' + t * z) := by ring
          _ ≤ t * a' + (a' + 1 * z) := add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_left small z))
          _ = _ := by rw [one_mul]
      calc m * D ≤ 2 * (t * ∑ y ∈ C, V y) + (2 * (m * a') + 2 * (m * (t * a))) := mean
        _ = 2 * (t * ∑ y ∈ C, V y) + 2 * m * (t * a + a') := by ring
        _ ≤ 2 * (t * ∑ y ∈ C, V y) + 2 * m * (t * a' + a) := add_le_add le_rfl (mul_le_mul_right trade _)
        _ = 2 * (t * (a' * m + ∑ y ∈ C, V y)) + 2 * (m * a) := by ring
        _ ≤ 2 * (t * (a' * ∑ y ∈ C, hit C y + ∑ y ∈ C, V y)) + 2 * (m * a) := by gcongr
        _ = 2 * (t * ∑ y ∈ C, (a' * hit C y + V y)) + 2 * (m * a) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := add_le_add (mul_le_mul_right average _) le_rfl
    choose victim next facts bound using each
    refine ⟨fun w => round (suspects see cls before.length e S) exclude nothing before e (fun C => victim C w)
        fun C => next C w,
      fun w inS => ?_, ?_⟩
    · exact round_cases (fun _ law => law = nothing ∨ ∃ p, p ≠ w ∧ law = exclude p) (fun _ => Or.inl rfl)
        (fun C => Or.inr ⟨_, (facts C w inS).2.1, rfl⟩) fun C laws seen => (facts C w inS).2.2 laws seen
    · have parts : ∑ C, μ (F C) = μ E := sum_measure_fibres mS mE
      have many : 2 ≤ (remaining Sat picture before).card := by rw [← hS]; omega
      calc μ E * searchSum p (sizeIn cls S) = ∑ C, μ (F C) * searchSum p (sizeIn cls S) := by
            rw [← Finset.sum_mul, parts]
        _ ≤ ∑ C, (2 * ∑ w ∈ S, share cls p S w * (hit C (victim C w) + later C (victim C w) (next C w)) +
              2 * (μ (F C) * openWeight p (sizeIn cls S))) := Finset.sum_le_sum fun C _ => bound C
        _ = 2 * ∑ w ∈ S, share cls p S w * ∑ C, (hit C (victim C w) + later C (victim C w) (next C w)) +
              2 * (μ E * openWeight p (sizeIn cls S)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, parts, Finset.sum_comm]
            simp only [Finset.mul_sum]
        _ ≤ _ := by
            refine add_le_add (mul_le_mul_right (Finset.sum_le_sum fun w inS => mul_le_mul_right ?_ _) _) le_rfl
            refine sum_round_le (fun ω laws => see (heldDuring (hold ω) laws)) mS mE (fun C => next C w)
              (hit := fun C => {ω | hold ω before ∉ C ∨ hold ω before = victim C w})
              (fun C => measurableSet_hold measurable before fun p => p ∉ C ∨ p = victim C w) fun C => ?_
            -- whoever is no suspect has moved, and whoever is excluded has to
            have rest : (remaining Sat picture (told (victim C w))).Nonempty := by
              rw [after]
              exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (facts C w inS).1]; omega)
            filter_upwards [honest before some, honest _ rest] with ω one two struck suspected rests same
            rcases struck with innocent | excluded
            · exact innocent (suspected ▸ mem_suspects_of_rest found one rests)
            · rw [after, show hold ω (told (victim C w)) = hold ω before from same, excluded] at two
              exact Finset.notMem_erase _ _ two

/-- **The price of a search**, plus one: `(s + q / s) / 2`, where `s` is the sum of the harmonic numbers of the class
sizes and `q` is the sum of their squares. -/
noncomputable def searchPrice (cls : α → κ) (S : Finset α) : ℝ≥0∞ :=
  (classPrice cls S + (∑ c, harmonicSum (sizeIn cls S c) ^ 2) / classPrice cls S) / 2

omit [Fintype α] in
theorem classPrice_eq_sum_sizeIn (cls : α → κ) (S : Finset α) :
    classPrice cls S = ∑ c, harmonicSum (sizeIn cls S c) := rfl

/-- **Every agent meets a world and a source bound to it.**  Let a source find out everybody who rests, up to the class
of the picture.  Then for every agent with coins, whose picture is always possible, there are a world and a source
that tells only what is true in this world, sees only that much, and makes the picture change at least
`(s + q / s) / 2 - 1` times on average. -/
theorem exists_world_and_source [Nonempty World] [IsProbabilityMeasure μ]
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing)
    (finds : FindsOut see cls) {hold : Ω → List Law → α}
    (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty →
      ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws) :
    ∃ (w : World) (source : List Law → List τ → Law), (∀ hold n, Sat w (watched see source hold n)) ∧
      searchPrice cls (remaining Sat picture []) ≤ averageWatched μ see source hold + 1 := by
  classical
  set S := remaining Sat picture [] with hS
  have some : S.Nonempty := by
    obtain ⟨w⟩ := ‹Nonempty World›
    exact ⟨picture w, mem_remaining.mpr ⟨w, by simp [mem_possible], rfl⟩⟩
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr some).ne'
  let h (c : κ) : ℝ≥0∞ := harmonicSum (sizeIn cls S c)
  obtain ⟨source, spares, bound⟩ := exists_sources_from (μ := μ) (cls := cls) excludes idle finds measurable honest h n []
    size univ MeasurableSet.univ
  rw [← hS] at spares bound
  rw [measure_univ, one_mul, one_mul, Measure.restrict_univ] at bound
  have cost (w : α) : ∫⁻ ω, ((changesFrom (hold ω) (fun laws => source w laws (seenDuring see (hold ω) laws)) []).encard :
      ℝ≥0∞) ∂μ = averageWatched μ see (source w) hold := by
    have same (ω : Ω) : changesFrom (hold ω) (fun laws => source w laws (seenDuring see (hold ω) laws)) [] =
        {n | hold ω (history (watched see (source w) (hold ω)) (n + 1)) ≠
          hold ω (history (watched see (source w) (hold ω)) n)} := by
      simp only [changesFrom, watched, history_sourceOf, playFrom_nil]
    simp only [averageWatched, same]
  simp only [cost] at bound
  set s := classPrice cls S with hs
  set q := ∑ c, h c ^ 2 with hq
  have sum : ∑ c, h c = s := rfl
  have finite : s ≠ ∞ := classPrice_ne_top _ _
  have positive : s ≠ 0 := by
    obtain ⟨x, member⟩ := some
    have := classPrice_mono cls (Finset.singleton_subset_iff.mpr member)
    rw [classPrice_singleton cls (Finset.card_singleton x)] at this
    change 1 ≤ s at this
    exact fun zero => by
      rw [zero] at this
      exact absurd this (by simp)
  have value : searchSum h (sizeIn cls S) = q + s ^ 2 := by
    have pairs : ∑ c, ∑ d, min (h c * h d) (h d * h c) = s ^ 2 := by
      rw [sq, ← sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm (h d), min_self]
    calc searchSum h (sizeIn cls S) = ∑ c, h c * h c + ∑ c, ∑ d, min (h c * h d) (h d * h c) := rfl
      _ = q + s ^ 2 := by rw [pairs, hq]; simp only [sq]
  have weight : openWeight h (sizeIn cls S) = s := by
    rw [openWeight, ← sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split
    · next zero => simp only [h, zero, harmonicSum_zero]
    · rfl
  rw [value, weight] at bound
  let f : ℝ≥0∞ := searchPrice cls S
  have double : 2 * (s * f) = q + s ^ 2 := by
    have : f = (s + q / s) / 2 := rfl
    rw [this, mul_left_comm, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_add,
      ENNReal.mul_div_cancel positive finite, sq, add_comm]
  -- on average over the worlds it is enough, so it is enough for one of them
  obtain ⟨x, member, enough⟩ : ∃ x ∈ S, f ≤ averageWatched μ see (source x) hold + 1 := by
    by_contra none
    push Not at none
    have shares (x : α) (member : x ∈ S) : share cls h S x ≠ 0 ∧ share cls h S x ≠ ∞ := by
      have inside : 0 < sizeIn cls S (cls x) := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨member, rfl⟩⟩
      have least : h (cls x) ≠ 0 := fun zero => by
        have := harmonicSum_mono (show 1 ≤ sizeIn cls S (cls x) from inside)
        rw [harmonicSum_one, show harmonicSum (sizeIn cls S (cls x)) = 0 from zero] at this
        exact absurd this (by simp)
      exact ⟨mul_ne_zero least (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)),
        ENNReal.mul_ne_top (harmonicSum_ne_top _) (ENNReal.inv_ne_top.mpr (by exact_mod_cast inside.ne'))⟩
    have less : ∑ x ∈ S, share cls h S x * (averageWatched μ see (source x) hold + 1) < ∑ x ∈ S, share cls h S x * f :=
      ENNReal.sum_lt_sum_of_nonempty some fun x member =>
        (ENNReal.mul_lt_mul_iff_right (shares x member).1 (shares x member).2).mpr (none x member)
    have total : ∑ x ∈ S, share cls h S x = s := by rw [sum_share, weight]
    rw [← Finset.sum_mul, total] at less
    simp only [mul_add, mul_one, Finset.sum_add_distrib] at less
    rw [total] at less
    have twice := (ENNReal.mul_lt_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top).mpr less
    rw [double, mul_add] at twice
    exact absurd bound (not_le.mpr twice)
  obtain ⟨w, _, same⟩ := mem_remaining.mp member
  exact ⟨w, source x, fun hold n => (same ▸ spares x member : Spares exclude nothing (picture w) (source x)).holds
    excludes idle see hold n, enough⟩

end LowerBound

/-! ## A fair search -/

section FairSearch

/-- **Every hiding place costs the same.**  There are finitely many boxes, and to open box `c` costs `h c > 0`.  An
order of the boxes can be drawn at random so that the average cost up to and including the right box does not depend on
which box is the right one. -/
theorem exists_fair_search (n : ℕ) : ∀ (κ : Type uK) [Fintype κ] [Nonempty κ], Fintype.card κ = n →
    ∀ h : κ → ℝ, (∀ c, 0 < h c) →
      ∃ (I : Type uK) (_ : Fintype I) (chance : I → ℝ) (place : I → κ → ℕ), (∀ i, 0 ≤ chance i) ∧ ∑ i, chance i = 1 ∧
        (∀ i, Function.Injective (place i)) ∧ ∃ t, 0 < t ∧
          ∀ c, ∑ i, chance i * ∑ d with place i d ≤ place i c, h d = t := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ _ _ size h positive
  rcases subsingleton_or_nontrivial κ with one | many
  · -- one box
    obtain ⟨c₀⟩ := ‹Nonempty κ›
    refine ⟨PUnit, inferInstance, fun _ => 1, fun _ _ => 0, fun _ => zero_le_one, by simp,
      fun _ => Function.injective_of_subsingleton _, h c₀, positive c₀, fun c => ?_⟩
    have all : (Finset.univ : Finset κ) = {c₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun d _ => Subsingleton.elim _ _⟩
    simp [all]
  -- without box `j` the others can be searched fairly
  have rest (j : κ) : ∃ (I : Type uK) (_ : Fintype I) (chance : I → ℝ) (place : I → {d : κ // d ≠ j} → ℕ),
      (∀ i, 0 ≤ chance i) ∧ ∑ i, chance i = 1 ∧ (∀ i, Function.Injective (place i)) ∧ ∃ t, 0 < t ∧
        ∀ c, ∑ i, chance i * ∑ d with place i d ≤ place i c, h d = t := by
    obtain ⟨d, other⟩ := exists_ne j
    have : Nonempty {d : κ // d ≠ j} := ⟨⟨d, other⟩⟩
    have less : Fintype.card {d : κ // d ≠ j} < n := size ▸ Fintype.card_subtype_lt (x := j) (by simp)
    exact ih _ less _ rfl (fun d => h d) fun d => positive d
  choose I fin chance place nonneg total injective t tpos fair using rest
  let A : ℝ := ∑ j, (t j)⁻¹
  have Apos : 0 < A := Finset.sum_pos (fun j _ => inv_pos.mpr (tpos j)) Finset.univ_nonempty
  let first (j : κ) : ℝ := (t j)⁻¹ / A
  have firstPos (j : κ) : 0 < first j := div_pos (inv_pos.mpr (tpos j)) Apos
  have firstSum : ∑ j, first j = 1 := by
    simp only [first, ← Finset.sum_div]
    exact div_self Apos.ne'
  let place' (i : Σ j, I j) (d : κ) : ℕ := if same : d = i.1 then 0 else place i.1 i.2 ⟨d, same⟩ + 1
  refine ⟨Σ j, I j, inferInstance, fun i => first i.1 * chance i.1 i.2, place',
    fun i => mul_nonneg (firstPos i.1).le (nonneg i.1 i.2), ?_, fun i d d' same => ?_,
    ∑ j, first j * h j + (Fintype.card κ - 1) * A⁻¹, ?_, fun c => ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, total, mul_one, firstSum]
  · by_cases hd : d = i.1 <;> by_cases hd' : d' = i.1
    · rw [hd, hd']
    · simp [place', hd, hd'] at same
    · simp [place', hd, hd'] at same
    · simp only [place', hd, hd', dite_false, Nat.add_right_cancel_iff] at same
      exact congrArg Subtype.val (injective _ _ same)
  · have more : (1 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.one_lt_card
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos (fun j _ => mul_pos (firstPos j) (positive j)) Finset.univ_nonempty)
      (mul_nonneg (by linarith) (inv_pos.mpr Apos).le)
  · -- the cost of box `c`: if it comes first, its own; otherwise the first one's and that of a fair search
    rw [Fintype.sum_sigma]
    have inner (j : κ) : ∑ i : I j, first j * chance j i * ∑ d with place' ⟨j, i⟩ d ≤ place' ⟨j, i⟩ c, h d =
        first j * h j + if j = c then 0 else A⁻¹ := by
      by_cases same : c = j
      · subst same
        have only (i : I c) : (Finset.univ.filter fun d => place' ⟨c, i⟩ d ≤ place' ⟨c, i⟩ c) = {c} := by
          ext d
          simp only [place', dite_true, Nat.le_zero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro zero
            by_contra other
            simp [other] at zero
          · rintro rfl
            simp
        simp only [only, Finset.sum_singleton, ite_true, add_zero]
        rw [← Finset.sum_mul, ← Finset.mul_sum, total, mul_one]
      · have cut (i : I j) : ∑ d with place' ⟨j, i⟩ d ≤ place' ⟨j, i⟩ c, h d =
            h j + ∑ d with place j i d ≤ place j i ⟨c, same⟩, h d := by
          have here : place' ⟨j, i⟩ j = 0 := by simp [place']
          have there : place' ⟨j, i⟩ c = place j i ⟨c, same⟩ + 1 := by simp [place', same]
          rw [← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.filter fun d => place' ⟨j, i⟩ d ≤ place' ⟨j, i⟩ c by
            simp [here])]
          congr 1
          refine (Finset.sum_bij (fun (d : {d : κ // d ≠ j}) _ => (d : κ)) (fun d member => ?_) (fun d _ d' _ equal => Subtype.val_injective equal)
            (fun d member => ?_) fun d _ => rfl).symm
          · rw [Finset.mem_erase, Finset.mem_filter, there]
            refine ⟨d.2, Finset.mem_univ _, ?_⟩
            simpa [place', d.2] using (Finset.mem_filter.mp member).2
          · obtain ⟨other, member⟩ := Finset.mem_erase.mp member
            refine ⟨⟨d, other⟩, ?_, rfl⟩
            have := (Finset.mem_filter.mp member).2
            rw [there] at this
            simpa [place', other] using this
        have ne : ¬ j = c := fun equal => same equal.symm
        simp only [cut, ne, ite_false]
        calc ∑ i, first j * chance j i * (h j + ∑ d with place j i d ≤ place j i ⟨c, same⟩, h d)
            = first j * ((∑ i, chance j i) * h j + ∑ i, chance j i * ∑ d with place j i d ≤ place j i ⟨c, same⟩, h d) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = first j * h j + first j * t j := by rw [total, one_mul, fair, mul_add]
          _ = first j * h j + A⁻¹ := by
              congr 1
              simp only [first]
              rw [div_mul_eq_mul_div, inv_mul_cancel₀ (tpos j).ne', one_div]
    rw [Finset.sum_congr rfl fun j _ => inner j, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), ite_eq_left rfl, zero_add,
      Finset.sum_congr rfl fun j member => ite_eq_right (Finset.ne_of_mem_erase member), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- What a fair search costs: hide the thing with probability proportional to `h c`, and every order costs the same. -/
theorem fair_search_value {κ : Type uK} [Fintype κ] {I : Type uK} [Fintype I] {h : κ → ℝ} {chance : I → ℝ}
    {place : I → κ → ℕ} (total : ∑ i, chance i = 1) (injective : ∀ i, Function.Injective (place i)) {t : ℝ}
    (fair : ∀ c, ∑ i, chance i * ∑ d with place i d ≤ place i c, h d = t) :
    2 * ((∑ c, h c) * t) = ∑ c, h c ^ 2 + (∑ c, h c) ^ 2 := by
  classical
  have each (i : I) : 2 * ∑ c, h c * ∑ d with place i d ≤ place i c, h d = ∑ c, h c ^ 2 + (∑ c, h c) ^ 2 := by
    have open_ (c : κ) : h c * ∑ d with place i d ≤ place i c, h d = ∑ d, if place i d ≤ place i c then h c * h d else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
    have flip : ∑ c, ∑ d, (if place i d ≤ place i c then h c * h d else 0) =
        ∑ c, ∑ d, if place i c ≤ place i d then h c * h d else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm (h d)]
    simp only [open_]
    rw [two_mul]
    nth_rewrite 2 [flip]
    rw [← Finset.sum_add_distrib, sq (∑ c, h c), Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    have both (d : κ) : ((if place i d ≤ place i c then h c * h d else 0) + if place i c ≤ place i d then h c * h d else 0) =
        (if d = c then h c ^ 2 else 0) + h c * h d := by
      by_cases same : d = c
      · subst same
        simp [sq]
      · have ne : place i d ≠ place i c := fun equal => same (injective i equal)
        rcases lt_or_gt_of_ne ne with less | more
        · simp [same, less.le, not_le.mpr less]
        · simp [same, not_le.mpr more, le_of_lt more]
    rw [Finset.sum_congr rfl fun d _ => both d, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
      ite_eq_left (Finset.mem_univ _)]
  calc 2 * ((∑ c, h c) * t) = 2 * ∑ c, h c * ∑ i, chance i * ∑ d with place i d ≤ place i c, h d := by
        rw [Finset.sum_mul]
        simp only [fair]
    _ = ∑ i, chance i * (2 * ∑ c, h c * ∑ d with place i d ≤ place i c, h d) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by rw [Finset.sum_congr rfl fun i _ => by rw [each i], ← Finset.sum_mul, total, one_mul]

end FairSearch

/-! ## One agent for every world -/

section Exact

variable [Fintype α] [Fintype κ] {Sat : World → Law → Prop} {picture : World → α} {cls : α → κ} {see : List α → τ}

/-- **One agent for every world.**  It draws a fair order of the classes and a hidden order of the pictures in each
class, and holds the first possible picture.  Against every source that is bound to one world and cannot tell two
pictures of one class apart, it pays at most the price of a search, whichever world it is. -/
theorem exists_agent_for_every_world [Nonempty World] (blind : Blind see cls) :
    ∃ (Ω : Type (max uK uP)) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (hold : Ω → List Law → α), (∀ laws p, MeasurableSet {ω | hold ω laws = p}) ∧
        (∀ ω laws, (remaining Sat picture laws).Nonempty → hold ω laws ∈ remaining Sat picture laws) ∧
        ∀ (w : World) (source : List Law → List τ → Law), (∀ ω n, Sat w (watched see source (hold ω) n)) →
          averageWatched μ see source hold + 1 ≤ searchPrice cls (remaining Sat picture []) := by
  classical
  have : Nonempty α := ‹Nonempty World›.map picture
  set S := remaining Sat picture [] with hS
  have occurs (w : World) : picture w ∈ S := mem_remaining.mpr ⟨w, by simp [mem_possible], rfl⟩
  have full (w : World) : sizeIn cls S (cls (picture w)) ≠ 0 := by
    have some : 0 < sizeIn cls S (cls (picture w)) :=
      Finset.card_pos.mpr ⟨picture w, Finset.mem_filter.mpr ⟨occurs w, rfl⟩⟩
    exact some.ne'
  let Kept : Type uK := {c : κ // sizeIn cls S c ≠ 0}
  have : Nonempty Kept := ‹Nonempty World›.map fun w => ⟨_, full w⟩
  let H (c : κ) : ℝ≥0∞ := harmonicSum (sizeIn cls S c)
  let h (c : Kept) : ℝ := (H c).toReal
  have finite (c : κ) : H c ≠ ∞ := harmonicSum_ne_top _
  have positive (c : Kept) : 0 < h c := by
    refine ENNReal.toReal_pos (fun zero => ?_) (finite _)
    have := harmonicSum_mono (Nat.one_le_iff_ne_zero.mpr c.2)
    rw [harmonicSum_one, show harmonicSum (sizeIn cls S c) = 0 from zero] at this
    exact absurd this (by simp)
  -- sums over all classes and over those that are not empty
  have lift (P : κ → Prop) (f : ℝ≥0∞ → ℝ≥0∞) (g : ℝ → ℝ) (zero : f 0 = 0) (nonneg : ∀ x, 0 < x → 0 ≤ g x)
      (cast : ∀ c : Kept, f (H c) = ENNReal.ofReal (g (h c))) :
      ∑ c with P c, f (H c) = ENNReal.ofReal (∑ c ∈ Finset.univ.filter (fun c : Kept => P c.1), g (h c)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => nonneg _ (positive c), Finset.sum_filter, Finset.sum_filter,
      ← Fintype.sum_subtype_add_sum_subtype (fun c => sizeIn cls S c ≠ 0)]
    have none : ∑ c : {c : κ // ¬ sizeIn cls S c ≠ 0}, (if P c then f (H c) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have empty : sizeIn cls S c = 0 := not_not.mp c.2
      have : H c = 0 := by simp only [H, empty, harmonicSum_zero]
      rw [this, zero, ite_self]
    rw [none, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases inside : P c
    · rw [ite_eq_left inside, ite_eq_left inside]
      exact cast c
    · rw [ite_eq_right inside, ite_eq_right inside]
  obtain ⟨I, _, chance, place, nonneg, total, injective, t, tpos, fair⟩ := exists_fair_search _ Kept rfl h positive
  -- empty classes come somewhere in between
  let everywhere (i : I) (c : κ) : ℕ :=
    if some : sizeIn cls S c ≠ 0 then 2 * place i ⟨c, some⟩ else 2 * (Fintype.equivFin κ c : ℕ) + 1
  have injective' (i : I) : Function.Injective (everywhere i) := by
    intro c d same
    simp only [everywhere] at same
    split at same <;> split at same
    · exact congrArg Subtype.val (injective i (by omega : place i ⟨c, _⟩ = place i ⟨d, _⟩))
    · omega
    · omega
    · exact (Fintype.equivFin κ).injective (Fin.ext (by omega))
  let _ : MeasurableSpace I := ⊤
  have _ : DiscreteMeasurableSpace I := ⟨fun _ => trivial⟩
  have sumOne : ∑ i, ENNReal.ofReal (chance i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i, total, ENNReal.ofReal_one]
  let ν : Measure I := (PMF.ofFintype (fun i => ENNReal.ofReal (chance i)) sumOne).toMeasure
  have point (i : I) : ν {i} = ENNReal.ofReal (chance i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i), PMF.ofFintype_apply]
  let one (i : I) (order : Numberings α) (laws : List Law) : α := hiddenOrder Sat picture (everywhere i) cls order laws
  have agent (i : I) : Anonymous Sat picture cls (uniformOrder α) (one i) :=
    anonymous_hiddenOrder Sat picture (injective' i) cls
  have : Fintype (Numberings α) := Fintype.ofFinite _
  refine ⟨I × Numberings α, inferInstance, ν.prod (uniformOrder α), inferInstance, fun ω => one ω.1 ω.2,
    fun _ _ => MeasurableSet.of_discrete, fun ω laws some => (agent ω.1).honest ω.2 laws some,
    fun w source truthful => ?_⟩
  -- the class of this world, and the classes that come no later
  let c₀ : Kept := ⟨_, full w⟩
  have each (i : I) : averageWatched (uniformOrder α) see source (one i) + 1 ≤
      ENNReal.ofReal (∑ d with place i d ≤ place i c₀, h d) := by
    refine ((agent i).averageWatched_add_one_le_within blind source
      (fun order => Satisfiable.soFar ⟨w, truthful (i, order)⟩)
      (J := Finset.univ.filter fun d => everywhere i d ≤ everywhere i c₀) fun order n => ?_).trans (le_of_eq ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have still : picture w ∈ remaining Sat picture (history (watched see source (one i order)) n) :=
        mem_remaining.mpr ⟨w, mem_possible_history.mpr fun j _ => truthful (i, order) j, rfl⟩
      exact place_le_of_rank_le ((leader_spec ⟨_, still⟩).2 _ still)
    · have := lift (fun d => everywhere i d ≤ everywhere i c₀) id id rfl (fun _ pos => pos.le)
        fun c => (ENNReal.ofReal_toReal (finite c)).symm
      refine Eq.trans ?_ (this.trans (congrArg ENNReal.ofReal ?_))
      · change ∑ c ∈ _, H c = ∑ c ∈ _, H c
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Finset.mem_filter]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have left : everywhere i d = 2 * place i d := dite_eq_left d.2
        have right : everywhere i c₀ = 2 * place i c₀ := dite_eq_left c₀.2
        rw [left, right]
        omega
  have mixed : averageWatched (ν.prod (uniformOrder α)) see source (fun ω => one ω.1 ω.2) =
      ∑ i, ENNReal.ofReal (chance i) * averageWatched (uniformOrder α) see source (one i) := by
    rw [averageWatched, lintegral_prod _ Measurable.of_discrete.aemeasurable, lintegral_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [point, mul_comm]
    rfl
  calc averageWatched (ν.prod (uniformOrder α)) see source (fun ω => one ω.1 ω.2) + 1
      = ∑ i, ENNReal.ofReal (chance i) * (averageWatched (uniformOrder α) see source (one i) + 1) := by
        rw [mixed]
        simp only [mul_add, mul_one, Finset.sum_add_distrib, sumOne]
    _ ≤ ∑ i, ENNReal.ofReal (chance i) * ENNReal.ofReal (∑ d with place i d ≤ place i c₀, h d) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_right (each i) _
    _ = ENNReal.ofReal t := by
        rw [← fair c₀, ENNReal.ofReal_sum_of_nonneg fun i _ =>
          mul_nonneg (nonneg i) (Finset.sum_nonneg fun d _ => (positive d).le)]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (nonneg i)).symm
    _ = searchPrice cls S := by
        have value := fair_search_value total injective fair
        set s := ∑ c, h c
        set q := ∑ c, h c ^ 2
        have spos : 0 < s := Finset.sum_pos (fun c _ => positive c) Finset.univ_nonempty
        have solved : t = (s + q / s) / 2 := by
          have scaled : s * (2 * t) = s * (s + q / s) := by
            rw [mul_add, mul_div_cancel₀ _ spos.ne']
            linarith
          have := mul_left_cancel₀ spos.ne' scaled
          linarith
        have sumS : classPrice cls S = ENNReal.ofReal s := by
          have := lift (fun _ => True) id id rfl (fun _ pos => pos.le) fun c => (ENNReal.ofReal_toReal (finite c)).symm
          change ∑ c, H c = _
          simpa using this
        have sumQ : ∑ c, harmonicSum (sizeIn cls S c) ^ 2 = ENNReal.ofReal q := by
          have := lift (fun _ => True) (fun x => x ^ 2) (fun x => x ^ 2) (by simp) (fun _ _ => sq_nonneg _)
            fun c => by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (finite c)]
          change ∑ c, H c ^ 2 = _
          simpa using this
        rw [searchPrice, sumS, sumQ, solved, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add spos.le
          (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) spos.le), ENNReal.ofReal_div_of_pos spos,
          ENNReal.ofReal_ofNat]

/-- **The exact price against a source that has one world in mind** is `(s + q / s) / 2 - 1`, where `s` is the sum of
the harmonic numbers of the class sizes and `q` the sum of their squares. -/
theorem exact_price_against_a_world [Nonempty World] {exclude : α → Law} {nothing : Law}
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing) (blind : Blind see cls)
    (finds : FindsOut see cls) :
    (∃ (Ω : Type (max uK uP)) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (hold : Ω → List Law → α), (∀ laws p, MeasurableSet {ω | hold ω laws = p}) ∧
        (∀ ω laws, (remaining Sat picture laws).Nonempty → hold ω laws ∈ remaining Sat picture laws) ∧
        ∀ (w : World) (source : List Law → List τ → Law), (∀ ω n, Sat w (watched see source (hold ω) n)) →
          averageWatched μ see source hold + 1 ≤ searchPrice cls (remaining Sat picture [])) ∧
    ∀ {Ω : Type uO} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hold : Ω → List Law → α),
      (∀ laws p, MeasurableSet {ω | hold ω laws = p}) →
      (∀ laws, (remaining Sat picture laws).Nonempty → ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws) →
      ∃ (w : World) (source : List Law → List τ → Law), (∀ hold n, Sat w (watched see source hold n)) ∧
        searchPrice cls (remaining Sat picture []) ≤ averageWatched μ see source hold + 1 :=
  ⟨exists_agent_for_every_world blind, fun _ _ _ measurable honest =>
    exists_world_and_source excludes idle finds measurable honest⟩

omit [Fintype α] in
/-- If nothing can be told apart, the world does not matter: the price is `H N - 1`. -/
theorem searchPrice_of_alike {S : Finset α} (some : S.Nonempty) (alike : ∀ p ∈ S, ∀ q ∈ S, cls p = cls q) :
    searchPrice cls S = harmonicSum S.card := by
  classical
  obtain ⟨x, member⟩ := some
  have size (c : κ) : sizeIn cls S c = if c = cls x then S.card else 0 := by
    unfold sizeIn
    split
    · next equal => rw [Finset.filter_true_of_mem fun q inside => (alike q inside x member).trans equal.symm]
    · next other =>
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun q inside equal => other (equal.symm.trans (alike q inside x member))
  have squares : ∑ c, harmonicSum (sizeIn cls S c) ^ 2 = harmonicSum S.card ^ 2 := by
    rw [Finset.sum_eq_single (cls x)]
    · rw [size, ite_eq_left rfl]
    · intro c _ other
      rw [size, ite_eq_right other]
      simp
    · exact fun none => absurd (Finset.mem_univ _) none
  have positive : harmonicSum S.card ≠ 0 := fun zero => by
    have := harmonicSum_mono (Nat.one_le_iff_ne_zero.mpr (Finset.card_pos.mpr ⟨x, member⟩).ne')
    rw [harmonicSum_one, zero] at this
    exact absurd this (by simp)
  rw [searchPrice, classPrice_of_alike alike, squares, sq, ENNReal.mul_div_cancel_right positive (harmonicSum_ne_top _),
    ← two_mul, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

omit [Fintype α] in
/-- If every picture is seen, the price is `(N + 1) / 2 - 1`: half of what a source without a world can force. -/
theorem searchPrice_of_injective {S : Finset α} (some : S.Nonempty) (injective : Set.InjOn cls S) :
    searchPrice cls S = (S.card + 1) / 2 := by
  classical
  have squares : ∑ c, harmonicSum (sizeIn cls S c) ^ 2 = classPrice cls S := by
    rw [classPrice_eq_sum_sizeIn]
    refine Finset.sum_congr rfl fun c _ => ?_
    have few : sizeIn cls S c ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
      obtain ⟨insideP, sameP⟩ := Finset.mem_filter.mp hp
      obtain ⟨insideQ, sameQ⟩ := Finset.mem_filter.mp hq
      exact injective insideP insideQ (sameP.trans sameQ.symm)
    interval_cases sizeIn cls S c <;> simp
  have positive : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr some).ne'
  rw [searchPrice, squares, classPrice_of_injective injective, ENNReal.div_self positive (ENNReal.natCast_ne_top _)]

end Exact

end Mettapedia.Logic.WorldModel.DefiniteViews
