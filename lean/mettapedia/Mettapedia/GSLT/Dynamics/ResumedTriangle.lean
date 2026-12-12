module

public import Mettapedia.Machines.Step.TriangleBound

/-!
# Resuming an indexed triangle join

An insertion at one read fixes two columns. Read the smaller of the two
remaining projections and probe the other. For an insertion into several
reads, the last changed read owns each new witness, in authored read order.
The cost counts visits to prepared projections. Index admission is separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ResumedTriangle

open Finset Mettapedia.Machines.Step.Seeker Mettapedia.Machines.Step.TriangleBound

variable {Key : Type*} [LinearOrder Key]

abbrev Witness (Key : Type*) := (Key × Key) × Key

def intersection (left right : Finset Key) : Finset Key :=
  if left.card ≤ right.card then left.filter (· ∈ right) else right.filter (· ∈ left)

theorem intersection_exact (left right : Finset Key) :
    intersection left right = left ∩ right := by
  ext key
  unfold intersection
  split <;> simp [and_comm]

/-- Anchor the two fixed columns on the inserted edge. -/
def resume (delta next closes : Finset (Key × Key)) : Finset (Witness Key) :=
  delta.biUnion fun edge =>
    (intersection (row next edge.2) (row closes edge.1)).image (edge, ·)

theorem mem_resume (delta next closes : Finset (Key × Key)) (a b c : Key) :
    ((a, b), c) ∈ resume delta next closes ↔ (a, b) ∈ delta ∧ (b, c) ∈ next ∧ (a, c) ∈ closes := by
  simp only [resume, Finset.mem_biUnion, Finset.mem_image, intersection_exact,
    Finset.mem_inter, mem_row, Prod.mk.injEq]
  constructor
  · rintro ⟨edge, there, value, ⟨after, last⟩, rfl, rfl⟩
    exact ⟨there, after, last⟩
  · rintro ⟨there, after, last⟩
    exact ⟨(a, b), there, c, ⟨after, last⟩, rfl, rfl⟩

def flip (relation : Finset (Key × Key)) : Finset (Key × Key) :=
  relation.image Prod.swap

@[simp] theorem mem_flip (relation : Finset (Key × Key)) (a b : Key) :
    (a, b) ∈ flip relation ↔ (b, a) ∈ relation := by
  simp [flip, Finset.mem_image, Prod.exists, Prod.swap, Prod.mk.injEq]

def restoreSecond (witness : Witness Key) : Witness Key :=
  ((witness.2, witness.1.1), witness.1.2)

def restoreThird (witness : Witness Key) : Witness Key :=
  ((witness.1.1, witness.2), witness.1.2)

def bySecond (first delta third : Finset (Key × Key)) : Finset (Witness Key) :=
  (resume delta (flip third) (flip first)).image restoreSecond

def byThird (first second delta : Finset (Key × Key)) : Finset (Witness Key) :=
  (resume delta (flip second) first).image restoreThird

theorem mem_bySecond (first delta third : Finset (Key × Key)) (a b c : Key) :
    ((a, b), c) ∈ bySecond first delta third ↔
      (a, b) ∈ first ∧ (b, c) ∈ delta ∧ (a, c) ∈ third := by
  constructor
  · intro h
    obtain ⟨⟨⟨y,z⟩,x⟩, present, eq⟩ := Finset.mem_image.mp h
    simp only [restoreSecond, Prod.mk.injEq] at eq
    rcases eq with ⟨⟨rfl,rfl⟩,rfl⟩
    have actual := (mem_resume delta (flip third) (flip first) y z x).mp present
    simp only [mem_flip] at actual
    exact ⟨actual.2.2, actual.1, actual.2.1⟩
  · rintro ⟨r,s,t⟩
    refine Finset.mem_image.mpr ⟨((b,c),a), (mem_resume _ _ _ _ _ _).mpr ?_, rfl⟩
    simpa using And.intro s (And.intro t r)

theorem mem_byThird (first second delta : Finset (Key × Key)) (a b c : Key) :
    ((a, b), c) ∈ byThird first second delta ↔
      (a, b) ∈ first ∧ (b, c) ∈ second ∧ (a, c) ∈ delta := by
  constructor
  · intro h
    obtain ⟨⟨⟨x,z⟩,y⟩, present, eq⟩ := Finset.mem_image.mp h
    simp only [restoreThird, Prod.mk.injEq] at eq
    rcases eq with ⟨⟨rfl,rfl⟩,rfl⟩
    have actual := (mem_resume delta (flip second) first x z y).mp present
    simp only [mem_flip] at actual
    exact ⟨actual.2.2, actual.2.1, actual.1⟩
  · rintro ⟨r,s,t⟩
    refine Finset.mem_image.mpr ⟨((a,c),b), (mem_resume _ _ _ _ _ _).mpr ?_, rfl⟩
    simpa using And.intro t (And.intro s r)

def batch (r s t r' s' t' : Finset (Key × Key)) : Finset (Witness Key) :=
  resume (r' \ r) s t ∪ bySecond r' (s' \ s) t ∪ byThird r' s' (t' \ t)

theorem batch_exact (r s t r' s' t' : Finset (Key × Key))
    (hr : r ⊆ r') (hs : s ⊆ s') (ht : t ⊆ t') :
    batch r s t r' s' t' = resume r' s' t' \ resume r s t := by
  ext witness
  rcases witness with ⟨⟨a,b⟩,c⟩
  simp only [batch, Finset.mem_union, Finset.mem_sdiff, mem_resume, mem_bySecond, mem_byThird]
  have hr' : (a,b) ∈ r → (a,b) ∈ r' := fun h => hr h
  have hs' : (b,c) ∈ s → (b,c) ∈ s' := fun h => hs h
  have ht' : (a,c) ∈ t → (a,c) ∈ t' := fun h => ht h
  tauto

theorem batch_owners_disjoint (r s t r' s' t' : Finset (Key × Key)) :
    Disjoint (resume (r' \ r) s t) (bySecond r' (s' \ s) t) ∧
      Disjoint (resume (r' \ r) s t ∪ bySecond r' (s' \ s) t) (byThird r' s' (t' \ t)) := by
  simp only [Finset.disjoint_left]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ first second
    simp only [mem_resume, Finset.mem_sdiff, mem_bySecond] at first second
    exact second.2.1.2 first.2.1
  · rintro ⟨⟨a,b⟩,c⟩ earlier last
    simp only [Finset.mem_union, mem_resume, Finset.mem_sdiff, mem_bySecond, mem_byThird] at earlier last
    exact last.2.2.2 (earlier.elim (·.2.2) (·.2.2))

def visits (delta next closes : Finset (Key × Key)) : Nat :=
  ∑ edge ∈ delta, min (row next edge.2).card (row closes edge.1).card

/-- The smaller projection is read once per anchor. Its candidates satisfy
the triangle AGM bound with the delta cardinality in the changed slot. -/
theorem visits_sq_le (delta next closes : Finset (Key × Key)) :
    (visits delta next closes) ^ 2 ≤ delta.card * next.card * closes.card := by
  simpa only [visits, card_row, visit] using sum_visit_sq_le delta next closes

theorem output_le_visits (delta next closes : Finset (Key × Key)) :
    (resume delta next closes).card ≤ visits delta next closes := by
  unfold resume visits
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro edge _
  apply Finset.card_image_le.trans
  rw [intersection_exact]
  exact le_min (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)

/-- In the prepared indexed model: validate and read each changed anchor,
read two posting lengths, copy and visit each selected position, probe the
other index, and write each output. The seek parameter bounds one exact probe. -/
def allowance (seek : Nat) (delta next closes : Finset (Key × Key)) : Nat :=
  4 * delta.card + (seek + 2) * visits delta next closes + (resume delta next closes).card

theorem balanced_upper (seek k : Nat) (delta next closes : Finset (Key × Key))
    (hd : delta.card ≤ k ^ 2) (hn : next.card ≤ k ^ 2) (hc : closes.card ≤ k ^ 2) :
    allowance seek delta next closes ≤ 4 * k ^ 2 + (seek + 3) * k ^ 3 := by
  have square : (visits delta next closes) ^ 2 ≤ (k ^ 3) ^ 2 := by
    calc
      _ ≤ delta.card * next.card * closes.card := visits_sq_le delta next closes
      _ ≤ (k ^ 2) * (k ^ 2) * (k ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul hd hn) hc
      _ = (k ^ 3) ^ 2 := by ring
  have linear : visits delta next closes ≤ k ^ 3 := by
    by_contra opposite
    have strict : k ^ 3 < visits delta next closes := by omega
    exact (not_lt_of_ge square) (Nat.pow_lt_pow_left strict (by decide : 2 ≠ 0))
  have output := (output_le_visits delta next closes).trans linear
  calc
    _ ≤ 4 * k ^ 2 + (seek + 2) * k ^ 3 + k ^ 3 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hd)
        (Nat.mul_le_mul_left (seek + 2) linear)) output
    _ = _ := by ring

private theorem row_product (pairs values : Finset Key) (key : Key) (present : key ∈ pairs) :
    row (pairs ×ˢ values) key = values := by
  ext item
  simp [mem_row, present]

theorem complete_triangle (a b c : Finset Key) :
    resume (a ×ˢ b) (b ×ˢ c) (a ×ˢ c) = (a ×ˢ b) ×ˢ c := by
  ext witness
  rcases witness with ⟨⟨x,y⟩,z⟩
  simp only [mem_resume, Finset.mem_product]
  tauto

theorem complete_triangle_visits (a b c : Finset Key) :
    visits (a ×ˢ b) (b ×ˢ c) (a ×ˢ c) = a.card * b.card * c.card := by
  unfold visits
  calc
    _ = ∑ _edge ∈ a ×ˢ b, c.card := by
      apply Finset.sum_congr rfl
      intro edge member
      obtain ⟨inA,inB⟩ := Finset.mem_product.mp member
      rw [row_product _ _ _ inB, row_product _ _ _ inA, min_self]
    _ = _ := by simp

/-- Every explicit complete stream must write at least this many witnesses.
The all-cross-product instances attain the probe bound up to the cost of
indexed membership. -/
theorem complete_triangle_output_lower_bound (a b c : Finset Key)
    (stream : List (Witness Key))
    (complete : stream.toFinset = resume (a ×ˢ b) (b ×ˢ c) (a ×ˢ c)) :
    a.card * b.card * c.card ≤ stream.length := by
  have bound := List.toFinset_card_le stream
  rwa [complete, complete_triangle, Finset.card_product, Finset.card_product] at bound

/-- All three relations have k² atoms in the instance that forces k³ explicit
outputs. Together with balanced_upper this gives a tight worst-case exponent
for the resumed enumeration. -/
theorem balanced_lower (k : Nat) (stream : List (Witness Nat))
    (complete : stream.toFinset =
      resume (range k ×ˢ range k) (range k ×ˢ range k) (range k ×ˢ range k)) :
    k ^ 3 ≤ stream.length := by
  have bound := complete_triangle_output_lower_bound (range k) (range k) (range k) stream complete
  simpa only [card_range, pow_succ, Nat.pow_zero, one_mul] using bound

/- The resident indexes price the whole current posting. An old-only
projection checks its occurrence ceiling while consuming the chosen posting
or testing the other one. The work bound uses the whole postings. -/

def windowIntersection (left right oldLeft oldRight : Finset Key) : Finset Key :=
  let smaller := if left.card ≤ right.card then left else right
  smaller.filter fun key => key ∈ oldLeft ∧ key ∈ oldRight

theorem windowIntersection_exact (left right oldLeft oldRight : Finset Key)
    (hl : oldLeft ⊆ left) (hr : oldRight ⊆ right) :
    windowIntersection left right oldLeft oldRight = oldLeft ∩ oldRight := by
  ext key
  unfold windowIntersection
  by_cases choose : left.card ≤ right.card
  · simp only [choose, ite_true, Finset.mem_filter, Finset.mem_inter]
    exact ⟨And.right, fun h => ⟨hl h.1, h⟩⟩
  · simp only [choose, ite_false, Finset.mem_filter, Finset.mem_inter]
    exact ⟨And.right, fun h => ⟨hr h.2, h⟩⟩

def resumeWindows (delta next closes readNext readCloses : Finset (Key × Key)) :
    Finset (Witness Key) :=
  delta.biUnion fun edge =>
    (windowIntersection (row next edge.2) (row closes edge.1)
      (row readNext edge.2) (row readCloses edge.1)).image (edge, ·)

theorem resumeWindows_exact (delta next closes readNext readCloses : Finset (Key × Key))
    (hn : readNext ⊆ next) (hc : readCloses ⊆ closes) :
    resumeWindows delta next closes readNext readCloses = resume delta readNext readCloses := by
  unfold resumeWindows resume
  apply Finset.biUnion_congr rfl
  intro edge _
  rw [intersection_exact, windowIntersection_exact]
  · intro key member
    exact (mem_row ..).mpr (hn ((mem_row ..).mp member))
  · intro key member
    exact (mem_row ..).mpr (hc ((mem_row ..).mp member))

theorem flip_mono {before after : Finset (Key × Key)} (h : before ⊆ after) :
    flip before ⊆ flip after := Finset.image_mono Prod.swap h

@[simp] theorem card_flip (relation : Finset (Key × Key)) :
    (flip relation).card = relation.card := by
  exact Finset.card_image_of_injective relation Prod.swap_injective

def resumeBatch (r s t r' s' t' : Finset (Key × Key)) : Finset (Witness Key) :=
  resumeWindows (r' \ r) s' t' s t ∪
    (resumeWindows (s' \ s) (flip t') (flip r') (flip t) (flip r')).image restoreSecond ∪
    (resumeWindows (t' \ t) (flip s') r' (flip s') r').image restoreThird

theorem resumeBatch_exact (r s t r' s' t' : Finset (Key × Key))
    (hr : r ⊆ r') (hs : s ⊆ s') (ht : t ⊆ t') :
    resumeBatch r s t r' s' t' = resume r' s' t' \ resume r s t := by
  unfold resumeBatch
  rw [resumeWindows_exact _ _ _ _ _ hs ht,
    resumeWindows_exact _ _ _ _ _ (flip_mono ht) (Subset.refl _),
    resumeWindows_exact _ _ _ _ _ (Subset.refl _) (Subset.refl _)]
  exact batch_exact r s t r' s' t' hr hs ht

def batchAllowance (seek : Nat) (r s t r' s' t' : Finset (Key × Key)) : Nat :=
  allowance seek (r' \ r) s' t' +
    allowance seek (s' \ s) (flip t') (flip r') +
    allowance seek (t' \ t) (flip s') r'

theorem balanced_batch_upper (seek k : Nat) (r s t r' s' t' : Finset (Key × Key))
    (hr : r'.card ≤ k ^ 2) (hs : s'.card ≤ k ^ 2) (ht : t'.card ≤ k ^ 2) :
    batchAllowance seek r s t r' s' t' ≤ 3 * (4 * k ^ 2 + (seek + 3) * k ^ 3) := by
  have one := balanced_upper seek k (r' \ r) s' t'
    ((Finset.card_le_card Finset.sdiff_subset).trans hr) hs ht
  have two := balanced_upper seek k (s' \ s) (flip t') (flip r')
    ((Finset.card_le_card Finset.sdiff_subset).trans hs)
    (by simpa only [card_flip] using ht) (by simpa only [card_flip] using hr)
  have three := balanced_upper seek k (t' \ t) (flip s') r'
    ((Finset.card_le_card Finset.sdiff_subset).trans ht)
    (by simpa only [card_flip] using hs) hr
  unfold batchAllowance
  omega

example : batch (∅ : Finset (Nat × Nat)) ∅ ∅ {(1,2)} {(2,3)} {(1,3)} = {((1,2),3)} := by
  decide

example : resume ({(1,2)} : Finset (Nat × Nat)) {(2,3)} {(1,4)} = ∅ := by decide

/-- Replacing a partner can invalidate the occurrence window. The
insertion-only premise in resumeBatch_exact rules out this witness. -/
example : resumeBatch (∅ : Finset (Nat × Nat)) {(2,3)} {(1,3)}
    {(1,2)} {(2,4),(2,5)} {(1,3)} ≠ ∅ := by decide

end Mettapedia.GSLT.Dynamics.ResumedTriangle
