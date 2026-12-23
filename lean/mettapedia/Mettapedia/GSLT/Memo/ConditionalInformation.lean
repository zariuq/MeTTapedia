module

public import Mettapedia.GSLT.Memo.OccurrenceInformation
public import Mettapedia.GSLT.Core.NonFactorization
public import Mathlib.Data.Nat.Log

/-!
# Exact supplementary memory with a retained observation

Both writer and reader know the report. The writer also sees the
actual history once, and the reader must reconstruct the requested
observation on every history, without rereading the store. A uniform
alphabet can be reused across reports, not within a report that hides
different results. This is a fixed-width, zero-error question.

Equal labels are compared only within one report (`readable_iff`), so the
least alphabet is as large as the largest fibre of results
(`least_alphabet`, `width_iff`). `labelOf` and `resultAt` attain it without
choice: a label is the position of the result in the codebook of its
report, every codebook starts at zero, and a position past its end denotes
nothing. Where there is no history no label is needed.

A report is free only for a reader who has it anyway. If it is stored
beside the label, the pairs that are used number at least the results
(`card_results_le_pairs`).

These numbers are capacities. `labelOf` computes a whole codebook and
searches it, and a new history may move a label; neither cost is bounded
here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.ConditionalInformation

open Mettapedia.GSLT.Core.NonFactorization

variable {H A B : Type*} (report : H → A) (target : H → B)

def supplements (C : Type*) :=
  ∃ (extra : H → C) (decode : A → C → Option B),
    ∀ h, decode (report h) (extra h) = some (target h)

abbrev Compatible (a : A) := {h : H // report h = a}

/-- **What a label has to separate.** A reader who knows the report can return
the result from the label exactly when, within each report, equal labels come
only from equal results. A label that is never used with some report may denote
nothing there. -/
theorem readable_iff {C : Type*} (extra : H → C) :
    (∃ decode : A → C → Option B, ∀ h, decode (report h) (extra h) = some (target h)) ↔
      ∀ x y, report x = report y → extra x = extra y → target x = target y := by
  have fibres := factors_iff_constantOnFibers_of_nonempty
    (fun h => (report h, extra h)) (fun h => some (target h))
  constructor
  · rintro ⟨decode, reads⟩ x y sameReport sameLabel
    exact Option.some.inj (fibres.mp ⟨fun pair => decode pair.1 pair.2, reads⟩ x y
      (Prod.ext sameReport sameLabel))
  · intro separates
    obtain ⟨recover, recovers⟩ := fibres.mpr fun x y same =>
      congrArg some (separates x y (congrArg Prod.fst same) (congrArg Prod.snd same))
    exact ⟨fun a c => recover (a, c), recovers⟩

/-- Where there is a history, a reader who always returns a result does as
well. Without one there may be no such reader
(`NonFactorization.Controls.empty_source_requires_output`). -/
theorem supplements_iff_factors [Nonempty H] (C : Type*) :
    supplements report target C ↔
      ∃ extra : H → C, Factors (fun h => (report h, extra h)) target := by
  let : Nonempty B := Nonempty.map target inferInstance
  refine exists_congr fun extra => (readable_iff report target extra).trans ?_
  rw [factors_iff_constantOnFibers_of_nonempty]
  simp only [ConstantOnFibers, Prod.mk.injEq, and_imp]

/-! ## Codebooks -/

section Codebook

variable [DecidableEq A] [DecidableEq B] (histories : List H)

/-- The results of the listed histories with one report, each once. -/
def codebook (a : A) : List B :=
  ((histories.filter fun h => report h = a).map target).dedup

/-- The label of a history: the position of its result in the codebook of its
report. Every codebook starts at zero, so different reports use the same
labels. -/
def labelOf (h : H) : ℕ := (codebook report target histories (report h)).idxOf (target h)

/-- The result at a position of a codebook, if the codebook is that long. -/
def resultAt (a : A) (n : ℕ) : Option B := (codebook report target histories a)[n]?

theorem mem_codebook {a : A} {b : B} :
    b ∈ codebook report target histories a ↔ ∃ h ∈ histories, report h = a ∧ target h = b := by
  simp [codebook, and_assoc]

/-- A codebook is as long as its report has results among the listed
histories. -/
theorem length_codebook (a : A) : (codebook report target histories a).length =
    (target '' {h | h ∈ histories ∧ report h = a}).ncard := by
  rw [codebook, ← List.toFinset_card_of_nodup (List.nodup_dedup _), ← Set.ncard_coe_finset]
  refine congrArg Set.ncard (Set.ext fun b => ?_)
  simp [and_assoc]

variable {histories}

theorem resultAt_labelOf {h : H} (listed : h ∈ histories) :
    resultAt report target histories (report h) (labelOf report target histories h) =
      some (target h) :=
  List.getElem?_idxOf ((mem_codebook report target histories).mpr ⟨h, listed, rfl, rfl⟩)

theorem labelOf_lt {h : H} (listed : h ∈ histories) :
    labelOf report target histories h < (codebook report target histories (report h)).length :=
  List.idxOf_lt_length_iff.mpr ((mem_codebook report target histories).mpr ⟨h, listed, rfl, rfl⟩)

/-- Every position of a codebook is the label of a history. -/
theorem exists_labelOf_eq {a : A} {n : ℕ}
    (inside : n < (codebook report target histories a).length) :
    ∃ h ∈ histories, report h = a ∧ labelOf report target histories h = n := by
  obtain ⟨h, listed, rfl, result⟩ :=
    (mem_codebook report target histories).mp (List.getElem_mem inside)
  refine ⟨h, listed, rfl, ?_⟩
  rw [labelOf, result]
  exact (List.nodup_dedup _).idxOf_getElem n inside

/-- The labels that a report does not use denote nothing there. -/
theorem resultAt_eq_none_iff {a : A} {n : ℕ} :
    resultAt report target histories a n = none ↔
      (codebook report target histories a).length ≤ n :=
  List.getElem?_eq_none_iff

end Codebook

variable [Fintype H] [DecidableEq A]

theorem alphabet (C : Type*) [Fintype C] [DecidableEq B] :
    supplements report target C ↔
      ∀ a, (Finset.univ.image (fun h : Compatible report a => target h.val)).card ≤
        Fintype.card C := by
  constructor
  · rintro ⟨extra,d,eq⟩ a
    apply (OccurrenceInformation.exact_alphabet _).mp
    refine ⟨fun h => extra h.val,fun x y same => ?_⟩
    apply Option.some.inj
    rw [← eq,← eq,x.property,y.property]
    exact congrArg (d a) same
  intro enough
  classical
  choose encode sound using fun a => (OccurrenceInformation.exact_alphabet _).mpr (enough a)
  let d (a : A) (c : C) : Option B :=
    if h : ∃ x, encode a x = c then some (target h.choose.val) else none
  refine ⟨fun h => encode (report h) ⟨h,rfl⟩,d,fun h => ?_⟩
  let x : Compatible report (report h) := ⟨h,rfl⟩
  have found : ∃ y, encode (report h) y = encode (report h) x := ⟨x,rfl⟩
  change d (report h) (encode (report h) x) = _
  rw [show d (report h) (encode (report h) x) = some (target found.choose.val) from
    dite_eq_left found]
  exact congrArg some (sound _ _ x found.choose_spec)

theorem reconstruct (C : Type*) [Fintype C] :
    supplements report id C ↔
      ∀ a, Fintype.card (Compatible report a) ≤ Fintype.card C := by
  classical
  rw [alphabet]
  apply forall_congr'
  intro a
  simp only [id_eq]
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ]

theorem bits (b : ℕ) :
    supplements report id (Fin b → Bool) ↔
      ∀ a, Fintype.card (Compatible report a) ≤ 2 ^ b := by
  simpa using reconstruct report (Fin b → Bool)

/-! ## The least alphabet -/

section Least

variable [DecidableEq B]

/-- The number of results of the histories with one report. -/
def fibreCard (a : A) : ℕ :=
  (Finset.univ.image fun h : Compatible report a => target h.val).card

/-- The largest number of results that one report leaves open. It is zero
when there is no history. -/
def maxFibreCard : ℕ := (Finset.univ.image report).sup (fibreCard report target)

theorem fibreCard_eq (a : A) : fibreCard report target a =
    ((Finset.univ.filter fun h => report h = a).image target).card := by
  refine congrArg Finset.card (Finset.ext fun b => ?_)
  simp

theorem length_codebook_of_complete {histories : List H} (complete : ∀ h, h ∈ histories) (a : A) :
    (codebook report target histories a).length = fibreCard report target a := by
  rw [length_codebook, fibreCard_eq, ← Set.ncard_coe_finset]
  refine congrArg Set.ncard (Set.ext fun b => ?_)
  simp [complete]

theorem fibreCard_le_max (a : A) : fibreCard report target a ≤ maxFibreCard report target := by
  by_cases used : a ∈ Finset.univ.image report
  · exact Finset.le_sup used
  · have empty : fibreCard report target a = 0 := by
      rw [fibreCard_eq, Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
      exact fun h _ same => used (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, same⟩)
    omega

/-- The labels taken from codebooks stay below the largest fibre. -/
theorem labelOf_lt_max {histories : List H} (complete : ∀ h, h ∈ histories) (h : H) :
    labelOf report target histories h < maxFibreCard report target :=
  ((labelOf_lt report target (complete h)).trans_eq
    (length_codebook_of_complete report target complete _)).trans_le
      (fibreCard_le_max report target _)

theorem supplements_iff_max (C : Type*) [Fintype C] :
    supplements report target C ↔ maxFibreCard report target ≤ Fintype.card C := by
  rw [alphabet]
  exact ⟨fun enough => Finset.sup_le fun a _ => enough a,
    fun enough a => (fibreCard_le_max report target a).trans enough⟩

/-- **The least alphabet is as large as the largest fibre of results.** The
labels of codebooks attain it; no alphabet with fewer labels will do. -/
theorem least_alphabet :
    IsLeast {n | supplements report target (Fin n)} (maxFibreCard report target) :=
  ⟨⟨fun h => ⟨labelOf report target Finset.univ.toList h,
      labelOf_lt_max report target (fun h => Finset.mem_toList.mpr (Finset.mem_univ h)) h⟩,
    fun a n => resultAt report target Finset.univ.toList a n,
    fun h => resultAt_labelOf report target (Finset.mem_toList.mpr (Finset.mem_univ h))⟩,
    fun n enough => by
      simpa only [Fintype.card_fin] using (supplements_iff_max report target (Fin n)).mp enough⟩

/-- Labels of `b` bits suffice exactly when `2 ^ b` is at least the largest
fibre. -/
theorem width_iff (b : ℕ) :
    supplements report target (Fin b → Bool) ↔ Nat.clog 2 (maxFibreCard report target) ≤ b := by
  rw [supplements_iff_max, Nat.clog_le_iff_le_pow (by decide)]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **A stored report counts.** Beside a free report the labels may be few.
If the report has to be kept as well, the reader works from pairs, and at
least as many pairs are used as there are results. -/
theorem card_results_le_pairs {C : Type*} [DecidableEq C] {extra : H → C}
    {decode : A → C → Option B} (reads : ∀ h, decode (report h) (extra h) = some (target h)) :
    (Finset.univ.image target).card ≤
      (Finset.univ.image fun h => (report h, extra h)).card := by
  have covers : (Finset.univ.image target).image some ⊆
      (Finset.univ.image fun h => (report h, extra h)).image fun pair => decode pair.1 pair.2 := by
    intro result member
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and] at member ⊢
    obtain ⟨h, rfl⟩ := member
    exact ⟨h, reads h⟩
  calc (Finset.univ.image target).card
      = ((Finset.univ.image target).image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective B)).symm
    _ ≤ _ := Finset.card_le_card covers
    _ ≤ _ := Finset.card_image_le

/-- In bits: the widths of the report and of the label add up to at least that
of the results. -/
theorem card_results_le_mul (C : Type*) [Fintype C] (enough : supplements report target C) :
    (Finset.univ.image target).card ≤ (Finset.univ.image report).card * Fintype.card C := by
  classical
  obtain ⟨extra, decode, reads⟩ := enough
  refine (card_results_le_pairs report target reads).trans ?_
  rw [← Finset.card_univ (α := C), ← Finset.card_product]
  refine Finset.card_le_card fun pair member => ?_
  obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp member
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ h), Finset.mem_univ _⟩

end Least

namespace Controls

theorem one_more : supplements (@Prod.fst Bool Bool) id Bool :=
  ⟨Prod.snd,fun a b => some (a,b),fun _ => rfl⟩

theorem cannot_forget : ¬ supplements (@Prod.fst Bool Bool) id Unit := by
  rintro ⟨_,d,ok⟩
  have a : d false () = some (false,false) := ok (false,false)
  have b : d false () = some (false,true) := ok (false,true)
  rw [a] at b
  cases b

/-- The four pairs of bits. -/
def pairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- One label stands for two results, each under its own report; under a
report with two results, a third label denotes nothing. -/
theorem labels_are_shared_across_reports :
    labelOf Prod.fst id pairs (false, true) = 1 ∧ labelOf Prod.fst id pairs (true, true) = 1 ∧
      resultAt Prod.fst id pairs false 1 = some (false, true) ∧
      resultAt Prod.fst id pairs true 1 = some (true, true) ∧
      resultAt Prod.fst id pairs true 2 = none := by decide

/-- Two labels do beside the first bit, if the reader has it anyway. Kept as
part of the memory, the first bit and the label take four values. -/
theorem a_stored_report_is_not_free {C : Type} [DecidableEq C] {extra : Bool × Bool → C}
    {decode : Bool → C → Option (Bool × Bool)}
    (reads : ∀ h, decode h.1 (extra h) = some h) :
    maxFibreCard (@Prod.fst Bool Bool) id = 2 ∧
      4 ≤ (Finset.univ.image fun h : Bool × Bool => (h.1, extra h)).card :=
  ⟨by decide, card_results_le_pairs (target := id) Prod.fst reads⟩

/-- No history needs no label; histories with one result need no bit. -/
theorem no_label_and_no_bit :
    supplements (fun _ : Empty => ()) (id : Empty → Empty) (Fin 0) ∧
      supplements (fun _ : Bool => ()) (fun _ => 7) (Fin 0 → Bool) :=
  ⟨(supplements_iff_max _ _ _).mpr (by decide), (width_iff _ _ _).mpr (by decide)⟩

end Controls

end Mettapedia.GSLT.Memo.ConditionalInformation
