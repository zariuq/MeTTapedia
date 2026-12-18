module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Nested
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Nested words from the declarations

Source derivations from the outermost application of a folding bag, each premise tied to one field
and each step with one collection site:

* `wellFormed`: each step's occurrence agrees with its subject's reception, arguments and binder
  depth (`declared_step`), and each premise is the source derivation on the argument of its field.
* `wellFormed_faithful`, `root_faithful`: a well-formed derivation is faithful: each premise's own
  application receives exactly the members its field receives, at every depth.
* `fine_eq_fits`: on well-formed faithful derivations, `fine` is `fits`, read from the declarations:
  each member field of each step receives exactly one of the step's own contributions.
* `exists_iff_fine`: for any source derivation, a target derivation with the translation's fields,
  members and premises carries exactly when `fine` holds.
* `block_order`, `nested_word`: a stable sort restricted to one field's contiguous block, with the
  same keys and the same relative source order, is the block's own stable sort, so the word read at
  a premise is the premise's own word.
* `target_eq_own`, `carrying_iff_fits`: the translation is the derivation its occurrences give
  (`own`), at every depth, and a carrying target derivation exists exactly when every step fits.
* `cut_*` and `deep_*` are corollaries; `twoTags_no_carrying` is a well-formed occurrence where its
  template does not match: it does not fit and has no carrying derivation. A matched application of
  a rule with one site, on a subject without collection patterns, fits (`MatchingFits`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Nested

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex (Order)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing (partition address)

/-! ## The members a traced argument contributes do not depend on its address -/

theorem contributions_values (T : Table) (r : Reception) (t : Pattern) :
    ∀ here here' : List ℕ,
      (contributions T r here t).map Prod.snd = (contributions T r here' t).map Prod.snd := by
  induction t using Pattern.inductionOn with
  | hbvar => intro here here'; simp [contributions, Function.comp_def]
  | hfvar => intro here here'; simp [contributions, Function.comp_def]
  | happly h xs ih =>
    intro here here'
    have spreadSame : ∀ (ys : List Pattern), (∀ q ∈ ys, ∀ here here' : List ℕ,
        (contributions T r here q).map Prod.snd = (contributions T r here' q).map Prod.snd) →
        ∀ (i : ℕ) (here here' : List ℕ),
          (spread T r here i ys).map Prod.snd = (spread T r here' i ys).map Prod.snd := by
      intro ys hys
      induction ys with
      | nil => intro _ _ _; rfl
      | cons y ys ihy =>
        intro i here here'
        rw [spread, spread, List.map_append, List.map_append, hys y List.mem_cons_self,
          ihy (fun q hq => hys q (List.mem_cons_of_mem _ hq))]
    rw [contributions, contributions]
    by_cases c : T h = some r ∧ r.folds = true ∧ xs.length = 2
    · rw [ite_eq_left c, ite_eq_left c]
      exact spreadSame xs ih 0 here here'
    · rw [ite_eq_right c, ite_eq_right c]
      simp [Function.comp_def]
  | hlambda n b _ => intro here here'; simp [contributions, Function.comp_def]
  | hmultiLambda n ns b _ => intro here here'; simp [contributions, Function.comp_def]
  | hsubst b x _ _ => intro here here'; simp [contributions, Function.comp_def]
  | hcollection k es rest _ => intro here here'; simp [contributions, Function.comp_def]

theorem spread_values (T : Table) (r : Reception) :
    ∀ (xs : List Pattern) (i : ℕ) (here here' : List ℕ),
      (spread T r here i xs).map Prod.snd = (spread T r here' i xs).map Prod.snd
  | [], _, _, _ => rfl
  | x :: xs, i, here, here' => by
    rw [spread, spread, List.map_append, List.map_append,
      contributions_values T r x (here ++ [i]) (here' ++ [i]), spread_values T r xs (i + 1) here here']

/-- **A traced argument contributes the members of its own application.** -/
theorem traced_values (T : Table) (r : Reception) (h : String) (xs : List Pattern) (here : List ℕ)
    (received : T h = some r) (folds : r.folds = true) (binary : xs.length = 2) :
    (contributions T r here (.apply h xs)).map Prod.snd = (spread T r [] 0 xs).map Prod.snd := by
  rw [contributions, ite_eq_left ⟨received, folds, binary⟩]
  exact spread_values T r xs 0 here []

variable (T : Table) (root : Occurrence)

theorem members_length (o : Occurrence) : (o.members T).length = (o.sizes T).sum := by
  rw [Occurrence.members, List.length_map, Occurrence.all_length]

theorem binary_members (o : Occurrence) (x y : Pattern) (args : o.args = [x, y]) :
    o.members T = (contributions T o.reception [0] x).map Prod.snd ++
      (contributions T o.reception [1] y).map Prod.snd := by
  simp only [Occurrence.members, Occurrence.all, args, spread, List.nil_append, List.append_nil,
    List.map_append]

theorem binary_sizes (o : Occurrence) (x y : Pattern) (args : o.args = [x, y]) :
    o.sizes T = [(contributions T o.reception [0] x).length,
      (contributions T o.reception [1] y).length] := by
  simp only [Occurrence.sizes, args, spreadSizes, List.nil_append]

/-- Members read in source order split into the blocks of two fields. -/
theorem split_values {α : Type} (u v : List α) (g : ℕ → α) (n : ℕ)
    (h : u ++ v = (List.range n).map g) :
    u = (List.range u.length).map g ∧ v = (List.range v.length).map fun j => g (u.length + j) := by
  have len : n = u.length + v.length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_map, List.length_range] at this
    omega
  subst len
  rw [List.range_add, List.map_append, List.map_map] at h
  obtain ⟨hu, hv⟩ := List.append_inj h (by simp)
  exact ⟨hu, hv⟩

/-! ## Well-formed source derivations -/

/-- The occurrence of the last step. -/
def Source.occurrence : Source → Occurrence
  | .step o _ _ => o

/-- The subject applies an operation received by `r` to the arguments of the occurrence. -/
def receivedOn (r : Reception) (o : Occurrence) : Pattern → Bool
  | .apply h xs => decide (T h = some r ∧ xs = o.args)
  | _ => false

theorem receivedOn_iff (r : Reception) (o : Occurrence) (s : Pattern) :
    receivedOn T r o s = true ↔ ∃ h, s = .apply h o.args ∧ T h = some r := by
  cases s
  case apply h xs =>
    simp only [receivedOn, decide_eq_true_eq, Pattern.apply.injEq]
    constructor
    · rintro ⟨received, rfl⟩
      exact ⟨h, ⟨rfl, rfl⟩, received⟩
    · rintro ⟨h', ⟨rfl, rfl⟩, received⟩
      exact ⟨received, rfl⟩
  all_goals simp [receivedOn]

mutual

/-- **A well-formed source derivation** on a subject below `d` binders, received by `r`: each
step's occurrence agrees with its subject's reception, arguments and binder depth, and each premise
is the source derivation on the argument of its field. -/
def wellFormed (r : Reception) (d : ℕ) (subject : Pattern) : Source → Bool
  | .step o places premises =>
    receivedOn T r o subject && decide (o.reception = r ∧ o.depth = d ∧ o.args.length = 2) &&
      wellFormedAll r d o places premises
termination_by structural t => t

def wellFormedAll (r : Reception) (d : ℕ) (o : Occurrence) : List ℕ → List Source → Bool
  | i :: is, q :: qs =>
    decide (i < o.args.length) && wellFormed r d (o.args.getD i absent) q &&
      wellFormedAll r d o is qs
  | [], [] => true
  | _, _ => false
termination_by structural _ qs => qs

end

/-- The occurrence the declarations give at a site applies the operation at that site of the
subject to its arguments, by the reception the table gives the operation, below its binders. -/
theorem declared_shape (template subject : Pattern) (depth : ℕ) (a : List ℕ) (o : Occurrence)
    (h : siteOccurrence T template subject depth a = some o) :
    ∃ head inner, subtermAt a subject = some (.apply head o.args, inner) ∧
      T head = some o.reception ∧ o.depth = depth + inner := by
  unfold siteOccurrence at h
  split at h
  next _ _ _ h2 ss inner _ hs =>
    split_ifs at h with c
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨h2, inner, hs, ?_, rfl⟩
    rw [← c.1]
    exact hr
  next => exact absurd h (by simp)

/-- **The occurrence the declarations give at the root of a subject receives its subject's
arguments below its binders**, by the reception the table gives the subject's operation. -/
theorem declared_step (template subject : Pattern) (depth : ℕ) (o : Occurrence)
    (h : siteOccurrence T template subject depth [] = some o) :
    receivedOn T o.reception o subject = true ∧ o.depth = depth := by
  obtain ⟨head, inner, hs, received, d⟩ := declared_shape T template subject depth [] o h
  have root : some (subject, 0) = some (Pattern.apply head o.args, inner) := hs
  simp only [Option.some.injEq, Prod.mk.injEq] at root
  obtain ⟨rfl, rfl⟩ := root
  exact ⟨(receivedOn_iff T o.reception o _).mpr ⟨head, rfl, received⟩, d⟩

theorem wellFormed_step (r : Reception) (d : ℕ) (s : Pattern) (o : Occurrence) (places : List ℕ)
    (premises : List Source) :
    wellFormed T r d s (.step o places premises) = true ↔
      (∃ h, s = .apply h o.args ∧ T h = some r) ∧
        (o.reception = r ∧ o.depth = d ∧ o.args.length = 2) ∧
          wellFormedAll T r d o places premises = true := by
  rw [wellFormed, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, receivedOn_iff, and_assoc]

mutual

/-- **Each premise's own application receives exactly the members its field receives**: the
outermost step's occurrences `lo, …, lo + n - 1`, in order. -/
def faithful (lo n : ℕ) : Source → Bool
  | .step o places premises =>
    decide (o.members T = (List.range n).map fun j => member T root (lo + j)) &&
      faithfulAll lo o places premises
termination_by structural t => t

def faithfulAll (lo : ℕ) (o : Occurrence) : List ℕ → List Source → Bool
  | i :: is, q :: qs =>
    faithful (lo + ((o.sizes T).take i).sum) ((o.sizes T).getD i 0) q && faithfulAll lo o is qs
  | _, _ => true
termination_by structural _ qs => qs

end

/-- **Well-formed source derivations are faithful**: each premise's own application receives
exactly the members its field receives, at every depth. -/
theorem wellFormed_faithful (r : Reception) (d : ℕ) (folds : r.folds = true) :
    ∀ (t : Source) (s : Pattern) (lo n : ℕ), wellFormed T r d s t = true →
      t.occurrence.members T = (List.range n).map (fun j => member T root (lo + j)) →
      faithful T root lo n t = true := by
  intro t
  induction t using Source.inductionOn with
  | step o places premises ih =>
    intro s lo n wf hm
    rw [wellFormed_step] at wf
    obtain ⟨-, ⟨reception, -, two⟩, kids⟩ := wf
    change o.members T = _ at hm
    obtain ⟨x, y, args⟩ := List.length_eq_two.mp two
    obtain ⟨left, right⟩ := split_values _ _ _ n ((binary_members T o x y args).symm.trans hm)
    have sizes := binary_sizes T o x y args
    rw [faithful, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hm, ?_⟩
    suffices all : ∀ (is : List ℕ) (qs : List Source), (∀ q ∈ qs, q ∈ premises) →
        wellFormedAll T r d o is qs = true → faithfulAll T root lo o is qs = true from
      all places premises (fun _ h => h) kids
    intro is
    induction is with
    | nil => intro qs _ _; cases qs <;> rfl
    | cons i is ihs =>
      intro qs within wfs
      cases qs with
      | nil => rfl
      | cons q qs =>
        rw [wellFormedAll, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at wfs
        obtain ⟨⟨lt, wq⟩, wrest⟩ := wfs
        rw [faithfulAll, Bool.and_eq_true]
        refine ⟨?_, ihs qs (fun q' h => within q' (List.mem_cons_of_mem _ h)) wrest⟩
        refine ih q (within q List.mem_cons_self) _ _ _ wq ?_
        obtain ⟨o', places', premises'⟩ := q
        rw [wellFormed_step] at wq
        obtain ⟨⟨h', subject, received⟩, ⟨reception', -, two'⟩, -⟩ := wq
        change o'.members T = _
        have own : o'.members T =
            (contributions T o.reception [i] (o.args.getD i absent)).map Prod.snd := by
          rw [subject, reception, traced_values T r h' o'.args [i] received folds two']
          unfold Occurrence.members Occurrence.all
          rw [reception']
        rw [own, sizes]
        rw [args] at lt
        have lt2 : i < 2 := by simpa using lt
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp only [args, List.getD_cons_zero, List.take_zero, List.sum_nil, Nat.add_zero]
          rw [List.length_map] at left
          exact left
        · simp only [args, List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons,
            List.take_zero, List.sum_cons, List.sum_nil, Nat.add_zero]
          rw [List.length_map, List.length_map] at right
          rw [right]
          refine List.map_congr_left fun j _ => ?_
          rw [Nat.add_assoc]

/-! ## Every step fits exactly when the translation applies -/

mutual

/-- **Every step fits**: each member field of each step's own occurrence receives exactly one of
its contributions (`Pack.MemberFits`, the condition of `Pack.pack_carries`). -/
def fits : Source → Bool
  | .step o _ premises => memberFits o.fields (Pack.groups T o) && fitsAll premises
termination_by structural t => t

def fitsAll : List Source → Bool
  | [] => true
  | q :: qs => fits q && fitsAll qs
termination_by structural qs => qs

end

theorem memberFits_iff_cards {fields : List Field} {groups : List Pool} :
    memberFits fields groups = true ↔
      List.Forall₂ (fun f (c : ℕ) => f = .member → c = 1) fields (groups.map Finset.card) := by
  rw [memberFits_iff, List.forall₂_map_right_iff]

theorem memberFits_congr {fields : List Field} {gs gs' : List Pool}
    (h : gs.map Finset.card = gs'.map Finset.card) :
    memberFits fields gs = memberFits fields gs' := by
  rw [Bool.eq_iff_iff, memberFits_iff_cards, memberFits_iff_cards, h]

theorem map_range_two {α : Type} (f : ℕ → α) : (List.range 2).map f = [f 0, f 1] := rfl

/-- The occurrences of the two fields of a binary occurrence, in source order. -/
theorem fieldPart_pair (o : Occurrence) (a b : ℕ) (sizes : o.sizes T = [a, b]) :
    Pack.fieldPart T o 0 = Finset.Ico 0 a ∧ Pack.fieldPart T o 1 = Finset.Ico a (a + b) := by
  refine ⟨?_, ?_⟩ <;> ext k <;>
    simp only [Pack.fieldPart, sizes, List.sum_cons, List.sum_nil, Nat.add_zero,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  · constructor
    · rintro ⟨hk, h⟩
      rw [fieldOf_pair a b k hk] at h
      by_cases c : k < a
      · exact ⟨Nat.zero_le _, c⟩
      · rw [ite_eq_right c] at h
        exact absurd h (by decide)
    · rintro ⟨-, hk⟩
      exact ⟨by omega, by rw [fieldOf_pair a b k (by omega), ite_eq_left hk]⟩
  · constructor
    · rintro ⟨hk, h⟩
      rw [fieldOf_pair a b k hk] at h
      by_cases c : k < a
      · rw [ite_eq_left c] at h
        exact absurd h (by decide)
      · exact ⟨Nat.le_of_not_lt c, hk⟩
    · rintro ⟨h1, hk⟩
      exact ⟨hk, by rw [fieldOf_pair a b k hk, ite_eq_right (by omega)]⟩

/-- The occurrences of a field of a step are its own occurrences of that field, shifted to where
the step's occurrences start. -/
theorem part_shift (o : Occurrence) (lo i : ℕ) :
    part T (Finset.Ico lo (lo + (o.sizes T).sum)) o lo i =
      (Pack.fieldPart T o i).map (addLeftEmbedding lo) := by
  ext k
  rw [part, Finset.mem_filter, Finset.mem_Ico, Finset.mem_map]
  simp only [origin, Pack.fieldPart, Finset.mem_filter, Finset.mem_range, addLeftEmbedding_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨k - lo, ⟨by omega, h3⟩, by omega⟩
  · rintro ⟨j, ⟨hj, h3⟩, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rwa [Nat.add_sub_cancel_left]

/-- The occurrences of field `i` of a binary step form the block where its premise starts. -/
theorem part_premise (o : Occurrence) (lo a b : ℕ) (sizes : o.sizes T = [a, b]) (i : ℕ)
    (hi : i < 2) :
    part T (Finset.Ico lo (lo + (o.sizes T).sum)) o lo i =
      Finset.Ico (lo + ((o.sizes T).take i).sum)
        (lo + ((o.sizes T).take i).sum + (o.sizes T).getD i 0) := by
  rw [part_shift]
  obtain ⟨zero, one⟩ := fieldPart_pair T o a b sizes
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [zero, Finset.map_add_left_Ico, sizes]
    simp
  · rw [one, Finset.map_add_left_Ico, sizes]
    simp [Nat.add_assoc]

theorem take_getD_le (sizes : List ℕ) (a b : ℕ) (h : sizes = [a, b]) (i : ℕ) (hi : i < 2) :
    (sizes.take i).sum + sizes.getD i 0 ≤ sizes.sum := by
  subst h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

theorem mem_bagOrder (key : ℕ → List ℕ) (N : ℕ) {k : ℕ} (h : k ∈ Finset.range N) :
    k ∈ bagOrder key N := by
  rw [(bagOrder_perm key N).mem_iff, List.mem_range]
  exact Finset.mem_range.mp h

theorem image_card (key : ℕ → List ℕ) (N : ℕ) (s : Pool) (sub : s ⊆ Finset.range N) :
    (s.image (placement .hashBag key N).position).card = s.card :=
  Finset.card_image_of_injOn fun _ ha _ hb e =>
    ranks_injOn _ (mem_bagOrder key N (sub ha)) (mem_bagOrder key N (sub hb)) e

/-- The groups a binary occurrence's own packing reads have its fields' sizes. -/
theorem groups_cards (o : Occurrence) (a b : ℕ) (sizes : o.sizes T = [a, b]) :
    (Pack.groups T o).map Finset.card = [a, b] := by
  obtain ⟨zero, one⟩ := fieldPart_pair T o a b sizes
  have each : ∀ i, ((Pack.fieldPart T o i).image
      (placement .hashBag (o.key T) (o.sizes T).sum).position).card =
        (Pack.fieldPart T o i).card :=
    fun i => image_card _ _ _ (Finset.filter_subset _ _)
  have h2 : (o.sizes T).length = 2 := by rw [sizes]; rfl
  show ((List.range (o.sizes T).length).map fun i => (Pack.fieldPart T o i).image
      (placement .hashBag (o.key T) (o.sizes T).sum).position).map Finset.card = [a, b]
  rw [List.map_map, h2, map_range_two]
  simp only [Function.comp_apply, each]
  rw [zero, one, Nat.card_Ico, Nat.card_Ico, Nat.sub_zero, Nat.add_sub_cancel_left]

/-- The groups the translation reads at a binary step have the step's own fields' sizes. -/
theorem partition_cards (o : Occurrence) (lo a b : ℕ) (sizes : o.sizes T = [a, b])
    (bound : lo + (o.sizes T).sum ≤ size T root) :
    (partition (place T root) (Finset.Ico lo (lo + (o.sizes T).sum)) (origin T o lo)
      (List.range (o.sizes T).length)).map Finset.card = [a, b] := by
  obtain ⟨zero, one⟩ := fieldPart_pair T o a b sizes
  have sub : ∀ i, part T (Finset.Ico lo (lo + (o.sizes T).sum)) o lo i ⊆
      Finset.range (size T root) := by
    intro i k hk
    have := (Finset.filter_subset _ _) hk
    rw [Finset.mem_Ico] at this
    rw [Finset.mem_range]
    omega
  have each : ∀ i, ((part T (Finset.Ico lo (lo + (o.sizes T).sum)) o lo i).image
      (place T root).position).card = (Pack.fieldPart T o i).card := by
    intro i
    rw [image_card _ _ _ (sub i), part_shift, Finset.card_map]
  have h2 : (o.sizes T).length = 2 := by rw [sizes]; rfl
  show ((List.range (o.sizes T).length).map fun i =>
      (part T (Finset.Ico lo (lo + (o.sizes T).sum)) o lo i).image (place T root).position).map
      Finset.card = [a, b]
  rw [List.map_map, h2, map_range_two]
  simp only [Function.comp_apply, each]
  rw [zero, one, Nat.card_Ico, Nat.card_Ico, Nat.sub_zero, Nat.add_sub_cancel_left]

/-- **On well-formed faithful derivations, `fine` is read from the declarations**: it holds
exactly when every step fits. -/
theorem fine_eq_fits :
    ∀ (t : Source) (s : Pattern) (lo n : ℕ),
      wellFormed T root.reception root.depth s t = true → faithful T root lo n t = true →
      lo + n ≤ size T root → fine T root (Finset.Ico lo (lo + n)) lo t = fits T t := by
  intro t
  induction t using Source.inductionOn with
  | step o places premises ih =>
    intro s lo n wf fa bound
    rw [wellFormed_step] at wf
    obtain ⟨-, ⟨-, -, two⟩, kids⟩ := wf
    rw [faithful, Bool.and_eq_true, decide_eq_true_eq] at fa
    obtain ⟨hm, fkids⟩ := fa
    obtain rfl : n = (o.sizes T).sum := by
      rw [← members_length, hm, List.length_map, List.length_range]
    obtain ⟨x, y, args⟩ := List.length_eq_two.mp two
    obtain ⟨a, b, sizes⟩ : ∃ a b, o.sizes T = [a, b] := ⟨_, _, binary_sizes T o x y args⟩
    have cover : ∀ k ∈ Finset.Ico lo (lo + (o.sizes T).sum),
        origin T o lo k < (o.sizes T).length := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact fieldOf_lt _ (by omega)
    have fitsEq : memberFits o.fields (partition (place T root)
        (Finset.Ico lo (lo + (o.sizes T).sum)) (origin T o lo) (List.range (o.sizes T).length)) =
        memberFits o.fields (Pack.groups T o) :=
      memberFits_congr ((partition_cards T root o lo a b sizes bound).trans
        (groups_cards T o a b sizes).symm)
    have rest : ∀ (is : List ℕ) (qs : List Source), (∀ q ∈ qs, q ∈ premises) →
        wellFormedAll T root.reception root.depth o is qs = true →
        faithfulAll T root lo o is qs = true →
        fineAll T root (Finset.Ico lo (lo + (o.sizes T).sum)) lo o is qs = fitsAll T qs := by
      intro is
      induction is with
      | nil =>
        intro qs _ wfs _
        cases qs with
        | nil => rfl
        | cons q qs => simp [wellFormedAll] at wfs
      | cons i is ihs =>
        intro qs within wfs fas
        cases qs with
        | nil => simp [wellFormedAll] at wfs
        | cons q qs =>
          rw [wellFormedAll, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at wfs
          obtain ⟨⟨lt, wq⟩, wrest⟩ := wfs
          rw [faithfulAll, Bool.and_eq_true] at fas
          obtain ⟨fq, frest⟩ := fas
          have lt2 : i < 2 := two ▸ lt
          have lts : i < (o.sizes T).length := by rw [sizes]; exact lt2
          have qbound := take_getD_le (o.sizes T) a b sizes i lt2
          rw [fineAll, fitsAll, decide_eq_true lts, Bool.true_and,
            part_premise T o lo a b sizes i lt2,
            ih q (within q List.mem_cons_self) _ _ _ wq fq (by omega),
            ihs qs (fun q' h => within q' (List.mem_cons_of_mem _ h)) wrest frest]
    rw [fine, fits, decide_eq_true cover, Bool.true_and, fitsEq,
      rest places premises (fun _ h => h) kids fkids]

/-! ## No carrying derivation exists where the translation does not apply -/

theorem aligns_cards : ∀ {fs : List Field} {p : Pool} {as : List Split},
    Aligns .hashBag true fs p as → (as.map fun a => a.picked.card).sum = p.card
  | [], _, _, h => by
    obtain ⟨rfl, empty⟩ := h
    rw [empty rfl]
    simp
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, _ :: _, h => by
    obtain ⟨⟨admits, -⟩, rest⟩ := h
    rw [List.map_cons, List.sum_cons, aligns_cards rest, conserve (by decide) admits]

theorem aligns_members {k : CollType} {closed : Bool} :
    ∀ {fs : List Field} {p : Pool} {as : List Split}, Aligns k closed fs p as →
      List.Forall₂ (fun f (a : Split) => f = .member → a.picked.card = 1) fs as
  | [], _, _, h => by
    obtain ⟨rfl, -⟩ := h
    exact .nil
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, _ :: _, h => by
    obtain ⟨⟨-, one⟩, rest⟩ := h
    exact .cons one (aligns_members rest)

theorem parts_card (w : Pool) (origin : ℕ → ℕ) : ∀ len : ℕ,
    ((List.range len).map fun j => (w.filter fun k => origin k = j).card).sum =
      (w.filter fun k => origin k < len).card
  | 0 => by simp
  | len + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, parts_card w origin len,
      List.map_singleton, List.sum_singleton, ← Finset.card_union_of_disjoint]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hk, h⟩ | ⟨hk, h⟩) <;> exact ⟨hk, by omega⟩
      · rintro ⟨hk, h⟩
        by_cases c : origin k < len
        · exact .inl ⟨hk, c⟩
        · exact .inr ⟨hk, by omega⟩
    · rw [Finset.disjoint_left]
      intro k hk hk'
      simp only [Finset.mem_filter] at hk hk'
      omega

/-- **Carrying forces `fine`.** If some derivation with the translation's fields, members and
premises carries, on a pool with the same members as the occurrences, then the fields of every
step cover its occurrences, every member field receives one position and every premise sits at a
field of its step. -/
theorem fine_of_carries (val : ℕ → Pattern) :
    ∀ (t : Source) (w : Pool) (lo : ℕ), w ⊆ Finset.range (size T root) →
      ∀ (p : Pool) (t' : Derivations.Tree Pattern), p.val.map val = w.val.map (member T root) →
      t'.erase = (target T root w lo t).erase →
      Derivations.carries .hashBag val p t' = true → fine T root w lo t = true := by
  intro t
  induction t using Source.inductionOn with
  | step o places premises ih =>
    intro w lo sub p t' vals spec h
    obtain ⟨fields', members', word', places', premises'⟩ := t'
    rw [target, Derivations.Tree.erase_step, Derivations.Tree.erase_step] at spec
    obtain ⟨rfl, rfl, -, samePlaces, kidsSpec⟩ := Derivations.Tree.step.inj spec
    simp only [Derivations.carries] at h
    cases read : Packing.receives .hashBag o.fields p word' with
    | none => simp [read] at h
    | some G =>
      simp only [read, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hG, kids⟩ := h
      rw [samePlaces] at kids
      obtain ⟨as, finished, hGas⟩ := Option.map_eq_some_iff.mp read
      have aligned := (positions_iff.mp finished).1
      have glen : G.length = (o.sizes T).length := by
        have := congrArg List.length hG
        simpa only [List.length_map, List.length_range] using this
      have cards : as.map (fun a => a.picked.card) =
          (List.range (o.sizes T).length).map fun j => (part T w o lo j).card := by
        have := congrArg (List.map Multiset.card) hG
        simp only [List.map_map, Function.comp_def, Multiset.card_map, Finset.card_val] at this
        rw [← hGas, List.map_map] at this
        exact this
      have pw : p.card = w.card := by
        have := congrArg Multiset.card vals
        simpa only [Multiset.card_map, Finset.card_val] using this
      have total : (w.filter fun k => origin T o lo k < (o.sizes T).length).card = w.card := by
        rw [← parts_card w (origin T o lo) (o.sizes T).length, ← pw, ← aligns_cards aligned,
          cards]
        rfl
      have cover : ∀ k ∈ w, origin T o lo k < (o.sizes T).length :=
        Finset.card_filter_eq_iff.mp total
      have pcards : (partition (place T root) w (origin T o lo)
          (List.range (o.sizes T).length)).map Finset.card =
          (List.range (o.sizes T).length).map fun j => (part T w o lo j).card := by
        unfold partition
        rw [List.map_map]
        refine List.map_congr_left fun j _ => ?_
        exact image_card (root.key T) (size T root) _ ((Finset.filter_subset _ _).trans sub)
      have memberOk : memberFits o.fields
          (partition (place T root) w (origin T o lo) (List.range (o.sizes T).length)) = true := by
        rw [memberFits_iff_cards, pcards, ← cards]
        exact List.forall₂_map_right_iff.mpr (aligns_members aligned)
      have kidsFine : ∀ (is : List ℕ) (qs : List Source) (qs' : List (Derivations.Tree Pattern)),
          (∀ q ∈ qs, q ∈ premises) →
          qs'.map Derivations.Tree.erase =
            (targetAll T root w lo o is qs).map Derivations.Tree.erase →
          Derivations.carriesAll .hashBag val G is qs' = true →
          fineAll T root w lo o is qs = true := by
        intro is qs
        induction qs generalizing is with
        | nil =>
          intro qs' _ hs hc
          rw [targetAll, List.map_nil, List.map_eq_nil_iff] at hs
          subst hs
          cases is with
          | nil => rfl
          | cons i is => simp [Derivations.carriesAll] at hc
        | cons q qs ihq =>
          intro qs' within hs hc
          cases qs' with
          | nil =>
            rw [targetAll] at hs
            simp at hs
          | cons q' qs' =>
            cases is with
            | nil => simp [Derivations.carriesAll] at hc
            | cons i is =>
              rw [targetAll, List.headD_cons, List.tail_cons, List.map_cons, List.map_cons,
                List.cons.injEq] at hs
              obtain ⟨hq, hqs⟩ := hs
              simp only [Derivations.carriesAll, Bool.and_eq_true] at hc
              obtain ⟨here, rest⟩ := hc
              cases hg : G[i]? with
              | none => simp [hg] at here
              | some g =>
                simp only [hg] at here
                obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hg
                have lt : i < (o.sizes T).length := glen ▸ hi
                have gvals : g.val.map val = (part T w o lo i).val.map (member T root) := by
                  have := congrArg (fun l => l[i]?) hG
                  simp only [List.getElem?_map, hg, List.getElem?_range lt, Option.map_some,
                    Option.some.injEq] at this
                  exact this
                rw [fineAll, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨lt, ih q (within q List.mem_cons_self) (part T w o lo i) _
                  ((Finset.filter_subset _ _).trans sub) g q' gvals hq here⟩,
                  ihq is qs' (fun q'' h => within q'' (List.mem_cons_of_mem _ h)) hqs rest⟩
      rw [fine, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨cover, memberOk⟩, kidsFine places premises premises' (fun _ h => h) kidsSpec kids⟩

/-- **A carrying target derivation exists exactly when `fine` holds**: some derivation with the
translation's fields, members and premises carries on the receiving positions of the occurrences
if and only if the translation applies, and then the translation itself carries. -/
theorem exists_iff_fine (t : Source) (w : Pool) (lo : ℕ) (sub : w ⊆ Finset.range (size T root)) :
    (∃ t' : Derivations.Tree Pattern, t'.erase = (target T root w lo t).erase ∧
      Derivations.carries .hashBag (Stages.atPosition T root) ((place T root).pool w) t' = true) ↔
      fine T root w lo t = true := by
  constructor
  · rintro ⟨t', spec, c⟩
    refine fine_of_carries T root (Stages.atPosition T root) t w lo sub _ t' ?_ spec c
    rw [place_pool]
    exact Pack.values_at_ranks (root.key T) (size T root) (member T root) w sub
  · intro h
    exact ⟨_, rfl, target_carries T root t w lo sub h⟩

/-! ## A stable sort restricted to a contiguous block is the block's own stable sort -/

/-- `i` comes before `j` in receiving order: a smaller key, or the same key and an earlier
occurrence. -/
def Before (key : ℕ → List ℕ) (i j : ℕ) : Prop :=
  Stages.keyOf key i < Stages.keyOf key j ∨ Stages.keyOf key i = Stages.keyOf key j ∧ i < j

theorem bagOrder_nodup (key : ℕ → List ℕ) (n : ℕ) : (bagOrder key n).Nodup :=
  (bagOrder_perm key n).nodup_iff.mpr List.nodup_range

theorem mem_bagOrder_iff (key : ℕ → List ℕ) (n k : ℕ) : k ∈ bagOrder key n ↔ k < n := by
  rw [(bagOrder_perm key n).mem_iff, List.mem_range]

/-- **The receiving order of a bag is sorted by keys, ties in source order.** -/
theorem bagOrder_pairwise (key : ℕ → List ℕ) (n : ℕ) :
    (bagOrder key n).Pairwise (Before key) := by
  have nd := bagOrder_nodup key n
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have mi : (bagOrder key n)[i] ∈ Finset.range n :=
    Finset.mem_range.mpr ((mem_bagOrder_iff key n _).mp (List.getElem_mem hi))
  have mj : (bagOrder key n)[j] ∈ Finset.range n :=
    Finset.mem_range.mpr ((mem_bagOrder_iff key n _).mp (List.getElem_mem hj))
  have r := Stages.bag_ranked key n _ mi _ mj
  change (bagOrder key n).idxOf (bagOrder key n)[i] <
    (bagOrder key n).idxOf (bagOrder key n)[j] ↔ _ at r
  rw [nd.idxOf_getElem i hi, nd.idxOf_getElem j hj] at r
  exact r.mp hij

/-- **A stable sort restricted to a contiguous block is the block's own stable sort**: the
occurrences `lo, …, lo + n - 1` of a bag, in its receiving order, are the receiving order of the
block's own keys, shifted, when the block keeps the keys. -/
theorem block_order (key key' : ℕ → List ℕ) (N lo n : ℕ) (fits : lo + n ≤ N)
    (same : ∀ j < n, key' j = key (lo + j)) :
    (bagOrder key N).filter (· ∈ Finset.Ico lo (lo + n)) = (bagOrder key' n).map (lo + ·) := by
  refine List.Perm.eq_of_pairwise (le := Before key) ?_ ?_ ?_ ?_
  · intro a b _ _ ab ba
    exfalso
    rcases ab with ab | ⟨ab, ab'⟩ <;> rcases ba with ba | ⟨ba, ba'⟩
    · exact lt_asymm ab ba
    · rw [ba] at ab
      exact lt_irrefl _ ab
    · rw [ab] at ba
      exact lt_irrefl _ ba
    · omega
  · exact (bagOrder_pairwise key N).filter _
  · rw [List.pairwise_map]
    refine (bagOrder_pairwise key' n).imp_of_mem fun {a b} ha hb h => ?_
    rw [mem_bagOrder_iff] at ha hb
    have ea : Stages.keyOf key' a = Stages.keyOf key (lo + a) := same a ha
    have eb : Stages.keyOf key' b = Stages.keyOf key (lo + b) := same b hb
    show Before key (lo + a) (lo + b)
    unfold Before at h ⊢
    rw [ea, eb] at h
    rcases h with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, by omega⟩
  · rw [List.perm_ext_iff_of_nodup ((bagOrder_nodup key N).filter _)
      ((bagOrder_nodup key' n).map (add_right_injective lo))]
    intro x
    simp only [List.mem_filter, mem_bagOrder_iff, decide_eq_true_eq, Finset.mem_Ico, List.mem_map]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨x - lo, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by omega, by omega⟩

/-! ## The words of a block are the block's own words -/

theorem write_cons (m : Placement) (s closed : Bool) (xs : List ℕ) (f : Field) (fs : List Field)
    (a : Split) (as : List Split) :
    Reindex.write m s closed xs (f :: fs) (a :: as) =
      Reindex.emit s (atField (Reindex.kind s) closed xs.toFinset f fs)
          ((Reindex.merge (Reindex.rows m xs a)).map Prod.snd) ++
        Reindex.write m s closed (Reindex.next xs a) fs as := rfl

/-- Entries at distinct increasing positions are already merged. -/
theorem merge_sorted : ∀ (l : List Reindex.Row), (l.map Prod.fst).Pairwise (· < ·) →
    Reindex.merge l = l
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    rw [Reindex.merge, merge_sorted xs h.2]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have lt : x.1 < y.1 := h.1 y.1 (by simp)
      rw [Reindex.add, ite_eq_right (Nat.ne_of_lt lt)]

theorem nodup_of_lt {xs : List ℕ} {g : ℕ → ℕ} (h : (xs.map g).Pairwise (· < ·)) : xs.Nodup :=
  (List.pairwise_map.mp h).imp fun hab e => by
    subst e
    exact lt_irrefl _ hab

/-- **Writing is invariant under a shift that keeps positions increasing and actions**: the word
written for the shifted occurrences equals the word written for the occurrences themselves. -/
theorem write_shift (m m' : Placement) (φ : ℕ → ℕ) (inside : ℕ → Prop) (fs : List Field) :
    ∀ (xs : List ℕ) (as bs : List Split),
      ((xs.map φ).map m.position).Pairwise (· < ·) → (xs.map m'.position).Pairwise (· < ·) →
      (∀ x ∈ xs, inside x) →
      List.Forall₂ (fun (a b : Split) => ∀ x, inside x → a.action (φ x) = b.action x) as bs →
      Reindex.write m false true (xs.map φ) fs as = Reindex.write m' false true xs fs bs := by
  induction fs with
  | nil => intro xs as bs _ _ _ _; rfl
  | cons f fs ih =>
    intro xs as bs hm hm' hin same
    cases same with
    | nil => rfl
    | cons hab rest =>
      rename_i a b as bs
      have nd : (xs.map φ).Nodup := nodup_of_lt hm
      have nd' : xs.Nodup := nodup_of_lt hm'
      have card : (xs.map φ).toFinset.card = xs.toFinset.card := by
        rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup nd', List.length_map]
      have mode : atField (Reindex.kind false) true (xs.map φ).toFinset f fs =
          atField (Reindex.kind false) true xs.toFinset f fs := by
        unfold atField
        rw [card]
      have digits : (Reindex.merge (Reindex.rows m (xs.map φ) a)).map Prod.snd =
          (Reindex.merge (Reindex.rows m' xs b)).map Prod.snd := by
        rw [merge_sorted _ (by simpa only [Reindex.rows, List.map_map, Function.comp_def] using hm),
          merge_sorted _ (by simpa only [Reindex.rows, List.map_map, Function.comp_def] using hm')]
        simp only [Reindex.rows, List.map_map, Function.comp_def]
        exact List.map_congr_left fun x hx => hab x (hin x hx)
      have sub : List.Sublist (Reindex.next xs b) xs := List.filter_sublist
      have tail : Reindex.next (xs.map φ) a = (Reindex.next xs b).map φ := by
        unfold Reindex.next
        rw [List.filter_map]
        congr 1
        exact List.filter_congr fun x hx => by
          simp only [Function.comp_apply, hab x (hin x hx)]
      rw [write_cons, write_cons, mode, digits, tail]
      congr 1
      exact ih (Reindex.next xs b) as bs (hm.sublist ((sub.map φ).map _))
        (hm'.sublist (sub.map _)) (fun x hx => hin x (sub.subset hx)) rest

/-- The receiving positions of a sublist of a bag's receiving order increase. -/
theorem positions_increasing (key : ℕ → List ℕ) (N : ℕ) {l : List ℕ}
    (sub : List.Sublist l (bagOrder key N)) :
    (l.map (placement .hashBag key N).position).Pairwise (· < ·) := by
  have all : ((bagOrder key N).map (placement .hashBag key N).position).Pairwise (· < ·) := by
    change ((bagOrder key N).map (StableOrder.number (bagOrder key N))).Pairwise (· < ·)
    rw [StableOrder.ordinals (bagOrder_nodup key N)]
    exact List.pairwise_lt_range
  exact all.sublist (sub.map _)

/-- **Nested words are each premise's own word**: the word the translation reads at a step whose
occurrences are the block `lo, …, lo + n - 1` of the outermost bag, with the same keys, is the
word of the step's own occurrence. -/
theorem nested_word (o : Occurrence) (bag : o.reception.kind = .hashBag) (lo : ℕ)
    (bound : lo + (o.sizes T).sum ≤ size T root)
    (keys : ∀ j < (o.sizes T).sum, o.key T j = root.key T (lo + j)) :
    address .hashBag (place T root) (Finset.Ico lo (lo + (o.sizes T).sum)) (origin T o lo)
        (List.range (o.sizes T).length)
        ((order T root).filter (· ∈ Finset.Ico lo (lo + (o.sizes T).sum))) o.fields =
      o.word T := by
  rw [Occurrence.word, bag, block_order (root.key T) (o.key T) (size T root) lo _ bound keys]
  refine write_shift (place T root) (placement .hashBag (o.key T) (o.sizes T).sum) (lo + ·)
    (· < (o.sizes T).sum) o.fields (bagOrder (o.key T) (o.sizes T).sum) _ _ ?_ ?_ ?_ ?_
  · rw [← block_order (root.key T) (o.key T) (size T root) lo _ bound keys]
    exact positions_increasing _ _ List.filter_sublist
  · exact positions_increasing _ _ (List.Sublist.refl _)
  · intro x hx
    exact (mem_bagOrder_iff _ _ _).mp hx
  · unfold Packing.pieces
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro v _ x hx
    have hw : lo + x ∈ Finset.Ico lo (lo + (o.sizes T).sum) := by
      rw [Finset.mem_Ico]
      omega
    have hr : x ∈ Finset.range (o.sizes T).sum := Finset.mem_range.mpr hx
    simp only [Reindex.Contributions.action v hw, Reindex.Contributions.action v hr, origin,
      Nat.add_sub_cancel_left]

/-- **Each nested word is its rule's word on the premise's own subject**: when a matching template
with one site gives a step its occurrence on its own subject, the word the translation reads at the
step is the word of that rule application. -/
theorem nested_rule_word (o : Occurrence) (bag : o.reception.kind = .hashBag) (lo : ℕ)
    (bound : lo + (o.sizes T).sum ≤ size T root)
    (keys : ∀ j < (o.sizes T).sum, o.key T j = root.key T (lo + j))
    (template subject : Pattern) (depth : ℕ) (a : List ℕ)
    (matched : Matches template subject = true) (one : sites T [] template = [a])
    (here : siteOccurrence T template subject depth a = some o) :
    ruleWord T template subject depth =
      some (address .hashBag (place T root) (Finset.Ico lo (lo + (o.sizes T).sum)) (origin T o lo)
        (List.range (o.sizes T).length)
        ((order T root).filter (· ∈ Finset.Ico lo (lo + (o.sizes T).sum))) o.fields) := by
  rw [nested_word T root o bag lo bound keys]
  exact ruleWord_single T template subject depth a matched one o here

/-! ## The translation of a well-formed derivation is the derivation its occurrences give -/

mutual

/-- **The derivation its occurrences give**: each step reads its own occurrence, with the
members its fields receive and its own word. -/
def own : Source → Derivations.Tree Pattern
  | .step o places premises =>
    .step o.fields (Pack.fieldMembers T o) (o.word T) places (ownAll premises)
termination_by structural t => t

def ownAll : List Source → List (Derivations.Tree Pattern)
  | [] => []
  | q :: qs => own q :: ownAll qs
termination_by structural qs => qs

end

/-- **Every nested word is the premise's own word**: on a well-formed faithful derivation from a
bag, the translation is the derivation its occurrences give, at every depth. -/
theorem target_eq_own (bag : root.reception.kind = .hashBag) :
    ∀ (t : Source) (s : Pattern) (lo n : ℕ),
      wellFormed T root.reception root.depth s t = true → faithful T root lo n t = true →
      lo + n ≤ size T root → target T root (Finset.Ico lo (lo + n)) lo t = own T t := by
  intro t
  induction t using Source.inductionOn with
  | step o places premises ih =>
    intro s lo n wf fa bound
    rw [wellFormed_step] at wf
    obtain ⟨-, ⟨reception, depth, two⟩, kids⟩ := wf
    rw [faithful, Bool.and_eq_true, decide_eq_true_eq] at fa
    obtain ⟨hm, fkids⟩ := fa
    obtain rfl : n = (o.sizes T).sum := by
      rw [← members_length, hm, List.length_map, List.length_range]
    obtain ⟨x, y, args⟩ := List.length_eq_two.mp two
    obtain ⟨a, b, sizes⟩ : ∃ a b, o.sizes T = [a, b] := ⟨_, _, binary_sizes T o x y args⟩
    have memberAt : ∀ k < (o.sizes T).sum,
        (o.members T).getD k absent = member T root (lo + k) := by
      intro k hk
      rw [hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      rfl
    have members : ((List.range (o.sizes T).length).map fun j =>
        (part T (Finset.Ico lo (lo + (o.sizes T).sum)) o lo j).val.map (member T root)) =
        Pack.fieldMembers T o := by
      unfold Pack.fieldMembers
      refine List.map_congr_left fun j _ => ?_
      rw [part_shift, Finset.map_val, Multiset.map_map]
      refine Multiset.map_congr rfl fun k hk => ?_
      have lt : k < (o.sizes T).sum :=
        Finset.mem_range.mp ((Finset.filter_subset _ _) (Finset.mem_val.mp hk))
      rw [Function.comp_apply, addLeftEmbedding_apply, memberAt k lt]
    have word : address .hashBag (place T root) (Finset.Ico lo (lo + (o.sizes T).sum))
        (origin T o lo) (List.range (o.sizes T).length)
        ((order T root).filter (· ∈ Finset.Ico lo (lo + (o.sizes T).sum))) o.fields = o.word T :=
      nested_word T root o (by rw [reception]; exact bag) lo bound fun j hj => by
        unfold Occurrence.key
        rw [depth, memberAt j hj]
        rfl
    have rest : ∀ (is : List ℕ) (qs : List Source), (∀ q ∈ qs, q ∈ premises) →
        wellFormedAll T root.reception root.depth o is qs = true →
        faithfulAll T root lo o is qs = true →
        targetAll T root (Finset.Ico lo (lo + (o.sizes T).sum)) lo o is qs = ownAll T qs := by
      intro is
      induction is with
      | nil =>
        intro qs _ wfs _
        cases qs with
        | nil => rfl
        | cons q qs => simp [wellFormedAll] at wfs
      | cons i is ihs =>
        intro qs within wfs fas
        cases qs with
        | nil => simp [wellFormedAll] at wfs
        | cons q qs =>
          rw [wellFormedAll, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at wfs
          obtain ⟨⟨lt, wq⟩, wrest⟩ := wfs
          rw [faithfulAll, Bool.and_eq_true] at fas
          obtain ⟨fq, frest⟩ := fas
          have lt2 : i < 2 := two ▸ lt
          have qbound := take_getD_le (o.sizes T) a b sizes i lt2
          rw [targetAll, ownAll, List.headD_cons, List.tail_cons,
            part_premise T o lo a b sizes i lt2,
            ih q (within q List.mem_cons_self) _ _ _ wq fq (by omega),
            ihs qs (fun q' h => within q' (List.mem_cons_of_mem _ h)) wrest frest]
    rw [target, own, members, word, rest places premises (fun _ h => h) kids fkids]

theorem map_getD_range {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun j => l.getD j d) = l := by
  apply List.ext_getElem
  · simp
  · intro i _ h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **The outermost application receives its own contributions**: a well-formed source
derivation from a folding reception is faithful. -/
theorem root_faithful (folds : root.reception.folds = true) (s : Pattern) (places : List ℕ)
    (premises : List Source)
    (wf : wellFormed T root.reception root.depth s (.step root places premises) = true) :
    faithful T root 0 (size T root) (.step root places premises) = true := by
  refine wellFormed_faithful T root root.reception root.depth folds _ s 0 (size T root) wf ?_
  change root.members T = _
  conv_lhs => rw [← map_getD_range (root.members T) absent]
  rw [members_length]
  simp only [Nat.zero_add]
  rfl

/-- **Exactly the derivations that fit carry**: for a well-formed source derivation from a folding
bag, some target derivation with the fields, members and premises its occurrences give carries on
the receiving pool if and only if every step fits. The derivation with each step's own word is then
one that carries (`own_carries`). -/
theorem carrying_iff_fits (bag : root.reception.kind = .hashBag)
    (folds : root.reception.folds = true) (s : Pattern) (places : List ℕ) (premises : List Source)
    (wf : wellFormed T root.reception root.depth s (.step root places premises) = true) :
    (∃ t' : Derivations.Tree Pattern, t'.erase = (own T (.step root places premises)).erase ∧
      Derivations.carries root.reception.kind (Stages.atPosition T root)
        (Finset.range (size T root)) t' = true) ↔
      fits T (.step root places premises) = true := by
  have fa := root_faithful T root folds s places premises wf
  have range_eq : Finset.range (size T root) = Finset.Ico 0 (0 + size T root) := by
    rw [Nat.zero_add, Nat.Ico_zero_eq_range]
  have same := target_eq_own T root bag _ s 0 (size T root) wf fa (by omega)
  rw [← range_eq] at same
  have pool : (place T root).pool (Finset.range (size T root)) = Finset.range (size T root) := by
    rw [place_pool]
    exact ranks_image _ _
  rw [bag, ← fine_eq_fits T root _ s 0 (size T root) wf fa (by omega), ← range_eq,
    ← exists_iff_fine T root _ (Finset.range (size T root)) 0 (Finset.Subset.refl _), pool, same]

/-- **The derivation its occurrences give carries** when every step fits. -/
theorem own_carries (bag : root.reception.kind = .hashBag) (folds : root.reception.folds = true)
    (s : Pattern) (places : List ℕ) (premises : List Source)
    (wf : wellFormed T root.reception root.depth s (.step root places premises) = true)
    (h : fits T (.step root places premises) = true) :
    Derivations.carries root.reception.kind (Stages.atPosition T root)
      (Finset.range (size T root)) (own T (.step root places premises)) = true := by
  have fa := root_faithful T root folds s places premises wf
  have range_eq : Finset.range (size T root) = Finset.Ico 0 (0 + size T root) := by
    rw [Nat.zero_add, Nat.Ico_zero_eq_range]
  have same := target_eq_own T root bag _ s 0 (size T root) wf fa (by omega)
  rw [← range_eq] at same
  have fine : fine T root (Finset.range (size T root)) 0 (.step root places premises) = true := by
    rw [range_eq, fine_eq_fits T root _ s 0 (size T root) wf fa (by omega)]
    exact h
  rw [bag, ← same]
  exact root_carries T root _ fine

theorem range_eq_Ico (n : ℕ) : Finset.range n = Finset.Ico 0 (0 + n) := by
  rw [Nat.zero_add, Nat.Ico_zero_eq_range]

/-! ## `bag_inP0_cut` and the two-level congruence, as corollaries -/

/-- The bag of `BagACURich` that receives `P`. -/
abbrev bagOf : Reception := ⟨"Bag", .hashBag, some { flatten := true, unit := some "Z" }⟩

/-- The occurrence of a rule whose pattern is `P(x,y)` on `P(s,t)`. -/
def pairAt (s t : Pattern) : Occurrence := ofVariables bagOf 0 [s, t]

/-- An occurrence is determined by its reception, depth, arguments and fields. -/
theorem occurrence_eq_of_tuple {x : Option Occurrence} {r : Reception} {d : ℕ}
    {args : List Pattern} {fields : List Field}
    (h : x.map (fun o => (o.reception, o.depth, o.args, o.fields)) = some (r, d, args, fields)) :
    x = some ⟨r, d, args, fields⟩ := by
  obtain ⟨o, rfl, e⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨r', d', args', fields'⟩ := o
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rfl

/-- The occurrences of `InP0` on `P(P(B,A),C)` and of `Root` on `P(B,A)`, read from the
declarations. -/
theorem cut_occurrences :
    (siteOccurrence Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) 0 []).map
        (fun o => (o.reception, o.depth, o.args, o.fields)) =
      some (bagOf, 0, [Cases.p (Cases.c "B") (Cases.c "A"), Cases.c "C"], ReceivingWords.binary) ∧
    (siteOccurrence Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) 0
        []).map (fun o => (o.reception, o.depth, o.args, o.fields)) =
      some (bagOf, 0, [Cases.c "B", Cases.c "A"], ReceivingWords.binary) := by
  decide +kernel

/-- **The source derivation of `bag_inP0_cut`**: `InP0` on `P(P(B,A),C)`, its premise `Root` on
`P(B,A)` at the field `S`. -/
def cutSource : Source :=
  .step (pairAt (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) [0]
    [.step (pairAt (Cases.c "B") (Cases.c "A")) [] []]

abbrev cutRoot : Occurrence := pairAt (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")

/-- The steps of the cut are the occurrences the declarations give at their sites. -/
theorem cut_declared :
    siteOccurrence Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) 0 [] = some cutRoot ∧
      siteOccurrence Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) 0 [] =
        some (pairAt (Cases.c "B") (Cases.c "A")) :=
  ⟨occurrence_eq_of_tuple cut_occurrences.1, occurrence_eq_of_tuple cut_occurrences.2⟩

/-- The source derivation of the cut is well-formed. -/
theorem cut_wellFormed :
    wellFormed Cases.bag bagOf 0 (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C"))
      cutSource = true := by
  decide +kernel

/-- Derived from well-formedness (`root_faithful`). -/
theorem cut_faithful : faithful Cases.bag cutRoot 0 (size Cases.bag cutRoot) cutSource = true :=
  root_faithful Cases.bag cutRoot rfl _ _ _ cut_wellFormed

theorem cut_fits : fits Cases.bag cutSource = true := by
  decide +kernel

/-- Derived from well-formedness and the fit of each step (`fine_eq_fits`). -/
theorem cut_fine :
    fine Cases.bag cutRoot (Finset.range (size Cases.bag cutRoot)) 0 cutSource = true := by
  rw [range_eq_Ico, fine_eq_fits Cases.bag cutRoot cutSource _ 0 _ cut_wellFormed cut_faithful
    (by omega)]
  exact cut_fits

theorem ruleWordAt_root (T : Table) (template term : Pattern) :
    ruleWordAt T template term [] = ruleWord T template term 0 := rfl

/-- **The declarations give the steps of the cut their own words**: the words of `InP0` on
`P(P(B,A),C)` and of `Root` on `P(B,A)` are the words of their occurrences. -/
theorem cut_own_words :
    ruleWordAt Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) [] =
        some (cutRoot.word Cases.bag) ∧
      ruleWordAt Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) [] =
        some ((pairAt (Cases.c "B") (Cases.c "A")).word Cases.bag) := by
  rw [ruleWordAt_root, ruleWordAt_root]
  exact ⟨ruleWord_single Cases.bag (Cases.bagRule "InP0")
      (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) 0 [] (by decide +kernel)
      (by decide +kernel) cutRoot cut_declared.1,
    ruleWord_single Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) 0 []
      (by decide +kernel) (by decide +kernel) (pairAt (Cases.c "B") (Cases.c "A"))
      cut_declared.2⟩

/-- **The cut translates to the derivation of `bag_inP0_cut`**, as a corollary: the translation
is the derivation its occurrences give (`target_eq_own`), whose words are those of `InP0` and
`Root` (`Cases.cut_words`). -/
theorem cut_target :
    target Cases.bag cutRoot (Finset.range (size Cases.bag cutRoot)) 0 cutSource =
      Derivations.cutTree [1, 1, 0, 1] [0, 1, 1] := by
  have outer : (pairAt (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")).word Cases.bag =
      [1, 1, 0, 1] := Option.some.inj (cut_own_words.1.symm.trans Cases.cut_words.1)
  have inner : (pairAt (Cases.c "B") (Cases.c "A")).word Cases.bag = [0, 1, 1] :=
    Option.some.inj (cut_own_words.2.symm.trans Cases.cut_words.2)
  rw [range_eq_Ico, target_eq_own Cases.bag cutRoot rfl cutSource _ 0 _ cut_wellFormed cut_faithful
    (by omega)]
  simp only [cutSource, own, ownAll, outer, inner, Derivations.cutTree,
    Derivations.Tree.step.injEq, List.cons.injEq, and_true, true_and]
  and_intros <;> decide +kernel

/-- **The cut's derivation carries, as a corollary of the translation.** -/
theorem cut_carries_from_source :
    Derivations.carries .hashBag Derivations.cutVal (Finset.range 3)
      (Derivations.cutTree [1, 1, 0, 1] [0, 1, 1]) = true := by
  have h := root_carries Cases.bag cutRoot cutSource cut_fine
  rw [cut_target] at h
  have size3 : size Cases.bag cutRoot = 3 := by decide +kernel
  rw [size3] at h
  have vals : Set.EqOn (Stages.atPosition Cases.bag cutRoot) Derivations.cutVal
      ↑(Finset.range 3) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel
  rwa [Derivations.carries_congr .hashBag _ _ _ _ vals] at h

/-- The occurrences of the two-level congruence, read from the declarations. -/
theorem deep_occurrences :
    (siteOccurrence Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) (Cases.c "D")) 0
        []).map (fun o => (o.reception, o.depth, o.args, o.fields)) =
      some (bagOf, 0, [Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C"), Cases.c "D"],
        ReceivingWords.binary) ∧
    (siteOccurrence Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) 0 []).map
        (fun o => (o.reception, o.depth, o.args, o.fields)) =
      some (bagOf, 0, [Cases.p (Cases.c "B") (Cases.c "A"), Cases.c "C"], ReceivingWords.binary) ∧
    (siteOccurrence Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) 0
        []).map (fun o => (o.reception, o.depth, o.args, o.fields)) =
      some (bagOf, 0, [Cases.c "B", Cases.c "A"], ReceivingWords.binary) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **Two levels of congruence**: `InP0` on `P(P(P(B,A),C),D)`, its premise `InP0` on
`P(P(B,A),C)` at `S`, whose premise `Root` on `P(B,A)` is at `S`. -/
def deepSource : Source :=
  .step (pairAt (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) (Cases.c "D")) [0]
    [.step (pairAt (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) [0]
      [.step (pairAt (Cases.c "B") (Cases.c "A")) [] []]]

abbrev deepRoot : Occurrence :=
  pairAt (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) (Cases.c "D")

/-- The steps of the two-level congruence are the occurrences the declarations give. -/
theorem deep_declared :
    siteOccurrence Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) (Cases.c "D")) 0
        [] = some deepRoot ∧
      siteOccurrence Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) 0 [] = some cutRoot ∧
      siteOccurrence Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) 0 [] =
        some (pairAt (Cases.c "B") (Cases.c "A")) :=
  ⟨occurrence_eq_of_tuple deep_occurrences.1, occurrence_eq_of_tuple deep_occurrences.2.1,
    occurrence_eq_of_tuple deep_occurrences.2.2⟩

theorem deep_wellFormed :
    wellFormed Cases.bag bagOf 0
      (Cases.p (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) (Cases.c "D"))
      deepSource = true := by
  decide +kernel

/-- Derived from well-formedness (`root_faithful`). -/
theorem deep_faithful :
    faithful Cases.bag deepRoot 0 (size Cases.bag deepRoot) deepSource = true :=
  root_faithful Cases.bag deepRoot rfl _ _ _ deep_wellFormed

theorem deep_fits : fits Cases.bag deepSource = true := by
  decide +kernel

/-- Derived from well-formedness and the fit of each step (`fine_eq_fits`). -/
theorem deep_fine :
    fine Cases.bag deepRoot (Finset.range (size Cases.bag deepRoot)) 0 deepSource = true := by
  rw [range_eq_Ico, fine_eq_fits Cases.bag deepRoot deepSource _ 0 _ deep_wellFormed deep_faithful
    (by omega)]
  exact deep_fits

/-- The declarations give the steps of the two-level congruence their own words. -/
theorem deep_own_words :
    ruleWordAt Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) (Cases.c "D")) [] =
        some (deepRoot.word Cases.bag) ∧
      ruleWordAt Cases.bag (Cases.bagRule "InP0")
        (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) [] =
        some (cutRoot.word Cases.bag) ∧
      ruleWordAt Cases.bag (Cases.bagRule "Root") (Cases.p (Cases.c "B") (Cases.c "A")) [] =
        some ((pairAt (Cases.c "B") (Cases.c "A")).word Cases.bag) := by
  refine ⟨?_, cut_own_words.1, cut_own_words.2⟩
  rw [ruleWordAt_root]
  exact ruleWord_single Cases.bag (Cases.bagRule "InP0")
    (Cases.p (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")) (Cases.c "D")) 0 []
    (by decide +kernel) (by decide +kernel) deepRoot deep_declared.1

/-- **The two-level congruence translates to its derivation**, as a corollary of `target_eq_own`
and the words computed from the declarations (`Derivations.deep_words`). -/
theorem deep_target :
    target Cases.bag deepRoot (Finset.range (size Cases.bag deepRoot)) 0 deepSource =
      Derivations.deepTree [1, 1, 1, 0, 1] [1, 1, 0, 1] [0, 1, 1] := by
  have outer : (pairAt (Cases.p (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C"))
      (Cases.c "D")).word Cases.bag = [1, 1, 1, 0, 1] :=
    Option.some.inj (deep_own_words.1.symm.trans Derivations.deep_words.1)
  have middle : (pairAt (Cases.p (Cases.c "B") (Cases.c "A")) (Cases.c "C")).word Cases.bag =
      [1, 1, 0, 1] := Option.some.inj (deep_own_words.2.1.symm.trans Derivations.deep_words.2.1)
  have inner : (pairAt (Cases.c "B") (Cases.c "A")).word Cases.bag = [0, 1, 1] :=
    Option.some.inj (deep_own_words.2.2.symm.trans Derivations.deep_words.2.2)
  rw [range_eq_Ico, target_eq_own Cases.bag deepRoot rfl deepSource _ 0 _ deep_wellFormed
    deep_faithful (by omega)]
  simp only [deepSource, own, ownAll, outer, middle, inner, Derivations.deepTree,
    Derivations.Tree.step.injEq, List.cons.injEq, and_true, true_and]
  and_intros <;> decide +kernel

theorem deep_carries_from_source :
    Derivations.carries .hashBag Derivations.deepVal (Finset.range 4)
      (Derivations.deepTree [1, 1, 1, 0, 1] [1, 1, 0, 1] [0, 1, 1]) = true := by
  have h := root_carries Cases.bag deepRoot deepSource deep_fine
  rw [deep_target] at h
  have size4 : size Cases.bag deepRoot = 4 := by decide +kernel
  rw [size4] at h
  have vals : Set.EqOn (Stages.atPosition Cases.bag deepRoot) Derivations.deepVal
      ↑(Finset.range 4) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide +kernel
  rwa [Derivations.carries_congr .hashBag _ _ _ _ vals] at h

/-! ## An unmatched occurrence that does not fit has no carrying derivation -/

/-- The occurrence at the site of `TwoTags` on `Use(P(Tag(A),P(B,C)))`, where its template does
not match: the member fields `Tag(x)` and `Tag(y)` with the arguments `Tag(A)` and `P(B,C)`. -/
def twoTagsRoot : Occurrence :=
  ⟨bagOf, 0, [Cases.tag (Cases.c "A"), Cases.p (Cases.c "B") (Cases.c "C")], [.member, .member]⟩

theorem twoTags_declared :
    siteOccurrence Cases.bag (Cases.bagRule "TwoTags")
        (Cases.use (Cases.p (Cases.tag (Cases.c "A")) (Cases.p (Cases.c "B") (Cases.c "C")))) 0
        [0] = some twoTagsRoot :=
  occurrence_eq_of_tuple (by decide +kernel)

/-- The template of `TwoTags` does not match `Use(P(Tag(A),P(B,C)))`: the occurrence is not a rule
application, and the rule gives it no word. -/
theorem twoTags_unmatched :
    ruleWordAt Cases.bag (Cases.bagRule "TwoTags")
        (Cases.use (Cases.p (Cases.tag (Cases.c "A")) (Cases.p (Cases.c "B") (Cases.c "C")))) [] =
      none := by
  decide +kernel

/-- The member field `Tag(y)` receives the two members `B` and `C` of `P(B,C)`. -/
theorem twoTags_sizes : twoTagsRoot.sizes Cases.bag = [1, 2] := by
  decide +kernel

theorem twoTags_wellFormed :
    wellFormed Cases.bag bagOf 0
      (Cases.p (Cases.tag (Cases.c "A")) (Cases.p (Cases.c "B") (Cases.c "C")))
      (.step twoTagsRoot [] []) = true := by
  decide +kernel

theorem twoTags_not_fits : fits Cases.bag (.step twoTagsRoot [] []) = false := by
  decide +kernel

/-- **A well-formed occurrence that does not fit has no carrying derivation**: on
`Use(P(Tag(A),P(B,C)))`, where the template of `TwoTags` does not match, no target derivation with
the fields, members and premises of the occurrence at its site carries on its receiving pool,
whatever its word. A matched application of a rule
with one site, on a subject without collection patterns, fits (`matching_fits`). -/
theorem twoTags_no_carrying :
    ¬ ∃ t' : Derivations.Tree Pattern,
      t'.erase = (own Cases.bag (.step twoTagsRoot [] [])).erase ∧
        Derivations.carries twoTagsRoot.reception.kind (Stages.atPosition Cases.bag twoTagsRoot)
          (Finset.range (size Cases.bag twoTagsRoot)) t' = true := by
  rw [carrying_iff_fits Cases.bag twoTagsRoot rfl rfl _ [] [] twoTags_wellFormed, twoTags_not_fits]
  decide

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Nested
