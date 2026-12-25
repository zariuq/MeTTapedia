module

public import Mettapedia.Algebra.RuleAlgebra.DerivedRule
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.InterleavedPaths
public import Mathlib.Data.Finsupp.Multiset

/-!
# Loans by name and loans by value

A commit names the occurrences that it takes, keeps and makes. A program sees their labels, and
never which occurrence it has. So a path can be asked for at another store in two ways. *By name* the
very occurrences of the path have to be there: its composite has to be enabled. *By value* the bag of
labels has to have what the composite takes and keeps, and in each region that it asked about the bag
that was seen there (`Commit.MatchesBag`).

Each query is asked by itself. The loans of a path that ran among others can contradict each other:
it saw a region empty, and later found something there. Such loans hold at no store, by name or by
value (`Controls.contradictory_looks`, `Controls.look_and_loan`).

## Results

* **Asking by value is exact** (`matchesBag_iff_exists_enabled`): the bag of a store is a match of a
  commit exactly when a commit with the same labels is enabled there.
* **It is exact for a path** (`matchesBag_composite_iff`). The composite of a path that ran somewhere
  has a match on the bag of a store exactly when the path itself runs there under other identities
  with the same labels. The match gives the bag in which it ends (`bag_fireList_rename`). So a
  program could have run there with the same replies, if its replies tell labels and not identities.
* **A loan by name is a loan by value** (`Enabled.matchesBag`). The converse fails: another copy may
  have taken the place of the borrowed one (`Controls.another_copy`, `Controls.replaced_copy`).
* **The rule algebra counts these matches.** `Commit.CountedAs label T c r` says that the commit `c`,
  counted by labels, is the rule `r`; then a match of `c` on a bag is a match of `r`
  (`Commit.CountedAs.step_eq_some_iff`). The composite of two steps, counted, is one of the summands
  of the formal sum of their rules (`Commit.CountedAs.andThen`). It need not be the least one,
  `Rule.andThen`: that one takes what the first step made wherever it can, and the path may have
  taken an older copy (`Controls.older_copy`).
* **The least summand speaks of all paths with the same labels** (`step_composite_iff`): the
  composite of the rules of a path has a match on the bag of a store exactly when some path runs
  there, with fresh identities, whose steps have the same labels and saw the same in the same
  regions, one by one, whichever copies they hand on to one another.

An occurrence that a commit saw in a whole region counts as kept, unless the commit takes it. The
regions of a commit are predicates on labels and can hold of infinitely many. A rule of the algebra
has a finite set of labels for its zero-residual guard, because its formal sums are products over the
labels that a rule mentions. So a region is cut to a finite set `T` of labels there. Nothing is lost
at a store whose labels lie in `T`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

open Mettapedia.Algebra.RuleAlgebra (Rule SingleRule Overlap1)

universe u v

variable {O : Type u} [DecidableEq O] {R : Type v} [DecidableEq R]

/-! ## Bags of labels -/

/-- How many occurrences of each label there are. -/
noncomputable def bag (label : O → R) (X : Finset O) : R →₀ ℕ :=
  Multiset.toFinsupp (labels label X)

variable {label : O → R} {T : Finset R}

omit [DecidableEq O] in
theorem bag_apply (X : Finset O) (a : R) :
    bag label X a = (X.filter fun o => label o = a).card := by
  rw [bag, Multiset.toFinsupp_apply, labels, Multiset.count_map]
  simp only [eq_comm (a := a)]
  rfl

theorem bag_union {X Y : Finset O} (apart : Disjoint X Y) (a : R) :
    bag label (X ∪ Y) a = bag label X a + bag label Y a := by
  rw [bag_apply, bag_apply, bag_apply, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter apart)]

theorem bag_sdiff {X Y : Finset O} (sub : Y ⊆ X) (a : R) :
    bag label Y a + bag label (X \ Y) a = bag label X a := by
  rw [← bag_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset sub]

omit [DecidableEq O] in
theorem bag_mono {X Y : Finset O} (sub : X ⊆ Y) (a : R) : bag label X a ≤ bag label Y a := by
  rw [bag_apply, bag_apply]
  exact Finset.card_le_card (Finset.filter_subset_filter _ sub)

omit [DecidableEq O] in
theorem bag_pos_iff {X : Finset O} {a : R} : bag label X a ≠ 0 ↔ ∃ o ∈ X, label o = a := by
  rw [bag_apply, Finset.card_ne_zero]
  exact ⟨fun ⟨o, h⟩ => ⟨o, Finset.mem_filter.mp h⟩, fun ⟨o, h⟩ => ⟨o, Finset.mem_filter.mpr h⟩⟩

omit [DecidableEq O] in
theorem bag_regionOf (X : Finset O) (region : R → Bool) (a : R) :
    bag label (regionOf label X region) a = if region a = true then bag label X a else 0 := by
  rw [bag_apply, regionOf, Finset.filter_filter]
  split_ifs with inRegion
  · rw [bag_apply]
    exact congrArg _ (Finset.filter_congr fun o _ => ⟨And.right, fun h => ⟨h ▸ inRegion, h⟩⟩)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun o _ h => inRegion (h.2 ▸ h.1)

theorem bag_insert {X : Finset O} {x : O} (new : x ∉ X) (a : R) :
    bag label (insert x X) a = (if label x = a then 1 else 0) + bag label X a := by
  rw [Finset.insert_eq, bag_union (Finset.disjoint_singleton_left.mpr new), bag_apply {x},
    Finset.filter_singleton, apply_ite Finset.card, Finset.card_singleton, Finset.card_empty]

/-- **Counting label by label.** Two lists of sets have equally many occurrences of a label if every
occurrence of it lies in equally many sets of the one list and of the other. -/
theorem bag_sum_eq {Xs Ys : List (Finset O)} {a : R}
    (same : ∀ o, label o = a → Xs.countP (o ∈ ·) = Ys.countP (o ∈ ·)) :
    (Xs.map (bag label · a)).sum = (Ys.map (bag label · a)).sum := by
  have count (Zs : List (Finset O)) (all : Finset O) (sub : ∀ Z ∈ Zs, Z ⊆ all) :
      (Zs.map (bag label · a)).sum =
        ∑ o ∈ all.filter (label · = a), Zs.countP (o ∈ ·) := by
    induction Zs with
    | nil => simp
    | cons Z Zs ih =>
      rw [List.map_cons, List.sum_cons, ih fun Y member => sub Y (List.mem_cons_of_mem _ member)]
      simp only [List.countP_cons, Finset.sum_add_distrib, decide_eq_true_eq]
      rw [Nat.add_comm, bag_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_filter]
      refine congrArg _ (congrArg _ (Finset.ext fun o => ?_))
      have := @sub Z List.mem_cons_self o
      simp only [Finset.mem_filter]
      tauto
  have inside (Zs : List (Finset O)) : ∀ Z ∈ Zs, Z ⊆ Zs.foldr (· ∪ ·) ∅ := by
    induction Zs with
    | nil => simp
    | cons Y rest ih =>
      intro Z member
      rcases List.mem_cons.mp member with rfl | later
      · exact Finset.subset_union_left
      · exact (ih Z later).trans Finset.subset_union_right
  rw [count Xs _ fun Z member => inside (Xs ++ Ys) Z (List.mem_append_left _ member),
    count Ys _ fun Z member => inside (Xs ++ Ys) Z (List.mem_append_right _ member)]
  exact Finset.sum_congr rfl fun o member => same o (Finset.mem_filter.mp member).2

/-- A set of occurrences chosen label by label. -/
theorem exists_bag {good : O → Prop} (f : R →₀ ℕ)
    (each : ∀ a, ∃ T : Finset O, (∀ o ∈ T, label o = a ∧ good o) ∧ T.card = f a) :
    ∃ T : Finset O, (∀ o ∈ T, good o) ∧ bag label T = f := by
  choose pick picked count using each
  refine ⟨f.support.biUnion pick, fun o member => ?_, Finsupp.ext fun a => ?_⟩
  · obtain ⟨a, _, inPick⟩ := Finset.mem_biUnion.mp member
    exact (picked a o inPick).2
  · rw [bag_apply, ← count a]
    refine congrArg _ (Finset.ext fun o => ?_)
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨b, _, inPick⟩, rfl⟩
      rwa [← (picked b o inPick).1] at inPick
    · intro inPick
      refine ⟨⟨a, Finsupp.mem_support_iff.mpr ?_, inPick⟩, (picked a o inPick).1⟩
      rw [← count a]
      exact (Finset.card_pos.mpr ⟨o, inPick⟩).ne'

/-- Occurrences of a store with a given bag of labels. -/
theorem exists_subset_bag {X : Finset O} {f : R →₀ ℕ} (le : ∀ a, f a ≤ bag label X a) :
    ∃ T ⊆ X, bag label T = f := by
  refine exists_bag f fun a => ?_
  have enough := le a
  rw [bag_apply] at enough
  obtain ⟨T, sub, count⟩ := Finset.exists_subset_card_eq enough
  exact ⟨T, fun o member => (Finset.mem_filter.mp (sub member)).symm, count⟩

/-- New occurrences with a given bag of labels, when no label ever runs out of identities. -/
theorem exists_fresh_bag (supply : ∀ a, (label ⁻¹' {a}).Infinite) (f : R →₀ ℕ) (used : Finset O) :
    ∃ T : Finset O, Disjoint T used ∧ bag label T = f := by
  obtain ⟨T, new, count⟩ := exists_bag (label := label) (good := (· ∉ used)) f fun a => by
    obtain ⟨T, sub, count⟩ := ((supply a).sdiff used.finite_toSet).exists_subset_card_eq (f a)
    exact ⟨T, fun o member => ⟨(sub member).1, fun h => (sub member).2 (Finset.mem_coe.mpr h)⟩,
      count⟩
  exact ⟨T, Finset.disjoint_left.mpr new, count⟩

/-- **Two sets with one bag of labels are one set under other identities.** The change of identities
keeps the labels, and agrees with a given one on a set `P` apart from the first. -/
theorem exists_rename {P : Finset O} {g : Equiv.Perm O} (keeps : ∀ o, label (g o) = label o)
    {X Y : Finset O} (apart : Disjoint X P) (apart' : Disjoint Y (P.map g.toEmbedding))
    (same : bag label X = bag label Y) :
    ∃ f : Equiv.Perm O, (∀ o, label (f o) = label o) ∧ (∀ o ∈ P, f o = g o) ∧
      X.map f.toEmbedding = Y := by
  induction X using Finset.induction_on generalizing Y with
  | empty =>
    refine ⟨g, keeps, fun _ _ => rfl, ?_⟩
    rw [Finset.map_empty, eq_comm, Finset.eq_empty_iff_forall_notMem]
    refine fun o member => (bag_pos_iff (label := label)).mpr ⟨o, member, rfl⟩ ?_
    rw [← same, bag_apply]
    simp
  | insert x X new ih =>
    obtain ⟨y, inY, sameLabel⟩ : ∃ y ∈ Y, label y = label x := by
      refine bag_pos_iff.mp ?_
      rw [← same]
      exact bag_pos_iff.mpr ⟨x, Finset.mem_insert_self x X, rfl⟩
    have notP := Finset.disjoint_left.mp apart
    obtain ⟨f, keepsF, onP, image⟩ := ih (Y := Y.erase y)
      (apart.mono_left (Finset.subset_insert x X)) (apart'.mono_left (Finset.erase_subset y Y)) (by
        ext a
        have := bag_insert (label := label) new a
        have whole := bag_insert (label := label) (Finset.notMem_erase y Y) a
        rw [Finset.insert_erase inY, ← same, this, sameLabel] at whole
        omega)
    have other (o : O) (different : o ≠ x) (notY : f o ≠ y) :
        (f.trans (Equiv.swap (f x) y)) o = f o := by
      rw [Equiv.trans_apply]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => different (f.injective h)) notY
    refine ⟨f.trans (Equiv.swap (f x) y), fun o => ?_, fun o inP => ?_, ?_⟩
    · rw [← keepsF o, Equiv.trans_apply, Equiv.swap_apply_def]
      split_ifs with h h
      · rw [h, keepsF, sameLabel]
      · rw [h, keepsF, sameLabel]
      · rfl
    · rw [other o (fun h => notP (Finset.mem_insert_self x X) (h ▸ inP)) fun h => ?_, onP o inP]
      refine Finset.disjoint_left.mp apart' inY (Finset.mem_map.mpr ⟨o, inP, ?_⟩)
      rw [← h]
      exact (onP o inP).symm
    · rw [Finset.map_insert, ← Finset.insert_erase inY, ← image, Finset.map_eq_image,
        Finset.map_eq_image]
      congr 1
      · exact Equiv.swap_apply_left _ _
      · refine Finset.image_congr fun o member => ?_
        refine other o (fun h => new (h ▸ Finset.mem_coe.mp member)) fun h => ?_
        have : f o ∈ Y.erase y := image ▸ Finset.mem_map_of_mem f.toEmbedding
          (Finset.mem_coe.mp member)
        exact Finset.notMem_erase y Y (h ▸ this)

/-! ## One step by value -/

namespace Commit

/-- **The match by value.** The bag `X` has what the commit takes and what it keeps, and in each region
that the commit asked about it has the labels that were seen there, each as often. -/
structure MatchesBag (label : O → R) (c : Commit O R) (X : R →₀ ℕ) : Prop where
  enough : ∀ a, bag label c.taken a + bag label c.kept a ≤ X a
  whole : ∀ q ∈ c.queries, ∀ a, bag label q.seen a = if q.region a = true then X a else 0

/-- The bag after a match. -/
noncomputable def nextBag (label : O → R) (c : Commit O R) (X : R →₀ ℕ) : R →₀ ℕ :=
  X - bag label c.taken + bag label c.made

/-- Two commits that look the same when labels are seen and identities are not: equal numbers of
occurrences of each label are taken, kept and made, and the same regions are asked about, in which
the same labels were seen, each as often. -/
structure SameLabels (label : O → R) (c d : Commit O R) : Prop where
  taken : bag label c.taken = bag label d.taken
  kept : bag label c.kept = bag label d.kept
  made : bag label c.made = bag label d.made
  queries : c.queries.map (fun q => (q.region, bag label q.seen)) =
    d.queries.map fun q => (q.region, bag label q.seen)

variable {c d : Commit O R} {store : Finset O} {X : R →₀ ℕ}

theorem bag_learnedFrom (c : Commit O R) (a : R) :
    bag label c.learnedFrom a =
      bag label c.taken a + bag label (c.learnedFrom \ c.taken) a :=
  (bag_sdiff (fun _ member => mem_learnedFrom.mpr (Or.inl member)) a).symm

omit [DecidableEq O] in
theorem SameLabels.symm (same : c.SameLabels label d) : d.SameLabels label c :=
  ⟨same.taken.symm, same.kept.symm, same.made.symm, same.queries.symm⟩

omit [DecidableEq O] in
/-- For each query of the one commit the other has one with the same region and the same labels. -/
theorem SameLabels.exists_query (same : c.SameLabels label d) {q : PredicateQuery O R}
    (member : q ∈ d.queries) :
    ∃ p ∈ c.queries, p.region = q.region ∧ bag label p.seen = bag label q.seen := by
  have image := List.mem_map_of_mem
    (f := fun q : PredicateQuery O R => (q.region, bag label q.seen)) member
  rw [← same.queries] at image
  obtain ⟨p, inC, eq⟩ := List.mem_map.mp image
  exact ⟨p, inC, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

omit [DecidableEq O] in
theorem SameLabels.matchesBag (same : c.SameLabels label d) (there : c.MatchesBag label X) :
    d.MatchesBag label X := by
  refine ⟨fun a => ?_, fun q member a => ?_⟩
  · rw [← same.taken, ← same.kept]
    exact there.enough a
  · obtain ⟨p, inC, region, seen⟩ := same.exists_query member
    rw [← region, ← seen]
    exact there.whole p inC a

omit [DecidableEq O] in
theorem SameLabels.nextBag_eq (same : c.SameLabels label d) : c.nextBag label X = d.nextBag label X := by
  rw [nextBag, nextBag, same.taken, same.made]

end Commit

namespace Enabled

variable {c d : Commit O R} {store : Finset O} {X : R →₀ ℕ}

omit [DecidableEq R] in
/-- Of a label in a region that it asked about, an enabled commit learned from all occurrences. -/
theorem mem_learnedFrom_of_region (enabled : Enabled label store c) {q : PredicateQuery O R}
    (member : q ∈ c.queries) {o : O} (present : o ∈ store)
    (inRegion : q.region (label o) = true) : o ∈ c.learnedFrom := by
  refine Commit.mem_learnedFrom.mpr (Or.inr (Or.inr (mem_seenOf.mpr ⟨q, member, ?_⟩)))
  rw [← enabled.queries_hold q member]
  exact mem_regionOf.mpr ⟨present, inRegion⟩

/-- Of a label in a region that it asked about, an enabled commit learned what the query saw. -/
theorem bag_learnedFrom_of_region (enabled : Enabled label store c) {q : PredicateQuery O R}
    (member : q ∈ c.queries) {a : R} (inRegion : q.region a = true) :
    bag label c.learnedFrom a = bag label q.seen a := by
  rw [← enabled.queries_hold q member, bag_regionOf, ite_eq_left inRegion, bag_apply, bag_apply]
  refine congrArg _ (Finset.ext fun o => ?_)
  simp only [Finset.mem_filter]
  exact and_congr_left fun named => ⟨fun h => enabled.learnedFrom_subset h,
    fun present => enabled.mem_learnedFrom_of_region member present (named ▸ inRegion)⟩

/-- Of a label in no such region it learned what it takes and what it keeps. -/
theorem bag_learnedFrom_of_unasked (enabled : Enabled label store c) {a : R}
    (unasked : ∀ q ∈ c.queries, q.region a ≠ true) :
    bag label c.learnedFrom a = bag label c.taken a + bag label c.kept a := by
  rw [← bag_union enabled.apart, bag_apply, bag_apply]
  refine congrArg _ (Finset.ext fun o => ?_)
  simp only [Finset.mem_filter, Finset.mem_union, Commit.mem_learnedFrom, ← or_assoc]
  refine and_congr_left fun named => or_iff_left fun seen => ?_
  obtain ⟨q, member, inSeen⟩ := mem_seenOf.mp seen
  rw [← enabled.queries_hold q member] at inSeen
  exact unasked q member (named ▸ (mem_regionOf.mp inSeen).2)

/-- **For a commit that is enabled somewhere, the match by value can be told from all that it learned
from together**: that much has to be there, and nothing else of the labels in its regions. -/
theorem matchesBag_iff (enabled : Enabled label store c) :
    c.MatchesBag label X ↔ (∀ a, bag label c.learnedFrom a ≤ X a) ∧
      ∀ q ∈ c.queries, ∀ a, q.region a = true → X a = bag label c.learnedFrom a := by
  constructor
  · intro there
    have whole (q) (member : q ∈ c.queries) (a : R) (inRegion : q.region a = true) :
        X a = bag label c.learnedFrom a := by
      rw [enabled.bag_learnedFrom_of_region member inRegion, there.whole q member a,
        ite_eq_left inRegion]
    refine ⟨fun a => ?_, whole⟩
    by_cases asked : ∃ q ∈ c.queries, q.region a = true
    · obtain ⟨q, member, inRegion⟩ := asked
      exact (whole q member a inRegion).ge
    · rw [enabled.bag_learnedFrom_of_unasked fun q member inRegion => asked ⟨q, member, inRegion⟩]
      exact there.enough a
  · rintro ⟨enough, whole⟩
    refine ⟨fun a => ?_, fun q member a => ?_⟩
    · rw [← bag_union enabled.apart]
      refine (bag_mono (fun o used => Commit.mem_learnedFrom.mpr ?_) a).trans (enough a)
      exact (Finset.mem_union.mp used).imp_right Or.inl
    · split_ifs with inRegion
      · rw [whole q member a inRegion, enabled.bag_learnedFrom_of_region member inRegion]
      · rw [← enabled.queries_hold q member, bag_regionOf, ite_eq_right inRegion]

/-- **An enabled commit is a match by value.** -/
theorem matchesBag (enabled : Enabled label store c) : c.MatchesBag label (bag label store) := by
  refine ⟨fun a => ?_, fun q member a => ?_⟩
  · rw [← bag_union enabled.apart]
    exact bag_mono (Finset.union_subset enabled.taken_subset enabled.kept_subset) a
  · rw [← enabled.queries_hold q member, bag_regionOf]

/-- Two commits with the same labels, each enabled somewhere, learned the same labels. -/
theorem bag_learnedFrom_eq {other : Finset O} (first : Enabled label store c)
    (second : Enabled label other d) (same : c.SameLabels label d) :
    bag label c.learnedFrom = bag label d.learnedFrom := by
  ext a
  by_cases asked : ∃ q ∈ d.queries, q.region a = true
  · obtain ⟨q, member, inRegion⟩ := asked
    obtain ⟨p, inC, region, seen⟩ := same.exists_query member
    rw [second.bag_learnedFrom_of_region member inRegion,
      first.bag_learnedFrom_of_region inC (region ▸ inRegion), seen]
  · rw [second.bag_learnedFrom_of_unasked fun q member inRegion => asked ⟨q, member, inRegion⟩,
      first.bag_learnedFrom_of_unasked fun p member inRegion => ?_, same.taken, same.kept]
    obtain ⟨q, inD, region, _⟩ := same.symm.exists_query member
    exact asked ⟨q, inD, region ▸ inRegion⟩

/-- Counted by labels, a firing removes what it takes and adds what it makes. -/
theorem bag_fire (enabled : Enabled label store c) :
    bag label (fire store c) = c.nextBag label (bag label store) := by
  ext a
  rw [fire, bag_union (Finset.disjoint_left.mpr fun o left made =>
    Finset.disjoint_left.mp enabled.fresh made (Finset.mem_sdiff.mp left).1)]
  have := bag_sdiff (label := label) enabled.taken_subset a
  simp only [Commit.nextBag, Finsupp.add_apply, Finsupp.tsub_apply]
  omega

end Enabled

/-- **Every match by value is a commit** with the same labels. What it makes avoids any finite set of
identities. -/
theorem exists_enabled_of_matchesBag (supply : ∀ a, (label ⁻¹' {a}).Infinite) {store : Finset O}
    {c : Commit O R} (there : c.MatchesBag label (bag label store)) (used : Finset O) :
    ∃ d : Commit O R, Enabled label store d ∧ c.SameLabels label d ∧ Disjoint d.made used := by
  obtain ⟨taken, inStore, takes⟩ := exists_subset_bag (label := label) (X := store)
    (f := bag label c.taken) fun a => (Nat.le_add_right ..).trans (there.enough a)
  obtain ⟨kept, inRest, keeps⟩ := exists_subset_bag (label := label) (X := store \ taken)
    (f := bag label c.kept) fun a => by
      have := there.enough a
      have split := bag_sdiff (label := label) inStore a
      rw [takes] at split
      omega
  obtain ⟨made, new, makes⟩ := exists_fresh_bag supply (bag label c.made) (store ∪ used)
  refine ⟨⟨taken, kept, made, c.queries.map fun q => ⟨q.region, regionOf label store q.region⟩⟩,
    ⟨inStore, fun o member => (Finset.mem_sdiff.mp (inRest member)).1,
      Finset.disjoint_left.mpr fun o inTaken inKept =>
        (Finset.mem_sdiff.mp (inRest inKept)).2 inTaken,
      new.mono_right Finset.subset_union_left, fun r member => ?_⟩,
    ⟨takes.symm, keeps.symm, makes.symm, ?_⟩, new.mono_right Finset.subset_union_right⟩
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp member
    rfl
  · rw [List.map_map]
    refine List.map_congr_left fun q member => Prod.ext rfl (Finsupp.ext fun a => ?_)
    rw [there.whole q member a]
    exact (bag_regionOf store q.region a).symm

/-- **Asking by value is exact for a commit**, whatever it asks: the bag of a store is a match exactly
when a commit with the same labels is enabled there. -/
theorem matchesBag_iff_exists_enabled (supply : ∀ a, (label ⁻¹' {a}).Infinite) {store : Finset O}
    {c : Commit O R} : c.MatchesBag label (bag label store) ↔
      ∃ d, Enabled label store d ∧ c.SameLabels label d := by
  constructor
  · intro there
    obtain ⟨d, enabled, same, _⟩ := exists_enabled_of_matchesBag supply there ∅
    exact ⟨d, enabled, same⟩
  · rintro ⟨d, enabled, same⟩
    exact same.symm.matchesBag enabled.matchesBag

/-! ## A path under other identities -/

omit [DecidableEq O] in
theorem bag_map {f : Equiv.Perm O} (keeps : ∀ o, label (f o) = label o) (X : Finset O) :
    bag label (X.map f.toEmbedding) = bag label X := by
  ext a
  rw [bag_apply, bag_apply, Finset.filter_map, Finset.card_map]
  refine congrArg _ (Finset.filter_congr fun o _ => ?_)
  change label (f o) = a ↔ _
  rw [keeps]

namespace Commit

/-- The same commit under other identities. -/
def rename (f : Equiv.Perm O) (c : Commit O R) : Commit O R where
  taken := c.taken.map f.toEmbedding
  kept := c.kept.map f.toEmbedding
  made := c.made.map f.toEmbedding
  queries := c.queries.map fun q => ⟨q.region, q.seen.map f.toEmbedding⟩

variable {f : Equiv.Perm O} {c d : Commit O R}

omit [DecidableEq O] [DecidableEq R] in
theorem mem_rename {o : O} :
    (o ∈ (c.rename f).taken ↔ f.symm o ∈ c.taken) ∧ (o ∈ (c.rename f).kept ↔ f.symm o ∈ c.kept) ∧
      (o ∈ (c.rename f).made ↔ f.symm o ∈ c.made) :=
  ⟨Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_map_equiv⟩

omit [DecidableEq R] in
theorem learnedFrom_rename (f : Equiv.Perm O) (c : Commit O R) :
    (c.rename f).learnedFrom = c.learnedFrom.map f.toEmbedding := by
  ext o
  simp only [mem_learnedFrom, Finset.mem_map_equiv, mem_rename, mem_seenOf]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨_, member, seen⟩
    obtain ⟨q, inC, rfl⟩ := List.mem_map.mp member
    exact ⟨q, inC, Finset.mem_map_equiv.mp seen⟩
  · rintro ⟨q, inC, seen⟩
    exact ⟨_, List.mem_map.mpr ⟨q, inC, rfl⟩, Finset.mem_map_equiv.mpr seen⟩

omit [DecidableEq O] in
/-- Other identities, same labels. -/
theorem sameLabels_rename (keeps : ∀ o, label (f o) = label o) (c : Commit O R) :
    c.SameLabels label (c.rename f) := by
  refine ⟨(bag_map keeps _).symm, (bag_map keeps _).symm, (bag_map keeps _).symm, ?_⟩
  simp [rename, Function.comp_def, bag_map keeps]

omit [DecidableEq R] in
theorem rename_andThen (keeps : ∀ o, label (f o) = label o) (c d : Commit O R) :
    (c.andThen label d).rename f = (c.rename f).andThen label (d.rename f) := by
  refine ext_members (fun o => ?_) (fun o => ?_) (fun o => ?_) ?_
  · simp only [mem_rename, mem_andThen_taken]
  · simp only [mem_rename, mem_andThen_kept]
  · simp only [mem_rename, mem_andThen_made]
  · simp only [rename, andThen_queries, List.map_append, List.map_map]
    refine congrArg _ (List.map_congr_left fun q _ => PredicateQuery.ext_seen rfl fun o => ?_)
    have old : label (f.symm o) = label o := by rw [← keeps, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, Finset.mem_map_equiv, PredicateQuery.mem_across_seen, old]

end Commit

omit [DecidableEq R] in
theorem composite_rename {f : Equiv.Perm O} (keeps : ∀ o, label (f o) = label o)
    (path : List (Commit O R)) :
    composite label (path.map (Commit.rename f)) = (composite label path).rename f := by
  induction path with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, composite_cons, ih, composite_cons, Commit.rename_andThen keeps]

omit [DecidableEq R] in
theorem madeOf_rename (f : Equiv.Perm O) (path : List (Commit O R)) :
    madeOf (path.map (Commit.rename f)) = (madeOf path).map f.toEmbedding := by
  induction path with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, madeOf, ih, madeOf, Finset.map_union]
    rfl

omit [DecidableEq R] in
theorem NeverReused.rename {path : List (Commit O R)} (h : NeverReused path) (f : Equiv.Perm O) :
    NeverReused (path.map (Commit.rename f)) := by
  have uses (c : Commit O R) : (c.rename f).uses = c.uses.map f.toEmbedding :=
    (Finset.map_union ..).symm
  refine ⟨fun d member => ?_, List.pairwise_map.mpr (h.order.imp fun order => ⟨?_, ?_⟩)⟩
  · obtain ⟨c, inPath, rfl⟩ := List.mem_map.mp member
    refine ⟨(Finset.disjoint_map _).mpr (h.proper c inPath).apart, ?_⟩
    rw [uses]
    exact (Finset.disjoint_map _).mpr (h.proper c inPath).new
  · rw [uses]
    exact (Finset.disjoint_map _).mpr order.gone
  · rw [uses, Commit.rename, Commit.rename, ← Finset.map_union]
    exact (Finset.disjoint_map _).mpr order.new

/-- **Asking by value is exact for a path.** A path ran with fresh identities from the store `origin`.
Its composite has a match on the bag of another store exactly when the path runs there under other
identities with the same labels. -/
theorem matchesBag_composite_iff (supply : ∀ a, (label ⁻¹' {a}).Infinite) {origin store : Finset O}
    {path : List (Commit O R)} (ran : Executable label origin path)
    (fresh : GloballyFresh origin path) :
    (composite label path).MatchesBag label (bag label store) ↔
      ∃ f : Equiv.Perm O, (∀ o, label (f o) = label o) ∧
        GloballyFresh store (path.map (Commit.rename f)) ∧
        Executable label store (path.map (Commit.rename f)) := by
  constructor
  · intro there
    have h := neverReused_of_executable ran fresh
    have enabled := enabled_composite h ran
    obtain ⟨enough, whole⟩ := enabled.matchesBag_iff.mp there
    have old := enabled.learnedFrom_subset
    have madeNew : Disjoint (madeOf path) origin := Finset.disjoint_left.mpr fun o made inOrigin => by
      obtain ⟨c, member, inC⟩ := mem_madeOf.mp made
      exact Finset.disjoint_left.mp (fresh.1 c member) inC inOrigin
    obtain ⟨here, inStore, sameHere⟩ := exists_subset_bag enough
    obtain ⟨new, notInStore, sameNew⟩ := exists_fresh_bag supply (bag label (madeOf path)) store
    obtain ⟨g, keepsG, _, imageOld⟩ := exists_rename (label := label) (P := ∅) (g := Equiv.refl O)
      (fun _ => rfl) (Finset.disjoint_empty_right _) (by simp) sameHere.symm
    obtain ⟨f, keeps, agrees, imageNew⟩ := exists_rename keepsG (madeNew.mono_right old)
      (by rw [imageOld]; exact notInStore.mono_right inStore) sameNew.symm
    have sameLabel (o : O) : label (f.symm o) = label o := by rw [← keeps, Equiv.apply_symm_apply]
    have back {o : O} (used : f.symm o ∈ (composite label path).learnedFrom) : o ∈ store := by
      refine inStore ?_
      rw [← imageOld]
      refine Finset.mem_map.mpr ⟨_, used, ?_⟩
      change g (f.symm o) = o
      rw [← agrees _ used, Equiv.apply_symm_apply]
    have onto {o : O} (member : o ∈ here) : f.symm o ∈ (composite label path).learnedFrom := by
      rw [← imageOld] at member
      obtain ⟨x, used, rfl⟩ := Finset.mem_map.mp member
      change f.symm (g x) ∈ _
      rwa [← agrees x used, Equiv.symm_apply_apply]
    have makesNew {X : Finset O} (sub : X ⊆ madeOf path) :
        Disjoint (X.map f.toEmbedding) store := by
      refine Disjoint.mono_left ?_ notInStore
      rw [← imageNew]
      exact Finset.map_subset_map.mpr sub
    refine ⟨f, keeps, ⟨fun d member => ?_, List.pairwise_map.mpr (fresh.2.imp fun apart =>
      (Finset.disjoint_map _).mpr apart)⟩, (enabled_composite_iff (h.rename f) ?_).mp ?_⟩
    · obtain ⟨c, inPath, rfl⟩ := List.mem_map.mp member
      exact makesNew fun o inC => mem_madeOf.mpr ⟨c, inPath, inC⟩
    · refine Disjoint.mono_left Finset.inter_subset_left ?_
      rw [madeOf_rename]
      exact makesNew (Finset.Subset.refl _)
    · rw [composite_rename keeps]
      refine ⟨fun o member => ?_, fun o member => ?_, (Finset.disjoint_map _).mpr enabled.apart,
        makesNew fun o inC => ((mem_composite h o).2.2.mp inC).1, fun r member => ?_⟩
      · exact back (Commit.mem_learnedFrom.mpr (Or.inl (Commit.mem_rename.1.mp member)))
      · exact back (Commit.mem_learnedFrom.mpr (Or.inr (Or.inl (Commit.mem_rename.2.1.mp member))))
      · obtain ⟨q, inQueries, rfl⟩ := List.mem_map.mp member
        refine Finset.ext fun o => ?_
        rw [mem_regionOf, Finset.mem_map_equiv, ← enabled.queries_hold q inQueries, mem_regionOf,
          sameLabel]
        refine and_congr_left fun inRegion => ⟨fun present => ?_, fun present => ?_⟩
        · have all := whole q inQueries (label o) inRegion
          rw [← sameHere, bag_apply, bag_apply] at all
          have same := Finset.eq_of_subset_of_card_le
            (Finset.filter_subset_filter (fun x => label x = label o) inStore) all.le
          have inHere : o ∈ store.filter fun x => label x = label o :=
            Finset.mem_filter.mpr ⟨present, rfl⟩
          rw [← same] at inHere
          exact old (onto (Finset.mem_filter.mp inHere).1)
        · refine back (Commit.mem_learnedFrom.mpr (Or.inr (Or.inr (mem_seenOf.mpr
            ⟨q, inQueries, ?_⟩))))
          rw [← enabled.queries_hold q inQueries]
          exact mem_regionOf.mpr ⟨present, by rwa [sameLabel]⟩
  · rintro ⟨f, keeps, freshThere, runs⟩
    have enabled := enabled_composite (neverReused_of_executable runs freshThere) runs
    rw [composite_rename keeps] at enabled
    exact (Commit.sameLabels_rename keeps _).symm.matchesBag enabled.matchesBag

/-- The path under other identities ends in the bag that the match by value gives. -/
theorem bag_fireList_rename {f : Equiv.Perm O} (keeps : ∀ o, label (f o) = label o)
    {store : Finset O} {path : List (Commit O R)}
    (fresh : GloballyFresh store (path.map (Commit.rename f)))
    (runs : Executable label store (path.map (Commit.rename f))) :
    bag label (fireList store (path.map (Commit.rename f))) =
      (composite label path).nextBag label (bag label store) := by
  rw [← fire_composite runs, (enabled_composite (neverReused_of_executable runs fresh) runs).bag_fire,
    composite_rename keeps, ← (Commit.sameLabels_rename keeps _).nextBag_eq]

/-! ## Rules -/

namespace Commit

/-- **Counted by labels, the commit `c` is the rule `r`.** What `c` learned from and does not take
counts as kept, whether `c` kept it or saw it in a whole region. Of the labels in its regions the
rule has those that lie in `T`. The commit has to be possible, that is, enabled at some store: a rule
says for each label once how many are kept, and has no form for demands that contradict each other. -/
structure CountedAs (label : O → R) (T : Finset R) (c : Commit O R) (r : Rule R) : Prop where
  possible : ∃ store, Enabled label store c
  take : bag label c.taken = r.take
  keep : bag label (c.learnedFrom \ c.taken) = r.keep
  make : bag label c.made = r.make
  exhaust : ∀ a, a ∈ r.exhaust ↔ a ∈ T ∧ ∃ q ∈ c.queries, q.region a = true

variable {c d : Commit O R} {r r₁ r₂ : Rule R} {store : Finset O} {X Y : R →₀ ℕ}

/-- For each finite set of labels, a commit that is enabled somewhere is counted by some rule. -/
theorem exists_countedAs (T : Finset R) (enabled : Enabled label store c) :
    ∃ r, c.CountedAs label T r :=
  ⟨⟨_, _, _, T.filter fun a => ∃ q ∈ c.queries, q.region a = true⟩, ⟨store, enabled⟩,
    rfl, rfl, rfl, fun _ => Finset.mem_filter⟩

theorem SameLabels.countedAs (same : c.SameLabels label d) (enabled : Enabled label store d)
    (counted : c.CountedAs label T r) : d.CountedAs label T r := by
  obtain ⟨origin, first⟩ := counted.possible
  refine ⟨⟨store, enabled⟩, same.taken ▸ counted.take, ?_, same.made ▸ counted.make, fun a => ?_⟩
  · rw [← counted.keep]
    ext a
    have all := DFunLike.congr_fun (first.bag_learnedFrom_eq enabled same) a
    have takes := DFunLike.congr_fun same.taken a
    rw [bag_learnedFrom c, bag_learnedFrom d] at all
    omega
  · rw [counted.exhaust a]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨p, member, inRegion⟩
      obtain ⟨q, inD, region, _⟩ := same.symm.exists_query member
      exact ⟨q, inD, region ▸ inRegion⟩
    · rintro ⟨q, member, inRegion⟩
      obtain ⟨p, inC, region, _⟩ := same.exists_query member
      exact ⟨p, inC, region ▸ inRegion⟩

namespace CountedAs

theorem asked (counted : c.CountedAs label T r) (a : R) :
    bag label c.learnedFrom a = r.take a + r.keep a := by
  rw [bag_learnedFrom, counted.take, counted.keep]

/-- **A match by value is a match of the rule.** -/
theorem step_of_matchesBag (counted : c.CountedAs label T r) (there : c.MatchesBag label X) :
    r.step X = some (c.nextBag label X) := by
  obtain ⟨_, enabled⟩ := counted.possible
  obtain ⟨enough, whole⟩ := enabled.matchesBag_iff.mp there
  refine Rule.step_eq_some_iff.mpr fun a => SingleRule.step_eq_some_iff.mpr ?_
  have covers := enough a
  rw [counted.asked] at covers
  refine ⟨covers, fun exhausts => ?_, ?_⟩
  · obtain ⟨_, q, member, inRegion⟩ := (counted.exhaust a).mp (of_decide_eq_true exhausts)
    rw [whole q member a inRegion, counted.asked]
    rfl
  · change c.nextBag label X a + r.take a = X a + r.make a
    rw [nextBag, counted.take, counted.make, Finsupp.add_apply, Finsupp.tsub_apply]
    omega

/-- On a bag whose labels lie in `T`, the matches of the rule are the matches by value. -/
theorem step_eq_some_iff (counted : c.CountedAs label T r) (within : X.support ⊆ T) :
    r.step X = some Y ↔ c.MatchesBag label X ∧ c.nextBag label X = Y := by
  constructor
  · intro step
    have each (a : R) := SingleRule.step_eq_some_iff.mp (Rule.step_eq_some_iff.mp step a)
    obtain ⟨_, enabled⟩ := counted.possible
    have there : c.MatchesBag label X := by
      refine enabled.matchesBag_iff.mpr ⟨fun a => ?_, fun q member a inRegion => ?_⟩
      · rw [counted.asked]
        exact (each a).1
      · rw [counted.asked]
        by_cases inT : a ∈ T
        · exact (each a).2.1
            (decide_eq_true ((counted.exhaust a).mpr ⟨inT, q, member, inRegion⟩))
        · have none_there := Finsupp.notMem_support_iff.mp fun present => inT (within present)
          have covers : r.take a + r.keep a ≤ X a := (each a).1
          omega
    exact ⟨there, Option.some_inj.mp ((counted.step_of_matchesBag there).symm.trans step)⟩
  · rintro ⟨there, rfl⟩
    exact counted.step_of_matchesBag there

/-- **An enabled commit is a match of its rule**, and the firing gives the bag of the match. -/
theorem step (counted : c.CountedAs label T r) (enabled : Enabled label store c) :
    r.step (bag label store) = some (bag label (fire store c)) := by
  rw [enabled.bag_fire]
  exact counted.step_of_matchesBag enabled.matchesBag

omit [DecidableEq R] in
/-- What the composite of two steps learned from and does not take. -/
private theorem learnedFrom_andThen (order : Precedes c d) (first : Enabled label store c)
    (second : Enabled label (fire store c) d) (o : O) :
    o ∈ (c.andThen label d).learnedFrom \ (c.andThen label d).taken ↔
      (o ∈ c.learnedFrom ∧ o ∉ c.taken) ∧ o ∉ d.taken ∨
        (o ∈ d.learnedFrom ∧ o ∉ d.taken) ∧ o ∉ c.made := by
  have moved : (∃ q ∈ d.queries, o ∈ (q.across label c).seen) ↔
      o ∈ store ∧ ∃ q ∈ d.queries, q.region (label o) = true := by
    have each (q) (member : q ∈ d.queries) :
        o ∈ (q.across label c).seen ↔ o ∈ store ∧ q.region (label o) = true := by
      rw [← (q.holds_fire_iff_across label first.taken_subset first.fresh).mp
        (second.queries_hold q member), mem_regionOf]
      rfl
    constructor
    · rintro ⟨q, member, seen⟩
      obtain ⟨present, inRegion⟩ := (each q member).mp seen
      exact ⟨present, q, member, inRegion⟩
    · rintro ⟨present, q, member, inRegion⟩
      exact ⟨q, member, (each q member).mpr ⟨present, inRegion⟩⟩
  have own : o ∈ seenOf d.queries ↔
      ((o ∈ store ∧ o ∉ c.taken) ∨ o ∈ c.made) ∧ ∃ q ∈ d.queries, q.region (label o) = true := by
    rw [mem_seenOf, ← mem_fire]
    constructor
    · rintro ⟨q, member, seen⟩
      rw [← second.queries_hold q member, mem_regionOf] at seen
      exact ⟨seen.1, q, member, seen.2⟩
    · rintro ⟨present, q, member, inRegion⟩
      refine ⟨q, member, ?_⟩
      rw [← second.queries_hold q member, mem_regionOf]
      exact ⟨present, inRegion⟩
  have := order.notMem o
  have := first.proper.notMem o
  have := second.proper.notMem o
  have := first.fresh.notMem_of_mem_left_finset (a := o)
  have := first.learnedFrom_subset (x := o)
  have := second.kept_subset (x := o)
  simp only [Finset.mem_sdiff, mem_learnedFrom, mem_andThen_taken, mem_andThen_kept,
    andThen_queries, mem_seenOf, List.mem_append, List.mem_map, or_and_right, exists_or,
    exists_exists_and_eq_and, moved, mem_fire] at *
  rw [← mem_seenOf, ← mem_seenOf] at *
  grind

/-- **The composite of two steps is counted by a summand of the formal sum** of their rules. Among
all summands `Rule.andThen r₁ r₂` asks the least (`Rule.andThen_least`). -/
theorem andThen (first : c.CountedAs label T r₁) (second : d.CountedAs label T r₂)
    (order : Precedes c d) (enabled : Enabled label store c)
    (next : Enabled label (fire store c) d) :
    ∃ r ∈ (Mettapedia.Algebra.RuleAlgebra.compose r₂ r₁).support,
      (c.andThen label d).CountedAs label T r := by
  have whole₁ (a : R) (inRegion : a ∈ r₁.exhaust) (o : O) (named : label o = a)
      (present : o ∈ store) : o ∈ c.learnedFrom := by
    obtain ⟨_, q, member, holds⟩ := (first.exhaust a).mp inRegion
    exact enabled.mem_learnedFrom_of_region member present (named ▸ holds)
  have whole₂ (a : R) (inRegion : a ∈ r₂.exhaust) (o : O) (named : label o = a)
      (present : o ∈ fire store c) : o ∈ d.learnedFrom := by
    obtain ⟨_, q, member, holds⟩ := (second.exhaust a).mp inRegion
    exact next.mem_learnedFrom_of_region member present (named ▸ holds)
  have facts (o : O) : (o ∈ c.taken → o ∈ c.learnedFrom ∧ o ∉ d.learnedFrom ∧ o ∉ c.made) ∧
      (o ∈ c.made → o ∉ c.learnedFrom ∧ o ∉ d.made ∧ o ∈ fire store c) ∧
      (o ∈ d.taken → o ∈ d.learnedFrom) ∧ (o ∈ d.learnedFrom → o ∈ fire store c) ∧
      (o ∈ c.learnedFrom → o ∈ store) ∧
      (o ∈ fire store c ↔ (o ∈ store ∧ o ∉ c.taken) ∨ o ∈ c.made) := by
    have := enabled.fresh.notMem_of_mem_left_finset (a := o)
    have := enabled.learnedFrom_subset (x := o)
    have := next.learnedFrom_subset (x := o)
    have := next.fresh.notMem_of_mem_left_finset (a := o)
    have : o ∈ c.taken → o ∈ c.learnedFrom := fun h => mem_learnedFrom.mpr (Or.inl h)
    have : o ∈ d.taken → o ∈ d.learnedFrom := fun h => mem_learnedFrom.mpr (Or.inl h)
    have := mem_fire (store := store) (c := c) (o := o)
    grind
  refine ⟨⟨bag label (c.andThen label d).taken, bag label
    ((c.andThen label d).learnedFrom \ (c.andThen label d).taken),
    bag label (c.andThen label d).made, r₁.exhaust ∪ r₂.exhaust⟩, ?_,
    ⟨store, enabled_andThen order enabled next⟩, rfl, rfl, rfl, fun a => ?_⟩
  · refine Rule.mem_support_compose_iff.mpr fun a => SingleRule.mem_support_compose1_iff.mpr
      ⟨⟨bag label (c.made ∩ d.taken) a, bag label ((c.learnedFrom \ c.taken) ∩ d.taken) a,
        bag label (c.made ∩ (d.learnedFrom \ d.taken)) a,
        bag label ((c.learnedFrom \ c.taken) ∩ (d.learnedFrom \ d.taken)) a⟩, ?_, ?_⟩
    all_goals
      have made₁ := bag_sum_eq (label := label) (a := a) (Xs := [c.made])
        (Ys := [c.made ∩ d.taken, c.made ∩ (d.learnedFrom \ d.taken), c.made \ d.learnedFrom])
        fun o _ => by
          have := facts o
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Finset.mem_inter,
            Finset.mem_sdiff]
          grind
      have kept₁ := bag_sum_eq (label := label) (a := a) (Xs := [c.learnedFrom \ c.taken])
        (Ys := [(c.learnedFrom \ c.taken) ∩ d.taken,
          (c.learnedFrom \ c.taken) ∩ (d.learnedFrom \ d.taken),
          (c.learnedFrom \ c.taken) \ d.learnedFrom]) fun o _ => by
          have := facts o
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Finset.mem_inter,
            Finset.mem_sdiff]
          grind
      have taken₂ := bag_sum_eq (label := label) (a := a) (Xs := [d.taken])
        (Ys := [c.made ∩ d.taken, (c.learnedFrom \ c.taken) ∩ d.taken,
          d.taken \ (c.made ∪ c.learnedFrom)]) fun o _ => by
          have := facts o
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Finset.mem_inter,
            Finset.mem_sdiff, Finset.mem_union]
          grind
      have kept₂ := bag_sum_eq (label := label) (a := a) (Xs := [d.learnedFrom \ d.taken])
        (Ys := [c.made ∩ (d.learnedFrom \ d.taken),
          (c.learnedFrom \ c.taken) ∩ (d.learnedFrom \ d.taken),
          (d.learnedFrom \ d.taken) \ (c.made ∪ c.learnedFrom)]) fun o _ => by
          have := facts o
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Finset.mem_inter,
            Finset.mem_sdiff, Finset.mem_union]
          grind
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, first.keep,
        first.make, second.take, second.keep] at made₁ kept₁ taken₂ kept₂
    · have empty (X : Finset O) (none_there : ∀ o ∈ X, label o ≠ a) : bag label X a = 0 := by
        by_contra some_there
        obtain ⟨o, member, named⟩ := bag_pos_iff.mp some_there
        exact none_there o member named
      refine ⟨?_, ?_, ?_, ?_, fun whole => ?_, fun whole => ?_⟩
      · dsimp only [Rule.atSpecies]; omega
      · dsimp only [Rule.atSpecies]; omega
      · dsimp only [Rule.atSpecies]; omega
      · dsimp only [Rule.atSpecies]; omega
      · have all := whole₁ a (of_decide_eq_true whole)
        have noneTaken := empty (d.taken \ (c.made ∪ c.learnedFrom)) fun o member named => by
          have := facts o
          have := all o named
          simp only [Finset.mem_sdiff, Finset.mem_union] at member
          grind
        have noneKept := empty ((d.learnedFrom \ d.taken) \ (c.made ∪ c.learnedFrom))
          fun o member named => by
            have := facts o
            have := all o named
            simp only [Finset.mem_sdiff, Finset.mem_union] at member
            grind
        constructor <;> dsimp only [Rule.atSpecies] <;> omega
      · have all := whole₂ a (of_decide_eq_true whole)
        have noneMade := empty (c.made \ d.learnedFrom) fun o member named => by
          have := facts o
          have := all o named
          simp only [Finset.mem_sdiff] at member
          grind
        have noneKept := empty ((c.learnedFrom \ c.taken) \ d.learnedFrom)
          fun o member named => by
            have := facts o
            have := all o named
            simp only [Finset.mem_sdiff] at member
            grind
        constructor <;> dsimp only [Rule.atSpecies] <;> omega
    · have takes := bag_sum_eq (label := label) (a := a)
        (Xs := [(c.andThen label d).taken, c.made ∩ d.taken]) (Ys := [c.taken, d.taken])
        fun o _ => by
          have := facts o
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Finset.mem_inter,
            mem_andThen_taken]
          grind
      have makes := bag_sum_eq (label := label) (a := a)
        (Xs := [(c.andThen label d).made, c.made ∩ d.taken]) (Ys := [c.made, d.made])
        fun o _ => by
          have := facts o
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Finset.mem_inter,
            mem_andThen_made]
          grind
      have keeps := bag_sum_eq (label := label) (a := a)
        (Xs := [(c.andThen label d).learnedFrom \ (c.andThen label d).taken,
          (c.learnedFrom \ c.taken) ∩ d.taken, c.made ∩ (d.learnedFrom \ d.taken),
          (c.learnedFrom \ c.taken) ∩ (d.learnedFrom \ d.taken)])
        (Ys := [c.learnedFrom \ c.taken, d.learnedFrom \ d.taken]) fun o _ => by
          have := facts o
          have := learnedFrom_andThen order enabled next o
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Finset.mem_inter, this,
            Finset.mem_sdiff]
          grind
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, first.take,
        first.keep, first.make, second.take, second.keep, second.make] at takes makes keeps
      simp only [Rule.atSpecies, Overlap1.composedRule, SingleRule.mk.injEq]
      refine ⟨by omega, by omega, by omega, by simp [Bool.decide_or]⟩
  · change a ∈ r₁.exhaust ∪ r₂.exhaust ↔ _
    rw [Finset.mem_union, first.exhaust, second.exhaust, ← and_or_left, andThen_queries]
    refine and_congr_right fun _ => ?_
    simp only [List.mem_append, or_and_right, exists_or, List.mem_map, exists_exists_and_eq_and]
    rfl

end CountedAs

end Commit

/-! ## Paths of rules -/

/-- **A path is a run of its rules on the bag of labels.** -/
theorem steps_of_executable {store : Finset O} {path : List (Commit O R)} {rules : List (Rule R)}
    (counted : List.Forall₂ (Commit.CountedAs label T) path rules)
    (executable : Executable label store path) :
    Rule.steps rules (bag label store) = some (bag label (fireList store path)) := by
  induction counted generalizing store with
  | nil => rfl
  | @cons c r path rules here _ ih =>
    obtain ⟨enabled, after⟩ := executable_cons_iff.mp executable
    rw [Rule.steps, here.step enabled, Option.bind_some, ih after, fireList_cons]

/-- A path that runs and has the same labels as another, step by step, is counted by its rules. -/
theorem countedAs_of_sameLabels {store : Finset O} {path other : List (Commit O R)}
    {rules : List (Rule R)} (counted : List.Forall₂ (Commit.CountedAs label T) path rules)
    (same : List.Forall₂ (Commit.SameLabels label) path other)
    (executable : Executable label store other) :
    List.Forall₂ (Commit.CountedAs label T) other rules := by
  induction counted generalizing other store with
  | nil => cases same; exact .nil
  | cons here _ ih =>
    cases same with
    | cons first rest =>
      obtain ⟨enabled, after⟩ := executable_cons_iff.mp executable
      exact .cons (first.countedAs enabled here) (ih rest after)

/-- If the rules of a path run on the bag of a store, then a path with the same labels, step by step,
starts at that store and ends in the bag that the rules give. All that it makes is fresh, and avoids
any finite set of identities. -/
theorem exists_sameLabels_path (supply : ∀ a, (label ⁻¹' {a}).Infinite) {store : Finset O}
    {path : List (Commit O R)} {rules : List (Rule R)} {after : R →₀ ℕ} (used : Finset O)
    (counted : List.Forall₂ (Commit.CountedAs label T) path rules)
    (old : (bag label store).support ⊆ T) (new : ∀ c ∈ path, (bag label c.made).support ⊆ T)
    (run : Rule.steps rules (bag label store) = some after) :
    ∃ other, List.Forall₂ (Commit.SameLabels label) path other ∧
      (∀ d ∈ other, Disjoint d.made used) ∧ GloballyFresh store other ∧
      Executable label store other ∧ bag label (fireList store other) = after := by
  induction counted generalizing store used with
  | nil => exact ⟨[], .nil, by simp, ⟨by simp, .nil⟩, .nil _, Option.some_inj.mp run⟩
  | @cons c r path rules here _ ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨there, rfl⟩ := (here.step_eq_some_iff old).mp first
    obtain ⟨d, enabled, same, apart⟩ := exists_enabled_of_matchesBag supply there used
    rw [same.nextBag_eq, ← enabled.bag_fire] at rest
    obtain ⟨other, sames, avoids, fresh, executable, result⟩ :=
      ih (store := fire store d) (used ∪ (store ∪ d.made)) (fun a member => by
        obtain ⟨o, present, rfl⟩ := bag_pos_iff.mp (Finsupp.mem_support_iff.mp member)
        rcases mem_fire.mp present with ⟨inStore, _⟩ | made
        · exact old (Finsupp.mem_support_iff.mpr (bag_pos_iff.mpr ⟨o, inStore, rfl⟩))
        · refine new c List.mem_cons_self (Finsupp.mem_support_iff.mpr ?_)
          rw [same.made]
          exact bag_pos_iff.mpr ⟨o, made, rfl⟩)
        (fun e member => new e (List.mem_cons_of_mem _ member)) rest
    have avoid (e) (member : e ∈ other) := Finset.disjoint_union_right.mp (avoids e member)
    refine ⟨d :: other, .cons same sames, List.forall_mem_cons.mpr
      ⟨apart, fun e member => (avoid e member).1⟩, ⟨List.forall_mem_cons.mpr ⟨enabled.fresh,
        fun e member => (Finset.disjoint_union_right.mp (avoid e member).2).1⟩, .cons
        (fun e member => (Finset.disjoint_union_right.mp (avoid e member).2).2.symm) fresh.2⟩,
      .cons enabled executable, result⟩

/-- **What the composite of the rules says.** It has a match on the bag of a store exactly when some
path with the same labels, step by step, starts there and makes only fresh identities; and the match
gives the bag in which that path ends. The labels of the store and of the products have to lie in
`T`. -/
theorem step_composite_iff (supply : ∀ a, (label ⁻¹' {a}).Infinite) {store : Finset O}
    {path : List (Commit O R)} {rules : List (Rule R)} {after : R →₀ ℕ}
    (counted : List.Forall₂ (Commit.CountedAs label T) path rules)
    (old : (bag label store).support ⊆ T) (new : ∀ c ∈ path, (bag label c.made).support ⊆ T) :
    (∃ r, Rule.composite rules = some r ∧ r.step (bag label store) = some after) ↔
      ∃ other, List.Forall₂ (Commit.SameLabels label) path other ∧ GloballyFresh store other ∧
        Executable label store other ∧ bag label (fireList store other) = after := by
  rw [← Option.bind_eq_some_iff, Rule.step_composite]
  constructor
  · intro run
    obtain ⟨other, same, _, fresh, executable, result⟩ :=
      exists_sameLabels_path supply ∅ counted old new run
    exact ⟨other, same, fresh, executable, result⟩
  · rintro ⟨other, same, _, executable, rfl⟩
    exact steps_of_executable (countedAs_of_sameLabels counted same executable) executable

/-! ## Controls -/

namespace Controls

open Commit

/-- Two occurrences of one atom, `0` and `1`. A reader kept `0`. At a store with `1` alone its loan
by name has failed, and its loan by value holds. -/
theorem another_copy :
    ¬ Enabled (fun _ => ()) {1} (keepOne 0 : Commit ℕ Unit) ∧
      (keepOne 0 : Commit ℕ Unit).MatchesBag (fun _ => ()) (bag (fun _ => ()) {1}) := by
  exact ⟨by decide, fun a => by simp [bag_apply], by simp⟩

/-- **A copy replaced by another.** The path saw the one copy `0` of an atom, somebody replaced it by
the copy `1`, and the path kept that one. By name its loans contradict each other and hold nowhere.
By value they hold where there is one copy: the program cannot tell the two, and a path with the same
labels runs there. -/
theorem replaced_copy :
    let run : List (ℕ × Commit ℕ Unit) :=
      [(0, ⟨∅, ∅, ∅, [⟨fun _ => true, {0}⟩]⟩), (1, ⟨{0}, ∅, {1}, []⟩), (0, keepOne 1)]
    let loans := (composite (fun _ => ()) (stepsOf 0 run)).loans (fun _ => ())
    Executable (fun _ => ()) {0} (run.map Prod.snd) ∧
      (∀ store, ¬ Enabled (fun _ => ()) store loans) ∧
      loans.MatchesBag (fun _ => ()) (bag (fun _ => ()) {5}) := by
  intro run loans
  have form : loans = ⟨∅, {1}, ∅, [⟨fun _ => true, {0}⟩]⟩ := by
    refine Commit.ext_members ?_ ?_ ?_ ?_
    all_goals simp [loans, run, stepsOf, Commit.loans, composite, Commit.andThen, Commit.idle,
      PredicateQuery.across, regionOf, Commit.writes]
  refine ⟨by decide, fun store enabled => ?_, ?_⟩
  · rw [form] at enabled
    have seen := enabled.queries_hold ⟨fun _ => true, {0}⟩ (List.mem_singleton_self _)
    have here : 1 ∈ regionOf (fun _ => ()) store fun _ => true :=
      mem_regionOf.mpr ⟨enabled.kept_subset (Finset.mem_singleton_self 1), rfl⟩
    rw [show regionOf (fun _ => ()) store (fun _ => true) = {0} from seen] at here
    exact absurd here (by decide)
  · rw [form]
    exact ⟨fun a => by simp [bag_apply], by simp [bag_apply]⟩

/-- **Two looks that contradict each other.** The path saw an empty store, somebody made `0`, and the
path saw `0`. The loans of the path hold at no store, and no bag is a match, though the bag of `{0}`
has every label that the path ever saw. -/
theorem contradictory_looks :
    let run : List (ℕ × Commit ℕ ℕ) := [(0, seesNothing), (1, makeOne 0), (0, seesZero)]
    Executable id ∅ (run.map Prod.snd) ∧
      ∀ X, ¬ ((composite id (stepsOf 0 run)).loans id).MatchesBag id X := by
  intro run
  have form : ((composite id (stepsOf 0 run)).loans id).queries =
      [⟨fun _ => true, ∅⟩, ⟨fun _ => true, {0}⟩] := rfl
  refine ⟨by decide, fun X there => ?_⟩
  have first := there.whole ⟨fun _ => true, ∅⟩ (by simp [form]) 0
  have second := there.whole ⟨fun _ => true, {0}⟩ (by simp [form]) 0
  simp only [bag_apply, ite_true] at first second
  exact absurd (first.trans second.symm) (by decide)

/-- **A look and a loan that contradict each other.** The path saw an empty store, somebody made `0`,
and the path kept it. Again no bag is a match. -/
theorem look_and_loan :
    let run : List (ℕ × Commit ℕ ℕ) := [(0, seesNothing), (1, makeOne 0), (0, keepOne 0)]
    Executable id ∅ (run.map Prod.snd) ∧
      ∀ X, ¬ ((composite id (stepsOf 0 run)).loans id).MatchesBag id X := by
  intro run
  have form : ((composite id (stepsOf 0 run)).loans id).queries = [⟨fun _ => true, ∅⟩] := rfl
  refine ⟨by decide, fun X there => ?_⟩
  have saw := there.whole ⟨fun _ => true, ∅⟩ (by simp [form]) 0
  have kept := there.enough 0
  rw [ite_eq_left rfl] at saw
  rw [← saw, bag_apply, bag_apply, bag_apply] at kept
  exact absurd kept (by decide)

/-- **Which copy is taken matters.** The path makes one copy of an atom and takes an older one. Its
composite takes a copy, so it has no match on the empty bag. The two rules, composed on their own,
do nothing: there the second step takes what the first made. -/
theorem older_copy :
    Executable (fun _ => ()) {0} [makeOne 1, (takeOne 0 : Commit ℕ Unit)] ∧
      ¬ (composite (fun _ => ()) [makeOne 1, (takeOne 0 : Commit ℕ Unit)]).MatchesBag
        (fun _ => ()) 0 ∧
      ∀ r₁ r₂ : Rule Unit, (makeOne 1 : Commit ℕ Unit).CountedAs (fun _ => ()) {()} r₁ →
        (takeOne 0 : Commit ℕ Unit).CountedAs (fun _ => ()) {()} r₂ →
        r₁.andThen r₂ = some Rule.id := by
  refine ⟨by decide, fun there => ?_, fun r₁ r₂ first second => ?_⟩
  · have := there.enough ()
    have one : bag (fun _ => ()) (composite (fun _ => ())
        [makeOne 1, (takeOne 0 : Commit ℕ Unit)]).taken () = 1 := by
      rw [bag_apply]
      decide
    simp only [one, Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  · refine Rule.andThen_eq_some_iff.mpr fun a => SingleRule.andThen_eq_some_iff.mpr ?_
    have t₁ : r₁.take a = 0 := by rw [← first.take]; simp [bag_apply]
    have k₁ : r₁.keep a = 0 := by rw [← first.keep]; simp [bag_apply, learnedFrom]
    have m₁ : r₁.make a = 1 := by rw [← first.make]; simp [bag_apply]
    have e₁ : a ∉ r₁.exhaust := by rw [first.exhaust]; simp
    have t₂ : r₂.take a = 1 := by rw [← second.take]; simp [bag_apply]
    have k₂ : r₂.keep a = 0 := by rw [← second.keep]; simp [bag_apply, learnedFrom]
    have m₂ : r₂.make a = 0 := by rw [← second.make]; simp [bag_apply]
    have e₂ : a ∉ r₂.exhaust := by rw [second.exhaust]; simp
    simp [Rule.atSpecies, Rule.id, t₁, k₁, m₁, e₁, t₂, k₂, m₂, e₂]

/-- **A region with infinitely many labels.** The commit saw that no number above `0` was there. Its
match by value is lost when any of them comes, and not when another `0` does. -/
theorem infinite_region :
    let sees : Commit ℕ ℕ := ⟨∅, ∅, ∅, [⟨fun n => decide (0 < n), ∅⟩]⟩
    (∀ k, sees.MatchesBag id (Finsupp.single 0 k)) ∧
      ∀ n, 0 < n → ¬ sees.MatchesBag id (Finsupp.single n 1) := by
  intro sees
  refine ⟨fun k => ⟨fun a => by simp [sees, bag_apply], fun q member a => ?_⟩,
    fun n positive there => ?_⟩
  · obtain rfl : q = ⟨fun n => decide (0 < n), ∅⟩ := by simpa [sees] using member
    rw [bag_apply]
    split_ifs with inRegion
    · rw [Finsupp.single_eq_of_ne (Nat.pos_iff_ne_zero.mp (of_decide_eq_true inRegion))]
      rfl
    · rfl
  · have := there.whole ⟨fun n => decide (0 < n), ∅⟩ (by simp [sees]) n
    rw [ite_eq_left (decide_eq_true positive), Finsupp.single_eq_same, bag_apply] at this
    exact absurd this (by simp)

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
