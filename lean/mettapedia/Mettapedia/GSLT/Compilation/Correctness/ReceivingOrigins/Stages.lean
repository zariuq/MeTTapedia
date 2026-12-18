module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Derivations
public import Mettapedia.CategoryTheory.IndLaxRelActions

/-!
# Receiving words along a route of stages

The route of CeTTa's `argument_partitions` theory `Renamed`, read from its declarations
(`Cases.argument_partitions_route`), packs `Pair` into the bag `Items` (stage `BagEntry`) and then
renames `A => Last`, `B => First` (stage `Renamed`). The renaming acts on every member, inside
`Tag(A)` too (`relabel`), and the receiving pool is sorted again, so positions move.

**The receiving placement is the stable sort.** The bag placement ranks the occurrences by their
keys, ties in source order (`bag_ranked`); it agrees with `StableOrder.plan` on every occurrence
(`placement_eq_plan`), so the theory of `StableOrder` applies to the receiving words.

**Positional carriage along two stages.** Translating a word stage by stage agrees with translating
it along the composite exactly when the intermediate order puts no pair that the last stage ties in
the reverse of source order (`StableOrder.compose_iff`). A later stage that keeps the members apart
ties no pair (`exact_of_injOn`): the route through `Reordered` composes (`reordered_route`). A stage
that ties a pair the first stage inverted makes the two routes differ on some word
(`fails_of_inversion`): identifying `A` and `B` after the bag ordered `B` after `A`
(`identify_fails_route`). This identification is an interpretation of the bag stage, not a
replacement written in the module.

**The route acting on derivations.** A stage map moves a carrying derivation: every word is
translated along the placement that sorts the mapped members, and every member is mapped
(`afterStage`); the result carries at the next stage (`Derivations.carries_move`). Along the
route `BagEntry → Renamed`, read as the chain `ℕ`, this is a functor (`routeAction`). Its graph
presents the derivations of the route's ind-object (`IndLaxRelActions.graphPresentation`): the
action of ind-morphisms composes exactly (`route_act_comp_iff`), and finitely many related pairs
are carried by one leg (`route_finite_support`). On `Expose(Pair(B,A))`, `Observe`'s word `[0,1,1]`
at `BagEntry` becomes `[1,0,1]` at `Renamed` (`observe_moves`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Stages

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (lexLe lexLe_refl lexLe_trans lexLe_antisymm
  lexLe_total)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.StableOrder

/-! ## Keys, linearly ordered -/

/-- Keys of members, ordered by `lexLe`. -/
def Key : Type := List ℕ

instance : LinearOrder Key where
  le a b := lexLe a b = true
  le_refl := lexLe_refl
  le_trans a b c := lexLe_trans a b c
  le_antisymm a b := lexLe_antisymm a b
  le_total a b := lexLe_total a b
  toDecidableLE a b := inferInstanceAs (Decidable (lexLe a b = true))

/-- A key function, read as linearly ordered keys. -/
def keyOf (key : ℕ → List ℕ) : ℕ → Key := key

theorem le_iff (a b : Key) : a ≤ b ↔ lexLe a b = true := Iff.rfl

/-! ## The receiving bag placement is the stable sort -/

/-- Insertion sort by keys ranks the occurrences by key, ties by their previous order. -/
theorem rank_insertion (key : ℕ → Key) {xs : List ℕ} (nd : xs.Nodup) :
    Ranked xs.toFinset key (number xs) (number (xs.insertionSort fun i j => key i ≤ key j)) := by
  let r : ℕ → ℕ → Prop := fun i j => key i ≤ key j
  have : Std.Total r := ⟨fun a b => le_total (key a) (key b)⟩
  have : IsTrans ℕ r := ⟨fun _ _ _ h g => le_trans h g⟩
  let ys := xs.insertionSort r
  have perm : ys.Perm xs := List.perm_insertionSort r xs
  have sorted : ys.Pairwise r := List.pairwise_insertionSort r xs
  have nd' : ys.Nodup := perm.nodup_iff.mpr nd
  have keep {a b : ℕ} (h : List.Sublist [a, b] xs) (le : key a ≤ key b) :
      number ys a < number ys b :=
    lt_of_sublist nd' (List.pair_sublist_insertionSort (r := r) le h)
  have compare {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (lt : key a < key b) :
      number ys a < number ys b := by
    rcases lt_trichotomy (number ys a) (number ys b) with h | h | h
    · exact h
    · have same := (number_dense nd').1 (List.mem_toFinset.mpr (perm.mem_iff.mpr ha))
        (List.mem_toFinset.mpr (perm.mem_iff.mpr hb)) h
      exact (lt.ne (congrArg key same)).elim
    · have wrong := sublist_of_lt (perm.mem_iff.mpr hb) (perm.mem_iff.mpr ha) h
      exact (lt.not_ge (sorted.forall_sublist wrong)).elim
  intro i hi j hj
  have a := List.mem_toFinset.mp hi
  have b := List.mem_toFinset.mp hj
  constructor
  · intro lt
    have le := sorted.forall_sublist (sublist_of_lt (perm.mem_iff.mpr a) (perm.mem_iff.mpr b) lt)
    rcases le.lt_or_eq with h | h
    · exact .inl h
    · refine .inr ⟨h, lt_of_not_ge ?_⟩
      intro back
      rcases back.lt_or_eq with rev | eq
      · exact lt.not_ge (keep (sublist_of_lt b a rev) h.ge).le
      · have same : j = i := (number_dense nd).1 hj hi eq
        exact (lt.ne (congrArg (number ys) same.symm))
  · rintro (lt | ⟨eq, lt⟩)
    · exact compare a b lt
    · exact keep (sublist_of_lt a b lt) eq.le

theorem bagOrder_eq (key : ℕ → List ℕ) (n : ℕ) :
    bagOrder key n = (List.range n).insertionSort fun i j => keyOf key i ≤ keyOf key j := by
  have h := sortBy_eq (fun i j => keyOf key i ≤ keyOf key j) (List.range n)
  unfold bagOrder
  rw [← h]
  rfl

/-- **The receiving bag placement ranks the occurrences by their keys**, ties in source order. -/
theorem bag_ranked (key : ℕ → List ℕ) (n : ℕ) :
    Ranked (Finset.range n) (keyOf key) id (placement .hashBag key n).position := by
  have positions_range : positions (Finset.range n) = List.range n := Finset.sort_range n
  have nd : (positions (Finset.range n)).Nodup := Finset.sort_nodup ..
  have r := rank_insertion (keyOf key) nd
  rw [show (positions (Finset.range n)).toFinset = Finset.range n by
    rw [positions_range]; ext k; simp] at r
  intro i hi j hj
  change (bagOrder key n).idxOf i < (bagOrder key n).idxOf j ↔ _
  rw [bagOrder_eq, ← positions_range]
  refine (r i hi j hj).trans ?_
  rw [number_original hi hj]
  rfl

theorem bag_dense (key : ℕ → List ℕ) (n : ℕ) :
    Dense (Finset.range n) (placement .hashBag key n).position := by
  have full := number_dense ((bagOrder_perm key n).nodup_iff.mpr List.nodup_range)
  rw [bagOrder_finset] at full
  exact full

/-- **The receiving bag placement is the stable placement** on every occurrence. -/
theorem placement_eq_plan (key : ℕ → List ℕ) (n : ℕ) :
    Set.EqOn (placement .hashBag key n).position (plan (Finset.range n) (keyOf key)).position
      ↑(Finset.range n) := by
  let lt : ℕ → ℕ → Prop := fun j i => keyOf key j < keyOf key i ∨
    keyOf key j = keyOf key i ∧ j < i
  have mine := bag_ranked key n
  have theirs := rank_initial (Finset.range n) (keyOf key)
  exact placements_agree lt (bag_dense key n) (plan_dense _ _)
    (fun i hi j hj => mine j hj i hi) (fun i hi j hj => theirs j hj i hi)

/-! ## Positional carriage along two stages -/

section Positional

variable {p : Pool} {first second : ℕ → Key}

/-- A later stage that keeps the first stage's members apart ties no pair. -/
theorem noInversion_of_injOn (inj : Set.InjOn second ↑((plan p first).pool p)) :
    NoInversion p first (second ∘ (plan p first).position) := by
  intro i hi j hj lt tie
  have same := inj (Finset.mem_coe.mpr ((plan p first).into hi))
    (Finset.mem_coe.mpr ((plan p first).into hj)) tie
  exact absurd ((plan_dense p first).1 hi hj same) (Nat.ne_of_lt lt)

/-- **Exact.** If the later stage keeps the members apart, translating any word stage by stage
is translating it along the composite. -/
theorem exact_of_injOn (inj : Set.InjOn second ↑((plan p first).pool p)) (closed : Bool)
    (fs : List Field) (ds : Word) :
    ((plan p first).translate .hashBag closed fs p ds).bind
        ((plan ((plan p first).pool p) second).translate .hashBag closed fs ((plan p first).pool p)) =
      (plan p (second ∘ (plan p first).position)).translate .hashBag closed fs p ds :=
  (compose_iff p first second).mpr (noInversion_of_injOn inj) closed fs ds

/-- **Failure.** If the later stage ties two occurrences that the first stage ordered against
their source order, some word is translated differently stage by stage and along the
composite. -/
theorem fails_of_inversion {i j : ℕ} (hi : i ∈ p) (hj : j ∈ p) (lt : i < j)
    (tie : second ((plan p first).position i) = second ((plan p first).position j))
    (reversed : first j < first i) :
    ¬ ∀ closed fs ds,
      ((plan p first).translate .hashBag closed fs p ds).bind
          ((plan ((plan p first).pool p) second).translate .hashBag closed fs
            ((plan p first).pool p)) =
        (plan p (second ∘ (plan p first).position)).translate .hashBag closed fs p ds := by
  intro h
  exact absurd ((compose_iff p first second).mp h i hi j hj lt tie) (not_le.mpr reversed)

end Positional

/-! ## The route of `Renamed` -/

/-- The receptions of the route to `BagEntry`: `Pair` packs into the bag `Items`; this agrees with
the declarations on every label of the module (`Cases.partitions_read`). -/
def bagEntry : Table := Cases.itemsTable

/-- The renaming of the route to `Renamed`, `A => Last`, `B => First`, applied to every member;
it agrees with the declarations on every label of the module (`Cases.partitions_read`). -/
def reorder : Pattern → Pattern := relabel Cases.reorderNames

/-- The receiving occurrence of `Expose(Pair(B,A))` at `BagEntry`. -/
def flipOccurrence : Occurrence := ofVariables Cases.itemsReception 0 [Cases.c "B", Cases.c "A"]

/-- The member at each receiving position of an occurrence. -/
def atPosition (T : Table) (o : Occurrence) (j : ℕ) : Pattern :=
  (o.members T).getD ((bagOrder (o.key T) (o.sizes T).sum).getD j 0) absent

/-- The keys after a later stage `σ`, on the receiving positions of the first. -/
def laterKeys (T : Table) (o : Occurrence) (σ : Pattern → Pattern) (j : ℕ) : Key :=
  ckey o.depth 0 (σ (atPosition T o j))

/-- A stage identifying `A` and `B`, as an interpretation of the bag stage. -/
def identifyAB : Pattern → Pattern :=
  relabel fun h => if h = "A" ∨ h = "B" then "K" else h

/-- **`Reordered` renames `A` and `B` everywhere**, inside other constructors too, leaves the
bag's constructor and unit alone, and presents a renamed collection again. -/
theorem reorder_read :
    bagEntry "Pair" = some Cases.itemsReception ∧
      reorder (Cases.tag (Cases.c "A")) = Cases.tag (Cases.c "Last") ∧
      reorder (Cases.c "B") = Cases.c "First" ∧
      reorder (.apply "Items" [.collection .hashBag [Cases.c "B", Cases.c "Unit"] none]) =
        .apply "Items" [.collection .hashBag [Cases.c "Unit", Cases.c "First"] none] := by
  decide +kernel

theorem flip_pool : (Finset.range (flipOccurrence.sizes bagEntry).sum) = Finset.range 2 := by
  decide +kernel

/-- **Exact control.** `Reordered` keeps the members apart; the receiving word of `Observe` on
`Expose(Pair(B,A))` moves from `[0,1,1]` to `[1,0,1]`. -/
theorem reordered_exact :
    flipOccurrence.word bagEntry = [0, 1, 1] ∧
      keyedWord .hashBag 0 ((flipOccurrence.members bagEntry).map reorder) [1, 1]
        ReceivingWords.binary = [1, 0, 1] ∧
      Set.InjOn (laterKeys bagEntry flipOccurrence reorder) ↑(Finset.range 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    first | rfl | exact absurd h (by decide +kernel)

theorem flip_plan_pool :
    (plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).pool (Finset.range 2) =
      Finset.range 2 := by
  have image := (plan_dense (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).2
  rw [Finset.card_range] at image
  change (Finset.range 2).image _ ∪ ∅ = _
  rw [Finset.union_empty, image]

/-- **The route through `Reordered` composes**: translating any word stage by stage is translating
it along the composite. -/
theorem reordered_route (closed : Bool) (fs : List Field) (ds : Word) :
    ((plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).translate .hashBag closed fs
        (Finset.range 2) ds).bind
      ((plan ((plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).pool
          (Finset.range 2)) (laterKeys bagEntry flipOccurrence reorder)).translate .hashBag
        closed fs ((plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).pool
          (Finset.range 2))) =
    (plan (Finset.range 2) (laterKeys bagEntry flipOccurrence reorder ∘
      (plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).position)).translate
        .hashBag closed fs (Finset.range 2) ds := by
  refine exact_of_injOn ?_ closed fs ds
  rw [flip_plan_pool]
  exact reordered_exact.2.2

/-- **Failure control.** The bag puts `B` (occurrence `0`) after `A` (occurrence `1`); a stage
identifying `A` and `B` ties them. -/
theorem identify_fails :
    keyOf (flipOccurrence.key bagEntry) 1 < keyOf (flipOccurrence.key bagEntry) 0 ∧
      ∀ i j, laterKeys bagEntry flipOccurrence identifyAB i =
        laterKeys bagEntry flipOccurrence identifyAB j ∨ 2 ≤ max i j := by
  refine ⟨?_, fun i j => ?_⟩
  · change lexLe _ _ = true ∧ ¬ lexLe _ _ = true
    decide +kernel
  · by_cases h : 2 ≤ max i j
    · exact .inr h
    · left
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide +kernel

/-- **Some word is translated differently stage by stage and along the composite.** -/
theorem identify_fails_route :
    ¬ ∀ closed fs ds,
      ((plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).translate .hashBag closed fs
          (Finset.range 2) ds).bind
        ((plan ((plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).pool
            (Finset.range 2)) (laterKeys bagEntry flipOccurrence identifyAB)).translate .hashBag
          closed fs ((plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).pool
            (Finset.range 2))) =
      (plan (Finset.range 2) (laterKeys bagEntry flipOccurrence identifyAB ∘
        (plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).position)).translate
          .hashBag closed fs (Finset.range 2) ds := by
  obtain ⟨reversed, tie⟩ := identify_fails
  have dense := plan_dense (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))
  have bound (i : ℕ) (hi : i ∈ Finset.range 2) :
      (plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).position i < 2 := by
    have := Finset.mem_image_of_mem
      (plan (Finset.range 2) (keyOf (flipOccurrence.key bagEntry))).position hi
    rw [dense.2, Finset.card_range] at this
    exact Finset.mem_range.mp this
  refine fails_of_inversion (i := 0) (j := 1) (by simp) (by simp) (by decide) ?_ reversed
  rcases tie _ _ with h | h
  · exact h
  · have := bound 0 (by simp)
    have := bound 1 (by simp)
    omega

/-! ## A bag read as a set -/

/-- **A bag interpreted as a set.** Reading `BagACURich`'s bag as `SetACIURich`'s set identifies
equal members, so the two positions of `Use(P(A,A))` meet at one: the placement sending both to
`0`. Along it the bag word of `Flip`, `[1,0,1]`, translates to `[2,1]`, the set word computed from
the set's own declarations, which gives `A` to both fields (`Packing.shared_image`). -/
theorem bag_to_set :
    ruleWordAt Cases.bag (Cases.bagRule "Flip") (Cases.use (Cases.p (Cases.c "A") (Cases.c "A")))
        [] = some [1, 0, 1] ∧
      ruleWordAt Cases.sets (Cases.setsRule "Flip")
        (Cases.use (Cases.p (Cases.c "A") (Cases.c "A"))) [] = some [2, 1] ∧
      (Placement.mk (fun _ => 0) ∅).translate .hashSet true [.group, .group] {0, 1} [1, 0, 1] =
        some [2, 1] ∧
      Packing.receives .hashSet [.group, .group] {0} [2, 1] = some [{0}, {0}] :=
  ⟨by decide +kernel, by decide +kernel, Packing.shared_image.2.2.2.1,
    Packing.shared_image.2.2.2.2.2⟩

/-! ## The route acting on derivations -/

/-- **A carrying derivation of a bag** below `depth` binders: a pool of `size` positions, its
members, and a derivation that carries them. -/
structure Evidence where
  depth : ℕ
  size : ℕ
  val : ℕ → Pattern
  tree : Derivations.Tree Pattern
  carried : Derivations.carries .hashBag val (Finset.range size) tree = true

/-- The keys after a stage that maps members by `σ`, at the bag's binder depth. -/
def stageKey (σ : Pattern → Pattern) (x : Evidence) (k : ℕ) : List ℕ :=
  ckey x.depth 0 (σ (x.val k))

/-- **A stage keeps the binder order.** Below two binders the outer variable (index `1`)
precedes the inner one (index `0`); keyed as if closed, the order would be reversed. -/
theorem binder_order :
    lexLe (ckey 2 0 (.bvar 1)) (ckey 2 0 (.bvar 0)) = true ∧
      lexLe (ckey 2 0 (.bvar 0)) (ckey 2 0 (.bvar 1)) = false ∧
      lexLe (ckey 0 0 (.bvar 0)) (ckey 0 0 (.bvar 1)) = true := by
  decide +kernel

theorem stage_fits (σ : Pattern → Pattern) (x : Evidence) :
    (placement .hashBag (stageKey σ x) x.size).Fits .hashBag true (Finset.range x.size) := by
  have := (Reindex.bag_order (closed := true) (bagOrder (stageKey σ x) x.size)
    ((bagOrder_perm (stageKey σ x) x.size).nodup_iff.mpr List.nodup_range)).2
  rw [bagOrder_finset] at this
  exact this

theorem stage_pool (σ : Pattern → Pattern) (x : Evidence) :
    (placement .hashBag (stageKey σ x) x.size).pool (Finset.range x.size) =
      Finset.range x.size := by
  change (Finset.range x.size).image (bagOrder (stageKey σ x) x.size).idxOf ∪ ∅ = _
  rw [Finset.union_empty, ranks_image]

/-- **A stage map moves a carrying derivation**: members mapped by `σ` and sorted again, words
translated along the sorting placement. -/
def afterStage (σ : Pattern → Pattern) (x : Evidence) : Evidence where
  depth := x.depth
  size := x.size
  val j := σ (x.val ((bagOrder (stageKey σ x) x.size).getD j 0))
  tree := Derivations.move .hashBag (placement .hashBag (stageKey σ x) x.size) σ
    (Finset.range x.size) x.tree
  carried := by
    have moved := Derivations.carries_move .hashBag (by decide)
      (placement .hashBag (stageKey σ x) x.size) σ x.val
      (fun j => σ (x.val ((bagOrder (stageKey σ x) x.size).getD j 0))) x.tree
      (Finset.range x.size) (stage_fits σ x) (fun i hi => by
        have mem : i ∈ bagOrder (stageKey σ x) x.size := by
          rw [(bagOrder_perm _ _).mem_iff, List.mem_range]
          exact Finset.mem_range.mp hi
        change σ (x.val ((bagOrder (stageKey σ x) x.size).getD
          ((bagOrder (stageKey σ x) x.size).idxOf i) 0)) = σ (x.val i)
        rw [at_rank mem]) x.carried
    rw [stage_pool] at moved
    exact moved

/-- **The route `BagEntry → Renamed` as a functor on the chain of its stages**: stage `0` is
`BagEntry`, every later stage is `Renamed`. -/
def routeAction (σ : Pattern → Pattern) : ℕ ⥤ Type where
  obj _ := Evidence
  map {i j} _ := TypeCat.ofHom fun x => if i = 0 ∧ 0 < j then afterStage σ x else x
  map_id i := by
    ext x
    simp
  map_comp {i j k} f g := by
    ext x
    have hij := leOfHom f
    have hjk := leOfHom g
    change (if i = 0 ∧ 0 < k then afterStage σ x else x) =
      (if j = 0 ∧ 0 < k then afterStage σ (if i = 0 ∧ 0 < j then afterStage σ x else x)
        else (if i = 0 ∧ 0 < j then afterStage σ x else x))
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi
        subst hj
        simp
      · have pos : 0 < j := Nat.pos_of_ne_zero hj
        simp [hi, hj, pos, show 0 < k by omega]
    · simp [hi, show j ≠ 0 by omega]

/-- The chain of stages as an ind-diagram: its value is the ind-object of the route. -/
def routeDiagram : Mettapedia.CategoryTheory.IndDiagram ℕ where
  I := ℕ
  F := 𝟭 ℕ

/-- The derivations of the route's ind-object. -/
abbrev routePresentation (σ : Pattern → Pattern) :=
  Mettapedia.CategoryTheory.LaxRelFunctor.graphPresentation (routeAction σ)
    routeDiagram

/-- **The action of ind-morphisms on the route's derivations composes exactly.** -/
theorem route_act_comp_iff (σ : Pattern → Pattern)
    {f g : routeDiagram.value ⟶ routeDiagram.value} (p r : (routePresentation σ).Evidence) :
    Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act (routePresentation σ)
        (routePresentation σ) (f ≫ g) p r ↔
      ∃ q, Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act (routePresentation σ)
          (routePresentation σ) f p q ∧
        Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act (routePresentation σ)
          (routePresentation σ) g q r :=
  Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.act_comp_iff _ _ _
    (Mettapedia.CategoryTheory.LaxRelFunctor.graphPresentation_cocartesian _ _)
    (Mettapedia.CategoryTheory.LaxRelFunctor.graphPresentation_cocartesian _ _)
    (fun _ _ _ a b _ _ x z h => ⟨(routeAction σ).map a x, rfl, by
      change (routeAction σ).map (a ≫ b) x = z at h
      rw [Functor.map_comp] at h
      exact h⟩) p r

/-- **One common refinement for finite evidence**: finitely many pairs related by an ind-morphism
of the route are carried by one leg between two stages. -/
theorem route_finite_support (σ : Pattern → Pattern) (f : routeDiagram.value ⟶ routeDiagram.value)
    (pairs : List ((routePresentation σ).Evidence × (routePresentation σ).Evidence))
    (h : ∀ pq ∈ pairs, Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Act
      (routePresentation σ) (routePresentation σ) f pq.1 pq.2) :
    ∃ (i j : ℕ) (a : routeDiagram.F.obj i ⟶ routeDiagram.F.obj j),
      Mettapedia.CategoryTheory.IndDiagram.Represents f i j a ∧
        ∀ pq ∈ pairs, ∃ (x z : Evidence),
          (routePresentation σ).ι i x = pq.1 ∧ (routePresentation σ).ι j z = pq.2 ∧
            (routeAction σ).map a x = z :=
  Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.finite_support _ _
    (Mettapedia.CategoryTheory.LaxRelFunctor.graphPresentation_cocartesian _ _) f
    pairs h

/-! ## `Observe` along the route -/

/-- The pool `A, B` of `Expose(Pair(B,A))` at `BagEntry`. -/
def observeVal (k : ℕ) : Pattern := [Cases.c "A", Cases.c "B"].getD k absent

/-- `Observe`'s derivation: `B` to `x`, `A` to `y`. -/
def observeTree (word : Word) : Derivations.Tree Pattern :=
  .step ReceivingWords.binary [{Cases.c "B"}, {Cases.c "A"}] word [] []

theorem observe_carries :
    Derivations.carries .hashBag observeVal (Finset.range 2) (observeTree [0, 1, 1]) = true := by
  rw [observeTree, Derivations.carries_binary]
  refine ⟨{1}, by decide, ?_, by decide, by simp [Derivations.carriesAll]⟩
  simp only [groupWord, positions, Finset.sort_range]
  decide

def observeEvidence : Evidence := ⟨0, 2, observeVal, observeTree [0, 1, 1], observe_carries⟩

/-- The pool `First, Last` at `Renamed`. -/
def renamedVal (k : ℕ) : Pattern := [Cases.c "First", Cases.c "Last"].getD k absent

def renamedTree (word : Word) : Derivations.Tree Pattern :=
  .step ReceivingWords.binary [{Cases.c "First"}, {Cases.c "Last"}] word [] []

theorem renamed_carries :
    Derivations.carries .hashBag renamedVal (Finset.range 2) (renamedTree [1, 0, 1]) = true := by
  rw [renamedTree, Derivations.carries_binary]
  refine ⟨{0}, by decide, ?_, by decide, by simp [Derivations.carriesAll]⟩
  simp only [groupWord, positions, Finset.sort_range]
  decide

theorem renamed_distinct : Set.InjOn renamedVal ↑(Finset.range 2) := by
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- **`Observe` moves along the route.** At `BagEntry` its word is `[0,1,1]`; the stage `Renamed`
sorts `First` before `Last`, and the moved derivation, which carries there, has the word
`[1,0,1]`: the only word that carries `First` to `x` and `Last` to `y`. -/
theorem observe_moves :
    (afterStage reorder observeEvidence).val 0 = Cases.c "First" ∧
      (afterStage reorder observeEvidence).val 1 = Cases.c "Last" ∧
      (afterStage reorder observeEvidence).tree = renamedTree [1, 0, 1] := by
  have v0 : (afterStage reorder observeEvidence).val 0 = Cases.c "First" := by decide +kernel
  have v1 : (afterStage reorder observeEvidence).val 1 = Cases.c "Last" := by decide +kernel
  refine ⟨v0, v1, ?_⟩
  have vals : Set.EqOn (afterStage reorder observeEvidence).val renamedVal ↑(Finset.range 2) := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact v0
    · exact v1
  have relabelled : Derivations.carries .hashBag renamedVal (Finset.range 2)
      (afterStage reorder observeEvidence).tree = true := by
    rw [← Derivations.carries_congr .hashBag _ _ _ _ vals]
    exact (afterStage reorder observeEvidence).carried
  have erased :
      (renamedTree [1, 0, 1]).erase = (afterStage reorder observeEvidence).tree.erase := by
    simp only [afterStage, observeEvidence, observeTree, renamedTree, Derivations.move,
      Derivations.moveAll, Derivations.Tree.erase_step, List.map_nil, List.map_cons,
      Derivations.Tree.step.injEq, and_true, true_and]
    decide +kernel
  exact (Derivations.carries_unique .hashBag renamedVal _ _ _ renamed_distinct renamed_carries
    relabelled erased).symm

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Stages
