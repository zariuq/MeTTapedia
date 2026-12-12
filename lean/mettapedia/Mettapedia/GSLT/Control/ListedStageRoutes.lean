module

public import Mettapedia.GSLT.Control.FilteredPathSearch
public import Mettapedia.GSLT.Scope.DisparitySearch
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-! # Common-stage probes from a listing of arrows

For effectively named stages, a finite word of arrow indices can be read
as a composable route. If such words present every arrow, dovetailing two
words lists every cospan, and hence supplies the cofinal probes used by
filtered search. A sequence also supplies probes by starting at the larger
of the two endpoint ranks and advancing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ListedStageRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open FilteredEvaluationSearch (Probe Cofinal naturalStages probeSearch)
open IndexedOperational IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Scope.DisparitySearch
  (diagonal exists_diagonal_eq listOfRank exists_listOfRank_eq)

universe u

structure StageArrow (J : Type u) [SmallCategory J] where
  source : J
  target : J
  arrow : source ⟶ target

variable {J : Type u} [SmallCategory J] [DecidableEq J]

def readRoute (arrows : Nat → Option (StageArrow J)) :
    (start : J) → List Nat → Option (Σ finish : J, start ⟶ finish)
  | start, [] => some ⟨start, 𝟙 start⟩
  | start, head :: tail =>
    match arrows head with
    | none => none
    | some next =>
      if same : start = next.source then
        (readRoute arrows next.target tail).map fun ⟨finish, rest⟩ =>
          ⟨finish, eqToHom same ≫ next.arrow ≫ rest⟩
      else none

/-- Concatenating represented routes represents their composite. -/
theorem readRoute_append {arrows : Nat → Option (StageArrow J)} {source middle target : J}
    {first second : List Nat} {f : source ⟶ middle} {g : middle ⟶ target}
    (firstReads : readRoute arrows source first = some ⟨middle, f⟩)
    (secondReads : readRoute arrows middle second = some ⟨target, g⟩) :
    readRoute arrows source (first ++ second) = some ⟨target, f ≫ g⟩ := by
  induction first generalizing source middle with
  | nil =>
      have boundary : (⟨source, 𝟙 source⟩ : Σ finish : J, source ⟶ finish) = ⟨middle, f⟩ :=
        Option.some.inj firstReads
      cases boundary
      simpa using secondReads
  | cons index tail ih =>
      cases stated : arrows index with
      | none => simp [readRoute, stated] at firstReads
      | some step =>
        by_cases startsHere : source = step.source
        · subst source
          cases tailReads : readRoute arrows step.target tail with
          | none => simp [readRoute, stated, tailReads] at firstReads
          | some route =>
            obtain ⟨finish, rest⟩ := route
            have boundary : (⟨finish, step.arrow ≫ rest⟩ : Σ b : J, step.source ⟶ b) = ⟨middle, f⟩ :=
              Option.some.inj (by simpa [readRoute, stated, tailReads] using firstReads)
            cases boundary
            have continued := ih tailReads secondReads
            simp [readRoute, stated, continued, Category.assoc]
        · simp [readRoute, stated, startsHere] at firstReads

/-- The primitive arrows supplied at individual indices. -/
def listed (arrows : Nat → Option (StageArrow J)) : MorphismProperty J :=
  fun source target f => ∃ index, arrows index = some ⟨source, target, f⟩

theorem listed_reads {arrows : Nat → Option (StageArrow J)} {source target : J}
    {f : source ⟶ target} (supplied : listed arrows f) :
    ∃ word, readRoute arrows source word = some ⟨target, f⟩ := by
  obtain ⟨index, atIndex⟩ := supplied
  exact ⟨[index], by simp [readRoute, atIndex]⟩

theorem generated_reads {arrows : Nat → Option (StageArrow J)} {source target : J}
    {f : source ⟶ target} (generated : (listed arrows).multiplicativeClosure f) :
    ∃ word, readRoute arrows source word = some ⟨target, f⟩ := by
  induction generated with
  | of _ supplied => exact listed_reads supplied
  | id stage => exact ⟨[], rfl⟩
  | comp_of _ _ _ supplied previous =>
      obtain ⟨first, firstReads⟩ := previous
      obtain ⟨second, secondReads⟩ := listed_reads supplied
      exact ⟨first ++ second, readRoute_append firstReads secondReads⟩

theorem readRoute_generated {arrows : Nat → Option (StageArrow J)} {source target : J}
    {word : List Nat} {f : source ⟶ target}
    (reads : readRoute arrows source word = some ⟨target, f⟩) :
    (listed arrows).multiplicativeClosure f := by
  induction word generalizing source with
  | nil =>
      have boundary : (⟨source, 𝟙 source⟩ : Σ finish : J, source ⟶ finish) = ⟨target, f⟩ :=
        Option.some.inj reads
      cases boundary
      exact .id _
  | cons index tail ih =>
      cases stated : arrows index with
      | none => simp [readRoute, stated] at reads
      | some step =>
        by_cases startsHere : source = step.source
        · subst source
          cases tailReads : readRoute arrows step.target tail with
          | none => simp [readRoute, stated, tailReads] at reads
          | some route =>
            obtain ⟨finish, rest⟩ := route
            have boundary : (⟨finish, step.arrow ≫ rest⟩ : Σ b : J, step.source ⟶ b) = ⟨target, f⟩ :=
              Option.some.inj (by simpa [readRoute, stated, tailReads] using reads)
            cases boundary
            exact (listed arrows).multiplicativeClosure.comp_mem _ _
              (.of _ ⟨index, by cases step; exact stated⟩) (ih tailReads)
        · simp [readRoute, stated, startsHere] at reads

/-- Reading a word realizes exactly the morphisms generated by the listing. -/
theorem reads_iff_generated {arrows : Nat → Option (StageArrow J)} {source target : J}
    {f : source ⟶ target} :
    (∃ word, readRoute arrows source word = some ⟨target, f⟩) ↔
      (listed arrows).multiplicativeClosure f :=
  ⟨fun ⟨_, reads⟩ => readRoute_generated reads, generated_reads⟩

def routeProbes (arrows : Nat → Option (StageArrow J)) (left right : J)
    (rank : Nat) : Option (Probe left right) :=
  let (first, second) := diagonal rank
  match readRoute arrows left (listOfRank first), readRoute arrows right (listOfRank second) with
  | some ⟨a, f⟩, some ⟨b, g⟩ =>
    if same : b = a then some ⟨a, f, g ≫ eqToHom same⟩ else none
  | _, _ => none

/-- Every cospan with represented legs occurs at a finite probe rank. -/
theorem routeProbes_lists {arrows : Nat → Option (StageArrow J)} {left right : J}
    (probe : Probe left right) {first second : List Nat}
    (firstReads : readRoute arrows left first = some ⟨probe.stage, probe.first⟩)
    (secondReads : readRoute arrows right second = some ⟨probe.stage, probe.second⟩) :
    ∃ rank, routeProbes arrows left right rank = some probe := by
  obtain ⟨i, firstRank⟩ := exists_listOfRank_eq first
  obtain ⟨j, secondRank⟩ := exists_listOfRank_eq second
  obtain ⟨rank, pairAt⟩ := exists_diagonal_eq i j
  refine ⟨rank, ?_⟩
  unfold routeProbes
  rw [pairAt]
  simp [firstRank, secondRank, firstReads, secondReads]

def Presents (arrows : Nat → Option (StageArrow J)) : Prop :=
  ∀ {source target : J} (f : source ⟶ target),
    ∃ word, readRoute arrows source word = some ⟨target, f⟩

theorem routeProbes_cofinal {arrows : Nat → Option (StageArrow J)} (presents : Presents arrows)
    (left right : J) : Cofinal (routeProbes arrows left right) := by
  intro probe
  obtain ⟨first, firstReads⟩ := presents probe.first
  obtain ⟨second, secondReads⟩ := presents probe.second
  obtain ⟨rank, listed⟩ := routeProbes_lists probe firstReads secondReads
  exact ⟨rank, probe, listed, 𝟙 probe.stage, by simp, by simp⟩

theorem routeProbes_cofinal_of_generates {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {source target : J} (f : source ⟶ target),
      (listed arrows).multiplicativeClosure f) (left right : J) :
    Cofinal (routeProbes arrows left right) :=
  routeProbes_cofinal (fun f => generated_reads (generates f)) left right

/-- Searching listed cospans finds exactly the positive paths in the filtered
colimit of the presented diagram. -/
theorem generated_search [IsFilteredOrEmpty J]
    (diagram : J ⥤ PathTheory.{u}) {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {source target : J} (f : source ⟶ target), (listed arrows).multiplicativeClosure f)
    {i j : J}
    (test : ∀ k, (diagram.obj k).theory.Term → (diagram.obj k).theory.Term → Nat → Bool)
    (exactAt : ∀ k a b, (diagram.obj k).theory.closure.Step a b ↔ ∃ n, test k a b n = true)
    (x : (diagram.obj i).theory.Term) (y : (diagram.obj j).theory.Term) :
    Reduction (diagram ⋙ PathTheory.closure) (inject (diagram ⋙ PathTheory.closure) i x)
        (inject (diagram ⋙ PathTheory.closure) j y) ↔
      ∃ n, ∀ b ≥ n, probeSearch (diagram ⋙ PathTheory.closure) (routeProbes arrows i j) test x y b = true :=
  FilteredPathSearch.cofinal_search diagram (routeProbes arrows i j)
    (routeProbes_cofinal_of_generates generates i j) test exactAt x y

def sequenceProbes (left right offset : Nat) : Option (Probe left right) :=
  naturalStages left right (max left right + offset)

theorem sequenceProbes_cofinal (left right : Nat) : Cofinal (sequenceProbes left right) := by
  intro probe
  have onLeft : left ≤ probe.stage := leOfHom probe.first
  have onRight : right ≤ probe.stage := leOfHom probe.second
  refine ⟨probe.stage - max left right, probe, ?_, 𝟙 probe.stage, by simp, by simp⟩
  unfold sequenceProbes
  rw [Nat.add_sub_of_le (max_le onLeft onRight)]
  simp only [naturalStages, onLeft, onRight, and_self, dite_true]
  cases probe
  congr

namespace Examples

def successive (n : Nat) : Option (StageArrow Nat) :=
  some ⟨n, n + 1, homOfLE (Nat.le_succ n)⟩

theorem read_two_links :
    readRoute successive 0 [0, 1] = some ⟨2, homOfLE (by decide : 0 ≤ 2)⟩ := by
  simp [readRoute, successive]

theorem wrong_first_link :
    readRoute successive 0 [1, 0] = none := rfl

end Examples

#print axioms readRoute_append
#print axioms reads_iff_generated
#print axioms routeProbes_cofinal
#print axioms generated_search
#print axioms sequenceProbes_cofinal

end Mettapedia.GSLT.Control.ListedStageRoutes
