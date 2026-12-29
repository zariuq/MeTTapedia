module

public import Mettapedia.GSLT.Dynamics.RuleChange.Together
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Data.Set.Finite.Basic

/-!
# Which classes of changes are well-behaved?

The theories over the same rules, with the changes between them, are a category (`Theories`): to change nothing is a
change, and two changes one after the other are one. Whoever decides which changes may be made picks out a class of
them. Two things make such a class good to live with.

* **One after the other.** With two changes the whole belongs to the class, too. Then the class is a category itself, a
  part of the category of all changes, and however many allowed changes follow each other, the whole is an allowed one.
  In Mathlib: `MorphismProperty.IsMultiplicative`, and `WideSubcategory`.
* **At once.** Two changes of the same version that were looked at separately can be made together (`Change.both`).

| the class | one after the other | at once |
|---|---|---|
| `Lists L M`: only rules from the list `L` come, and only rules from the list `M` go | yes | yes, `lists_both` |
| `Preserves Φ`: a promise `Φ` that held for the old version holds for the new one | yes | no, `Twins.not_at_once` |
| `MakesUp`: for each removed rule there is a run of the new theory | yes | no, `Twins.not_at_once` |
| `AddsAtMostOne`: a small change | no, `small_changes_add_up` | no, `small_changes_add_up_at_once` |

**Lists.** Many classes are of this kind. No rule goes, or none comes: one of the lists is empty. The judge stays: its
rules are not on the list of those that may go. And every check that looks at one rule at a time is a list, the list of
the rules that pass it (`keeps_iff_list`, `lowers_iff_list`).

**Nothing else can be checked separately.** Take a class of changes that contains with each change all its parts, and
with two changes both of them together. On finite changes it is given by two lists (`separate_iff_lists`), and only on
these (`separate_needs_finite`).

**Promises.** Whatever the promise is, if each change is checked at the version that is in force when it is made, then
all of them in a row keep it. So one can always go step by step, as long as every step is checked. At once is for
lists. And "it is only a small change" is no check at all.

A promise is here a statement about the theory alone, for instance that its rules keep an invariant. Whether the state
in which a change finds the system is one that the new theory can live with is another question
(`Controls.safe_before_and_after_but_not_across`).
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v w

/-- **The theories over the rules `Rule`**, as the objects of the category whose arrows are the changes. -/
structure Theories (Rule : Type u) where
  rules : Set Rule

namespace Theories

variable {Rule : Type u}

instance : Category (Theories Rule) where
  Hom A B := Change A.rules B.rules
  id A := .same A.rules
  comp c d := c.andThen d
  id_comp c := c.same_andThen
  comp_id c := c.andThen_same
  assoc c d e := c.andThen_assoc d e

variable {L M : Set Rule} {A B C : Theories Rule}

/-! ## Two lists -/

variable (L M) in
/-- **A class given by two lists**: only rules from `L` come, and only rules from `M` go. -/
def Lists : MorphismProperty (Theories Rule) := fun _ _ c => Change.added c ⊆ L ∧ Change.removed c ⊆ M

instance : (Lists L M).IsMultiplicative where
  id_mem A := by
    constructor <;> rintro r ⟨inA, notInA⟩ <;> exact (notInA inA).elim
  comp_mem c d first second := by
    constructor
    · exact (Change.added_andThen c d).subset.trans
        (Set.union_subset second.1 (Set.inter_subset_left.trans first.1))
    · exact (Change.removed_andThen c d).subset.trans
        (Set.union_subset first.2 (Set.inter_subset_right.trans second.2))

/-- **At once**: both changes together are allowed if each of them is. -/
theorem lists_both {A B C : Set Rule} (c : Change A B) (d : Change A C)
    (first : c.added ⊆ L ∧ c.removed ⊆ M) (second : d.added ⊆ L ∧ d.removed ⊆ M) :
    (c.both d).added ⊆ L ∧ (c.both d).removed ⊆ M := by
  rw [Change.added_both, Change.removed_both]
  exact ⟨Set.union_subset first.1 second.1, Set.union_subset first.2 second.2⟩

/-- To take a change back the lists change places. -/
theorem lists_undo {A B : Set Rule} (c : Change A B) :
    (c.added ⊆ L ∧ c.removed ⊆ M) ↔ c.undo.added ⊆ M ∧ c.undo.removed ⊆ L := and_comm

section Checks

variable {State : Type v} {fires : Book Rule State} {I P : State → Prop} {N : Set Rule}

/-- "The added rules keep `I`" is a list. -/
theorem keeps_iff_list : fires.Keeps N I ↔ N ⊆ {r | fires.Keeps {r} I} :=
  ⟨fun keeps r isNew _ same => (Set.mem_singleton_iff.mp same) ▸ keeps r isNew, fun all r isNew => all isNew r rfl⟩

/-- "The added rules lower the measure" is a list. -/
theorem lowers_iff_list {W : Type w} [Preorder W] {μ : State → W} :
    fires.Lowers N I P μ ↔ N ⊆ {r | fires.Lowers {r} I P μ} :=
  ⟨fun lowers r isNew _ same => (Set.mem_singleton_iff.mp same) ▸ lowers r isNew, fun all r isNew => all isNew r rfl⟩

end Checks

/-- **Nothing but lists can be checked separately.** `may N R` says that one may add the rules `N` and remove the rules
`R`. One may change nothing; with a change one may make each part of it; and with two changes both together. Then, for
finite changes, one may add what may be added alone, and remove what may be removed alone. -/
theorem separate_iff_lists {may : Set Rule → Set Rule → Prop} (nothing : may ∅ ∅)
    (parts : ∀ N R N' R', may N R → N' ⊆ N → R' ⊆ R → may N' R')
    (both : ∀ N R N' R', may N R → may N' R' → may (N ∪ N') (R ∪ R')) {N R : Set Rule} (few : N.Finite)
    (few' : R.Finite) : may N R ↔ N ⊆ {r | may {r} ∅} ∧ R ⊆ {r | may ∅ {r}} := by
  constructor
  · exact fun allowed =>
      ⟨fun r comes => parts N R _ _ allowed (Set.singleton_subset_iff.mpr comes) (Set.empty_subset R),
        fun r goes => parts N R _ _ allowed (Set.empty_subset N) (Set.singleton_subset_iff.mpr goes)⟩
  · rintro ⟨comes, goes⟩
    have add : may N ∅ := by
      induction N, few using Set.Finite.induction_on with
      | empty => exact nothing
      | insert _ _ ih =>
          have := both _ _ _ _ (comes (Set.mem_insert _ _)) (ih fun r there => comes (Set.mem_insert_of_mem _ there))
          rwa [Set.singleton_union, Set.union_empty] at this
    have remove : may ∅ R := by
      induction R, few' using Set.Finite.induction_on with
      | empty => exact nothing
      | insert _ _ ih =>
          have := both _ _ _ _ (goes (Set.mem_insert _ _)) (ih fun r there => goes (Set.mem_insert_of_mem _ there))
          rwa [Set.singleton_union, Set.union_empty] at this
    simpa using both _ _ _ _ add remove

/-- **Only for finite changes.** That a change is finite can be checked separately, too: it meets all that is asked
for in `separate_iff_lists`. Each single rule may be added, but not all of them. -/
theorem separate_needs_finite : ∃ may : Set ℕ → Set ℕ → Prop, may ∅ ∅ ∧
    (∀ N R N' R', may N R → N' ⊆ N → R' ⊆ R → may N' R') ∧
      (∀ N R N' R', may N R → may N' R' → may (N ∪ N') (R ∪ R')) ∧
        ¬ (may Set.univ ∅ ↔ Set.univ ⊆ {r | may {r} ∅} ∧ ∅ ⊆ {r | may ∅ {r}}) := by
  refine ⟨fun N R => N.Finite ∧ R.Finite, ⟨Set.finite_empty, Set.finite_empty⟩,
    fun N R N' R' allowed fewer fewer' => ⟨allowed.1.subset fewer, allowed.2.subset fewer'⟩,
    fun N R N' R' first second => ⟨first.1.union second.1, first.2.union second.2⟩, fun same => ?_⟩
  exact Set.infinite_univ (same.mpr ⟨fun r _ => ⟨Set.finite_singleton r, Set.finite_empty⟩, Set.empty_subset _⟩).1

/-! ## Promises -/

/-- **The changes that keep a promise**: if it holds for the old theory, it does for the new one. -/
def Preserves (Φ : Set Rule → Prop) : MorphismProperty (Theories Rule) := fun A B _ => Φ A.rules → Φ B.rules

instance (Φ : Set Rule → Prop) : (Preserves Φ).IsMultiplicative where
  id_mem _ := id
  comp_mem _ _ first second := second ∘ first

variable {State : Type v} (fires : Book Rule State)

/-- **The changes that make up for what they remove**: for each firing of a removed rule there is a run of the new
theory. These are the ones that keep all that can happen (`Book.can_kept_iff`). -/
def MakesUp : MorphismProperty (Theories Rule) := fun _ B c =>
  ∀ r ∈ Change.removed c, ∀ s t, fires r s t → fires.Reach B.rules s t

instance : (MakesUp fires).IsMultiplicative where
  id_mem _ := fun _ goes => (goes.2 goes.1).elim
  comp_mem c d first second := Book.replaced_andThen c d first second

/-! ## Small changes -/

/-- At most one rule is added. -/
def AddsAtMostOne : MorphismProperty (Theories Rule) := fun _ _ c => (Change.added c).Subsingleton

/-- **Small changes add up.** Two changes that add one rule each add two, one after the other. -/
theorem small_changes_add_up : ¬ (AddsAtMostOne (Rule := Bool)).IsStableUnderComposition := by
  intro stable
  let c : (⟨∅⟩ : Theories Bool) ⟶ ⟨{true}⟩ := Change.keepAll ∅ {true}
  let d : (⟨{true}⟩ : Theories Bool) ⟶ ⟨{true, false}⟩ := Change.keepAll {true} {true, false}
  have second : ∀ r ∈ Change.added d, r = false := by
    rintro (_ | _) ⟨_, notOld⟩
    · rfl
    · exact (notOld ⟨rfl, .inl rfl⟩).elim
  have both : (Change.added (Change.andThen c d)).Subsingleton := stable.comp_mem c d
    (by rintro r ⟨rfl, -⟩ r' ⟨rfl, -⟩; rfl) (fun r isNew r' isNew' => (second r isNew).trans (second r' isNew').symm)
  have : true = false := both (by simp [Change.added, Change.andThen, c, d, Change.keepAll])
    (by simp [Change.added, Change.andThen, c, d, Change.keepAll])
  exact absurd this (by simp)

/-- And so do two at once. -/
theorem small_changes_add_up_at_once : (∀ b : Bool, (Change.keepAll ∅ {b}).added.Subsingleton) ∧
    ¬ ((Change.keepAll ∅ {true}).both (Change.keepAll ∅ {false})).added.Subsingleton := by
  refine ⟨fun b => Set.subsingleton_singleton.anti Set.sdiff_subset, fun small => ?_⟩
  rw [Change.added_both] at small
  have : true = false :=
    small (.inl (by simp [Change.added, Change.keepAll])) (.inr (by simp [Change.added, Change.keepAll]))
  exact absurd this (by simp)

end Theories

/-- **Not at once.** Each of the two changes in `Twins.both_gone` keeps all that can happen, and each keeps the promise
that `1` can be reached from `0`. Together they do neither. -/
theorem Twins.not_at_once :
    (∀ b, Book.Can twin Set.univ (· = 1) 0 → Book.Can twin {b} (· = 1) 0) ∧
      (∀ b, ∀ r ∈ (keepOne b).removed, ∀ s t, twin r s t → Book.Reach twin {b} s t) ∧
        ¬ Book.Can twin ((keepOne true).shared ∩ (keepOne false).shared ∪
          ((keepOne true).added ∪ (keepOne false).added)) (· = 1) 0 := by
  refine ⟨fun b _ => ⟨1, .single ⟨b, rfl, rfl, rfl⟩, rfl⟩, fun b _ _ s t fired => .single ⟨b, rfl, fired⟩, ?_⟩
  rintro ⟨t, run, rfl⟩
  rcases Relation.ReflTransGen.cases_head run with same | ⟨m, step, _⟩
  · exact absurd same (by simp)
  · exact both_gone.2 _ _ step

#print axioms Theories.lists_both
#print axioms Theories.separate_iff_lists
#print axioms Theories.separate_needs_finite
#print axioms Theories.small_changes_add_up
#print axioms Theories.small_changes_add_up_at_once
#print axioms Twins.not_at_once

end Mettapedia.GSLT.Dynamics.RuleChange
