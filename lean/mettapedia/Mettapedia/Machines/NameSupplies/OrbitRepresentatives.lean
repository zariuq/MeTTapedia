module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.List.Sections
public import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Finite representatives of bounded name words

For a word of names, keep the protected names and rename distinct private names into a fixed
fresh alphabet. The permutation is global, so equal names stay equal across arbitrary positions.
The executable catalogue of bounded words covers all orbits; it need not be an irredundant
catalogue. An application filters this catalogue by its own legality judgment.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NameSupplies.OrbitRepresentatives

variable {Name : Type} [DecidableEq Name]

abbrev Fixes (publicNames : List Name) (p : Equiv.Perm Name) : Prop :=
  ∀ n ∈ publicNames, p n = n

theorem pair_disjoint (publicNames sources targets : List Name) (distinctSource : sources.Nodup)
    (distinctTarget : targets.Nodup) (lengths : sources.length = targets.length)
    (sourcePrivate : ∀ a ∈ sources, a ∉ publicNames) (targetPrivate : ∀ a ∈ targets, a ∉ publicNames) :
    ∃ p : Equiv.Perm Name, Fixes publicNames p ∧ sources.map p = targets := by
  suffices law : ∀ size (names xs ys : List Name), xs.length = size → xs.Nodup → ys.Nodup →
      xs.length = ys.length → (∀ a ∈ xs, a ∉ names) → (∀ a ∈ ys, a ∉ names) →
      ∃ p : Equiv.Perm Name, Fixes names p ∧ xs.map p = ys by
    exact law sources.length publicNames sources targets rfl distinctSource distinctTarget lengths sourcePrivate targetPrivate
  intro size
  induction size using Nat.strong_induction_on with
  | ind size ih =>
    intro publicNames sources targets sizeEq distinctSource distinctTarget lengths sourcePrivate targetPrivate
    cases sources with
    | nil =>
      cases targets with
      | nil => exact ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩
      | cons _ _ => cases lengths
    | cons src rest =>
      cases targets with
      | nil => cases lengths
      | cons dst tail =>
        let q := Equiv.swap src dst
        have fixed : Fixes publicNames q := by
          intro exposed inside
          exact Equiv.swap_apply_of_ne_of_ne
            (Ne.symm (fun same => sourcePrivate src (List.mem_cons_self ..) (same ▸ inside)))
            (Ne.symm (fun same => targetPrivate dst (List.mem_cons_self ..) (same ▸ inside)))
        have sourceTail := List.nodup_cons.mp distinctSource
        have targetTail := List.nodup_cons.mp distinctTarget
        have atHead : q src = dst := Equiv.swap_apply_left _ _
        have movesPrivately : ∀ item ∈ rest.map q, item ∉ dst :: publicNames := by
          intro moved listed forbidden
          obtain ⟨original, originalInTail, rfl⟩ := List.mem_map.mp listed
          rcases List.mem_cons.mp forbidden with collided | exposed
          · have same : original = src := q.injective (collided.trans atHead.symm)
            exact sourceTail.1 (same ▸ originalInTail)
          · have same : q original = original := q.injective (fixed _ exposed)
            exact sourcePrivate original (List.mem_cons_of_mem _ originalInTail) (same ▸ exposed)
        have staysPrivate : ∀ item ∈ tail, item ∉ dst :: publicNames := by
          intro item listed exposed
          rcases List.mem_cons.mp exposed with collided | visible
          · exact targetTail.1 (collided ▸ listed)
          · exact targetPrivate item (List.mem_cons_of_mem _ listed) visible
        have smaller : (rest.map q).length < size := by
          rw [← sizeEq, List.length_map, List.length_cons]
          exact Nat.lt_succ_self _
        obtain ⟨r, retained, moved⟩ := ih _ smaller (dst :: publicNames) (rest.map q) tail rfl
          (List.Nodup.map q.injective sourceTail.2) targetTail.2 (by simpa using Nat.succ.inj lengths) movesPrivately staysPrivate
        refine ⟨r * q, ?_, ?_⟩
        · intro exposed inside
          change r (q exposed) = exposed
          rw [fixed exposed inside]
          exact retained exposed (List.mem_cons_of_mem _ inside)
        · change r (q src) :: rest.map (fun x => r (q x)) = dst :: tail
          rw [atHead, retained dst (List.mem_cons_self ..)]
          apply congrArg (List.cons dst)
          simpa only [List.map_map, Function.comp_def] using moved

def privateNames (publicNames word : List Name) : List Name :=
  (word.filter fun n => !publicNames.contains n).dedup

/-- Match a fresh batch without changing a prior correspondence. The protected names here
include already published private names, not merely the original public alphabet. -/
theorem extend_pair (old : List Name) (prior : Equiv.Perm Name) (fresh chosen : List Name)
    (freshDistinct : fresh.Nodup) (chosenDistinct : chosen.Nodup) (aligned : fresh.length = chosen.length)
    (sourceNew : ∀ name ∈ fresh, name ∉ old) (targetNew : ∀ name ∈ chosen, name ∉ old.map prior) :
    ∃ next : Equiv.Perm Name, (∀ name ∈ old, next name = prior name) ∧ fresh.map next = chosen := by
  have mappedNew : ∀ name ∈ fresh.map prior, name ∉ old.map prior := by
    intro name fromFresh fromOld
    obtain ⟨raw, existsFresh, rfl⟩ := List.mem_map.mp fromFresh
    obtain ⟨remembered, existsOld, equal⟩ := List.mem_map.mp fromOld
    exact sourceNew raw existsFresh ((prior.injective equal) ▸ existsOld)
  obtain ⟨adjust, fixed, mapped⟩ := pair_disjoint (old.map prior) (fresh.map prior) chosen
    (List.Nodup.map prior.injective freshDistinct) chosenDistinct
    (by simpa only [List.length_map] using aligned) mappedNew targetNew
  refine ⟨adjust * prior, fun name named => fixed _ (List.mem_map_of_mem named), ?_⟩
  change fresh.map (fun name => adjust (prior name)) = chosen
  simpa only [List.map_map, Function.comp_def] using mapped

omit [DecidableEq Name] in
/-- A new source name cannot be sent to an image already used by a retained name. -/
theorem cannot_reuse_prior_image {old : List Name} {prior next : Equiv.Perm Name}
    (retained : ∀ name ∈ old, next name = prior name) {before later : Name}
    (seen : before ∈ old) (newName : later ∉ old) : next later ≠ prior before := by
  rw [← retained before seen]
  exact fun equal => newName ((next.injective equal).symm ▸ seen)

theorem complete_private {publicNames word : List Name} {name : Name} (seen : name ∈ word)
    (outside : name ∉ publicNames) : name ∈ privateNames publicNames word := by
  simp [privateNames, seen, outside]

/-- Bounded observations have finitely many representatives once public names and the number of
distinct private names are bounded. This constructs one permutation fixing every public name. -/
theorem named_in_alphabet (publicNames spare word : List Name) (unique : spare.Nodup)
    (privateSpare : ∀ name ∈ spare, name ∉ publicNames)
    (enough : (privateNames publicNames word).length ≤ spare.length) :
    ∃ p : Equiv.Perm Name, Fixes publicNames p ∧ ∀ name ∈ word.map p, name ∈ publicNames ++ spare := by
  let used := privateNames publicNames word
  let target := spare.take used.length
  have exactly : used.length = target.length := by
    unfold target
    rw [List.length_take, Nat.min_eq_left (show used.length ≤ spare.length from enough)]
  have usedPrivate : ∀ name ∈ used, name ∉ publicNames := by
    intro name listed
    have occ : name ∈ word.filter (fun n => !publicNames.contains n) := List.mem_dedup.mp listed
    simpa using (List.mem_filter.mp occ).2
  have targetPrivate : ∀ name ∈ target, name ∉ publicNames :=
    fun name listed => privateSpare _ (List.mem_of_mem_take listed)
  obtain ⟨p, fixed, lookup⟩ := pair_disjoint publicNames used target
    (List.nodup_dedup _) unique.take exactly usedPrivate targetPrivate
  refine ⟨p, fixed, ?_⟩
  intro observed listed
  obtain ⟨original, seen, rfl⟩ := List.mem_map.mp listed
  by_cases publicName : original ∈ publicNames
  · rw [fixed original publicName]
    exact List.mem_append_left _ publicName
  · have inTarget : p original ∈ used.map p := List.mem_map_of_mem (complete_private seen publicName)
    rw [lookup] at inTarget
    exact List.mem_append_right _ (List.mem_of_mem_take inTarget)

/-- Enumerate all words in a finite alphabet at the selected length. The table's order is actual
list order; the coverage theorem does not depend on ordering the quotient. -/
def catalogue (alphabet : List Name) (width : Nat) : List (List Name) :=
  List.sections (List.replicate width alphabet)

omit [DecidableEq Name] in
theorem in_catalogue (alphabet word : List Name) (member : ∀ a ∈ word, a ∈ alphabet) :
    word ∈ catalogue alphabet word.length := by
  apply List.mem_sections.mpr
  induction word with
  | nil => exact .nil
  | cons name word ih =>
    exact .cons (member name (List.mem_cons_self ..))
      (ih fun a found => member a (List.mem_cons_of_mem _ found))

theorem catalogue_covers (publicNames spare word : List Name) (unique : spare.Nodup)
    (separated : ∀ name ∈ spare, name ∉ publicNames) (enough : (privateNames publicNames word).length ≤ spare.length) :
    ∃ p : Equiv.Perm Name, Fixes publicNames p ∧ word.map p ∈ catalogue (publicNames ++ spare) word.length := by
  obtain ⟨p, fixed, picked⟩ := named_in_alphabet publicNames spare word unique separated enough
  exact ⟨p, fixed, by simpa only [List.length_map] using in_catalogue _ _ picked⟩

end Mettapedia.Machines.NameSupplies.OrbitRepresentatives
