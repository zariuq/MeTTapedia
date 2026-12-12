module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSeedDifferences

/-!
# A scoped set publishes images only of surviving occurrences

Remove by entry identity, apply one common transport to the survivors, and
deduplicate at publication. Closed members fixed by the transport can stay in
the store. Counting matching entry occurrences is not counting the resulting
members of the image set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.ScopedPublication

open scoped symmDiff

variable {Atom : Type*} [DecidableEq Atom]

theorem survivors_image (transport : Atom → Atom) (entry taken opened : Finset Atom)
    (fixed : ∀ atom ∈ entry, atom ∉ opened → transport atom = atom) :
    (entry \ taken).image transport =
      (entry \ (taken ∪ opened)) ∪ ((entry \ taken) ∩ opened).image transport := by
  ext atom
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_or]
  constructor
  · rintro ⟨prior, ⟨present, survives⟩, rfl⟩
    by_cases openAtom : prior ∈ opened
    · exact .inr ⟨prior, ⟨⟨present, survives⟩, openAtom⟩, rfl⟩
    · rw [fixed prior present openAtom]
      exact .inl ⟨present, survives, openAtom⟩
  · rintro (⟨present, survives, closed⟩ | ⟨prior, ⟨⟨present, survives⟩, _⟩, rfl⟩)
    · exact ⟨atom, ⟨present, survives⟩, fixed atom present closed⟩
    · exact ⟨prior, ⟨present, survives⟩, rfl⟩

/-- The private Space can retain fixed members. Replace the old open
inventory with the transported survivors and newly produced members. No
injectivity is required of the solver's transport. -/
theorem split_update (transport : Atom → Atom) (entry taken opened made : Finset Atom)
    (fixed : ∀ atom ∈ entry, atom ∉ opened → transport atom = atom) :
    update transport entry taken made =
      update id entry (taken ∪ opened) (((entry \ taken) ∩ opened).image transport ∪ made) := by
  simp only [update, Finset.image_id]
  rw [survivors_image transport entry taken opened fixed, Finset.union_assoc]

/-- The visited key is computed from the net changes *after* reading the
shared frame. It need not copy unchanged members or store a solver snapshot. -/
theorem compact_scope_publish (transport : Atom → Atom) (seed entry taken opened made : Finset Atom)
    (fixed : ∀ atom ∈ entry, atom ∉ opened → transport atom = atom) :
    SeedDifferences.key seed entry ∆
        (entry ∆ update id entry (taken ∪ opened) (((entry \ taken) ∩ opened).image transport ∪ made)) =
      SeedDifferences.key seed (update transport entry taken made) := by
  rw [← split_update transport entry taken opened made fixed]
  exact SeedDifferences.advance_key seed entry (update transport entry taken made)

/-- The matching fiber is a collection of entry identities. Publishing its
image can lose multiplicity without losing any of the resulting members. -/
theorem image_matching (transport : Atom → Atom) (entry : Finset Atom) (target : Atom) :
    (entry.image transport).filter (· = target) =
      (entry.filter fun atom => transport atom = target).image transport := by
  ext atom
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨prior, present, rfl⟩, hit⟩
    exact ⟨prior, ⟨present, hit⟩, rfl⟩
  · rintro ⟨prior, ⟨present, hit⟩, rfl⟩
    exact ⟨⟨prior, present, rfl⟩, hit⟩

theorem published_count_le_entry (transport : Atom → Atom) (entry : Finset Atom) (target : Atom) :
    ((entry.image transport).filter (· = target)).card ≤
      (entry.filter fun atom => transport atom = target).card := by
  rw [image_matching]
  exact Finset.card_image_le

/-- A non-injective refinement can make the two guard observations differ. -/
theorem guard_count_changes_after_publication :
    let entry : Finset Nat := {0, 1}
    let transport : Nat → Nat := fun _ => 2
    (entry.filter fun atom => transport atom = 2).card = 2 ∧
      ((entry.image transport).filter (· = 2)).card = 1 := by decide

/-- Taking before transport leaves the image of the other occurrence.
Removing the chosen atom's image after transport would erase it as well. -/
theorem transporting_before_take_loses_survivor :
    update (fun _ => 2) ({0, 1} : Finset Nat) {0} ∅ = {2} ∧
      (({0, 1} : Finset Nat).image (fun _ => 2) \ ({0} : Finset Nat).image (fun _ => 2)) = ∅ := by decide

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.ScopedPublication
