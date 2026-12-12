module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Bisimulation
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReactionOccurrences
public import Mathlib.Data.List.NodupEquivFin

/-! # Aligning the occurrences of a direct and a heated ρ process

An alignment pairs *occurrences*, not distinct prime values. There is no
distinguished pairing of duplicates. Choose one alignment for the entire
state before comparing firings; do not choose a different numbering for
each possible successor. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical (canonicalize)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalBag
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

/-- Order a finite collection of witnesses according to the given
presentation of their images. Equal images still require separate copies. -/
theorem lift_order {α β : Type*} (f : α → β) (xs : List β) (ids : Multiset α)
    (image : ids.map f = xs) :
    ∃ ys : List α, (ys : Multiset α) = ids ∧ ys.map f = xs := by
  classical
  induction xs generalizing ids with
  | nil => exact ⟨[], (Multiset.map_eq_zero.mp image).symm, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, mem, val, remaining⟩ := (Multiset.map_eq_cons f ids (xs : Multiset β) x).mpr image
    obtain ⟨ys, all_, eq⟩ := ih _ remaining
    exact ⟨a :: ys, by rw [← Multiset.cons_coe, all_, Multiset.cons_erase mem],
      by simp [val, eq]⟩

abbrev ReadValue := ℕ → G [] .pr

structure Alignment (P : RhoProcess) (s : State) (value : ReadValue) where
  number : Fin (ordered (fromProcess P).1).length ≃ {o // o ∈ s.present}
  reads (i) : canonicalize (read (value (number i).1)) = (ordered (fromProcess P).1)[i.val]

theorem exists_alignment {s : State} {P : RhoProcess} {v : ReadValue}
    (rep : RepresentsBy s P v) (heated : ∀ o ∈ s.present, spine (v o) = 0) :
    Nonempty (Alignment P s v) := by
  classical
  let xs := ordered (fromProcess P).1
  let f := fun o => canonicalize (read (v o))
  have readout : s.present.val.map f = (xs : Multiset Pattern) :=
    (inventory_heated rep.closed heated).symm.trans (rep.inventory_eq.trans (ordered_multiset _).symm)
  obtain ⟨ys, ids, same⟩ := lift_order f xs _ readout
  have nd : ys.Nodup := by change (ys : Multiset ℕ).Nodup; rw [ids]; exact s.present.nodup
  have mem : ∀ o, o ∈ ys ↔ o ∈ s.present := fun o => by
    change o ∈ (ys : Multiset ℕ) ↔ _; rw [ids]; rfl
  have len : xs.length = ys.length := by rw [← same, List.length_map]
  let e := (finCongr len).trans ((List.Nodup.getEquiv ys nd).trans
    (Equiv.subtypeEquivRight mem))
  refine ⟨⟨e, fun i => ?_⟩⟩
  change f ys[(finCongr len i).val] = xs[i.val]
  have bound : i.val < (ys.map f).length := by simpa only [same] using i.isLt
  have eq := List.getElem_map (f := f) (l := ys) (i := i.val) (h := bound)
  exact eq.symm.trans (by simp only [same])

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
