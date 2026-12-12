module

public import Mettapedia.GSLT.Core.CoordinateSupport
public import Mettapedia.Languages.MeTTa.PeTTa.BridgeKit
public import Mettapedia.Languages.MeTTa.PeTTa.RetainedRows

/-! # Exact support of an ordered call-row observation

The retained rows distinguish two head predicates precisely when they differ on
an equation head or a literal arrow declaration in the program. Multiplicity
and order are observable in the rows. For deciding whether a predicate retains
any rows, membership of the call heads suffices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Eval

open SpaceSemantics (Program)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open BridgeKit (arrowHead)

def callHeadNames (program : Program) : List String :=
  program.equations.map (·.head) ++ program.declarations.filterMap arrowHead

private theorem retainedCallDeclaration_eq_any (keep : String → Bool) (row : Atom) :
    retainedCallDeclaration keep row = (arrowHead row).any keep := by
  unfold retainedCallDeclaration arrowHead
  split <;> first | rfl | split <;> simp_all

private theorem filter_eq_iff_on_members {α : Type*} (rows : List α) (f g : α → Bool) :
    rows.filter f = rows.filter g ↔ ∀ row ∈ rows, f row = g row := by
  refine ⟨fun same row member => Bool.eq_iff_iff.mpr ?_, List.filter_congr⟩
  calc
    (f row = true) ↔ row ∈ rows.filter f := by simp [member]
    _ ↔ row ∈ rows.filter g := by rw [same]
    _ ↔ g row = true := by simp [member]

theorem retainedRows_eq_iff_on_callHeadNames (p : Program) (f g : String → Bool) :
    retainedRows f p = retainedRows g p ↔ ∀ head ∈ callHeadNames p, f head = g head := by
  simp only [retainedRows, Prod.mk.injEq, filter_eq_iff_on_members, callHeadNames,
    List.mem_append, List.mem_map, List.mem_filterMap, retainedCallDeclaration_eq_any]
  constructor
  · rintro ⟨eqs, decls⟩ head (⟨row, member, rfl⟩ | ⟨row, member, found⟩)
    · exact eqs row member
    · simpa only [found, Option.any_some] using decls row member
  · intro same
    refine ⟨fun row mem => same row.head (.inl ⟨row, mem, rfl⟩), fun row mem => ?_⟩
    cases found : arrowHead row with
    | none => rfl
    | some head => exact same head (.inr ⟨row, mem, found⟩)

/-- A restricted table of predicate answers recovers both ordered row lists
exactly when it contains every callable head. -/
theorem retainedRows_factors_iff (p : Program) (seen : Set String) :
    GSLT.Core.NonFactorization.Factors (seen.domRestrict (π := fun _ => Bool))
      (fun keep => retainedRows keep p) ↔ {h | h ∈ callHeadNames p} ⊆ seen := by
  rw [GSLT.Core.NonFactorization.factors_domRestrict_iff_dependsOn]
  exact GSLT.Core.NonFactorization.dependsOn_iff_subset_of_eq_iff_eqOn
    (retainedRows_eq_iff_on_callHeadNames p)

theorem retainedRows_empty_iff_all_callHeadNames (p : Program) (keep : String → Bool) :
    retainedRows keep p = ([], []) ↔ (callHeadNames p).all (fun head => !keep head) = true := by
  have empty : retainedRows (fun _ => false) p = ([], []) := by
    apply retainedRows_empty_of_all
    · simp
    · apply List.all_eq_true.mpr
      intro row _
      rw [retainedCallDeclaration_eq_any]
      cases arrowHead row <;> rfl
  rw [← empty, retainedRows_eq_iff_on_callHeadNames, List.all_eq_true]
  simp

end Mettapedia.Languages.MeTTa.PeTTa.Eval
