module

public import Mettapedia.Machines.ConstraintPropagation.DomainProjection

/-!
# When a conditional occurrence can travel as plain syntax

A variable may have a different type at every coordinate. A public
assignment is represented by any total extension. The hidden coordinates
of a stored occurrence are existential. There is one copy per occurrence,
not one per witness of its private conditions.

Projection preserves intersection for all laws on two given supports
exactly when no hidden, variable coordinate is shared by the supports.
Erasure to plain syntax is a separate question, relative to a family of
readers. For a finite ordered batch the count alone detects unsound
erasure, since erasure can only add occurrences.

These are laws for pure constraints. They do not discard control,
transfer rights, or delay effects that would run on instantiation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.VisibleProjection

open DomainProjection

variable {Q : Type*} {V : Q → Type*} {A : Type*}

/-- Extend the public observation to a possible world of the occurrence. -/
def visible (S : Set Q) (law : Law V) : Law V :=
  {w | ∃ u ∈ law, S.domRestrict u = S.domRestrict w}

/-- Any other coordinates can change while this law continues to hold. -/
def Reads (law : Law V) (S : Set Q) : Prop :=
  ∀ ⦃u v⦄, u ∈ law → S.domRestrict u = S.domRestrict v → v ∈ law

theorem mem_visible {law : Law V} {S : Set Q} {w : ∀ q, V q} :
    w ∈ visible S law ↔ ∃ u ∈ law, ∀ i ∈ S, u i = w i := by
  constructor
  · rintro ⟨u, h, same⟩
    exact ⟨u, h, fun i hi => congrFun same ⟨i, hi⟩⟩
  · rintro ⟨u, h, same⟩
    exact ⟨u, h, funext fun i => same i i.property⟩

theorem visible_eq_iff (S : Set Q) (law : Law V) :
    visible S law = law ↔ Reads law S := by
  constructor
  · intro eq u v hu same
    rw [← eq]
    exact ⟨u, hu, same⟩
  · intro reads
    apply Set.Subset.antisymm
    · rintro v ⟨u, h, same⟩
      exact reads h same
    · exact fun v h => ⟨v, h, rfl⟩

theorem visible_visible (S T : Set Q) (law : Law V) :
    visible S (visible T law) = visible (S ∩ T) law := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨u, hu, same⟩ := mem_visible.mp h
    obtain ⟨v, hv, inner⟩ := mem_visible.mp hu
    exact mem_visible.mpr ⟨v, hv, fun i hi => (inner i hi.2).trans (same i hi.1)⟩
  · intro h
    obtain ⟨v, hv, same⟩ := mem_visible.mp h
    refine mem_visible.mpr ⟨S.piecewise w v, mem_visible.mpr ⟨v, hv, ?_⟩, ?_⟩
    · intro i hi
      by_cases inside : i ∈ S
      · simpa [Set.piecewise, inside] using same i ⟨inside, hi⟩
      · simp [Set.piecewise, inside]
    · intro i hi
      simp [Set.piecewise, hi]

/-- A one-coordinate observation agrees with the existing domain projection.
Joint observations may carry strictly more than all these menus together. -/
theorem one_coordinate (law : Law V) (D : Menus V) (i : Q) (w : ∀ q, V q) :
    w ∈ visible {i} (solutions law D) ↔ w i ∈ project law D i := by
  rw [mem_visible, mem_project]
  simp

/-- A private coordinate that only has one possible value is harmless. -/
def Separates (V : Q → Type*) (S U T : Set Q) : Prop :=
  ∀ i ∈ U ∩ T, i ∉ S → Subsingleton (V i)

theorem visible_inter {S U T : Set Q} {left right : Law V}
    (separate : Separates V S U T) (hl : Reads left U) (hr : Reads right T) :
    visible S (left ∩ right) = visible S left ∩ visible S right := by
  classical
  apply Set.Subset.antisymm
  · rintro w ⟨u, h, same⟩
    exact ⟨⟨u, h.1, same⟩, ⟨u, h.2, same⟩⟩
  · rintro w ⟨l,r⟩
    obtain ⟨u, hu, lu⟩ := mem_visible.mp l
    obtain ⟨v, hv, rv⟩ := mem_visible.mp r
    refine mem_visible.mpr ⟨U.piecewise u v, ⟨hl hu ?_, hr hv ?_⟩, ?_⟩
    · funext i
      simp [Set.domRestrict, Set.piecewise, i.property]
    · funext i
      change v i = U.piecewise u v i
      by_cases hi : (i : Q) ∈ U
      · rw [Set.piecewise_eq_of_mem U u v hi]
        by_cases shown : (i : Q) ∈ S
        · exact (rv i shown).trans (lu i shown).symm
        · exact (separate i ⟨hi,i.property⟩ shown).elim _ _
      · simp [Set.piecewise, hi]
    · intro i hi
      by_cases member : i ∈ U
      · simpa [Set.piecewise, member] using lu i hi
      · simpa [Set.piecewise, member] using rv i hi

/-- Necessity uses only two equality tests on a single hidden coordinate. -/
theorem separates_iff (base : ∀ i, V i) (S U T : Set Q) :
    Separates V S U T ↔
      ∀ left right : Law V, Reads left U → Reads right T →
        visible S (left ∩ right) = visible S left ∩ visible S right := by
  classical
  constructor
  · intro h _ _ hl hr
    exact visible_inter h hl hr
  · intro all i hi hidden
    let atValue (x : V i) : Law V := {w | w i = x}
    have reads (x : V i) (M : Set Q) (inside : i ∈ M) : Reads (atValue x) M := by
      intro u v hu same
      exact (congrFun same ⟨i, inside⟩).symm.trans hu
    have can (x : V i) : base ∈ visible S (atValue x) := by
      refine mem_visible.mpr ⟨Function.update base i x, ?_, ?_⟩
      · simp [atValue]
      · intro j hj
        have different : j ≠ i := fun e => hidden (e ▸ hj)
        simp [different]
    constructor
    intro x y
    have both : base ∈ visible S (atValue x ∩ atValue y) := by
      rw [all _ _ (reads x U hi.1) (reads y T hi.2)]
      exact ⟨can x, can y⟩
    obtain ⟨w, hw, _⟩ := both
    exact (show w i = x from hw.1).symm.trans hw.2

/-- When no exposed coordinate is needed, a single private witness suffices.
The law can still be correlated or have many different private witnesses. -/
theorem disjoint_erase {S U : Set Q} {law : Law V} (reads : Reads law U)
    (apart : Disjoint S U) (holds : law.Nonempty) : visible S law = Set.univ := by
  rw [← (visible_eq_iff U law).mpr reads, visible_visible, Set.disjoint_iff_inter_eq_empty.mp apart]
  obtain ⟨u, hu⟩ := holds
  exact Set.eq_univ_of_forall fun _ => mem_visible.mpr ⟨u, hu, by simp⟩

/-- The caller sees the occurrences in order. A successful extension
provides no multiplicity of its own. -/
noncomputable def reopen (S : Set Q) (rows : List (A × Law V)) (w : ∀ q, V q) : List A := by
  classical
  exact (rows.filter (fun r => decide (w ∈ visible S r.2))).map Prod.fst

theorem erase_count_iff (S : Set Q) (rows : List (A × Law V)) (readers : Law V) :
    (∀ w ∈ readers, (reopen S rows w).length = rows.length) ↔
    ∀ row ∈ rows, readers ⊆ visible S row.2 := by
  classical
  simp only [reopen, List.length_map, List.length_filter_eq_length_iff, decide_eq_true_eq]
  exact ⟨fun h row hr w hw => h w hw row hr, fun h w hw row hr => h row hr hw⟩

theorem erase_iff (S : Set Q) (rows : List (A × Law V)) (readers : Law V) :
    (∀ w ∈ readers, reopen S rows w = rows.map Prod.fst) ↔
    ∀ row ∈ rows, readers ⊆ visible S row.2 := by
  classical
  constructor
  · intro h
    apply (erase_count_iff S rows readers).mp
    intro w hw
    rw [h w hw, List.length_map]
  · intro h w hw
    unfold reopen
    rw [List.filter_eq_self.mpr fun r hr => decide_eq_true (h r hr hw)]

namespace Controls

/-- Each slot by itself can take both Boolean values, but erasing the
relation between them would admit a diagonal pair. -/
def apart : Law (fun _ : Bool => Bool) := {w | w false ≠ w true}

theorem separate_menus_lose_correlation :
    visible {false} apart = Set.univ ∧ visible {true} apart = Set.univ ∧
    (fun _ => false) ∉ visible Set.univ apart := by
  refine ⟨Set.eq_univ_of_forall fun w => ?_, Set.eq_univ_of_forall fun w => ?_, ?_⟩
  · rw [mem_visible]
    refine ⟨fun i => if i then !(w false) else w false, ?_, ?_⟩
    · simp [apart]
    · simp
  · rw [mem_visible]
    refine ⟨fun i => if i then w true else !(w true), ?_, ?_⟩
    · simp [apart]
    · simp
  · intro h
    obtain ⟨w, hw, same⟩ := mem_visible.mp h
    exact hw ((same false trivial).trans (same true trivial).symm)

/-- Equal, closed payloads can impose different obligations outside
the payload, and losing the obligation changes the count. -/
theorem one_of_two :
    let rows := [("ok", {w : Bool → Bool | w false}), ("ok", (Set.univ : Set (Bool → Bool)))]
    reopen {false} rows (fun _ => false) = ["ok"] ∧
    reopen {false} rows (fun _ => true) = ["ok", "ok"] := by
  have required : ∀ w : Bool → Bool,
      w ∈ visible {false} {v : Bool → Bool | v false} ↔ w false := by
    intro w
    rw [mem_visible]
    constructor
    · rintro ⟨v, h, eq⟩
      rw [← eq false (by simp)]
      exact h
    · exact fun h => ⟨w,h,fun _ _ => rfl⟩
  have any (w : Bool → Bool) : w ∈ visible {false} (Set.univ : Set (Bool → Bool)) :=
    ⟨w, trivial, rfl⟩
  simp [reopen, required, any]

end Controls

end Mettapedia.Machines.ConstraintPropagation.VisibleProjection
