module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

/-!
# Every world has a placement

A placement (`Placement`) gives a world and every world inside it a location, the locations distinct, apart from given
names and from every name the world holds. There are infinitely many names, so every world has one, its locations
apart from finitely many further names too (`exists_placement`).

* **Placing apart from finitely many names** (`exists_placed_apart`, `exists_placedList_apart`): a world stands at a
  location outside the names, and its worlds are placed one after another, each apart from the names, from that
  location and from the locations of the worlds placed before it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

mutual
  /-- **A world placed apart from finitely many names**: it and the worlds inside it at distinct locations, none of
  them among the names. -/
  theorem exists_placed_apart : ∀ (avoid : Finset String) (world : World Pattern), ∃ placed : Placed,
      placed.erase = world ∧ (placed.location :: placed.labels).Nodup ∧
        ∀ location ∈ placed.location :: placed.labels, location ∉ avoid
    | avoid, .mk boundary atoms worlds => by
        obtain ⟨location, outside⟩ := Infinite.exists_notMem_finset avoid
        obtain ⟨placed, erased, distinct, apart⟩ := exists_placedList_apart (insert location avoid) worlds
        exact ⟨.mk location boundary atoms placed, by rw [Placed.erase, erased],
          List.nodup_cons.mpr ⟨fun member => apart location member (Finset.mem_insert_self _ _), distinct⟩,
          List.forall_mem_cons.mpr ⟨outside, fun other inside avoided =>
            apart other inside (Finset.mem_insert_of_mem avoided)⟩⟩

  /-- A list of worlds placed apart from finitely many names: the worlds inside them at distinct locations, none of them
  among the names. -/
  theorem exists_placedList_apart : ∀ (avoid : Finset String) (worlds : List (World Pattern)),
      ∃ placed : List Placed, Placed.erase.eraseList placed = worlds ∧ (Placed.labels.labelsList placed).Nodup ∧
        ∀ location ∈ Placed.labels.labelsList placed, location ∉ avoid
    | _, [] => ⟨[], rfl, List.nodup_nil, nofun⟩
    | avoid, world :: worlds => by
        obtain ⟨first, erased, distinct, apart⟩ := exists_placed_apart avoid world
        obtain ⟨rest, erasedRest, distinctRest, apartRest⟩ :=
          exists_placedList_apart (avoid ∪ (first.location :: first.labels).toFinset) worlds
        refine ⟨first :: rest, by rw [Placed.erase.eraseList, erased, erasedRest], ?_⟩
        rw [Placed.labels.labelsList]
        refine ⟨List.nodup_append.mpr ⟨distinct, distinctRest, fun here inFirst there inRest same => ?_⟩,
          List.forall_mem_append.mpr ⟨apart, fun location inRest avoided =>
            apartRest location inRest (Finset.mem_union_left _ avoided)⟩⟩
        subst same
        exact apartRest _ inRest (Finset.mem_union_right _ (List.mem_toFinset.mpr inFirst))
end

/-- **Every world has a placement** under distinct names, its locations apart from finitely many further names. -/
theorem exists_placement {names : List String} (distinct : names.Nodup) (world : World Pattern)
    (avoid : Finset String) :
    ∃ placed : Placed, Placement names world placed ∧
      ∀ location ∈ placed.location :: placed.labels, location ∉ avoid := by
  obtain ⟨placed, places, apart, outside⟩ :=
    exists_placed_apart (avoid ∪ (names.toFinset ∪ (namesOf world).toFinset)) world
  refine ⟨placed, ⟨places, List.nodup_append.mpr ⟨apart, distinct, fun here member there named same => ?_⟩,
    fun location member held => outside location member
      (Finset.mem_union_right _ (Finset.mem_union_right _ (List.mem_toFinset.mpr held)))⟩,
    fun location member avoided => outside location member (Finset.mem_union_left _ avoided)⟩
  subst same
  exact outside _ member (Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr named)))

#print axioms exists_placement

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
