module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Realization

/-!
# Positions in a placed world

A placed world is a world with a location at every world inside it. A **position** in a placed world
(`PlacedContext`, `PlacedContext.Holds`) is a path of placed worlds into it, each with the worlds it holds beside the
next, up to the order of worlds. Erasing the locations makes it a position in the world (`Holds.erase`).

* **A placed world read through its parts** (`Placed.erase_eq`, `Placed.labels_eq`, `rootLocated_eq`,
  `locatedAtoms_marker`): its erasure, its locations and its located atoms are read from its location, boundary atoms,
  atoms and placed worlds. The locations and the located atoms of a list of placed worlds are those of each world
  (`Placed.labelsList_eq_flatMap`, `locatedList_eq_flatMap`), so they split over an append (`Placed.labelsList_append`,
  `locatedList_append`).
* **The located atoms around a position** (`rootLocated_fill`): the located atoms of a placed world are those around a
  position beside the located atoms of the world at it, read as a root; its locations are likewise those around the
  position beside the world's own (`labels_fill`).
* **Every located atom has a position** (`located_at`): it is an atom of the world at a position, located at that
  world's location, or the marker of a world that world holds.
* **A location names one world** (`Holds.unique`): when the locations of a placed world are distinct, the worlds at
  two positions with one location are one world.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

/-! ## Placed worlds -/

namespace Placed

/-- The boundary atoms of a placed world. -/
def boundary : Placed → List Pattern
  | mk _ boundary _ _ => boundary

/-- The atoms of a placed world. -/
def atoms : Placed → List Pattern
  | mk _ _ atoms _ => atoms

/-- The placed worlds a placed world holds. -/
def worlds : Placed → List Placed
  | mk _ _ _ worlds => worlds

@[simp] theorem location_mk (location : String) (boundary atoms : List Pattern) (worlds : List Placed) :
    (mk location boundary atoms worlds).location = location := rfl

@[simp] theorem boundary_mk (location : String) (boundary atoms : List Pattern) (worlds : List Placed) :
    (mk location boundary atoms worlds).boundary = boundary := rfl

@[simp] theorem atoms_mk (location : String) (boundary atoms : List Pattern) (worlds : List Placed) :
    (mk location boundary atoms worlds).atoms = atoms := rfl

@[simp] theorem worlds_mk (location : String) (boundary atoms : List Pattern) (worlds : List Placed) :
    (mk location boundary atoms worlds).worlds = worlds := rfl

theorem eraseList_eq_map : ∀ worlds : List Placed, erase.eraseList worlds = worlds.map erase
  | [] => rfl
  | world :: worlds => by rw [erase.eraseList, eraseList_eq_map worlds, List.map_cons]

theorem erase_mk (location : String) (boundary atoms : List Pattern) (worlds : List Placed) :
    (mk location boundary atoms worlds).erase = .mk boundary atoms (worlds.map erase) := by
  rw [erase, eraseList_eq_map]

theorem erase_eq (world : Placed) : world.erase = .mk world.boundary world.atoms (world.worlds.map erase) := by
  obtain ⟨_, _, _, _⟩ := world
  exact erase_mk _ _ _ _

theorem boundary_erase (world : Placed) : world.erase.boundary = world.boundary := by
  obtain ⟨_, _, _, _⟩ := world
  rfl

theorem labels_mk (location : String) (boundary atoms : List Pattern) (worlds : List Placed) :
    (mk location boundary atoms worlds).labels = labels.labelsList worlds := rfl

theorem labels_eq (world : Placed) : world.labels = labels.labelsList world.worlds := by
  obtain ⟨_, _, _, _⟩ := world
  rfl

theorem labelsList_eq_flatMap : ∀ worlds : List Placed,
    labels.labelsList worlds = worlds.flatMap fun world => world.location :: world.labels
  | [] => rfl
  | world :: worlds => by
      rw [labels.labelsList, labelsList_eq_flatMap worlds, List.flatMap_cons, List.cons_append]

/-- The labels of two lists of placed worlds are the labels of each. -/
theorem labelsList_append (first second : List Placed) :
    labels.labelsList (first ++ second) = labels.labelsList first ++ labels.labelsList second := by
  simp only [labelsList_eq_flatMap, List.flatMap_append]

/-- The locations of a world a placed world holds, its own first, are among the placed world's locations. -/
theorem mem_labels_of_mem {location : String} {boundary atoms : List Pattern} {worlds : List Placed} {world : Placed}
    (member : world ∈ worlds) {name : String} (listed : name ∈ world.location :: world.labels) :
    name ∈ (mk location boundary atoms worlds).labels := by
  rw [labels, labelsList_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨world, member, listed⟩

end Placed

theorem locatedList_eq_flatMap (parent : String) : ∀ worlds : List Placed,
    locatedAtoms.locatedList parent worlds = worlds.flatMap (locatedAtoms parent)
  | [] => rfl
  | world :: worlds => by rw [locatedAtoms.locatedList, locatedList_eq_flatMap parent worlds, List.flatMap_cons]

/-- The located atoms of two lists of placed worlds are the located atoms of each. -/
theorem locatedList_append (parent : String) (first second : List Placed) :
    locatedAtoms.locatedList parent (first ++ second) =
      locatedAtoms.locatedList parent first ++ locatedAtoms.locatedList parent second := by
  simp only [locatedList_eq_flatMap, List.flatMap_append]

theorem rootLocated_mk (location : String) (boundary atoms : List Pattern) (worlds : List Placed) :
    rootLocated (.mk location boundary atoms worlds) =
      atoms.map (locate location) ++ locatedAtoms.locatedList location worlds := rfl

theorem locatedAtoms_mk (parent location : String) (boundary atoms : List Pattern) (worlds : List Placed) :
    locatedAtoms parent (.mk location boundary atoms worlds) =
      markerAt parent location boundary ++ atoms.map (locate location) ++ locatedAtoms.locatedList location worlds :=
  rfl

theorem rootLocated_eq (world : Placed) :
    rootLocated world = world.atoms.map (locate world.location) ++ locatedAtoms.locatedList world.location world.worlds := by
  obtain ⟨_, _, _, _⟩ := world
  rfl

theorem locatedAtoms_marker (parent : String) (world : Placed) :
    locatedAtoms parent world = markerAt parent world.location world.boundary ++ rootLocated world := by
  rw [locatedAtoms_eq, Placed.boundary_erase]

/-! ## Positions -/

/-- **A position in a placed world**: the path of placed worlds into it, each with its location, its boundary atoms,
its atoms and the placed worlds it holds beside the next. -/
inductive PlacedContext where
  | hole
  | inside (location : String) (boundary atoms : List Pattern) (worldsRest : List Placed) (context : PlacedContext)

namespace PlacedContext

/-- **The placed world with a placed world at the position.** -/
def fill : PlacedContext → Placed → Placed
  | hole, world => world
  | inside location boundary atoms worldsRest context, world =>
      .mk location boundary atoms (context.fill world :: worldsRest)

/-- **The position in the world**, the locations erased. -/
def erase : PlacedContext → Context Pattern
  | hole => .hole
  | inside _ boundary atoms worldsRest context => .inside boundary atoms (worldsRest.map Placed.erase) context.erase

theorem erase_fill : ∀ (context : PlacedContext) (world : Placed),
    (context.fill world).erase = context.erase.fill world.erase
  | hole, _ => rfl
  | inside location boundary atoms worldsRest context, world => by
      rw [fill, Placed.erase_mk, List.map_cons, erase_fill context world]
      rfl

/-- **The world at a position**, up to the order of the worlds along it. -/
inductive Holds : PlacedContext → Placed → Placed → Prop
  | hole (world : Placed) : Holds hole world world
  | inside {context : PlacedContext} {world inner : Placed} {location : String} {boundary atoms : List Pattern}
      {worlds worldsRest : List Placed} (holds : Holds context world inner) (among : worlds.Perm (inner :: worldsRest)) :
      Holds (inside location boundary atoms worldsRest context) world (.mk location boundary atoms worlds)

theorem holds_fill : ∀ (context : PlacedContext) (world : Placed), Holds context world (context.fill world)
  | hole, world => .hole world
  | inside _ _ _ _ context, world => .inside (holds_fill context world) (.refl _)

/-- **A position in a placed world is a position in the world**, the locations erased. -/
theorem Holds.erase {context : PlacedContext} {world whole : Placed} (holds : Holds context world whole) :
    context.erase.Holds world.erase whole.erase := by
  induction holds with
  | hole world => exact .hole _
  | @inside context world inner location boundary atoms worlds worldsRest _ among recurse =>
      rw [Placed.erase_mk]
      exact .inside recurse (by rw [← List.map_cons]; exact among.map Placed.erase)

/-! ## The located atoms and the locations around a position -/

/-- The location of the world at the top of a position, for a world at `location` at the position. -/
def topLocation : PlacedContext → String → String
  | hole, location => location
  | inside location _ _ _ _, _ => location

/-- The boundary atoms of the world at the top of a position, for a world with `boundary` at the position. -/
def topBoundary : PlacedContext → List Pattern → List Pattern
  | hole, boundary => boundary
  | inside _ boundary _ _ _, _ => boundary

theorem location_fill : ∀ (context : PlacedContext) (world : Placed),
    (context.fill world).location = context.topLocation world.location
  | hole, _ => rfl
  | inside _ _ _ _ _, _ => rfl

theorem boundary_fill : ∀ (context : PlacedContext) (world : Placed),
    (context.fill world).boundary = context.topBoundary world.boundary
  | hole, _ => rfl
  | inside _ _ _ _ _, _ => rfl

/-- **The located atoms around a position**, for a world at `here` with `boundary` at it: the atoms of each world along
the position at its location, the marker of the world below it, and the located atoms of the worlds it holds beside. -/
def around : PlacedContext → String → List Pattern → List Pattern
  | hole, _, _ => []
  | inside location _ atoms worldsRest context, here, boundary =>
      atoms.map (locate location) ++ markerAt location (context.topLocation here) (context.topBoundary boundary) ++
        context.around here boundary ++ locatedAtoms.locatedList location worldsRest

/-- **The located atoms at a position**: those around it, beside the located atoms of the world at it read as a
root. -/
theorem rootLocated_fill : ∀ (context : PlacedContext) (world : Placed),
    (rootLocated (context.fill world)).Perm (context.around world.location world.boundary ++ rootLocated world)
  | hole, world => by simp [fill, around]
  | inside location boundary atoms worldsRest context, world => by
      have recurse := rootLocated_fill context world
      have marked : locatedAtoms location (context.fill world) =
          markerAt location (context.topLocation world.location) (context.topBoundary world.boundary) ++
            rootLocated (context.fill world) := by
        rw [locatedAtoms_eq, Placed.boundary_erase, location_fill, boundary_fill]
      simp only [fill, around, rootLocated, locatedAtoms.locatedList, marked, List.append_assoc]
      refine List.Perm.append_left _ (List.Perm.append_left _ ((recurse.append_right _).trans ?_))
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm

/-- **The locations of the worlds along a position and beside it.** -/
def locations : PlacedContext → List String
  | hole => []
  | inside location _ _ worldsRest context => location :: (context.locations ++ Placed.labels.labelsList worldsRest)

/-- **The locations at a position**: those along and beside it, beside the location of the world at it and the
locations inside that world. -/
theorem labels_fill : ∀ (context : PlacedContext) (world : Placed),
    ((context.fill world).location :: (context.fill world).labels).Perm
      (context.locations ++ world.location :: world.labels)
  | hole, world => by simp [fill, locations]
  | inside location boundary atoms worldsRest context, world => by
      have recurse := labels_fill context world
      show (location :: ((context.fill world).location :: (context.fill world).labels ++
          Placed.labels.labelsList worldsRest)).Perm
        (location :: ((context.locations ++ Placed.labels.labelsList worldsRest) ++ (world.location :: world.labels)))
      refine List.Perm.cons _ ?_
      have moved : ((context.fill world).location :: (context.fill world).labels ++
          Placed.labels.labelsList worldsRest).Perm
            ((context.locations ++ world.location :: world.labels) ++ Placed.labels.labelsList worldsRest) :=
        recurse.append_right _
      refine moved.trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm

/-! ## Positions up to order -/

theorem Holds.location_eq {context : PlacedContext} {world whole : Placed} (holds : Holds context world whole) :
    whole.location = (context.fill world).location := by
  cases holds <;> rfl

theorem Holds.boundary_eq {context : PlacedContext} {world whole : Placed} (holds : Holds context world whole) :
    whole.boundary = (context.fill world).boundary := by
  cases holds <;> rfl

theorem locatedList_perm (parent : String) {worlds worlds' : List Placed} (permutation : worlds.Perm worlds') :
    (locatedAtoms.locatedList parent worlds).Perm (locatedAtoms.locatedList parent worlds') := by
  rw [locatedList_eq_flatMap, locatedList_eq_flatMap]
  exact permutation.flatMap_right _

theorem labelsList_perm {worlds worlds' : List Placed} (permutation : worlds.Perm worlds') :
    (Placed.labels.labelsList worlds).Perm (Placed.labels.labelsList worlds') := by
  rw [Placed.labelsList_eq_flatMap, Placed.labelsList_eq_flatMap]
  exact permutation.flatMap_right _

/-- **The located atoms of a placed world are those of the world with the position's worlds first.** -/
theorem Holds.rootLocated_perm {context : PlacedContext} {world whole : Placed} (holds : Holds context world whole) :
    (rootLocated whole).Perm (rootLocated (context.fill world)) := by
  induction holds with
  | hole world => exact .refl _
  | @inside context world inner location boundary atoms worlds worldsRest holds among recurse =>
      simp only [fill, rootLocated]
      refine List.Perm.append_left _ ((locatedList_perm location among).trans ?_)
      simp only [locatedAtoms.locatedList, locatedAtoms_eq, Placed.boundary_erase]
      rw [holds.location_eq, holds.boundary_eq]
      exact ((recurse.append_left _).append_right _)

/-- **The locations of a placed world are those of the world with the position's worlds first.** -/
theorem Holds.labels_perm {context : PlacedContext} {world whole : Placed} (holds : Holds context world whole) :
    (whole.location :: whole.labels).Perm ((context.fill world).location :: (context.fill world).labels) := by
  induction holds with
  | hole world => exact .refl _
  | @inside context world inner location boundary atoms worlds worldsRest holds among recurse =>
      simp only [fill, Placed.location, Placed.labels]
      refine List.Perm.cons _ ((labelsList_perm among).trans ?_)
      simp only [Placed.labels.labelsList]
      exact recurse.append_right _

/-- **The world at a position has one of the placed world's locations.** -/
theorem Holds.mem_locations {context : PlacedContext} {world whole : Placed} (holds : Holds context world whole) :
    world.location ∈ whole.location :: whole.labels := by
  induction holds with
  | hole world => exact List.mem_cons_self
  | @inside context world inner location boundary atoms worlds worldsRest holds among recurse =>
      exact List.mem_cons_of_mem _ (Placed.mem_labels_of_mem (among.symm.subset List.mem_cons_self) recurse)

/-- **A world a world at a position holds is at a position.** -/
theorem Holds.child {context : PlacedContext} {world whole : Placed} (holds : Holds context world whole)
    {child : Placed} (member : child ∈ world.worlds) : ∃ context', Holds context' child whole := by
  induction holds with
  | hole world =>
      obtain ⟨location, boundary, atoms, worlds⟩ := world
      change child ∈ worlds at member
      obtain ⟨before, after, rfl⟩ := List.append_of_mem member
      exact ⟨PlacedContext.inside location boundary atoms (before ++ after) .hole,
        .inside (.hole child) List.perm_middle⟩
  | @inside context world inner location boundary atoms worlds worldsRest holds among recurse =>
      obtain ⟨context', holds'⟩ := recurse member
      exact ⟨PlacedContext.inside location boundary atoms worldsRest context', .inside holds' among⟩

/-- **A location names one world**: when a placed world's locations are distinct, the worlds at two positions with
one location are one world. -/
theorem Holds.unique {context₁ : PlacedContext} {world₁ whole : Placed} (first : Holds context₁ world₁ whole) :
    (whole.location :: whole.labels).Nodup → ∀ {context₂ : PlacedContext} {world₂ : Placed},
      Holds context₂ world₂ whole → world₁.location = world₂.location → world₁ = world₂ := by
  induction first with
  | hole world =>
      intro distinct context₂ world₂ second same
      cases second with
      | hole => rfl
      | @inside _ _ inner₂ location boundary atoms worlds _ holds₂ among₂ =>
          exfalso
          have deep : world₂.location ∈ (Placed.mk location boundary atoms worlds).labels :=
            Placed.mem_labels_of_mem (among₂.symm.subset List.mem_cons_self) holds₂.mem_locations
          rw [← same] at deep
          exact (List.nodup_cons.mp distinct).1 deep
  | @inside context world inner location boundary atoms worlds worldsRest holds among recurse =>
      intro distinct context₂ world₂ second same
      cases second with
      | hole =>
          exfalso
          have deep : world.location ∈ (Placed.mk location boundary atoms worlds).labels :=
            Placed.mem_labels_of_mem (among.symm.subset List.mem_cons_self) holds.mem_locations
          rw [same] at deep
          exact (List.nodup_cons.mp distinct).1 deep
      | @inside _ _ inner₂ _ _ _ _ worldsRest₂ holds₂ among₂ =>
          have tail : (Placed.labels.labelsList worlds).Nodup := (List.nodup_cons.mp distinct).2
          have split : ((inner.location :: inner.labels) ++ Placed.labels.labelsList worldsRest).Nodup :=
            (labelsList_perm among).nodup_iff.mp tail
          have innerDistinct := (List.nodup_append.mp split).1
          by_cases sameInner : inner₂ = inner
          · subst sameInner
            exact recurse innerDistinct holds₂ same
          · exfalso
            have inRest : inner₂ ∈ worldsRest := by
              have member := among.subset (among₂.symm.subset List.mem_cons_self)
              rcases List.mem_cons.mp member with equal | inRest
              · exact absurd equal sameInner
              · exact inRest
            have elsewhere : world₂.location ∈ Placed.labels.labelsList worldsRest := by
              rw [Placed.labelsList_eq_flatMap]
              exact List.mem_flatMap.mpr ⟨inner₂, inRest, holds₂.mem_locations⟩
            exact (List.nodup_append.mp split).2.2 _ holds.mem_locations _ elsewhere same

/-! ## Every located atom has a position -/

/-- **Where a located atom comes from**: the world at a position, with the atom one of its atoms located at its
location, or the marker of a named world it holds. -/
def Origin (whole : Placed) (located : Pattern) : Prop :=
  ∃ (context : PlacedContext) (world : Placed), Holds context world whole ∧
    ((∃ atom ∈ world.atoms, located = locate world.location atom) ∨
      ∃ child ∈ world.worlds, ∃ name : String, child.boundary = [.fvar name] ∧
        located = .apply "LAmb" [.fvar world.location, .fvar child.location, .fvar name])

mutual
  /-- **Every located atom has a position**, when every world inside is named. -/
  theorem located_at : ∀ (whole : Placed), (∀ world ∈ inner whole.erase, ∃ name : String, world.boundary = [.fvar name]) →
      ∀ located ∈ rootLocated whole, Origin whole located
    | .mk location boundary atoms worlds, named, located, member => by
        simp only [rootLocated, List.mem_append, List.mem_map] at member
        rcases member with ⟨atom, inAtoms, rfl⟩ | inList
        · exact ⟨.hole, _, .hole _, .inl ⟨atom, inAtoms, rfl⟩⟩
        · obtain ⟨child, rest, among, origin⟩ := locatedList_at location worlds
            (fun world member => named world (by simpa only [Placed.erase, inner] using member)) located inList
          rcases origin with ⟨name, boundaryIs, rfl⟩ | ⟨context, world, holds, shape⟩
          · exact ⟨.hole, _, .hole _, .inr ⟨child, among.symm.subset List.mem_cons_self, name, boundaryIs, rfl⟩⟩
          · exact ⟨.inside location boundary atoms rest context, world, .inside holds among, shape⟩

  /-- The located atoms of a list of placed worlds at `parent` come from one of the worlds: its marker, or a position
  in it. -/
  theorem locatedList_at : ∀ (parent : String) (worlds : List Placed),
      (∀ world ∈ inner.innerList (Placed.erase.eraseList worlds), ∃ name : String, world.boundary = [.fvar name]) →
      ∀ located ∈ locatedAtoms.locatedList parent worlds, ∃ (child : Placed) (rest : List Placed),
        worlds.Perm (child :: rest) ∧
        ((∃ name : String, child.boundary = [.fvar name] ∧
            located = .apply "LAmb" [.fvar parent, .fvar child.location, .fvar name]) ∨ Origin child located)
    | _, [], _, _, member => absurd member List.not_mem_nil
    | parent, child :: worlds, named, located, member => by
        rw [locatedAtoms.locatedList, List.mem_append, locatedAtoms_eq] at member
        rcases member with inChild | inRest
        · rcases List.mem_append.mp inChild with marked | deeper
          · obtain ⟨name, boundaryIs⟩ := named child.erase (by simp [Placed.erase.eraseList, inner.innerList])
            rw [Placed.boundary_erase] at boundaryIs
            rw [Placed.boundary_erase, boundaryIs] at marked
            simp only [markerAt, List.mem_singleton] at marked
            exact ⟨child, worlds, .refl _, .inl ⟨name, boundaryIs, marked⟩⟩
          · exact ⟨child, worlds, .refl _, .inr (located_at child
              (fun world member => named world (by simp [Placed.erase.eraseList, inner.innerList, member]))
              located deeper)⟩
        · obtain ⟨found, rest, among, origin⟩ := locatedList_at parent worlds
            (fun world member => named world (by simp [Placed.erase.eraseList, inner.innerList, member]))
            located inRest
          exact ⟨found, child :: rest, (among.cons child).trans (.swap _ _ _), origin⟩
end

end PlacedContext

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
