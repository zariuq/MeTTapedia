module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.PlacedPositions

/-!
# Where the redexes of a named block come from

The components of the named block of a placement (`namedBlock`) are its located atoms (`rootLocated`) with names
closed. A reaction of the located calculus takes a capability `LIn/LOut/LOpen[p, n, K]` and markers `LAmb[p, ℓ, m]`;
each of them comes from a world of the state.

* **Closing and renaming keep applications** (`closeNamesAt_eq_apply`, `rename_eq_apply`): a pattern closed or
  renamed to an application is an application with the same label.
* **The located form at the top**: no core constructor is a marker or a capability of the located calculus
  (`core_label_not_located`), so a typed process read located is no marker (`encode_ne_marker`), and it is a
  capability only as an ambient capability read located (`encode_eq_capability`).
* **Where a capability comes from** (`capability_origin`): in a sound state, it is a capability atom of the world at a
  position, over a name, located at that world's location.
* **Where a marker comes from** (`marker_origin`): it is the marker of a named world that the world at a position
  holds.

Both hold whatever names are closed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Substitution (closeFVar)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext hasType_apply_inversion)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (rename rename_apply rename_bvar rename_fvar rename_lambda
  rename_multiLambda rename_subst rename_collection isObject_apply_member)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (encode prefix_inv name_cases_ambient)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (markers capabilities ambientCapability
  ambientCapability_mem)

/-! ## Closing and renaming keep applications -/

/-- **Renaming keeps an application**: a pattern renamed to an application is one, with the same label. -/
theorem rename_eq_apply {relabel : Nat → Nat} {pattern : Pattern} {label : String} {arguments : List Pattern}
    (renamed : rename relabel pattern = .apply label arguments) :
    ∃ arguments', pattern = .apply label arguments' ∧ arguments = arguments'.map (rename relabel) := by
  cases pattern with
  | apply label' arguments' =>
      rw [rename_apply, Pattern.apply.injEq] at renamed
      obtain ⟨rfl, rfl⟩ := renamed
      exact ⟨_, rfl, rfl⟩
  | bvar => simp [rename_bvar] at renamed
  | fvar => simp [rename_fvar] at renamed
  | lambda => simp [rename_lambda] at renamed
  | multiLambda => simp [rename_multiLambda] at renamed
  | subst => simp [rename_subst] at renamed
  | collection => simp [rename_collection] at renamed

/-- **Closing a name keeps an application**: a pattern closed to an application is one, with the same label. -/
theorem closeFVar_eq_apply {level : Nat} {name : String} {pattern : Pattern} {label : String}
    {arguments : List Pattern} (closed : closeFVar level name pattern = .apply label arguments) :
    ∃ arguments', pattern = .apply label arguments' ∧ arguments = arguments'.map (closeFVar level name) := by
  cases pattern with
  | apply label' arguments' =>
      simp only [closeFVar, Pattern.apply.injEq] at closed
      obtain ⟨rfl, rfl⟩ := closed
      exact ⟨_, rfl, rfl⟩
  | fvar other =>
      simp only [closeFVar] at closed
      split at closed <;> cases closed
  | _ => simp [closeFVar] at closed

/-- **Closing names keeps an application**: a pattern closed to an application is one, with the same label. -/
theorem closeNamesAt_eq_apply {depth : Nat} : ∀ {names : List String} {pattern : Pattern} {label : String}
    {arguments : List Pattern}, closeNamesAt depth names pattern = .apply label arguments →
      ∃ arguments', pattern = .apply label arguments' ∧ arguments = arguments'.map (closeNamesAt depth names)
  | [], _, _, _, closed => ⟨_, closed, (List.map_id _).symm⟩
  | _ :: _, _, _, _, closed => by
      obtain ⟨_, deeper, rfl⟩ := closeFVar_eq_apply closed
      obtain ⟨arguments, rfl, rfl⟩ := closeNamesAt_eq_apply deeper
      exact ⟨arguments, rfl, by rw [List.map_map]; rfl⟩

/-! ## The located form at the top -/

/-- **A core constructor is neither a marker nor a capability of the located calculus.** -/
theorem core_label_not_located {free : FreeTypeContext} {bound : List TypeExpr} {label : String}
    {arguments : List Pattern} {type : TypeExpr}
    (typed : HasType ambientCoreCalc free bound (.apply label arguments) type) :
    label ∉ markers ∧ label ∉ capabilities := by
  obtain ⟨rule, member, rfl, -⟩ := hasType_apply_inversion typed
  have apart : ∀ rule ∈ ambientCoreCalc.terms, rule.label ∉ markers ∧ rule.label ∉ capabilities := by decide
  exact apart rule member

/-- **No located atom is a marker.** -/
theorem encode_ne_marker {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {atom : Pattern}
    (typed : HasType ambientCoreCalc free bound atom type) (relabel : Nat → Nat) (here : Pattern)
    (arguments : List Pattern) : encode relabel here atom ≠ .apply "LAmb" arguments := by
  have core : ∀ label arguments', atom = .apply label arguments' → label ∉ markers := fun _ _ same =>
    (core_label_not_located (same ▸ typed)).1
  intro shape
  unfold encode at shape
  -- the six alternatives of `encode`: four of applications, then a bag, then any other pattern
  split at shape
  rotate_right 2
  · -- a bag reads located as a bag
    cases shape
  · -- any other pattern is only renamed, keeping its label
    obtain ⟨_, same, -⟩ := rename_eq_apply shape
    exact core _ _ same (by decide)
  -- an application reads located as a located constructor, or renamed with its label
  all_goals
    split_ifs at shape <;> simp only [rename_apply, Pattern.apply.injEq] at shape
  all_goals first
    | exact absurd shape.1 (by decide)
    | exact core _ _ rfl (by rw [shape.1]; decide)

/-- **A located atom with a capability's label is the capability, located.** -/
theorem encode_eq_capability {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {atom : Pattern}
    (typed : HasType ambientCoreCalc free bound atom type) {relabel : Nat → Nat} {here : Pattern} {label : String}
    (listed : label ∈ capabilities) {arguments : List Pattern}
    (shape : encode relabel here atom = .apply label arguments) :
    ∃ name process, atom = .apply (ambientCapability label) [name, process] ∧
      arguments = [here, rename relabel name, encode relabel here process] := by
  have core : ∀ label' arguments', atom = .apply label' arguments' → label' ∉ capabilities := fun _ _ same =>
    (core_label_not_located (same ▸ typed)).2
  unfold encode at shape
  -- the six alternatives of `encode`: four of applications, then a bag, then any other pattern
  split at shape
  rotate_right 2
  · -- a bag reads located as a bag
    cases shape
  · -- any other pattern is only renamed, keeping its label
    obtain ⟨_, same, -⟩ := rename_eq_apply shape
    exact absurd listed (core _ _ same)
  -- an application reads located as a located constructor, or renamed with its label
  all_goals
    split_ifs at shape <;> simp only [rename_apply, Pattern.apply.injEq] at shape <;> obtain ⟨rfl, rfl⟩ := shape
  all_goals first
    | exact absurd listed (by decide)
    | exact absurd listed (core _ _ rfl)
    | exact ⟨_, _, by subst_vars; simp [ambientCapability], rfl⟩

/-! ## Atoms at positions -/

theorem allAtomsList_eq_flatMap : ∀ worlds : List (World Pattern),
    allAtoms.allAtomsList worlds = worlds.flatMap allAtoms
  | [] => rfl
  | world :: worlds => by rw [allAtoms.allAtomsList, allAtomsList_eq_flatMap worlds, List.flatMap_cons]

/-- **An atom of the world at a position is an atom of the whole**, the locations erased. -/
theorem PlacedContext.Holds.mem_allAtoms {context : PlacedContext} {world whole : Placed}
    (holds : PlacedContext.Holds context world whole) {atom : Pattern} (member : atom ∈ world.atoms) :
    atom ∈ allAtoms whole.erase := by
  induction holds with
  | hole world =>
      obtain ⟨_, _, _, _⟩ := world
      rw [Placed.erase_mk, allAtoms]
      exact List.mem_append_left _ member
  | inside _ among recurse =>
      rw [Placed.erase_mk, allAtoms, allAtomsList_eq_flatMap]
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_, List.mem_map.mpr ⟨_, among.symm.subset List.mem_cons_self, rfl⟩, recurse member⟩)

/-! ## Where the redexes come from -/

/-- **A capability of the named block is a capability atom of a world, located there.** -/
theorem capability_origin {publicNames : Finset String} {σ : State} (sound : Sound publicNames σ)
    {names : List String} {placed : Placed} (placement : Placement names σ.1 placed)
    {label : String} (listed : label ∈ capabilities) {depth : Nat} {closedNames : List String}
    {at' name continuation : Pattern}
    (member : .apply label [at', name, continuation] ∈ (rootLocated placed).map (closeNamesAt depth closedNames)) :
    ∃ (context : PlacedContext) (world : Placed) (ambientName : String) (process : Pattern),
      PlacedContext.Holds context world placed ∧
      .apply (ambientCapability label) [.fvar ambientName, process] ∈ world.atoms ∧
      at' = closeNamesAt depth closedNames (.fvar world.location) ∧
      name = closeNamesAt depth closedNames (.fvar ambientName) ∧
      continuation = closeNamesAt depth closedNames (locate world.location process) := by
  obtain ⟨located, inRoot, closed⟩ := List.mem_map.mp member
  obtain ⟨arguments, rfl, argumentsIs⟩ := closeNamesAt_eq_apply closed
  obtain ⟨context, world, holds, origin⟩ :=
    PlacedContext.located_at placed (by rw [placement.places]; exact sound.named) _ inRoot
  rcases origin with ⟨atom, inAtoms, locatedIs⟩ | ⟨_, -, _, -, markerIs⟩
  · obtain ⟨typed, object⟩ := sound.typed atom (placement.places ▸ holds.mem_allAtoms inAtoms)
    obtain ⟨_, process, rfl, rfl⟩ := encode_eq_capability typed listed locatedIs.symm
    rcases name_cases_ambient (prefix_inv (ambientCapability_mem listed) typed).1 rfl
        (isObject_apply_member (before := []) (after := [process]) object) with
      ⟨_, -, found⟩ | ⟨ambientName, rfl, -⟩
    · simp at found
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at argumentsIs
      obtain ⟨rfl, rfl, rfl⟩ := argumentsIs
      exact ⟨context, world, ambientName, process, holds, inAtoms, rfl, rfl, rfl⟩
  · obtain ⟨rfl, -⟩ := Pattern.apply.inj markerIs
    exact absurd listed (by decide)

/-- **A marker of the named block is the marker of a world inside a world.** -/
theorem marker_origin {publicNames : Finset String} {σ : State} (sound : Sound publicNames σ)
    {names : List String} {placed : Placed} (placement : Placement names σ.1 placed) {depth : Nat}
    {closedNames : List String} {at' child name : Pattern}
    (member : .apply "LAmb" [at', child, name] ∈ (rootLocated placed).map (closeNamesAt depth closedNames)) :
    ∃ (context : PlacedContext) (world inner : Placed) (innerName : String),
      PlacedContext.Holds context world placed ∧ inner ∈ world.worlds ∧ inner.boundary = [.fvar innerName] ∧
      at' = closeNamesAt depth closedNames (.fvar world.location) ∧
      child = closeNamesAt depth closedNames (.fvar inner.location) ∧
      name = closeNamesAt depth closedNames (.fvar innerName) := by
  obtain ⟨located, inRoot, closed⟩ := List.mem_map.mp member
  obtain ⟨arguments, rfl, argumentsIs⟩ := closeNamesAt_eq_apply closed
  obtain ⟨context, world, holds, origin⟩ :=
    PlacedContext.located_at placed (by rw [placement.places]; exact sound.named) _ inRoot
  rcases origin with ⟨atom, inAtoms, locatedIs⟩ | ⟨inner, inWorlds, innerName, boundaryIs, markerIs⟩
  · exact absurd locatedIs.symm
      (encode_ne_marker (sound.typed atom (placement.places ▸ holds.mem_allAtoms inAtoms)).1 id _ arguments)
  · obtain ⟨-, rfl⟩ := Pattern.apply.inj markerIs
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at argumentsIs
    obtain ⟨rfl, rfl, rfl⟩ := argumentsIs
    exact ⟨context, world, inner, innerName, holds, inWorlds, boundaryIs, rfl, rfl, rfl⟩

#print axioms encode_ne_marker
#print axioms encode_eq_capability
#print axioms capability_origin
#print axioms marker_origin

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
