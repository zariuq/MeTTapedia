module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.WorldProcesses
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Realization
public import Mettapedia.Languages.ProcessCalculi.Ambient.EncodingReacts
public import Mettapedia.Languages.ProcessCalculi.Ambient.EncodingTyped

/-!
# Nested worlds read back under their issued names

A state reads back as its root's process with the issued names restricted (`readback`). The equivalences of mobile
ambients with restriction are stated over free names, and closing a name is not a congruence of them in general. So the
read-back is taken apart the other way round: the names are closed in the world first (`World.map`), and the world with
closed names reads back, in the context of the restrictions, as the closed process (`toProcess_map`). Every lemma of
`Nested.WorldProcesses` holds in any context of bound names, so it applies to the closed world as it stands.

* **Maps on worlds and positions** (`World.map`, `Context.map`): a map on atoms commutes with positions (`fill_map`)
  and keeps worlds the same up to order (`World.Equiv.map`).
* **Closed worlds are typed** (`Typed.map`, `closed_typed`): closing the names of a world of typed atoms over free
  names makes a world typed in the context of the names.
* **Restriction leaves a world** (`fill_extrude`): a restriction at a position of a world is equivalent to the
  restriction around the whole world, everything outside the position lifted past it.
* **The read-back of a state** (`readback_closed`, `readback_congr`, `readback_facts`): the restrictions around the
  closed world's process, a closed typed object; closed worlds with equivalent processes read back as equivalent
  processes, and a sound state shows at most one source state (`shows_unique`): two enumerations of its issued names
  differ by an order of the restrictions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested

universe u v

/-! ## Maps on worlds and positions -/

namespace World

variable {T : Type u} {U : Type v}

/-- **A world with a map on its atoms**, on boundaries and inside, at every depth. -/
def map (f : T → U) : World T → World U
  | mk boundary atoms worlds => mk (boundary.map f) (atoms.map f) (mapList worlds)
where
  /-- A list of worlds with the map on their atoms. -/
  mapList : List (World T) → List (World U)
    | [] => []
    | world :: worlds => map f world :: mapList worlds

theorem mapList_eq (f : T → U) : ∀ worlds : List (World T), map.mapList f worlds = worlds.map (map f)
  | [] => rfl
  | world :: worlds => by rw [map.mapList, mapList_eq f worlds, List.map_cons]

@[simp] theorem map_mk (f : T → U) (boundary atoms : List T) (worlds : List (World T)) :
    (mk boundary atoms worlds).map f = mk (boundary.map f) (atoms.map f) (worlds.map (map f)) := by
  rw [map, mapList_eq]

@[simp] theorem boundary_map (f : T → U) : ∀ world : World T, (world.map f).boundary = world.boundary.map f
  | mk _ _ _ => by rw [map_mk, boundary_mk, boundary_mk]

/-- **A map keeps worlds the same up to order.** -/
theorem Equiv.map (f : T → U) : ∀ {world world' : World T}, Equiv world world' → Equiv (world.map f) (world'.map f)
  | _, _, .mk boundaryPerm atomsPerm worldsPerm related => by
      rw [map_mk, map_mk]
      exact .mk (boundaryPerm.map f) (atomsPerm.map f) (worldsPerm.map _) (mapRelated related)
where
  /-- Lists of worlds related world by world stay related under the map. -/
  mapRelated : ∀ {first second : List (World T)}, List.Forall₂ Equiv first second →
      List.Forall₂ Equiv (first.map (World.map f)) (second.map (World.map f))
    | _, _, .nil => .nil
    | _, _, .cons here rest => .cons (Equiv.map f here) (mapRelated rest)

end World

namespace Context

variable {T : Type u} {U : Type v}

/-- **A position with a map on its atoms.** -/
def map (f : T → U) : Context T → Context U
  | hole => hole
  | inside boundary atoms worldsRest context =>
      inside (boundary.map f) (atoms.map f) (worldsRest.map (World.map f)) (context.map f)

/-- **A map commutes with filling a position.** -/
theorem fill_map (f : T → U) : ∀ (context : Context T) (world : World T),
    (context.fill world).map f = (context.map f).fill (world.map f)
  | hole, _ => rfl
  | inside _ _ _ context, world => by
      simp only [fill, map, World.map_mk, List.map_cons, fill_map f context world]

/-- **The boundary of a filled position under a map**, when the world at the position has the mapped boundary. -/
theorem boundary_fill_map (f : T → U) : ∀ (context : Context T) {world : World T} {world' : World U},
    world'.boundary = world.boundary.map f → ((context.map f).fill world').boundary = (context.fill world).boundary.map f
  | hole, _, _, same => same
  | inside _ _ _ _, _, _, _ => by simp only [map, fill, World.boundary_mk]

end Context

namespace Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr CollType)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList_eq_map closeFVar)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex ProcEquiv SortedEquiv Members IsOrder bag_typed bag_fill
  restrict_typed restrict_fill extrusion_equivalent lift_typed restricts_typed restricts_congr isObject_restricts
  isObject_closeFVar block_reorder_equivalent orders_reorders orders_complete rename)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (canonA canonA_eq_iff)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc coreSignature)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock amb_typed amb_fill boundary_equivalent)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType amb_inv nu_inv)
open Mettapedia.Languages.ProcessCalculi.Ambient.Steps (liftBVars_bag)

/-! ## Reading a mapped world back -/

private theorem headD_map {f : Pattern → Pattern} (zero : f (.apply "AZero" []) = .apply "AZero" []) :
    ∀ list : List Pattern, (list.map f).headD (.apply "AZero" []) = f (list.headD (.apply "AZero" []))
  | [] => by rw [List.map_nil, List.headD_nil, zero]
  | _ :: _ => by rw [List.map_cons, List.headD_cons, List.headD_cons]

/-- **A world mapped reads back as its process mapped**, for a map through bags and ambients that keeps inaction. -/
theorem toProcess_map {f : Pattern → Pattern}
    (bag : ∀ elements, f (.collection .hashBag elements none) = .collection .hashBag (elements.map f) none)
    (ambient : ∀ name content, f (.apply "AAmb" [name, content]) = .apply "AAmb" [f name, f content])
    (zero : f (.apply "AZero" []) = .apply "AZero" []) :
    ∀ world : World Pattern, toProcess (world.map f) = f (toProcess world)
  | .mk boundary atoms worlds => by
      rw [World.map_mk, toProcess_mk, toProcess_mk, bag, List.map_append, List.map_map, List.map_map, ambients worlds]
where
  /-- The ambients of a list of mapped worlds. -/
  ambients : ∀ worlds : List (World Pattern), worlds.map (ambientOf ∘ World.map f) = worlds.map (f ∘ ambientOf)
    | [] => rfl
    | world :: worlds => by
        rw [List.map_cons, List.map_cons, ambients worlds, Function.comp_apply, Function.comp_apply, ambientOf, ambientOf,
          ambient, World.boundary_map, headD_map zero, toProcess_map bag ambient zero world]

private theorem lift_ambient (cutoff shift : Nat) (name content : Pattern) :
    liftBVars cutoff shift (.apply "AAmb" [name, content]) =
      .apply "AAmb" [liftBVars cutoff shift name, liftBVars cutoff shift content] := by
  simp [liftBVars]

private theorem lift_zero (cutoff shift : Nat) : liftBVars cutoff shift (.apply "AZero" []) = .apply "AZero" [] := by
  simp [liftBVars]

/-- **A world lifted reads back as its process lifted.** -/
theorem toProcess_lift (cutoff shift : Nat) (world : World Pattern) :
    toProcess (world.map (liftBVars cutoff shift)) = liftBVars cutoff shift (toProcess world) :=
  toProcess_map (liftBVars_bag cutoff shift) (lift_ambient cutoff shift) (lift_zero cutoff shift) world

/-- The ambient of a lifted world is the lifted ambient. -/
theorem ambientOf_lift (cutoff shift : Nat) (world : World Pattern) :
    ambientOf (world.map (liftBVars cutoff shift)) = liftBVars cutoff shift (ambientOf world) := by
  rw [ambientOf, ambientOf, lift_ambient, World.boundary_map, headD_map (lift_zero cutoff shift), toProcess_lift]

/-! ## Typed worlds under maps -/

variable {bound : List TypeExpr}

/-- **A map that keeps processes and names typed keeps a world typed**, from one context of bound variables to
another. -/
theorem Typed.map {bound' : List TypeExpr} {f : Pattern → Pattern}
    (processes : ∀ pattern, HasType ambientCoreCalc nameContext bound pattern procType →
      HasType ambientCoreCalc nameContext bound' (f pattern) procType)
    (names : ∀ pattern, HasType ambientCoreCalc nameContext bound pattern nameType →
      HasType ambientCoreCalc nameContext bound' (f pattern) nameType) :
    ∀ {world : World Pattern}, Typed bound world → Typed bound' (world.map f) := by
  intro world typed
  induction typed with
  | @mk boundary atoms worlds atomsTyped named _ recurse =>
      rw [World.map_mk]
      refine .mk (fun atom member => ?_) (fun world member => ?_) (fun world member => ?_)
      · obtain ⟨original, originalIn, rfl⟩ := List.mem_map.mp member
        exact processes original (atomsTyped original originalIn)
      · obtain ⟨original, originalIn, rfl⟩ := List.mem_map.mp member
        obtain ⟨name, boundaryIs, nameTyped⟩ := named original originalIn
        exact ⟨f name, by rw [World.boundary_map, boundaryIs, List.map_cons, List.map_nil], names name nameTyped⟩
      · obtain ⟨original, originalIn, rfl⟩ := List.mem_map.mp member
        exact recurse original originalIn

/-- **A typed world lifted past bound variables is typed under them.** -/
theorem Typed.lift (inserted : List TypeExpr) {world : World Pattern} (typed : Typed bound world) :
    Typed (inserted ++ bound) (world.map (liftBVars 0 inserted.length)) :=
  Typed.map (fun _ typed => by simpa using lift_typed (inner := []) (inserted := inserted) (outer := bound) typed)
    (fun _ typed => by simpa using lift_typed (inner := []) (inserted := inserted) (outer := bound) typed) typed

/-! ## Restriction leaves a world -/

/-- **A restriction at a position leaves the world**: when the world at a position is equivalent to a restriction
around another, the whole is equivalent to the restriction around the whole with the other at the position and
everything outside the position lifted past the restriction. -/
theorem fill_extrude : ∀ (context : Context Pattern) {world world' : World Pattern},
    Typed bound (context.fill world) → world'.boundary = world.boundary.map (liftBVars 0 1) →
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound (toProcess world)
      (.apply "ANu" [.lambda none (toProcess world')]) →
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound (toProcess (context.fill world))
      (.apply "ANu" [.lambda none (toProcess ((context.map (liftBVars 0 1)).fill world'))])
  | .hole, _, _, _, _, equivalent => equivalent
  | .inside boundary atoms worldsRest context, world, world', typed, same, equivalent => by
      simp only [Context.fill, Context.map] at typed ⊢
      have members := members_typed typed
      obtain ⟨name, named, nameTyped⟩ := typed.named (context.fill world) List.mem_cons_self
      have innerTyped := typed.inner (context.fill world) List.mem_cons_self
      have recurse := fill_extrude context innerTyped same equivalent
      have bodyTyped : HasType ambientCoreCalc nameContext (nameType :: bound)
          (toProcess ((context.map (liftBVars 0 1)).fill world')) procType :=
        nu_inv ((SortedEquiv.typed_iff recurse).mp (toProcess_typed innerTyped))
      have liftedName : HasType ambientCoreCalc nameContext (nameType :: bound) (liftBVars 0 1 name) nameType := by
        simpa using lift_typed (language := ambientCoreCalc) (inner := []) (inserted := [nameType]) (outer := bound)
          nameTyped
      have atomsMembers : Members ambientCoreCalc ambientBlock nameContext bound atoms :=
        fun element member => members element (List.mem_append_left _ member)
      have restMembers : Members ambientCoreCalc ambientBlock nameContext bound (worldsRest.map ambientOf) :=
        fun element member => members element (List.mem_append_right _ (List.mem_cons_of_mem _ member))
      have newName : ((context.map (liftBVars 0 1)).fill world').boundary = [liftBVars 0 1 name] := by
        rw [Context.boundary_fill_map (liftBVars 0 1) context same, named, List.map_cons, List.map_nil]
      -- the ambient at the position: its restriction leaves it
      have ambientStep : ProcEquiv ambientCoreCalc ambientBlock nameContext bound
          (.apply "AAmb" [name, toProcess (context.fill world)])
          (.apply "ANu" [.lambda none (.apply "AAmb" [liftBVars 0 1 name,
            toProcess ((context.map (liftBVars 0 1)).fill world')])]) :=
        .trans _ _ _ (amb_fill nameTyped recurse) (boundary_equivalent nameTyped bodyTyped)
      -- the restriction moves to the front of the bag and leaves it
      have front := bag_reorder (atomsMembers.append (Members.cons (amb_typed nameTyped (toProcess_typed innerTyped))
        restMembers))
        (List.perm_middle (a := Pattern.apply "AAmb" [name, toProcess (context.fill world)]) (l₁ := atoms)
          (l₂ := worldsRest.map ambientOf))
      have moved := bag_fill (language := ambientCoreCalc) (block := ambientBlock) (before := []) (rest := none)
        Members.nil (atomsMembers.append restMembers) ambientStep
      simp only [List.nil_append] at moved
      have extruded := extrusion_equivalent (language := ambientCoreCalc) (block := ambientBlock)
        (body := .apply "AAmb" [liftBVars 0 1 name, toProcess ((context.map (liftBVars 0 1)).fill world')])
        (amb_typed liftedName bodyTyped) (atomsMembers.append restMembers)
      -- under the restriction, the lifted atoms go back in front
      have liftedMembers : Members ambientCoreCalc ambientBlock nameContext (nameType :: bound)
          ((atoms ++ worldsRest.map ambientOf).map (liftBVars 0 1)) := by
        simpa using (atomsMembers.append restMembers).lift [nameType]
      have back : ProcEquiv ambientCoreCalc ambientBlock nameContext (nameType :: bound)
          (.collection .hashBag (.apply "AAmb" [liftBVars 0 1 name,
            toProcess ((context.map (liftBVars 0 1)).fill world')] ::
            (atoms ++ worldsRest.map ambientOf).map (liftBVars 0 1)) none)
          (.collection .hashBag (atoms.map (liftBVars 0 1) ++ ambientOf ((context.map (liftBVars 0 1)).fill world') ::
            (worldsRest.map (World.map (liftBVars 0 1))).map ambientOf) none) := by
        rw [ambientOf_named newName, List.map_map]
        have ambientsLifted : worldsRest.map (ambientOf ∘ World.map (liftBVars 0 1)) =
            worldsRest.map (liftBVars 0 1 ∘ ambientOf) :=
          List.map_congr_left fun world _ => ambientOf_lift 0 1 world
        rw [ambientsLifted, List.map_append, ← List.map_map]
        exact bag_reorder (Members.cons (amb_typed liftedName bodyTyped) (by rw [← List.map_append]; exact liftedMembers))
          List.perm_middle.symm
      rw [toProcess_mk, toProcess_mk, List.map_cons, List.map_cons, ambientOf_named named]
      exact .trans _ _ _ front (.trans _ _ _ moved (.trans _ _ _ extruded (restrict_fill back)))

/-! ## Closing names in a world -/

/-- **A world with names closed reads back as its process with the names closed.** -/
theorem toProcess_close (depth : Nat) (names : List String) (world : World Pattern) :
    toProcess (world.map (closeNamesAt depth names)) = closeNamesAt depth names (toProcess world) :=
  toProcess_map (fun elements => closeNamesAt_collection depth names .hashBag elements none)
    (fun name content => by simp [closeNamesAt_apply]) (by simp [closeNamesAt_apply]) world

/-- **A typed world over free names, its names closed, is typed in the context of the names.** -/
theorem Typed.close {world : World Pattern} (typed : Typed [] world) (names : List String) :
    Typed (List.replicate names.length nameType) (world.map (closeNamesAt 0 names)) :=
  Typed.map (fun _ typed => closeNamesAt_typed typed (fun _ => rfl) names) (fun _ typed => closeNamesAt_typed typed (fun _ => rfl) names) typed

/-! ## The read-back of a state -/

/-- **The read-back is the restrictions around the closed world's process.** -/
theorem readback_closed (names : List String) (world : World Pattern) :
    readback names world =
      Prenex.restricts ambientBlock names.length (toProcess (world.map (closeNamesAt 0 names))) := by
  rw [readback, toProcess_close]

/-- **Closed worlds with equivalent processes read back as equivalent processes.** -/
theorem readback_congr {names : List String} {world world' : World Pattern}
    (equivalent : ProcEquiv ambientCoreCalc ambientBlock nameContext (List.replicate names.length nameType)
      (toProcess (world.map (closeNamesAt 0 names))) (toProcess (world'.map (closeNamesAt 0 names)))) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext [] (readback names world) (readback names world') := by
  rw [readback_closed, readback_closed]
  exact restricts_congr names.length (by rw [List.append_nil]; exact equivalent)

/-- **A world of typed object atoms whose worlds inside are named reads back as a closed typed object.** -/
theorem readback_facts (names : List String) {world : World Pattern}
    (typed : ∀ atom ∈ allAtoms world, HasType ambientCoreCalc nameContext [] atom procType ∧
      isObjectPattern atom = true)
    (named : ∀ inside ∈ inner world, ∃ name : String, inside.boundary = [.fvar name]) :
    HasType ambientCoreCalc nameContext [] (readback names world) procType ∧
      isObjectPattern (readback names world) = true := by
  obtain ⟨processTyped, processObject, -⟩ := toProcess_facts world typed named
  refine ⟨restricts_typed names.length (by rw [List.append_nil]; exact closeNamesAt_typed processTyped (fun _ => rfl) names), ?_⟩
  rw [readback, isObject_restricts, isObject_closeNamesAt]
  exact processObject

/-- **A sound state shows at most one source state**: two enumerations of its issued names differ by an order of the
restrictions, and reordered restrictions are equivalent. -/
theorem shows_unique {publicNames : Finset String} {a b : Pattern} {σ : State} (sound : Sound publicNames σ)
    (first : Shows a σ) (second : Shows b σ) : a = b := by
  obtain ⟨names, distinct, members, rfl⟩ := first
  obtain ⟨names', distinct', members', rfl⟩ := second
  have permutation : names.Perm names' :=
    (List.perm_ext_iff_of_nodup distinct distinct').mpr fun name => (members name).trans (members' name).symm
  obtain ⟨order, isOrder, renames⟩ := closeNamesAt_perm permutation distinct
  obtain ⟨processTyped, processObject, -⟩ := toProcess_facts σ.1 sound.typed sound.named
  have closedTyped := closeNamesAt_typed processTyped (fun _ => rfl) names
  have reordered := block_reorder_equivalent (language := ambientCoreCalc) (block := ambientBlock) (bound := [])
    (orders_reorders _ _ (orders_complete _ _ isOrder)) (components := [closeNamesAt 0 names (toProcess σ.1)])
    (Members.cons (by rw [List.append_nil]; exact closedTyped) Members.nil)
  have firstFacts := readback_facts names sound.typed sound.named
  have secondFacts := readback_facts names' sound.typed sound.named
  have equivalent : ProcEquiv ambientCoreCalc ambientBlock nameContext [] (readback names σ.1) (readback names' σ.1) := by
    have same : readback names' σ.1 = Prenex.toPattern ambientBlock
        ⟨names.length, [closeNamesAt 0 names (toProcess σ.1)].map (rename (Prenex.permute names.length order))⟩ := by
      rw [readback, renames _ (closed_of_typed processTyped), permutation.length_eq]
      rfl
    rw [same]
    exact reordered.2
  exact (canonA_eq_iff nameContext_names firstFacts.1 firstFacts.2 secondFacts.1 secondFacts.2).mpr equivalent

#print axioms fill_extrude
#print axioms shows_unique

end Ambients

end Mettapedia.GSLT.Compilation.Hosting.Nested
