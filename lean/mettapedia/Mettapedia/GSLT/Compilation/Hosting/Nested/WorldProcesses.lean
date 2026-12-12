module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
import all Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
public import Mettapedia.Languages.ProcessCalculi.Ambient.FullEquivalences
import all Mettapedia.Languages.ProcessCalculi.Ambient.FullEquivalences
public import Mettapedia.Languages.ProcessCalculi.Ambient.ReadReactions
import all Mettapedia.Languages.ProcessCalculi.Ambient.ReadReactions
public import Mettapedia.Languages.ProcessCalculi.Ambient.EncodingSteps
import all Mettapedia.Languages.ProcessCalculi.Ambient.EncodingSteps
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mettapedia.GSLT.Compilation.Hosting.Nested.Placement
import all Mettapedia.GSLT.Compilation.Hosting.Nested.Store
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationObjects
import all Mettapedia.Languages.ProcessCalculi.Ambient.EncodingLaws
import all Mettapedia.Languages.ProcessCalculi.Ambient.LocatedReacts
/-!
# The processes of nested worlds

A world reads back as the bag of its atoms and of the ambients its worlds are (`toProcess`). This file shows what that
process does when the store fires, in any context of bound names.

* **Typed worlds** (`Typed`): the atoms are processes and each world inside is named by one name, at every depth. Their
  processes are processes (`toProcess_typed`).
* **Order does not matter** (`toProcess_equiv`): worlds that are the same up to order read back as equivalent processes,
  and so does a world and the world at a position it holds (`holds_equiv`).
* **Positions** (`fill_equiv`, `fill_step`): equivalent worlds at a position make equivalent worlds, and a step of a
  world at a position is a step of the whole.
* **Heating** (`split_equiv`, `clear_equiv`, `enclose_equiv`): the heating firings read back as equivalent processes.
* **Reactions** (`open_step`, `enter_step`, `exit_step`): the reacting firings read back as steps of mobile ambients,
  up to equivalence.

Each firing is read at its arranged form (`Fire.arranged`): the world it fires at, with the atoms it takes and reads
first and the worlds it takes first, written exactly as the rule writes them. A world is the same as its arranged form up
to order, so the two read back as equivalent processes.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (ProcEquiv SortedEquiv Members BlockSignature bag_typed bag_fill
  collection_congr forall₂_imp_mem forall₂_partner_left)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc coreSignature)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock amb_typed amb_fill AmbNuRawStep)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType amb_inv bag_inv prefix_inv)

/-! ## The ambient of a world -/

/-- **The ambient a world is**: its name around its process. -/
def ambientOf (world : World Pattern) : Pattern :=
  .apply "AAmb" [world.boundary.headD (.apply "AZero" []), toProcess world]

theorem ambientsOf_eq_map : ∀ worlds : List (World Pattern), toProcess.ambientsOf worlds = worlds.map ambientOf
  | [] => rfl
  | world :: worlds => by simp only [toProcess.ambientsOf, ambientsOf_eq_map worlds, ambientOf, List.map_cons]

theorem toProcess_mk (boundary atoms : List Pattern) (worlds : List (World Pattern)) :
    toProcess (.mk boundary atoms worlds) = .collection .hashBag (atoms ++ worlds.map ambientOf) none := by
  rw [toProcess, ambientsOf_eq_map]

@[simp] theorem ambientOf_mk (name : Pattern) (atoms : List Pattern) (worlds : List (World Pattern)) :
    ambientOf (.mk [name] atoms worlds) = .apply "AAmb" [name, toProcess (.mk [name] atoms worlds)] := rfl

theorem ambientOf_named {world : World Pattern} {name : Pattern} (named : world.boundary = [name]) :
    ambientOf world = .apply "AAmb" [name, toProcess world] := by
  rw [ambientOf, named, List.headD_cons]

/-! ## Typed worlds -/

/-- **A typed world** in a context of bound variables: its atoms are processes, and each world inside it is named by one
name and typed, at every depth. -/
inductive Typed (bound : List TypeExpr) : World Pattern → Prop
  | mk {boundary atoms : List Pattern} {worlds : List (World Pattern)}
      (atomsTyped : ∀ atom ∈ atoms, HasType ambientCoreCalc nameContext bound atom procType)
      (named : ∀ world ∈ worlds,
        ∃ name, world.boundary = [name] ∧ HasType ambientCoreCalc nameContext bound name nameType)
      (inner : ∀ world ∈ worlds, Typed bound world) :
      Typed bound (.mk boundary atoms worlds)

variable {bound : List TypeExpr}

theorem Typed.atoms {boundary atoms : List Pattern} {worlds : List (World Pattern)}
    (typed : Typed bound (.mk boundary atoms worlds)) :
    ∀ atom ∈ atoms, HasType ambientCoreCalc nameContext bound atom procType := by
  cases typed with
  | mk atomsTyped _ _ => exact atomsTyped

theorem Typed.named {boundary atoms : List Pattern} {worlds : List (World Pattern)}
    (typed : Typed bound (.mk boundary atoms worlds)) :
    ∀ world ∈ worlds, ∃ name, world.boundary = [name] ∧ HasType ambientCoreCalc nameContext bound name nameType := by
  cases typed with
  | mk _ named _ => exact named

theorem Typed.inner {boundary atoms : List Pattern} {worlds : List (World Pattern)}
    (typed : Typed bound (.mk boundary atoms worlds)) : ∀ world ∈ worlds, Typed bound world := by
  cases typed with
  | mk _ _ inner => exact inner

/-- **A named world's ambient** is a process. -/
theorem ambientOf_typed {world : World Pattern}
    (named : ∃ name, world.boundary = [name] ∧ HasType ambientCoreCalc nameContext bound name nameType)
    (typed : HasType ambientCoreCalc nameContext bound (toProcess world) procType) :
    HasType ambientCoreCalc nameContext bound (ambientOf world) procType := by
  obtain ⟨name, boundary, nameTyped⟩ := named
  rw [ambientOf_named boundary]
  exact amb_typed nameTyped typed

/-- **The process of a typed world is a process.** -/
theorem toProcess_typed {world : World Pattern} (typed : Typed bound world) :
    HasType ambientCoreCalc nameContext bound (toProcess world) procType := by
  induction typed with
  | @mk boundary atoms worlds atomsTyped named _ recurse =>
      rw [toProcess_mk]
      refine bag_typed (language := ambientCoreCalc) (block := ambientBlock) fun element member => ?_
      rcases List.mem_append.mp member with inAtoms | inWorlds
      · exact atomsTyped element inAtoms
      · obtain ⟨world, worldIn, rfl⟩ := List.mem_map.mp inWorlds
        exact ambientOf_typed (named world worldIn) (recurse world worldIn)

/-- The members of a typed world's process are processes. -/
theorem members_typed {boundary atoms : List Pattern} {worlds : List (World Pattern)}
    (typed : Typed bound (.mk boundary atoms worlds)) :
    Members ambientCoreCalc ambientBlock nameContext bound (atoms ++ worlds.map ambientOf) := by
  intro element member
  rcases List.mem_append.mp member with inAtoms | inWorlds
  · exact typed.atoms element inAtoms
  · obtain ⟨world, worldIn, rfl⟩ := List.mem_map.mp inWorlds
    exact ambientOf_typed (typed.named world worldIn) (toProcess_typed (typed.inner world worldIn))

/-! ## Bags -/

/-- A bag in another order. -/
theorem bag_reorder {first second : List Pattern} (members : Members ambientCoreCalc ambientBlock nameContext bound first)
    (permutation : first.Perm second) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound (.collection .hashBag first none)
      (.collection .hashBag second none) := by
  have secondMembers : Members ambientCoreCalc ambientBlock nameContext bound second :=
    fun element member => members element (permutation.symm.subset member)
  exact SortedEquiv.ofDerived (DerivedInstance.bagPerm_of_sorted ⟨nameContext, bound, bag_typed members⟩ permutation)
    (bag_typed members) (bag_typed secondMembers)

/-- A bag inside a bag spreads into it. -/
theorem bag_spread {pre inner post : List Pattern}
    (preMembers : Members ambientCoreCalc ambientBlock nameContext bound pre)
    (innerMembers : Members ambientCoreCalc ambientBlock nameContext bound inner)
    (postMembers : Members ambientCoreCalc ambientBlock nameContext bound post) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound
      (.collection .hashBag (pre ++ .collection .hashBag inner none :: post) none)
      (.collection .hashBag (pre ++ inner ++ post) none) := by
  have typed : HasType ambientCoreCalc nameContext bound
      (.collection .hashBag (pre ++ .collection .hashBag inner none :: post) none) procType :=
    bag_typed (preMembers.append (Members.cons (bag_typed innerMembers) postMembers))
  exact SortedEquiv.ofDerived (coreSignature.flatten typed) typed
    (bag_typed ((preMembers.append innerMembers).append postMembers))

/-- Inaction inside a bag is dropped. -/
theorem bag_drop_unit {pre post : List Pattern} (preMembers : Members ambientCoreCalc ambientBlock nameContext bound pre)
    (postMembers : Members ambientCoreCalc ambientBlock nameContext bound post) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound
      (.collection .hashBag (pre ++ .apply "AZero" [] :: post) none) (.collection .hashBag (pre ++ post) none) := by
  have typed : HasType ambientCoreCalc nameContext bound (.collection .hashBag (pre ++ .apply "AZero" [] :: post) none)
      procType := bag_typed (preMembers.append (Members.cons coreSignature.unit_typed postMembers))
  exact SortedEquiv.ofDerived (coreSignature.unitElim typed) typed (bag_typed (preMembers.append postMembers))

/-- A one-member bag is its member. -/
theorem bag_single {process : Pattern} (typed : HasType ambientCoreCalc nameContext bound process procType) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound (.collection .hashBag [process] none) process :=
  SortedEquiv.ofDerived (coreSignature.singleton typed) (bag_typed (Members.cons typed Members.nil)) typed

/-! ## Order does not matter -/

/-- A world the same up to order as a world named by one name is named by it. -/
theorem boundary_of_equiv {world world' : World Pattern} (same : World.Equiv world world') {name : Pattern}
    (named : world.boundary = [name]) : world'.boundary = [name] := by
  cases same with
  | mk boundaryPerm _ _ _ =>
      rw [World.boundary_mk] at named ⊢
      rw [named] at boundaryPerm
      exact List.perm_singleton.mp boundaryPerm.symm

theorem Typed.of_equiv {world : World Pattern} (typed : Typed bound world) :
    ∀ {world' : World Pattern}, World.Equiv world world' → Typed bound world' := by
  induction typed with
  | @mk boundary atoms worlds atomsTyped named _ recurse =>
      intro world' equivalent
      cases equivalent with
      | @mk _ boundary' _ atoms' _ middle worlds' _ atomsPerm worldsPerm related =>
          have inMiddle : ∀ world ∈ middle, world ∈ worlds := fun world member => worldsPerm.symm.subset member
          refine .mk (fun atom member => atomsTyped atom (atomsPerm.symm.subset member)) ?_ ?_
          · intro world member
            obtain ⟨original, originalIn, same⟩ := forall₂_partner_left related member
            obtain ⟨name, boundary, nameTyped⟩ := named original (inMiddle original originalIn)
            exact ⟨name, boundary_of_equiv same boundary, nameTyped⟩
          · intro world member
            obtain ⟨original, originalIn, same⟩ := forall₂_partner_left related member
            exact recurse original (inMiddle original originalIn) same

/-- **Worlds the same up to order read back as equivalent processes.** -/
theorem toProcess_equiv {world : World Pattern} (typed : Typed bound world) :
    ∀ {world' : World Pattern}, World.Equiv world world' →
      ProcEquiv ambientCoreCalc ambientBlock nameContext bound (toProcess world) (toProcess world') := by
  induction typed with
  | @mk boundary atoms worlds atomsTyped named inner recurse =>
      intro world' equivalent
      have typed : Typed bound (.mk boundary atoms worlds) := .mk atomsTyped named inner
      cases equivalent with
      | @mk _ boundary' _ atoms' _ middle worlds' _ atomsPerm worldsPerm related =>
          rw [toProcess_mk, toProcess_mk]
          have inMiddle : ∀ world ∈ middle, world ∈ worlds := fun world member => worldsPerm.symm.subset member
          have reordered := bag_reorder (members_typed typed) (atomsPerm.append (worldsPerm.map ambientOf))
          have middleTyped : Typed bound (.mk boundary atoms' middle) :=
            .mk (fun atom member => atomsTyped atom (atomsPerm.symm.subset member))
              (fun world member => named world (inMiddle world member))
              (fun world member => inner world (inMiddle world member))
          have pairs : List.Forall₂ (ProcEquiv ambientCoreCalc ambientBlock nameContext bound)
              (middle.map ambientOf) (worlds'.map ambientOf) := by
            rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
            refine forall₂_imp_mem related fun world member world' same => ?_
            obtain ⟨name, boundary, nameTyped⟩ := named world (inMiddle world member)
            rw [ambientOf_named boundary, ambientOf_named (boundary_of_equiv same boundary)]
            exact amb_fill nameTyped (recurse world (inMiddle world member) same)
          have congruent := collection_congr (language := ambientCoreCalc) (block := ambientBlock) none
            (fun element member => (members_typed middleTyped) element (List.mem_append_right _ member)) pairs atoms'
            (fun element member => middleTyped.atoms element member)
          exact .trans _ _ _ reordered congruent

/-! ## Positions -/

/-- **A world is the same, up to order, as the world at a position it holds.** -/
theorem holds_equiv {context : Context Pattern} {inner world : World Pattern} (holds : context.Holds inner world) :
    World.Equiv world (context.fill inner) := by
  induction holds with
  | hole deep => exact World.Equiv.refl deep
  | @inside _ _ _ boundary atoms _ worldsRest _ among recurse =>
      exact .mk (.refl boundary) (.refl atoms) among (.cons recurse (World.Equiv.refl.reflList worldsRest))

theorem fill_boundary (context : Context Pattern) {world world' : World Pattern}
    (boundary : world.boundary = world'.boundary) : (context.fill world).boundary = (context.fill world').boundary := by
  cases context with
  | hole => exact boundary
  | inside => rfl

/-- **Equivalent worlds at a position make equivalent worlds.** -/
theorem fill_equiv : ∀ (context : Context Pattern) {world world' : World Pattern},
    Typed bound (context.fill world) → world.boundary = world'.boundary →
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound (toProcess world) (toProcess world') →
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound (toProcess (context.fill world))
      (toProcess (context.fill world'))
  | .hole, _, _, _, _, equivalent => equivalent
  | .inside boundary atoms worldsRest context, world, world', typed, same, equivalent => by
      simp only [Context.fill] at typed ⊢
      have members := members_typed typed
      obtain ⟨name, named, nameTyped⟩ := typed.named (context.fill world) List.mem_cons_self
      have recurse := fill_equiv context (typed.inner (context.fill world) List.mem_cons_self) same equivalent
      rw [toProcess_mk, toProcess_mk, List.map_cons, List.map_cons, ambientOf_named named,
        ambientOf_named ((fill_boundary context same).symm.trans named)]
      exact bag_fill (language := ambientCoreCalc) (block := ambientBlock)
        (fun element member => members element (List.mem_append_left _ member))
        (fun element member => members element (List.mem_append_right _ (List.mem_cons_of_mem _ member)))
        (amb_fill nameTyped recurse)

/-- **A step of a world at a position is a step of the whole**, up to equivalence. -/
theorem fill_step : ∀ (context : Context Pattern) {world world' : World Pattern} {result : Pattern},
    Typed bound (context.fill world') → world.boundary = world'.boundary →
    AmbNuRawStep (toProcess world) result →
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound result (toProcess world') →
    ∃ result', AmbNuRawStep (toProcess (context.fill world)) result' ∧
      ProcEquiv ambientCoreCalc ambientBlock nameContext bound result' (toProcess (context.fill world'))
  | .hole, _, _, result, _, _, step, equivalent => ⟨result, step, equivalent⟩
  | .inside boundary atoms worldsRest context, world, world', _, typed, same, step, equivalent => by
      simp only [Context.fill] at typed ⊢
      have members := members_typed typed
      obtain ⟨name, named, nameTyped⟩ := typed.named (context.fill world') List.mem_cons_self
      have innerTyped := typed.inner (context.fill world') List.mem_cons_self
      obtain ⟨inner, innerStep, innerEquivalent⟩ := fill_step context innerTyped same step equivalent
      have resultTyped : HasType ambientCoreCalc nameContext bound inner procType :=
        (SortedEquiv.typed_iff innerEquivalent).mpr (toProcess_typed innerTyped)
      rw [toProcess_mk, toProcess_mk, List.map_cons, List.map_cons, ambientOf_named named,
        ambientOf_named ((fill_boundary context same).trans named)]
      refine ⟨.collection .hashBag (.apply "AAmb" [name, inner] :: (atoms ++ worldsRest.map ambientOf)) none, ?_, ?_⟩
      · have stepped := AmbNuRawStep.par
          (elements := atoms ++ .apply "AAmb" [name, toProcess (context.fill world)] :: worldsRest.map ambientOf)
          (tail := none) atoms.length (by simp) (target := .apply "AAmb" [name, inner])
          (by simpa [Mettapedia.Languages.ProcessCalculi.Ambient.Mobile.amb] using AmbNuRawStep.ambient name innerStep)
        simpa [List.eraseIdx_append_of_length_le] using stepped
      · have restMembers : Members ambientCoreCalc ambientBlock nameContext bound (worldsRest.map ambientOf) :=
          fun element member => members element (List.mem_append_right _ (List.mem_cons_of_mem _ member))
        have atomsMembers : Members ambientCoreCalc ambientBlock nameContext bound atoms :=
          fun element member => members element (List.mem_append_left _ member)
        have moved : ProcEquiv ambientCoreCalc ambientBlock nameContext bound
            (.collection .hashBag (.apply "AAmb" [name, inner] :: (atoms ++ worldsRest.map ambientOf)) none)
            (.collection .hashBag (atoms ++ .apply "AAmb" [name, inner] :: worldsRest.map ambientOf) none) :=
          bag_reorder (Members.cons (amb_typed nameTyped resultTyped) (atomsMembers.append restMembers))
            List.perm_middle.symm
        exact .trans _ _ _ moved (bag_fill (language := ambientCoreCalc) (block := ambientBlock) atomsMembers
          restMembers (amb_fill nameTyped innerEquivalent))

/-! ## A firing at its arranged form -/

/-- **A firing at its arranged form**: the world it fires at is the same, up to order, as the world holding exactly the
rule's taken and read atoms first and the rule's taken worlds first, and it makes the world the rule makes beside the
same rest. -/
theorem Fire.arranged {Rules : Rule Pattern → List String → Prop} {issued : Set String} {world world' : World Pattern}
    {fresh : List String} (fire : Fire Rules issued world world' fresh) :
    ∃ (rule : Rule Pattern) (boundaryRest atomsRest : List Pattern) (worldsRest : List (World Pattern)),
      Rules rule fresh ∧
      World.Equiv world (.mk (rule.takeBoundary ++ rule.readBoundary ++ boundaryRest)
        (rule.take ++ rule.read ++ atomsRest) (rule.takeWorlds ++ worldsRest)) ∧
      world' = .mk (rule.makeBoundary ++ rule.readBoundary ++ boundaryRest) (rule.make ++ rule.read ++ atomsRest)
        (rule.makeWorlds ++ worldsRest) := by
  cases fire with
  | @mk rule _ _ _ _ boundaryRest atomsRest _ worldsRest admitted _ _ onBoundary inside among matched =>
      exact ⟨rule, boundaryRest, atomsRest, worldsRest, admitted,
        .mk onBoundary inside among (List.rel_append matched (World.Equiv.refl.reflList worldsRest)), rfl⟩

/-! ## Heating -/

/-- **Splitting a bag reads back as spreading it.** -/
theorem split_equiv {boundary elements atomsRest : List Pattern} {worlds : List (World Pattern)}
    (typed : Typed bound (.mk boundary (.collection .hashBag elements none :: atomsRest) worlds)) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound
      (toProcess (.mk boundary (.collection .hashBag elements none :: atomsRest) worlds))
      (toProcess (.mk boundary (elements ++ atomsRest) worlds)) := by
  have members := members_typed typed
  have elementsTyped := bag_inv (typed.atoms _ List.mem_cons_self)
  rw [toProcess_mk, toProcess_mk]
  simpa [List.append_assoc] using bag_spread (pre := []) Members.nil elementsTyped
    (post := atomsRest ++ worlds.map ambientOf) (fun element member => members element (List.mem_cons_of_mem _ member))

/-- **Clearing inaction reads back as dropping it.** -/
theorem clear_equiv {boundary atomsRest : List Pattern} {worlds : List (World Pattern)}
    (typed : Typed bound (.mk boundary (.apply "AZero" [] :: atomsRest) worlds)) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound
      (toProcess (.mk boundary (.apply "AZero" [] :: atomsRest) worlds)) (toProcess (.mk boundary atomsRest worlds)) := by
  have members := members_typed typed
  rw [toProcess_mk, toProcess_mk]
  simpa using bag_drop_unit (pre := []) Members.nil (post := atomsRest ++ worlds.map ambientOf)
    (fun element member => members element (List.mem_cons_of_mem _ member))

/-- **Enclosing an ambient's content in a world reads back as the ambient.** -/
theorem enclose_equiv {boundary atomsRest : List Pattern} {worlds : List (World Pattern)} {name content : Pattern}
    (typed : Typed bound (.mk boundary (.apply "AAmb" [name, content] :: atomsRest) worlds)) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound
      (toProcess (.mk boundary (.apply "AAmb" [name, content] :: atomsRest) worlds))
      (toProcess (.mk boundary atomsRest (.mk [name] [content] [] :: worlds))) := by
  have members := members_typed typed
  obtain ⟨nameTyped, contentTyped⟩ := amb_inv (typed.atoms _ List.mem_cons_self)
  have restMembers : Members ambientCoreCalc ambientBlock nameContext bound (atomsRest ++ worlds.map ambientOf) :=
    fun element member => members element (List.mem_cons_of_mem _ member)
  have wrapped := bag_fill (language := ambientCoreCalc) (block := ambientBlock) (before := []) (rest := none) Members.nil
    restMembers (amb_fill nameTyped (.symm _ _ (bag_single contentTyped)))
  have moved := bag_reorder (Members.cons (amb_typed nameTyped (bag_typed (language := ambientCoreCalc)
    (block := ambientBlock) (Members.cons contentTyped Members.nil))) restMembers)
    (List.perm_middle (a := Pattern.apply "AAmb" [name, .collection .hashBag [content] none])
      (l₁ := atomsRest) (l₂ := worlds.map ambientOf)).symm
  simp only [List.nil_append] at wrapped
  simp only [toProcess_mk, List.map_cons, List.map_nil, ambientOf_mk, List.append_nil, List.cons_append]
  exact .trans _ _ _ wrapped moved

/-! ## Reactions -/

/-- **Opening reads back as a step**: `open n.P | n[Q] | R ⟶ P | Q | R`. -/
theorem open_step {boundary atomsRest atoms : List Pattern} {worlds worldsRest : List (World Pattern)}
    {name process : Pattern}
    (typed : Typed bound (.mk boundary (.apply "AOpen" [name, process] :: atomsRest)
      (.mk [name] atoms worlds :: worldsRest))) :
    ∃ result, AmbNuRawStep (toProcess (.mk boundary (.apply "AOpen" [name, process] :: atomsRest)
        (.mk [name] atoms worlds :: worldsRest))) result ∧
      ProcEquiv ambientCoreCalc ambientBlock nameContext bound result
        (toProcess (.mk boundary (process :: atoms ++ atomsRest) (worlds ++ worldsRest))) := by
  have members := members_typed typed
  obtain ⟨_, processTyped⟩ := prefix_inv (by decide) (typed.atoms _ List.mem_cons_self)
  have innerMembers := members_typed (typed.inner _ List.mem_cons_self)
  have restMembers : Members ambientCoreCalc ambientBlock nameContext bound (atomsRest ++ worldsRest.map ambientOf) :=
    fun element member => by
      rcases List.mem_append.mp member with inAtoms | inWorlds
      · exact members element (List.mem_cons_of_mem _ (List.mem_append_left _ inAtoms))
      · exact members element (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ inWorlds)))
  refine ⟨.collection .hashBag (process :: toProcess (.mk [name] atoms worlds) ::
    (atomsRest ++ worldsRest.map ambientOf)) none, ?_, ?_⟩
  · have stepped := AmbNuRawStep.open
      (elements := .apply "AOpen" [name, process] ::
        (atomsRest ++ ambientOf (.mk [name] atoms worlds) :: worldsRest.map ambientOf))
      (tail := none) 0 (by simp) atomsRest.length (by simp) name process (toProcess (.mk [name] atoms worlds))
      (by simp) (by simp [ambientOf_named (world := .mk [name] atoms worlds) rfl,
        Mettapedia.Languages.ProcessCalculi.Ambient.Mobile.amb])
    rw [toProcess_mk]
    simpa [List.eraseIdx_append_of_length_le] using stepped
  · rw [toProcess_mk (boundary := [name]), toProcess_mk]
    have spread := bag_spread (pre := [process]) (Members.cons processTyped Members.nil) innerMembers restMembers
    refine .trans _ _ _ spread (bag_reorder ((Members.cons processTyped Members.nil |>.append innerMembers).append
      restMembers) ?_)
    simp only [List.cons_append, List.map_append, List.append_assoc]
    exact List.Perm.cons _ (List.Perm.append_left atoms (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm))

/-- **Entering reads back as a step**: `n[in m.P | R] | m[S] | T ⟶ m[n[P | R] | S] | T`. -/
theorem enter_step {boundary atomsRest atoms targetAtoms : List Pattern}
    {worlds targetWorlds worldsRest : List (World Pattern)} {name target process : Pattern}
    (typed : Typed bound (.mk boundary atomsRest (.mk [name] (.apply "AIn" [target, process] :: atoms) worlds ::
      .mk [target] targetAtoms targetWorlds :: worldsRest))) :
    ∃ result, AmbNuRawStep (toProcess (.mk boundary atomsRest (.mk [name] (.apply "AIn" [target, process] :: atoms) worlds ::
        .mk [target] targetAtoms targetWorlds :: worldsRest))) result ∧
      ProcEquiv ambientCoreCalc ambientBlock nameContext bound result
        (toProcess (.mk boundary atomsRest
          (.mk [target] targetAtoms (.mk [name] (process :: atoms) worlds :: targetWorlds) :: worldsRest))) := by
  have members := members_typed typed
  have moverTyped := typed.inner _ List.mem_cons_self
  have hostTyped := typed.inner _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_, nameTyped⟩ := typed.named _ List.mem_cons_self
  obtain ⟨_, targetNamed, targetTyped⟩ := typed.named _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [World.boundary_mk, List.cons.injEq, and_true] at nameTyped targetNamed
  obtain ⟨rfl, nameTyped⟩ := nameTyped
  subst targetNamed
  have moverMembers := members_typed moverTyped
  obtain ⟨-, processTyped⟩ := prefix_inv (by decide) (moverTyped.atoms _ List.mem_cons_self)
  have bodyMembers : Members ambientCoreCalc ambientBlock nameContext bound (atoms ++ worlds.map ambientOf) :=
    fun element member => moverMembers element (List.mem_cons_of_mem _ member)
  have hostMembers := members_typed hostTyped
  have restMembers : Members ambientCoreCalc ambientBlock nameContext bound (atomsRest ++ worldsRest.map ambientOf) :=
    fun element member => by
      rcases List.mem_append.mp member with inAtoms | inWorlds
      · exact members element (List.mem_append_left _ inAtoms)
      · exact members element (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inWorlds)))
  have movedTyped : HasType ambientCoreCalc nameContext bound
      (.apply "AAmb" [name, .collection .hashBag (process :: (atoms ++ worlds.map ambientOf)) none]) procType :=
    amb_typed nameTyped (bag_typed (Members.cons processTyped bodyMembers))
  refine ⟨.collection .hashBag (.apply "AAmb" [target, .collection .hashBag
      [.apply "AAmb" [name, .collection .hashBag (process :: (atoms ++ worlds.map ambientOf)) none],
        toProcess (.mk [target] targetAtoms targetWorlds)] none] ::
      (atomsRest ++ worldsRest.map ambientOf)) none, ?_, ?_⟩
  · have stepped := AmbNuRawStep.enter
      (elements := atomsRest ++ ambientOf (.mk [name] (.apply "AIn" [target, process] :: atoms) worlds) ::
        ambientOf (.mk [target] targetAtoms targetWorlds) :: worldsRest.map ambientOf)
      (tail := none) atomsRest.length (by simp) atomsRest.length (by simp [List.eraseIdx_append_of_length_le]) name
      target process (toProcess (.mk [target] targetAtoms targetWorlds))
      (inner := .apply "AIn" [target, process] :: (atoms ++ worlds.map ambientOf)) (innerTail := none) 0 (by simp)
      (by simp [ambientOf_named (world := .mk [name] (.apply "AIn" [target, process] :: atoms) worlds) rfl,
        toProcess_mk, Mettapedia.Languages.ProcessCalculi.Ambient.Mobile.amb])
      (by simp)
      (by simp [List.eraseIdx_append_of_length_le, ambientOf_named (world := .mk [target] targetAtoms targetWorlds) rfl,
        Mettapedia.Languages.ProcessCalculi.Ambient.Mobile.amb])
    rw [toProcess_mk]
    simpa [List.eraseIdx_append_of_length_le, Mettapedia.Languages.ProcessCalculi.Ambient.Mobile.amb] using stepped
  · simp only [toProcess_mk, List.map_cons, ambientOf_mk, List.cons_append]
    have inside : ProcEquiv ambientCoreCalc ambientBlock nameContext bound
        (.collection .hashBag [.apply "AAmb" [name, .collection .hashBag (process :: (atoms ++ worlds.map ambientOf)) none],
          .collection .hashBag (targetAtoms ++ targetWorlds.map ambientOf) none] none)
        (.collection .hashBag (targetAtoms ++ .apply "AAmb" [name, .collection .hashBag
          (process :: (atoms ++ worlds.map ambientOf)) none] :: targetWorlds.map ambientOf) none) := by
      have spread := bag_spread (pre := [.apply "AAmb" [name, .collection .hashBag
        (process :: (atoms ++ worlds.map ambientOf)) none]]) (Members.cons movedTyped Members.nil) hostMembers
        (post := []) Members.nil
      simp only [List.append_nil] at spread
      refine .trans _ _ _ spread (bag_reorder ((Members.cons movedTyped Members.nil).append hostMembers) ?_)
      simp only [List.cons_append, List.nil_append]
      exact List.perm_middle.symm
    have outerMembers : Members ambientCoreCalc ambientBlock nameContext bound
        (.apply "AAmb" [target, .collection .hashBag (targetAtoms ++ .apply "AAmb" [name, .collection .hashBag
          (process :: (atoms ++ worlds.map ambientOf)) none] :: targetWorlds.map ambientOf) none] ::
          (atomsRest ++ worldsRest.map ambientOf)) :=
      Members.cons (amb_typed targetTyped ((SortedEquiv.typed_iff inside).mp
        (bag_typed (Members.cons movedTyped (Members.cons (by simpa [toProcess_mk] using toProcess_typed hostTyped)
          Members.nil))))) restMembers
    have filled := bag_fill (language := ambientCoreCalc) (block := ambientBlock) (before := []) (rest := none)
      Members.nil restMembers (amb_fill targetTyped inside)
    simp only [List.nil_append] at filled
    refine .trans _ _ _ filled (bag_reorder outerMembers ?_)
    exact List.perm_middle.symm

/-- **Leaving reads back as a step**: `m[n[out m.P | R] | S] ⟶ n[P | R] | m[S]`. -/
theorem exit_step {boundary atomsRest atoms parentAtoms : List Pattern}
    {worlds parentWorlds worldsRest : List (World Pattern)} {name parent process : Pattern}
    (typed : Typed bound (.mk boundary atomsRest (.mk [parent] parentAtoms
      (.mk [name] (.apply "AOut" [parent, process] :: atoms) worlds :: parentWorlds) :: worldsRest))) :
    ∃ result, AmbNuRawStep (toProcess (.mk boundary atomsRest (.mk [parent] parentAtoms
        (.mk [name] (.apply "AOut" [parent, process] :: atoms) worlds :: parentWorlds) :: worldsRest))) result ∧
      ProcEquiv ambientCoreCalc ambientBlock nameContext bound result
        (toProcess (.mk boundary atomsRest
          (.mk [name] (process :: atoms) worlds :: .mk [parent] parentAtoms parentWorlds :: worldsRest))) := by
  have members := members_typed typed
  have parentTyped := typed.inner _ List.mem_cons_self
  obtain ⟨_, parentNamed, parentNameTyped⟩ := typed.named _ List.mem_cons_self
  simp only [World.boundary_mk, List.cons.injEq, and_true] at parentNamed
  subst parentNamed
  have parentMembers := members_typed parentTyped
  have moverTyped := parentTyped.inner _ List.mem_cons_self
  obtain ⟨_, moverNamed, nameTyped⟩ := parentTyped.named _ List.mem_cons_self
  simp only [World.boundary_mk, List.cons.injEq, and_true] at moverNamed
  subst moverNamed
  have moverMembers := members_typed moverTyped
  obtain ⟨-, processTyped⟩ := prefix_inv (by decide) (moverTyped.atoms _ List.mem_cons_self)
  have bodyMembers : Members ambientCoreCalc ambientBlock nameContext bound (atoms ++ worlds.map ambientOf) :=
    fun element member => moverMembers element (List.mem_cons_of_mem _ member)
  have keptMembers : Members ambientCoreCalc ambientBlock nameContext bound
      (parentAtoms ++ parentWorlds.map ambientOf) := fun element member => by
    rcases List.mem_append.mp member with inAtoms | inWorlds
    · exact parentMembers element (List.mem_append_left _ inAtoms)
    · exact parentMembers element (List.mem_append_right _ (List.mem_cons_of_mem _ inWorlds))
  have restMembers : Members ambientCoreCalc ambientBlock nameContext bound (atomsRest ++ worldsRest.map ambientOf) :=
    fun element member => by
      rcases List.mem_append.mp member with inAtoms | inWorlds
      · exact members element (List.mem_append_left _ inAtoms)
      · exact members element (List.mem_append_right _ (List.mem_cons_of_mem _ inWorlds))
  have pairMembers : Members ambientCoreCalc ambientBlock nameContext bound
      [.apply "AAmb" [name, .collection .hashBag (process :: (atoms ++ worlds.map ambientOf)) none],
        .apply "AAmb" [parent, .collection .hashBag (parentAtoms ++ parentWorlds.map ambientOf) none]] :=
    Members.cons (amb_typed nameTyped (bag_typed (Members.cons processTyped bodyMembers)))
      (Members.cons (amb_typed parentNameTyped (bag_typed keptMembers)) Members.nil)
  refine ⟨.collection .hashBag (.collection .hashBag
      [.apply "AAmb" [name, .collection .hashBag (process :: (atoms ++ worlds.map ambientOf)) none],
        .apply "AAmb" [parent, .collection .hashBag (parentAtoms ++ parentWorlds.map ambientOf) none]] none ::
      (atomsRest ++ worldsRest.map ambientOf)) none, ?_, ?_⟩
  · have left := AmbNuRawStep.exit
      (contents := parentAtoms ++ ambientOf (.mk [name] (.apply "AOut" [parent, process] :: atoms) worlds) ::
        parentWorlds.map ambientOf)
      (tail := none) parentAtoms.length (by simp) name parent process
      (inner := .apply "AOut" [parent, process] :: (atoms ++ worlds.map ambientOf)) (innerTail := none) 0 (by simp)
      (by simp [ambientOf_named (world := .mk [name] (.apply "AOut" [parent, process] :: atoms) worlds) rfl,
        toProcess_mk, Mettapedia.Languages.ProcessCalculi.Ambient.Mobile.amb])
      (by simp)
    have stepped := AmbNuRawStep.par
      (elements := atomsRest ++ ambientOf (.mk [parent] parentAtoms
        (.mk [name] (.apply "AOut" [parent, process] :: atoms) worlds :: parentWorlds)) :: worldsRest.map ambientOf)
      (tail := none) atomsRest.length (by simp)
      (by simpa [ambientOf_named (world := .mk [parent] parentAtoms
        (.mk [name] (.apply "AOut" [parent, process] :: atoms) worlds :: parentWorlds)) rfl, toProcess_mk,
        List.eraseIdx_append_of_length_le, Mettapedia.Languages.ProcessCalculi.Ambient.Mobile.amb] using left)
    rw [toProcess_mk]
    simpa [List.eraseIdx_append_of_length_le] using stepped
  · simp only [toProcess_mk, List.map_cons, ambientOf_mk, List.cons_append]
    have spread := bag_spread (pre := []) Members.nil pairMembers restMembers
    simp only [List.nil_append] at spread
    refine .trans _ _ _ spread (bag_reorder (pairMembers.append restMembers) ?_)
    simp only [List.cons_append, List.nil_append]
    exact (List.perm_middle.trans (List.Perm.cons _ List.perm_middle)).symm

#print axioms toProcess_equiv
#print axioms fill_step
#print axioms enclose_equiv
#print axioms open_step
#print axioms enter_step
#print axioms exit_step

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
