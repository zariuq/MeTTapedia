module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.WorldReadback
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationGuardedSums

/-!
# Sound states of nested worlds, and their potential

A sound state (`Ambients.Sound`) is stated over all its atoms and all its worlds at once. Firings change one world at
one position, so the invariant is taken apart world by world here.

* **A property of every atom and every inner boundary** (`World.Every`): an inductive predicate, kept by order
  (`Every.of_equiv`), found at every position (`Every.at_fill`), and kept when the world at a position is replaced by
  one with the property (`Every.fill_replace`). It is the property of all atoms and all inner worlds' boundaries
  (`every_iff`).
* **Sound states** (`sound_iff`): an unnamed root, every atom a typed object without replication over known names, and
  every world inside named by one known name; no issued name public.
* **The potential at a position** (`potential_lt`): the potential of a state is the weight of the atoms around a
  position plus the weight of the world at it, and the weight is the same up to order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested

universe u

/-! ## A property of every atom and every inner boundary -/

namespace World

variable {T : Type u}

/-- **Every atom of a world has a property, and every world inside it has a boundary with another**, at every depth.
The world's own boundary is free. -/
inductive Every (atomOk : T → Prop) (boundaryOk : List T → Prop) : World T → Prop
  | mk {boundary atoms : List T} {worlds : List (World T)}
      (atomsOk : ∀ atom ∈ atoms, atomOk atom)
      (named : ∀ world ∈ worlds, boundaryOk world.boundary)
      (inner : ∀ world ∈ worlds, Every atomOk boundaryOk world) :
      Every atomOk boundaryOk (mk boundary atoms worlds)

variable {atomOk : T → Prop} {boundaryOk : List T → Prop}

theorem Every.atoms {boundary atoms : List T} {worlds : List (World T)}
    (every : Every atomOk boundaryOk (World.mk boundary atoms worlds)) : ∀ atom ∈ atoms, atomOk atom := by
  cases every with
  | mk atomsOk _ _ => exact atomsOk

theorem Every.named {boundary atoms : List T} {worlds : List (World T)}
    (every : Every atomOk boundaryOk (World.mk boundary atoms worlds)) :
    ∀ world ∈ worlds, boundaryOk world.boundary := by
  cases every with
  | mk _ named _ => exact named

theorem Every.inner {boundary atoms : List T} {worlds : List (World T)}
    (every : Every atomOk boundaryOk (World.mk boundary atoms worlds)) :
    ∀ world ∈ worlds, Every atomOk boundaryOk world := by
  cases every with
  | mk _ _ inner => exact inner

/-- The boundaries of worlds the same up to order are the same up to order. -/
theorem Equiv.boundary_perm {world world' : World T} (same : Equiv world world') :
    world.boundary.Perm world'.boundary := by
  cases same with
  | mk boundaryPerm _ _ _ => exact boundaryPerm

private theorem forall₂_exists_left {α β : Type u} {R : α → β → Prop} : ∀ {first : List α} {second : List β},
    List.Forall₂ R first second → ∀ b ∈ second, ∃ a ∈ first, R a b
  | [], [], .nil, _, member => absurd member List.not_mem_nil
  | a :: _, _ :: _, .cons here rest, b, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨a, List.mem_cons_self, here⟩
      · obtain ⟨a', inRest, related⟩ := forall₂_exists_left rest b later
        exact ⟨a', List.mem_cons_of_mem _ inRest, related⟩

/-- **The property is kept by order**, when the property of boundaries is. -/
theorem Every.of_equiv
    (perm : ∀ {boundary boundary' : List T}, boundary.Perm boundary' → boundaryOk boundary → boundaryOk boundary')
    {world : World T} (every : Every atomOk boundaryOk world) :
    ∀ {world' : World T}, Equiv world world' → Every atomOk boundaryOk world' := by
  induction every with
  | @mk boundary atoms worlds atomsOk named _ recurse =>
      intro world' equivalent
      cases equivalent with
      | @mk _ boundary' _ atoms' _ middle worlds' _ atomsPerm worldsPerm related =>
          have inMiddle : ∀ world ∈ middle, world ∈ worlds := fun world member => worldsPerm.symm.subset member
          refine .mk (fun atom member => atomsOk atom (atomsPerm.symm.subset member)) ?_ ?_
          · intro world member
            obtain ⟨original, originalIn, same⟩ := forall₂_exists_left related world member
            exact perm same.boundary_perm (named original (inMiddle original originalIn))
          · intro world member
            obtain ⟨original, originalIn, same⟩ := forall₂_exists_left related world member
            exact recurse original (inMiddle original originalIn) same

/-- **A weaker property** of atoms and boundaries holds where a stronger one does. -/
theorem Every.mono {atomOk' : T → Prop} {boundaryOk' : List T → Prop} (atomImp : ∀ atom, atomOk atom → atomOk' atom)
    (boundaryImp : ∀ boundary, boundaryOk boundary → boundaryOk' boundary) {world : World T}
    (every : Every atomOk boundaryOk world) : Every atomOk' boundaryOk' world := by
  induction every with
  | mk atomsOk named _ recurse =>
      exact .mk (fun atom member => atomImp atom (atomsOk atom member))
        (fun world member => boundaryImp _ (named world member)) recurse

/-- **The world at a position has the property** when the whole does. -/
theorem Every.at_fill : ∀ (context : Context T) {world : World T},
    Every atomOk boundaryOk (context.fill world) → Every atomOk boundaryOk world
  | .hole, _, every => every
  | .inside _ _ _ context, _, every => by
      simp only [Context.fill] at every
      exact Every.at_fill context (every.inner _ List.mem_cons_self)

/-- **Replacing the world at a position** by one with the property, its boundary having the property whenever the old
one did, keeps the property. -/
theorem Every.fill_replace : ∀ (context : Context T) {world world' : World T},
    Every atomOk boundaryOk (context.fill world) → Every atomOk boundaryOk world' →
    (boundaryOk world.boundary → boundaryOk world'.boundary) → Every atomOk boundaryOk (context.fill world')
  | .hole, _, _, _, every', _ => every'
  | .inside boundary atoms worldsRest context, world, world', every, every', boundaryImp => by
      simp only [Context.fill] at every ⊢
      refine .mk every.atoms (fun inside member => ?_) (fun inside member => ?_)
      · rcases List.mem_cons.mp member with rfl | inRest
        · cases context with
          | hole => exact boundaryImp (every.named _ List.mem_cons_self)
          | inside boundary' atoms' worldsRest' context' =>
              exact every.named ((Context.inside boundary' atoms' worldsRest' context').fill world) List.mem_cons_self
        · exact every.named inside (List.mem_cons_of_mem _ inRest)
      · rcases List.mem_cons.mp member with rfl | inRest
        · exact Every.fill_replace context (every.inner _ List.mem_cons_self) every' boundaryImp
        · exact every.inner inside (List.mem_cons_of_mem _ inRest)

end World

namespace Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (labels size sizeList)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType)

/-! ## Every atom and every inner boundary -/

/-- **The property of every atom and every inner boundary** is the property of all atoms and of the boundaries of all
worlds inside. -/
theorem every_iff {atomOk : Pattern → Prop} {boundaryOk : List Pattern → Prop} : ∀ world : World Pattern,
    World.Every atomOk boundaryOk world ↔
      (∀ atom ∈ allAtoms world, atomOk atom) ∧ ∀ inside ∈ inner world, boundaryOk inside.boundary
  | .mk boundary atoms worlds => by
      simp only [allAtoms, inner]
      constructor
      · intro every
        obtain ⟨atomsRest, innerOk⟩ := (list worlds).mp ⟨every.named, every.inner⟩
        exact ⟨fun atom member => (List.mem_append.mp member).elim (every.atoms atom) (atomsRest atom), innerOk⟩
      · rintro ⟨atomsOk, innerOk⟩
        obtain ⟨named, inside⟩ := (list worlds).mpr
          ⟨fun atom member => atomsOk atom (List.mem_append_right _ member), innerOk⟩
        exact .mk (fun atom member => atomsOk atom (List.mem_append_left _ member)) named inside
where
  /-- The property of a list of worlds. -/
  list : ∀ worlds : List (World Pattern),
      ((∀ world ∈ worlds, boundaryOk world.boundary) ∧ ∀ world ∈ worlds, World.Every atomOk boundaryOk world) ↔
        (∀ atom ∈ allAtoms.allAtomsList worlds, atomOk atom) ∧
          ∀ inside ∈ inner.innerList worlds, boundaryOk inside.boundary
    | [] => by simp [allAtoms.allAtomsList, inner.innerList]
    | world :: worlds => by
        have head := every_iff (atomOk := atomOk) (boundaryOk := boundaryOk) world
        have rest := list worlds
        simp only [allAtoms.allAtomsList, inner.innerList, List.mem_cons, List.mem_append]
        constructor
        · rintro ⟨named, every⟩
          obtain ⟨atomsOk, innerOk⟩ := head.mp (every world (.inl rfl))
          obtain ⟨atomsRest, innerRest⟩ := rest.mp
            ⟨fun other member => named other (.inr member), fun other member => every other (.inr member)⟩
          refine ⟨fun atom member => member.elim (atomsOk atom) (atomsRest atom), fun inside member => ?_⟩
          rcases member with (rfl | inInner) | inRest
          · exact named inside (.inl rfl)
          · exact innerOk inside inInner
          · exact innerRest inside inRest
        · rintro ⟨atomsOk, innerOk⟩
          have headOk := head.mpr ⟨fun atom member => atomsOk atom (.inl member),
            fun inside member => innerOk inside (.inl (.inr member))⟩
          obtain ⟨namedRest, everyRest⟩ := rest.mpr ⟨fun atom member => atomsOk atom (.inr member),
            fun inside member => innerOk inside (.inr member)⟩
          refine ⟨fun other member => ?_, fun other member => ?_⟩
          · rcases member with rfl | inRest
            · exact innerOk other (.inl (.inl rfl))
            · exact namedRest other inRest
          · rcases member with rfl | inRest
            · exact headOk
            · exact everyRest other inRest

/-- **The names of a world** are the names of its boundary, of its atoms and of the boundaries of the worlds inside. -/
theorem namesOf_iff {known : String → Prop} : ∀ world : World Pattern,
    (∀ name ∈ namesOf world, known name) ↔
      (∀ pattern ∈ world.boundary, ∀ name ∈ freeVars pattern, known name) ∧
        (∀ atom ∈ allAtoms world, ∀ name ∈ freeVars atom, known name) ∧
          ∀ inside ∈ inner world, ∀ pattern ∈ inside.boundary, ∀ name ∈ freeVars pattern, known name
  | .mk boundary atoms worlds => by
      have rest := list worlds
      simp only [namesOf, allAtoms, inner, World.boundary_mk, List.mem_append, List.mem_flatMap]
      constructor
      · intro names
        obtain ⟨atomsRest, innerRest⟩ := rest.mp fun name member => names name (.inr member)
        refine ⟨fun pattern member name free => names name (.inl (.inl ⟨pattern, member, free⟩)),
          fun atom member name free => ?_, innerRest⟩
        rcases member with inAtoms | inRest
        · exact names name (.inl (.inr ⟨atom, inAtoms, free⟩))
        · exact atomsRest atom inRest name free
      · rintro ⟨boundaryNames, atomNames, innerNames⟩ name member
        rcases member with (⟨pattern, inBoundary, free⟩ | ⟨atom, inAtoms, free⟩) | inRest
        · exact boundaryNames pattern inBoundary name free
        · exact atomNames atom (.inl inAtoms) name free
        · exact rest.mpr ⟨fun atom member => atomNames atom (.inr member), innerNames⟩ name inRest
where
  /-- The names of a list of worlds. -/
  list : ∀ worlds : List (World Pattern),
      (∀ name ∈ namesOf.namesList worlds, known name) ↔
        (∀ atom ∈ allAtoms.allAtomsList worlds, ∀ name ∈ freeVars atom, known name) ∧
          ∀ inside ∈ inner.innerList worlds, ∀ pattern ∈ inside.boundary, ∀ name ∈ freeVars pattern, known name
    | [] => by simp [namesOf.namesList, allAtoms.allAtomsList, inner.innerList]
    | world :: worlds => by
        have head := namesOf_iff (known := known) world
        have rest := list worlds
        simp only [namesOf.namesList, allAtoms.allAtomsList, inner.innerList, List.mem_append, List.mem_cons]
        constructor
        · intro names
          obtain ⟨boundaryNames, atomNames, innerNames⟩ := head.mp fun name member => names name (.inl member)
          obtain ⟨atomsRest, innerRest⟩ := rest.mp fun name member => names name (.inr member)
          refine ⟨fun atom member => member.elim (atomNames atom) (atomsRest atom), fun inside member => ?_⟩
          rcases member with (rfl | inInner) | inRest
          · exact boundaryNames
          · exact innerNames inside inInner
          · exact innerRest inside inRest
        · rintro ⟨atomNames, innerNames⟩ name member
          rcases member with inHead | inRest
          · exact head.mpr ⟨innerNames world (.inl (.inl rfl)), fun atom member => atomNames atom (.inl member),
              fun inside member => innerNames inside (.inl (.inr member))⟩ name inHead
          · exact rest.mpr ⟨fun atom member => atomNames atom (.inr member),
              fun inside member => innerNames inside (.inr member)⟩ name inRest

/-! ## Sound states, world by world -/

/-- **A sound atom** under a ledger: a typed object, without replication, over names public or issued. -/
def AtomSound (publicNames : Finset String) (issued : Set String) (atom : Pattern) : Prop :=
  (HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true) ∧ "ARep" ∉ labels atom ∧
    ∀ name ∈ freeVars atom, name ∈ publicNames ∨ name ∈ issued

/-- **A sound boundary** under a ledger: one name, public or issued. -/
def BoundarySound (publicNames : Finset String) (issued : Set String) (boundary : List Pattern) : Prop :=
  ∃ name : String, boundary = [.fvar name] ∧ (name ∈ publicNames ∨ name ∈ issued)

theorem BoundarySound.perm {publicNames : Finset String} {issued : Set String} {boundary boundary' : List Pattern}
    (permutation : boundary.Perm boundary') (sound : BoundarySound publicNames issued boundary) :
    BoundarySound publicNames issued boundary' := by
  obtain ⟨name, rfl, known⟩ := sound
  exact ⟨name, List.perm_singleton.mp permutation.symm, known⟩

theorem AtomSound.mono {publicNames : Finset String} {issued issued' : Set String} (more : issued ⊆ issued')
    {atom : Pattern} (sound : AtomSound publicNames issued atom) : AtomSound publicNames issued' atom :=
  ⟨sound.1, sound.2.1, fun name free => (sound.2.2 name free).imp_right fun inIssued => more inIssued⟩

theorem BoundarySound.mono {publicNames : Finset String} {issued issued' : Set String} (more : issued ⊆ issued')
    {boundary : List Pattern} (sound : BoundarySound publicNames issued boundary) :
    BoundarySound publicNames issued' boundary := by
  obtain ⟨name, rfl, known⟩ := sound
  exact ⟨name, rfl, known.imp_right fun inIssued => more inIssued⟩

/-- **A sound state, world by world**: an unnamed root, every atom sound and every inner boundary sound under the
ledger, and no issued name public. -/
theorem sound_iff {publicNames : Finset String} {σ : State} :
    Sound publicNames σ ↔ σ.1.boundary = [] ∧
      World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2) σ.1 ∧ ∀ name ∈ σ.2, name ∉ publicNames := by
  constructor
  · intro sound
    obtain ⟨-, atomNames, innerNames⟩ := (namesOf_iff σ.1).mp sound.known
    refine ⟨sound.rootUnnamed, (every_iff σ.1).mpr ⟨fun atom member => ⟨sound.typed atom member,
      sound.plain atom member, atomNames atom member⟩, fun inside member => ?_⟩, sound.issuedHidden⟩
    obtain ⟨name, named⟩ := sound.named inside member
    exact ⟨name, named, innerNames inside member (.fvar name) (by rw [named]; exact List.mem_singleton_self _) name
      (by simp [freeVars])⟩
  · rintro ⟨rootUnnamed, every, issuedHidden⟩
    obtain ⟨atomsSound, boundariesSound⟩ := (every_iff σ.1).mp every
    refine ⟨rootUnnamed, fun inside member => ?_, fun atom member => (atomsSound atom member).1,
      fun atom member => (atomsSound atom member).2.1, issuedHidden, (namesOf_iff σ.1).mpr ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨name, named, -⟩ := boundariesSound inside member
      exact ⟨name, named⟩
    · rw [rootUnnamed]
      exact fun _ member => absurd member List.not_mem_nil
    · exact fun atom member => (atomsSound atom member).2.2
    · intro inside member pattern inBoundary name free
      obtain ⟨other, named, known⟩ := boundariesSound inside member
      rw [named, List.mem_singleton] at inBoundary
      subst inBoundary
      simp only [freeVars, List.mem_singleton] at free
      subst free
      exact known

/-! ## The potential at a position -/

/-- **The weight of an atom in the potential**: its size when heating takes it apart, nothing otherwise. -/
noncomputable def heatWeight (atom : Pattern) : Nat :=
  haveI := Classical.decPred Heatable
  if Heatable atom then size atom else 0

theorem potential_eq (σ : State) : potential σ = ((allAtoms σ.1).map heatWeight).sum := rfl

theorem heatWeight_le (atom : Pattern) : heatWeight atom ≤ size atom := by
  unfold heatWeight
  split_ifs <;> omega

theorem heatWeight_of_heatable {atom : Pattern} (heatable : Heatable atom) : heatWeight atom = size atom := by
  unfold heatWeight
  exact ite_eq_left heatable

theorem allAtomsList_append : ∀ first second : List (World Pattern),
    allAtoms.allAtomsList (first ++ second) = allAtoms.allAtomsList first ++ allAtoms.allAtomsList second
  | [], _ => rfl
  | world :: first, second => by
      rw [List.cons_append, allAtoms.allAtomsList, allAtoms.allAtomsList, allAtomsList_append first second,
        List.append_assoc]

theorem allAtomsList_perm {worlds worlds' : List (World Pattern)} (permutation : worlds.Perm worlds') :
    (allAtoms.allAtomsList worlds).Perm (allAtoms.allAtomsList worlds') := by
  induction permutation with
  | nil => exact .refl _
  | cons world _ recurse =>
      simp only [allAtoms.allAtomsList]
      exact recurse.append_left _
  | swap first second rest =>
      simp only [allAtoms.allAtomsList, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  | trans _ _ first second => exact first.trans second

/-- **Worlds the same up to order hold the same atoms up to order.** -/
theorem allAtoms_perm : ∀ {world world' : World Pattern}, World.Equiv world world' →
    (allAtoms world).Perm (allAtoms world')
  | _, _, .mk _ atomsPerm worldsPerm related => by
      simp only [allAtoms]
      exact atomsPerm.append ((allAtomsList_perm worldsPerm).trans (list related))
where
  /-- Lists of worlds related world by world hold the same atoms up to order. -/
  list : ∀ {first second : List (World Pattern)}, List.Forall₂ World.Equiv first second →
      (allAtoms.allAtomsList first).Perm (allAtoms.allAtomsList second)
    | _, _, .nil => .refl _
    | _, _, .cons here rest => by
        simp only [allAtoms.allAtomsList]
        exact (allAtoms_perm here).append (list rest)

/-- **The atoms around a position**: the atoms of the worlds along the path and of the worlds beside it. -/
def atomsAround : Context Pattern → List Pattern
  | .hole => []
  | .inside _ atoms worldsRest context => atoms ++ allAtoms.allAtomsList worldsRest ++ atomsAround context

/-- **A filled position holds the atoms around it and the atoms of the world at it.** -/
theorem allAtoms_fill : ∀ (context : Context Pattern) (world : World Pattern),
    (allAtoms (context.fill world)).Perm (atomsAround context ++ allAtoms world)
  | .hole, _ => .refl _
  | .inside boundary atoms worldsRest context, world => by
      simp only [Context.fill, allAtoms, allAtoms.allAtomsList, atomsAround, List.append_assoc]
      refine List.Perm.append_left atoms ?_
      exact ((allAtoms_fill context world).append_right _).trans List.perm_append_comm

/-- **The potential falls** when a world at a position is replaced by a lighter one, the state holding the atoms of the
filled position up to order. -/
theorem potential_lt {σ σ' : State} {context : Context Pattern} {arranged world' : World Pattern}
    (atomsSame : (allAtoms σ.1).Perm (allAtoms (context.fill arranged))) (after : σ'.1 = context.fill world')
    (lighter : ((allAtoms world').map heatWeight).sum < ((allAtoms arranged).map heatWeight).sum) :
    potential σ' < potential σ := by
  have before : ((allAtoms σ.1).map heatWeight).sum =
      ((atomsAround context).map heatWeight).sum + ((allAtoms arranged).map heatWeight).sum := by
    rw [(atomsSame.map heatWeight).sum_eq, ((allAtoms_fill context arranged).map heatWeight).sum_eq, List.map_append,
      List.sum_append]
  have afterSum : ((allAtoms σ'.1).map heatWeight).sum =
      ((atomsAround context).map heatWeight).sum + ((allAtoms world').map heatWeight).sum := by
    rw [after, ((allAtoms_fill context world').map heatWeight).sum_eq, List.map_append, List.sum_append]
  rw [potential_eq, potential_eq, before, afterSum]
  omega

end Ambients

end Mettapedia.GSLT.Compilation.Hosting.Nested
