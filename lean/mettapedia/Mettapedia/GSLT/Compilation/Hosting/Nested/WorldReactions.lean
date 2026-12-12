module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.NamedReactions
import all Mettapedia.GSLT.Compilation.Hosting.Nested.NamedReactions
public import Mettapedia.GSLT.Compilation.Hosting.Nested.BlockLaws
import all Mettapedia.GSLT.Compilation.Hosting.Nested.BlockLaws
public import Mettapedia.GSLT.Compilation.Hosting.Nested.PlacedPositions
import all Mettapedia.GSLT.Compilation.Hosting.Nested.PlacedPositions
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Heating
import all Mettapedia.GSLT.Compilation.Hosting.Nested.Heating
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Placing
import all Mettapedia.GSLT.Compilation.Hosting.Nested.Placing
public import Mettapedia.GSLT.Compilation.Hosting.Nested.RedexOrigins
import all Mettapedia.GSLT.Compilation.Hosting.Nested.RedexOrigins
public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingOpened
import all Mettapedia.Languages.ProcessCalculi.Ambient.DecodingOpened
import all Mathlib.Data.List.Nodup
import all Init.Data.List.Pairwise
import all Init.Data.List.Find
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
/-!
# Reactions of the named block as world firings

A reaction of a heated state's named block is a firing of the world tree: the redex's parts are located atoms of
worlds at one position, the firing there replaces them, and the block of the located atoms it leaves is the reacted
block, reordered.

* **A move's reacted block** (`reacted_reordered`): the reacted components beside the continuation's are, reordered,
  the block of the continuation, the moved marker, the kept markers and the other located atoms, closed under the
  same names.
* **A placement after a firing** (`placement_of_dropped`): the placement's locations, rearranged or fewer, place the
  reached state, which issues no name.
* **Entering fires** (`enter_fires`): a world entering a world beside it fires at their parent; the located atoms of
  the reached state are those before, the capability's continuation in place of the capability and the mover's marker
  under the target.
* **A fired reaction shows its contractum** (`reacted_shows`): when the located atoms before a firing are a redex's
  parts beside others, and those after are what the redex leaves beside the same others, the reached state reads back
  as the contractum. A move's mover is not its target (`move_apart`).
* **An entering reaction fires** (`enter_reaction`): the redex's parts are the markers of two worlds beside each other
  and a capability of the first naming the second; the world firing reaches a state related to the contractum.
* **Exiting fires** (`exit_fires`, `exit_reaction`): a world leaving the world holding it fires at that world's
  parent; its marker moves from its host to the parent.
* **Relocating** (`rename_relocate_locate`, `rename_relocate_marker`, `relocated_list`): once names are closed,
  renaming a location's index to its parent's turns the located atoms placed at the location into those placed at the
  parent, and keeps every closed atom that does not mention the location (`rename_relocate_unused`). Lifting past a
  block commutes with relocating (`lift_relocate`), and a continuation that does not use the location keeps its group
  (`group_relocated`).
* **Opening fires** (`open_fires`, `opened_reordered`, `open_reaction`): a world opened by a capability of the world
  holding it fires there; its atoms and worlds join that world. The reacted block, the opened marker removed and the
  opened location renamed to its parent, is the block of the located atoms left, reordered, with the opened location
  restricted once more; dropping that unused restriction gives the reached named block, which reads back as the
  contractum.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVars_zero liftBVarsList freeVars)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn liftIndex)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex Reordered ProcEquiv BlockSignature decompose decomposeList
  decomposeList_atoms rename rename_id rename_congr rename_comp rename_bvar rename_apply liftBVars_eq_rename shiftAbove
  decompose_renameOuter liftIndex_zero)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType encode_rename rename_encode)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (WellLocated canonA decodeForm childOf markers capabilities
  ambientCapability decompose_long decode_opened relocate_location relocate_other)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding renaming relocate → relocateIndex
open Mettapedia.Languages.ProcessCalculi.Ambient.Steps (LocRedex reactList reacted_perm two_kept_absurd reacted_well
  reacted_equivalent reacted_objects encode_capability)

/-! ## A move's reacted block -/

/-- **A move's reacted block is the block of the located atoms it leaves**: the reacted components beside the
continuation's are, reordered, the block of the continuation, the moved marker, the kept markers and the others,
closed under the same names. -/
theorem reacted_reordered {isLoc : Pattern → Prop} {place : Pattern} {root : String} {names : List String}
    {before others : List Pattern} {redex : LocRedex} {rest : List Pattern}
    (well : WellLocated isLoc place ⟨names.length, before.map (closeNamesAt 0 (root :: names))⟩)
    (split : (before.map (closeNamesAt 0 (root :: names))).Perm (redex.parts ++ rest))
    {markerAtom capabilityAtom continuationAtom movedAtom : Pattern} {keptAtoms : List Pattern}
    (beforeIs : before.Perm (markerAtom :: capabilityAtom :: (keptAtoms ++ others)))
    (marker : closeNamesAt 0 (root :: names) markerAtom = redex.markerPart)
    (capability : closeNamesAt 0 (root :: names) capabilityAtom = redex.capabilityPart)
    (kept : keptAtoms.map (closeNamesAt 0 (root :: names)) = redex.keptParts)
    (moved : closeNamesAt 0 (root :: names) movedAtom = redex.movedPart)
    (continuation : closeNamesAt 0 (root :: names) continuationAtom = redex.continuationOf)
    (atoms : ∀ atom ∈ movedAtom :: (keptAtoms ++ others),
      decompose locatedBlock (closeNamesAt 0 (root :: names) atom) =
        Prenex.atom (closeNamesAt 0 (root :: names) atom))
    {owned : Nat} {group : List Pattern} (decomposed : decompose locatedBlock redex.continuationOf = ⟨owned, group⟩) :
    Reordered ⟨names.length + owned, (reactList redex.capabilityPart redex.markerPart redex.movedPart
        (before.map (closeNamesAt 0 (root :: names)))).map (liftBVars 0 owned) ++ group⟩
      (blockOf root names (continuationAtom :: movedAtom :: (keptAtoms ++ others))) := by
  -- the rest is the others, closed
  have restIs : rest.Perm (others.map (closeNamesAt 0 (root :: names))) := by
    have closed := beforeIs.map (closeNamesAt 0 (root :: names))
    simp only [List.map_cons, List.map_append, marker, capability, kept] at closed
    have front : (redex.parts ++ rest).Perm
        ((redex.capabilityPart :: redex.markerPart :: redex.keptParts) ++ rest) :=
      (LocRedex.parts_perm redex).append_right rest
    have both : ((redex.capabilityPart :: redex.markerPart :: redex.keptParts) ++
        others.map (closeNamesAt 0 (root :: names))).Perm
        ((redex.capabilityPart :: redex.markerPart :: redex.keptParts) ++ rest) := by
      refine ((closed.trans (.swap _ _ _)).symm.trans ?_)
      exact split.trans front
    exact ((List.perm_append_left_iff _).mp both).symm
  -- the block of the located atoms left
  have unlifted : ∀ list : List Pattern, list.map (liftBVars 0 0) = list := fun list => by
    conv_rhs => rw [← List.map_id list]
    exact List.map_congr_left fun pattern _ => liftBVars_zero pattern 0
  have leftAtoms : decomposeList locatedBlock ((movedAtom :: (keptAtoms ++ others)).map
      (closeNamesAt 0 (root :: names))) = ⟨0, (movedAtom :: (keptAtoms ++ others)).map
      (closeNamesAt 0 (root :: names))⟩ :=
    decomposeList_atoms fun atom member => by
      obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
      exact atoms original originalMember
  have blockIs : blockOf root names (continuationAtom :: movedAtom :: (keptAtoms ++ others)) =
      ⟨owned + names.length, group ++ (redex.movedPart :: (redex.keptParts ++
        others.map (closeNamesAt 0 (root :: names)))).map (liftBVars 0 owned)⟩ := by
    have mapped : (continuationAtom :: movedAtom :: (keptAtoms ++ others)).map (closeNamesAt 0 (root :: names)) =
        redex.continuationOf :: (movedAtom :: (keptAtoms ++ others)).map (closeNamesAt 0 (root :: names)) := by
      rw [List.map_cons, continuation]
    rw [blockOf, mapped, decomposeList, decomposed, leftAtoms]
    simp only [Prenex.par, Prenex.restrictOuter, Nat.add_zero, unlifted, List.map_cons, List.map_append, moved,
      kept]
  rw [blockIs, Nat.add_comm owned]
  refine Reordered.of_perm (List.perm_append_comm.trans (List.Perm.append_left group ?_))
  exact ((reacted_perm well split).trans (.cons _ (.append_left _ restIs))).map _

/-! ## Members of a list, up to order -/

/-- A member of a list is its head, up to order. -/
theorem exists_perm_cons {α : Type*} {list : List α} {item : α} (member : item ∈ list) :
    ∃ rest, list.Perm (item :: rest) := by
  obtain ⟨front, back, rfl⟩ := List.append_of_mem member
  exact ⟨front ++ back, List.perm_middle⟩

/-- Two different members of a list are its first two, up to order. -/
theorem exists_perm_two {α : Type*} {list : List α} {first second : α} (firstIn : first ∈ list)
    (secondIn : second ∈ list) (apart : first ≠ second) : ∃ rest, list.Perm (first :: second :: rest) := by
  obtain ⟨rest, permutation⟩ := exists_perm_cons firstIn
  have secondRest : second ∈ rest := by
    rcases List.mem_cons.mp (permutation.subset secondIn) with same | inRest
    · exact absurd same.symm apart
    · exact inRest
  obtain ⟨rest', permutation'⟩ := exists_perm_cons secondRest
  exact ⟨rest', permutation.trans (.cons _ permutation')⟩

/-! ## A placement after a firing -/

/-- **A placement's locations, rearranged or fewer, place a reached state that issues no name**, when they are not
public: the reached state's names are public or issued. -/
theorem placement_of_dropped {publicNames : Finset String} {σ σ' : State} {names : List String}
    {placed placed' : Placed} (placement : Placement names σ.1 placed)
    (hidden : ∀ location ∈ placed.location :: placed.labels, location ∉ publicNames)
    (members : ∀ name, name ∈ names ↔ name ∈ σ.2) (sound' : Sound publicNames σ') (issued : σ'.2 = σ.2)
    (places : placed'.erase = σ'.1) {dropped : List String}
    (fewer : (placed.location :: placed.labels).Perm (dropped ++ (placed'.location :: placed'.labels))) :
    Placement names σ'.1 placed' ∧ ∀ location ∈ placed'.location :: placed'.labels, location ∉ publicNames := by
  have apart := placement.apart
  have kept : ∀ location ∈ placed'.location :: placed'.labels, location ∈ placed.location :: placed.labels :=
    fun location member => fewer.symm.subset (List.mem_append_right _ member)
  have notNamed : ∀ location ∈ placed.location :: placed.labels, location ∉ names := fun location member named =>
    List.disjoint_of_nodup_append apart member named
  refine ⟨⟨places, ?_, fun location member inNames => ?_⟩, fun location member => hidden _ (kept _ member)⟩
  · have whole : (dropped ++ ((placed'.location :: placed'.labels) ++ names)).Nodup := by
      rw [← List.append_assoc]
      exact ((fewer.append_right names).nodup_iff).mp apart
    exact whole.sublist (List.sublist_append_right _ _)
  · have before := kept _ member
    rcases sound'.known location inNames with isPublic | issuedName
    · exact hidden _ before isPublic
    · rw [issued, ← members] at issuedName
      exact notNamed _ before issuedName

/-! ## Entering -/

/-- **A world entering a world beside it fires at their parent**: the reached state is sound and placed by the same
locations rearranged; its located atoms are those before, the capability's continuation in place of the capability
and the mover's marker under the target. -/
theorem enter_fires {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {names : List String} (members : ∀ name, name ∈ names ↔ name ∈ σ.2) {placed : Placed}
    (placement : Placement names σ.1 placed)
    (hidden : ∀ location ∈ placed.location :: placed.labels, location ∉ publicNames)
    {context : PlacedContext} {parent mover target : Placed} (holds : PlacedContext.Holds context parent placed)
    (moverIn : mover ∈ parent.worlds) (targetIn : target ∈ parent.worlds) (apart : mover ≠ target)
    {moverName targetName : String} (moverNamed : mover.boundary = [.fvar moverName])
    (targetNamed : target.boundary = [.fvar targetName]) {process : Pattern}
    (capabilityIn : .apply "AIn" [.fvar targetName, process] ∈ mover.atoms) :
    ∃ (σ' : State) (placed' : Placed) (others : List Pattern),
      Step (AmbientRule publicNames) σ σ' ∧ Sound publicNames σ' ∧ σ'.2 = σ.2 ∧
      Placement names σ'.1 placed' ∧ (∀ location ∈ placed'.location :: placed'.labels, location ∉ publicNames) ∧
      placed'.location = placed.location ∧ (names ++ placed'.labels).Perm (names ++ placed.labels) ∧
      (rootLocated placed).Perm (.apply "LAmb" [.fvar parent.location, .fvar mover.location, .fvar moverName] ::
        locate mover.location (.apply "AIn" [.fvar targetName, process]) ::
        ([.apply "LAmb" [.fvar parent.location, .fvar target.location, .fvar targetName]] ++ others)) ∧
      (rootLocated placed').Perm (locate mover.location process ::
        .apply "LAmb" [.fvar target.location, .fvar mover.location, .fvar moverName] ::
        ([.apply "LAmb" [.fvar parent.location, .fvar target.location, .fvar targetName]] ++ others)) := by
  obtain ⟨worldsRest, among⟩ := exists_perm_two moverIn targetIn apart
  obtain ⟨atomsRest, inside⟩ := exists_perm_cons capabilityIn
  have heldErased : context.erase.Holds parent.erase σ.1 := placement.places ▸ holds.erase
  have moverEquiv : World.Equiv mover.erase (.mk [.fvar moverName]
      (.apply "AIn" [.fvar targetName, process] :: atomsRest) (mover.worlds.map Placed.erase)) := by
    rw [Placed.erase_eq, moverNamed]
    exact .mk (.refl _) inside (.refl _) (World.Equiv.refl.reflList _)
  have targetEquiv : World.Equiv target.erase
      (.mk [.fvar targetName] target.atoms (target.worlds.map Placed.erase)) := by
    rw [Placed.erase_eq, targetNamed]
    exact World.Equiv.refl _
  have worldsAmong : (parent.worlds.map Placed.erase).Perm
      (mover.erase :: target.erase :: worldsRest.map Placed.erase) := by
    simpa using among.map Placed.erase
  -- the firing at the parent
  have admitted : AmbientRule publicNames
      { takeWorlds := [.mk [.fvar moverName] (.apply "AIn" [.fvar targetName, process] :: atomsRest)
          (mover.worlds.map Placed.erase), .mk [.fvar targetName] target.atoms (target.worlds.map Placed.erase)]
        makeWorlds := [.mk [.fvar targetName] target.atoms (.mk [.fvar moverName] (process :: atomsRest)
          (mover.worlds.map Placed.erase) :: target.worlds.map Placed.erase)] } [] :=
    .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩)))))
  have fire : Fire (AmbientRule publicNames) σ.2 parent.erase (.mk parent.boundary parent.atoms
      (.mk [.fvar targetName] target.atoms (.mk [.fvar moverName] (process :: atomsRest)
        (mover.worlds.map Placed.erase) :: target.worlds.map Placed.erase) :: worldsRest.map Placed.erase)) [] := by
    rw [Placed.erase_eq]
    exact Fire.mk (boundaryRest := parent.boundary) (atomsRest := parent.atoms) (taken := [mover.erase, target.erase])
      (worldsRest := worldsRest.map Placed.erase) admitted List.nodup_nil
      (fun _ member => absurd member List.not_mem_nil) (.refl _) (.refl _) worldsAmong
      (.cons moverEquiv (.cons targetEquiv .nil))
  have step := (⟨[], fires_iff_position.mpr ⟨context.erase, _, _, heldErased, rfl, fire⟩, (issue_nil _).symm⟩ :
    Step (AmbientRule publicNames) σ (context.erase.fill _, σ.2))
  -- the reached state is sound
  have position : Arranged σ context.erase (.mk parent.boundary parent.atoms
      (.mk [.fvar moverName] (.apply "AIn" [.fvar targetName, process] :: atomsRest) (mover.worlds.map Placed.erase) ::
        .mk [.fvar targetName] target.atoms (target.worlds.map Placed.erase) :: worldsRest.map Placed.erase)) :=
    ⟨parent.erase, heldErased, by
      rw [Placed.erase_eq]
      exact .mk (.refl _) (.refl _) worldsAmong (.cons moverEquiv (.cons targetEquiv (World.Equiv.refl.reflList _)))⟩
  obtain ⟨_, _, related'⟩ := enter_observed related position
  -- the reached placement
  let parent' : Placed := .mk parent.location parent.boundary parent.atoms
    (.mk target.location [.fvar targetName] target.atoms
      (.mk mover.location [.fvar moverName] (process :: atomsRest) mover.worlds :: target.worlds) :: worldsRest)
  have places' : (context.fill parent').erase = context.erase.fill (.mk parent.boundary parent.atoms
      (.mk [.fvar targetName] target.atoms (.mk [.fvar moverName] (process :: atomsRest)
        (mover.worlds.map Placed.erase) :: target.worlds.map Placed.erase) :: worldsRest.map Placed.erase)) := by
    rw [PlacedContext.erase_fill]
    simp only [parent', Placed.erase_mk, List.map_cons]
  have locationSame : (context.fill parent').location = placed.location := by
    rw [holds.location_eq, PlacedContext.location_fill, PlacedContext.location_fill]
    rfl
  have labelsSame : ((context.fill parent').location :: (context.fill parent').labels).Perm
      (placed.location :: placed.labels) := by
    refine (PlacedContext.labels_fill _ _).trans ((List.Perm.append_left _ (.cons _ ?_)).trans
      ((holds.labels_perm.trans (PlacedContext.labels_fill _ _)).symm))
    rw [Placed.labels_eq parent]
    refine List.Perm.trans ?_ (PlacedContext.labelsList_perm among).symm
    simp only [parent', Placed.labels.labelsList, Placed.location_mk, Placed.worlds_mk, Placed.labels_eq]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, List.cons_append, ← Multiset.singleton_add]
    abel
  obtain ⟨placement', hidden'⟩ := placement_of_dropped (σ' := (_, σ.2)) placement hidden members related'.sound rfl
    places' (dropped := []) labelsSame.symm
  -- the located atoms before and after
  have worldsLocated := Multiset.coe_eq_coe.mpr (PlacedContext.locatedList_perm parent.location among)
  have atomsLocated := Multiset.coe_eq_coe.mpr (inside.map (locate mover.location))
  refine ⟨_, context.fill parent', context.around parent.location parent.boundary ++
    parent.atoms.map (locate parent.location) ++ atomsRest.map (locate mover.location) ++
    locatedAtoms.locatedList mover.location mover.worlds ++ rootLocated target ++
    locatedAtoms.locatedList parent.location worldsRest, step, related'.sound, rfl, placement', hidden', locationSame,
    ?_, ?_, ?_⟩
  · rw [locationSame] at labelsSame
    exact labelsSame.cons_inv.append_left names
  · refine holds.rootLocated_perm.trans ((PlacedContext.rootLocated_fill _ _).trans ?_)
    rw [← Multiset.coe_eq_coe, rootLocated_eq parent]
    simp only [← Multiset.coe_add]
    rw [worldsLocated]
    simp only [locatedAtoms.locatedList, locatedAtoms_marker, moverNamed, targetNamed, markerAt, rootLocated_eq mover,
      ← Multiset.coe_add]
    rw [atomsLocated]
    simp only [List.map_cons, ← Multiset.cons_coe, List.cons_append, ← Multiset.singleton_add, ← Multiset.coe_add,
      List.nil_append]
    abel
  · refine (PlacedContext.rootLocated_fill _ _).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [parent', rootLocated_mk, Placed.location_mk, Placed.boundary_mk, locatedAtoms_mk, locatedAtoms.locatedList,
      markerAt, List.map_cons, rootLocated_eq target, ← Multiset.coe_add, ← Multiset.cons_coe, List.cons_append,
      ← Multiset.singleton_add, List.nil_append]
    abel

/-! ## A fired reaction shows its contractum -/

/-- **A capability located is the located capability** at the location. -/
theorem locate_capability {label : String} (listed : label ∈ capabilities) (here : String) (name process : Pattern) :
    locate here (.apply (ambientCapability label) [name, process]) =
      .apply label [.fvar here, name, locate here process] := by
  rw [locate, encode_capability listed, rename_id]
  rfl

/-- **A move's mover is not its target**: their markers would be two markers of one child. -/
theorem move_apart {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
    (well : WellLocated isLoc place ⟨count, components⟩) {entering : Bool}
    {parent mover target moverName targetName continuation : Pattern} {rest : List Pattern}
    (split : components.Perm
      ((LocRedex.move entering parent mover target moverName targetName continuation).parts ++ rest)) :
    mover ≠ target := by
  rintro rfl
  exact two_kept_absurd (keep := fun component => childOf component == some mover) (well.unique_any mover)
    (split.trans (.cons _ (.swap _ _ _))) (by simp [childOf, markers]) (by simp [childOf, markers])

/-- **A reaction fired as a world firing shows its contractum**: when the located atoms before the firing are the
redex's parts beside others, and those after are what the redex leaves beside the same others, over the same root and
the same names and locations up to order, the reached state reads back as the contractum. -/
theorem reacted_shows {publicNames : Finset String} {σ σ' : State} (sound : Sound publicNames σ) (heated : Heated σ)
    (sound' : Sound publicNames σ') {names : List String} {placed placed' : Placed}
    (placement : Placement names σ.1 placed) (placement' : Placement names σ'.1 placed')
    (rooted : placed'.location = placed.location) (relabeled : (names ++ placed'.labels).Perm (names ++ placed.labels))
    {redex : LocRedex} {rest : List Pattern} (split : (namedBlock names placed).components.Perm (redex.parts ++ rest))
    {contractum : Pattern} (typed : HasType ambientCoreCalc nameContext [] contractum procType)
    (object : isObjectPattern contractum = true)
    (reads : ∀ {owned : Nat} {group : List Pattern}, decompose locatedBlock redex.continuationOf = ⟨owned, group⟩ →
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock nameContext [nameType]
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar 0)
          ⟨(namedBlock names placed).count + owned,
            (reactList redex.capabilityPart redex.markerPart redex.movedPart
              (namedBlock names placed).components).map (liftBVars 0 owned) ++ group⟩))
        (rename Nat.succ contractum))
    {markerAtom capabilityAtom continuationAtom movedAtom : Pattern} {keptAtoms others : List Pattern}
    (before : (rootLocated placed).Perm (markerAtom :: capabilityAtom :: (keptAtoms ++ others)))
    (after : (rootLocated placed').Perm (continuationAtom :: movedAtom :: (keptAtoms ++ others)))
    (marker : closeNamesAt 0 (placed.location :: (names ++ placed.labels)) markerAtom = redex.markerPart)
    (capability : closeNamesAt 0 (placed.location :: (names ++ placed.labels)) capabilityAtom = redex.capabilityPart)
    (kept : keptAtoms.map (closeNamesAt 0 (placed.location :: (names ++ placed.labels))) = redex.keptParts)
    (moved : closeNamesAt 0 (placed.location :: (names ++ placed.labels)) movedAtom = redex.movedPart)
    (continuation : closeNamesAt 0 (placed.location :: (names ++ placed.labels)) continuationAtom =
      redex.continuationOf)
    (movedOwn : decompose locatedBlock (closeNamesAt 0 (placed.location :: (names ++ placed.labels)) movedAtom) =
      Prenex.atom (closeNamesAt 0 (placed.location :: (names ++ placed.labels)) movedAtom)) :
    canonA (readback names σ'.1) = canonA contractum := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  obtain ⟨⟨-, well, members, objects⟩, -, blockIs, own⟩ := namedBlock_reads sound heated placement
  have facts : Facts (namedBlock names placed) := ⟨well, members, objects⟩
  rw [blockIs] at facts split reads
  obtain ⟨well, members, objects⟩ := facts
  obtain ⟨owned, group, decomposed⟩ : ∃ owned group, decompose locatedBlock redex.continuationOf = ⟨owned, group⟩ :=
    ⟨_, _, rfl⟩
  have wellR := reacted_well well split decomposed
  have membersR := (reacted_equivalent well members split decomposed).1
  have objectsR := reacted_objects objects split decomposed
  -- the reacted block, reordered, is the named block reached
  have distinct : (names ++ placed.labels).Nodup :=
    List.perm_append_comm.nodup_iff.mp (List.nodup_cons.mp placement.apart).2
  have closedAfter : ∀ atom ∈ continuationAtom :: movedAtom :: (keptAtoms ++ others), ∀ index, ¬ FreeIn index atom :=
    fun atom member => closed_of_typed (rootLocated_facts placed' (by rw [placement'.places]; exact sound'.typed)
      (by rw [placement'.places]; exact sound'.named) atom (after.symm.subset member)).1
  have ownAtoms : ∀ atom ∈ movedAtom :: (keptAtoms ++ others),
      decompose locatedBlock (closeNamesAt 0 (placed.location :: (names ++ placed.labels)) atom) =
        Prenex.atom (closeNamesAt 0 (placed.location :: (names ++ placed.labels)) atom) := by
    intro atom member
    rcases List.mem_cons.mp member with rfl | inRest
    · exact movedOwn
    · exact own _ (List.mem_map_of_mem
        (before.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest))))
  have reordered := (reacted_reordered well split before marker capability kept moved continuation ownAtoms
    decomposed).trans (blockOf_reordered placed.location relabeled.symm distinct after.symm closedAfter)
  have reached : blockOf placed.location (names ++ placed'.labels) (rootLocated placed') = namedBlock names placed' := by
    rw [namedBlock, rooted]
  rw [reached] at reordered
  exact shows_contractum sound' placement' wellR membersR objectsR typed object (reads decomposed)
    (reordered.equivalent membersR)

/-! ## Entering, as a reaction -/

/-- **An entering reaction of the named block fires**: its parts are the markers of two worlds beside each other and a
capability of the first naming the second, so the first enters the second, reaching a state related to the
contractum. -/
theorem enter_reaction {publicNames : Finset String} {a b : Pattern} {σ : State} (related : Related publicNames a σ)
    (heated : Heated σ) {names : List String} (distinct : names.Nodup) (members : ∀ name, name ∈ names ↔ name ∈ σ.2)
    {placed : Placed} (placement : Placement names σ.1 placed)
    (hidden : ∀ location ∈ placed.location :: placed.labels, location ∉ publicNames)
    {contractum : Pattern} (typed : HasType ambientCoreCalc nameContext [] contractum procType)
    (object : isObjectPattern contractum = true) (key : canonA contractum = b)
    {redex : LocRedex} {parent mover target moverName targetName continuation : Pattern}
    (entering : redex = .move true parent mover target moverName targetName continuation)
    {rest : List Pattern} (split : (namedBlock names placed).components.Perm (redex.parts ++ rest))
    (reads : ∀ {owned : Nat} {group : List Pattern}, decompose locatedBlock redex.continuationOf = ⟨owned, group⟩ →
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock nameContext [nameType]
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar 0)
          ⟨(namedBlock names placed).count + owned,
            (reactList redex.capabilityPart redex.markerPart redex.movedPart
              (namedBlock names placed).components).map (liftBVars 0 owned) ++ group⟩))
        (rename Nat.succ contractum)) :
    ∃ σ', Step (AmbientRule publicNames) σ σ' ∧ Related publicNames b σ' := by
  subst entering
  have sound := related.sound
  obtain ⟨⟨-, well, -, -⟩, -, blockIs, -⟩ := namedBlock_reads sound heated placement
  have well' : WellLocated (· = Pattern.bvar 0) (.bvar 0) (namedBlock names placed) := well
  have split' := split
  rw [blockIs] at well' split'
  have partIn : ∀ part ∈ (LocRedex.move true parent mover target moverName targetName continuation).parts,
      part ∈ (rootLocated placed).map (closeNamesAt 0 (placed.location :: (names ++ placed.labels))) :=
    fun part member => split'.symm.subset (List.mem_append_left _ member)
  -- the parts' origins
  obtain ⟨context, parentWorld, moverWorld, moverLabel, holds, moverIn, moverNamed, parentIs, moverIs, moverNameIs⟩ :=
    marker_origin sound placement (at' := parent) (partIn _ List.mem_cons_self)
  obtain ⟨_, capabilityWorld, targetLabel, process, capabilityHolds, capabilityIn, moverIs', targetNameIs,
      continuationIs⟩ :=
    capability_origin sound placement (label := "LIn") (by decide)
      (partIn _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨_, parentWorld', targetWorld, targetLabel', holds', targetIn, targetNamed, parentIs', targetIs,
      targetNameIs'⟩ :=
    marker_origin sound placement (partIn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  -- the origins are the parent, the mover and the target
  have closing : (placed.location :: (names ++ placed.labels)).Nodup :=
    (List.perm_append_comm.cons placed.location).nodup_iff.mp placement.apart
  have locations : (placed.location :: placed.labels).Nodup :=
    placement.apart.sublist (List.sublist_append_left _ _)
  obtain ⟨_, moverHolds⟩ := holds.child moverIn
  have sameMover : capabilityWorld = moverWorld := capabilityHolds.unique locations moverHolds
    (closeNamesAt_fvar_injective 0 closing (moverIs'.symm.trans moverIs))
  have sameParent : parentWorld' = parentWorld :=
    holds'.unique locations holds (closeNamesAt_fvar_injective 0 closing (parentIs'.symm.trans parentIs))
  have sameTarget : targetLabel' = targetLabel :=
    closeNamesAt_fvar_injective 0 closing (targetNameIs'.symm.trans targetNameIs)
  subst sameMover sameParent sameTarget
  have movers : capabilityWorld ≠ targetWorld := by
    rintro rfl
    exact move_apart well' split' (moverIs.trans targetIs.symm)
  have capabilityIn' : .apply "AIn" [.fvar targetLabel', process] ∈ capabilityWorld.atoms := by
    simpa [ambientCapability] using capabilityIn
  -- the firing
  obtain ⟨σ', placed', others, fired, sound', issued, placement', hidden', rooted, relabeled, before, after⟩ :=
    enter_fires related members placement hidden holds moverIn targetIn movers moverNamed targetNamed capabilityIn'
  subst parentIs moverIs moverNameIs targetIs targetNameIs continuationIs
  have shown := reacted_shows sound heated sound' placement placement' rooted relabeled split typed object reads
    before after (by rw [closeNamesAt_apply]; rfl)
    (by rw [show Pattern.apply "AIn" [.fvar targetLabel', process] =
          .apply (ambientCapability "LIn") [.fvar targetLabel', process] by simp [ambientCapability],
        locate_capability (by decide), closeNamesAt_apply]
        rfl)
    (by simp only [List.map_cons, List.map_nil, closeNamesAt_apply]; rfl) (by rw [closeNamesAt_apply]; rfl) rfl
    (by rw [closeNamesAt_apply, List.map_cons, List.map_cons]; exact decompose_long locatedBlock "LAmb" _ _ _)
  exact ⟨σ', fired, sound', names, distinct, fun name => by rw [issued]; exact members name, shown.trans key⟩

/-! ## Exiting -/

/-- **A world leaving the world holding it fires at that world's parent**: the reached state is sound and placed by
the same locations rearranged; its located atoms are those before, the capability's continuation in place of the
capability and the mover's marker at the parent. -/
theorem exit_fires {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {names : List String} (members : ∀ name, name ∈ names ↔ name ∈ σ.2) {placed : Placed}
    (placement : Placement names σ.1 placed)
    (hidden : ∀ location ∈ placed.location :: placed.labels, location ∉ publicNames)
    {context : PlacedContext} {parent host mover : Placed} (holds : PlacedContext.Holds context parent placed)
    (hostIn : host ∈ parent.worlds) (moverIn : mover ∈ host.worlds)
    {hostName moverName : String} (hostNamed : host.boundary = [.fvar hostName])
    (moverNamed : mover.boundary = [.fvar moverName]) {process : Pattern}
    (capabilityIn : .apply "AOut" [.fvar hostName, process] ∈ mover.atoms) :
    ∃ (σ' : State) (placed' : Placed) (others : List Pattern),
      Step (AmbientRule publicNames) σ σ' ∧ Sound publicNames σ' ∧ σ'.2 = σ.2 ∧
      Placement names σ'.1 placed' ∧ (∀ location ∈ placed'.location :: placed'.labels, location ∉ publicNames) ∧
      placed'.location = placed.location ∧ (names ++ placed'.labels).Perm (names ++ placed.labels) ∧
      (rootLocated placed).Perm (.apply "LAmb" [.fvar host.location, .fvar mover.location, .fvar moverName] ::
        locate mover.location (.apply "AOut" [.fvar hostName, process]) ::
        ([.apply "LAmb" [.fvar parent.location, .fvar host.location, .fvar hostName]] ++ others)) ∧
      (rootLocated placed').Perm (locate mover.location process ::
        .apply "LAmb" [.fvar parent.location, .fvar mover.location, .fvar moverName] ::
        ([.apply "LAmb" [.fvar parent.location, .fvar host.location, .fvar hostName]] ++ others)) := by
  obtain ⟨worldsRest, among⟩ := exists_perm_cons hostIn
  obtain ⟨hostWorldsRest, hostAmong⟩ := exists_perm_cons moverIn
  obtain ⟨atomsRest, inside⟩ := exists_perm_cons capabilityIn
  have heldErased : context.erase.Holds parent.erase σ.1 := placement.places ▸ holds.erase
  have moverEquiv : World.Equiv mover.erase (.mk [.fvar moverName]
      (.apply "AOut" [.fvar hostName, process] :: atomsRest) (mover.worlds.map Placed.erase)) := by
    rw [Placed.erase_eq, moverNamed]
    exact .mk (.refl _) inside (.refl _) (World.Equiv.refl.reflList _)
  have hostEquiv : World.Equiv host.erase (.mk [.fvar hostName] host.atoms
      (.mk [.fvar moverName] (.apply "AOut" [.fvar hostName, process] :: atomsRest) (mover.worlds.map Placed.erase) ::
        hostWorldsRest.map Placed.erase)) := by
    rw [Placed.erase_eq, hostNamed]
    exact .mk (.refl _) (.refl _) (by simpa using hostAmong.map Placed.erase)
      (.cons moverEquiv (World.Equiv.refl.reflList _))
  have worldsAmong : (parent.worlds.map Placed.erase).Perm (host.erase :: worldsRest.map Placed.erase) := by
    simpa using among.map Placed.erase
  -- the firing at the parent
  have admitted : AmbientRule publicNames
      { takeWorlds := [.mk [.fvar hostName] host.atoms
          (.mk [.fvar moverName] (.apply "AOut" [.fvar hostName, process] :: atomsRest) (mover.worlds.map Placed.erase) ::
            hostWorldsRest.map Placed.erase)]
        makeWorlds := [.mk [.fvar moverName] (process :: atomsRest) (mover.worlds.map Placed.erase),
          .mk [.fvar hostName] host.atoms (hostWorldsRest.map Placed.erase)] } [] :=
    .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl⟩)))))
  have fire : Fire (AmbientRule publicNames) σ.2 parent.erase (.mk parent.boundary parent.atoms
      (.mk [.fvar moverName] (process :: atomsRest) (mover.worlds.map Placed.erase) ::
        .mk [.fvar hostName] host.atoms (hostWorldsRest.map Placed.erase) :: worldsRest.map Placed.erase)) [] := by
    rw [Placed.erase_eq]
    exact Fire.mk (boundaryRest := parent.boundary) (atomsRest := parent.atoms) (taken := [host.erase])
      (worldsRest := worldsRest.map Placed.erase) admitted List.nodup_nil
      (fun _ member => absurd member List.not_mem_nil) (.refl _) (.refl _) worldsAmong (.cons hostEquiv .nil)
  have step := (⟨[], fires_iff_position.mpr ⟨context.erase, _, _, heldErased, rfl, fire⟩, (issue_nil _).symm⟩ :
    Step (AmbientRule publicNames) σ (context.erase.fill _, σ.2))
  -- the reached state is sound
  have position : Arranged σ context.erase (.mk parent.boundary parent.atoms
      (.mk [.fvar hostName] host.atoms
        (.mk [.fvar moverName] (.apply "AOut" [.fvar hostName, process] :: atomsRest) (mover.worlds.map Placed.erase) ::
          hostWorldsRest.map Placed.erase) :: worldsRest.map Placed.erase)) :=
    ⟨parent.erase, heldErased, by
      rw [Placed.erase_eq]
      exact .mk (.refl _) (.refl _) worldsAmong (.cons hostEquiv (World.Equiv.refl.reflList _))⟩
  obtain ⟨_, _, related'⟩ := exit_observed related position
  -- the reached placement
  let parent' : Placed := .mk parent.location parent.boundary parent.atoms
    (.mk mover.location [.fvar moverName] (process :: atomsRest) mover.worlds ::
      .mk host.location [.fvar hostName] host.atoms hostWorldsRest :: worldsRest)
  have places' : (context.fill parent').erase = context.erase.fill (.mk parent.boundary parent.atoms
      (.mk [.fvar moverName] (process :: atomsRest) (mover.worlds.map Placed.erase) ::
        .mk [.fvar hostName] host.atoms (hostWorldsRest.map Placed.erase) :: worldsRest.map Placed.erase)) := by
    rw [PlacedContext.erase_fill]
    simp only [parent', Placed.erase_mk, List.map_cons]
  have locationSame : (context.fill parent').location = placed.location := by
    rw [holds.location_eq, PlacedContext.location_fill, PlacedContext.location_fill]
    rfl
  have labelsSame : ((context.fill parent').location :: (context.fill parent').labels).Perm
      (placed.location :: placed.labels) := by
    refine (PlacedContext.labels_fill _ _).trans ((List.Perm.append_left _ (.cons _ ?_)).trans
      ((holds.labels_perm.trans (PlacedContext.labels_fill _ _)).symm))
    rw [Placed.labels_eq parent]
    refine List.Perm.trans ?_ (PlacedContext.labelsList_perm among).symm
    simp only [parent', Placed.labels.labelsList, Placed.location_mk, Placed.worlds_mk, Placed.labels_eq]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, List.cons_append, ← Multiset.singleton_add]
    rw [Multiset.coe_eq_coe.mpr (PlacedContext.labelsList_perm hostAmong)]
    simp only [Placed.labels.labelsList, Placed.labels_eq, ← Multiset.coe_add, ← Multiset.cons_coe, List.cons_append,
      ← Multiset.singleton_add]
    abel
  obtain ⟨placement', hidden'⟩ := placement_of_dropped (σ' := (_, σ.2)) placement hidden members related'.sound rfl
    places' (dropped := []) labelsSame.symm
  -- the located atoms before and after
  have worldsLocated := Multiset.coe_eq_coe.mpr (PlacedContext.locatedList_perm parent.location among)
  have hostLocated := Multiset.coe_eq_coe.mpr (PlacedContext.locatedList_perm host.location hostAmong)
  have atomsLocated := Multiset.coe_eq_coe.mpr (inside.map (locate mover.location))
  refine ⟨_, context.fill parent', context.around parent.location parent.boundary ++
    parent.atoms.map (locate parent.location) ++ host.atoms.map (locate host.location) ++
    atomsRest.map (locate mover.location) ++ locatedAtoms.locatedList mover.location mover.worlds ++
    locatedAtoms.locatedList host.location hostWorldsRest ++ locatedAtoms.locatedList parent.location worldsRest, step,
    related'.sound, rfl, placement', hidden', locationSame, ?_, ?_, ?_⟩
  · rw [locationSame] at labelsSame
    exact labelsSame.cons_inv.append_left names
  · refine holds.rootLocated_perm.trans ((PlacedContext.rootLocated_fill _ _).trans ?_)
    rw [← Multiset.coe_eq_coe, rootLocated_eq parent]
    simp only [← Multiset.coe_add]
    rw [worldsLocated]
    simp only [locatedAtoms.locatedList, locatedAtoms_marker, hostNamed, markerAt, rootLocated_eq host,
      ← Multiset.coe_add]
    rw [hostLocated]
    simp only [locatedAtoms.locatedList, locatedAtoms_marker, moverNamed, markerAt, rootLocated_eq mover,
      ← Multiset.coe_add]
    rw [atomsLocated]
    simp only [List.map_cons, ← Multiset.cons_coe, List.cons_append, ← Multiset.singleton_add, ← Multiset.coe_add,
      List.nil_append]
    abel
  · refine (PlacedContext.rootLocated_fill _ _).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [parent', rootLocated_mk, Placed.location_mk, Placed.boundary_mk, locatedAtoms_mk, locatedAtoms.locatedList,
      markerAt, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe, List.cons_append, ← Multiset.singleton_add,
      List.nil_append]
    abel

/-- **An exiting reaction of the named block fires**: its parts are the marker of a world inside a host, the host's
marker and a capability of the first naming the host, so the first leaves the host, reaching a state related to the
contractum. -/
theorem exit_reaction {publicNames : Finset String} {a b : Pattern} {σ : State} (related : Related publicNames a σ)
    (heated : Heated σ) {names : List String} (distinct : names.Nodup) (members : ∀ name, name ∈ names ↔ name ∈ σ.2)
    {placed : Placed} (placement : Placement names σ.1 placed)
    (hidden : ∀ location ∈ placed.location :: placed.labels, location ∉ publicNames)
    {contractum : Pattern} (typed : HasType ambientCoreCalc nameContext [] contractum procType)
    (object : isObjectPattern contractum = true) (key : canonA contractum = b)
    {redex : LocRedex} {parent mover target moverName targetName continuation : Pattern}
    (exiting : redex = .move false parent mover target moverName targetName continuation)
    {rest : List Pattern} (split : (namedBlock names placed).components.Perm (redex.parts ++ rest))
    (reads : ∀ {owned : Nat} {group : List Pattern}, decompose locatedBlock redex.continuationOf = ⟨owned, group⟩ →
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock nameContext [nameType]
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar 0)
          ⟨(namedBlock names placed).count + owned,
            (reactList redex.capabilityPart redex.markerPart redex.movedPart
              (namedBlock names placed).components).map (liftBVars 0 owned) ++ group⟩))
        (rename Nat.succ contractum)) :
    ∃ σ', Step (AmbientRule publicNames) σ σ' ∧ Related publicNames b σ' := by
  subst exiting
  have sound := related.sound
  obtain ⟨-, -, blockIs, -⟩ := namedBlock_reads sound heated placement
  have split' := split
  rw [blockIs] at split'
  have partIn : ∀ part ∈ (LocRedex.move false parent mover target moverName targetName continuation).parts,
      part ∈ (rootLocated placed).map (closeNamesAt 0 (placed.location :: (names ++ placed.labels))) :=
    fun part member => split'.symm.subset (List.mem_append_left _ member)
  -- the parts' origins
  obtain ⟨context, hostWorld, moverWorld, moverLabel, hostHolds, moverIn, moverNamed, targetIs, moverIs, moverNameIs⟩ :=
    marker_origin sound placement (at' := target) (partIn _ List.mem_cons_self)
  obtain ⟨_, capabilityWorld, hostLabel, process, capabilityHolds, capabilityIn, moverIs', targetNameIs,
      continuationIs⟩ :=
    capability_origin sound placement (label := "LOut") (by decide)
      (partIn _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨_, grandWorld, hostWorld', hostLabel', grandHolds, hostIn, hostNamed, parentIs, targetIs', targetNameIs'⟩ :=
    marker_origin sound placement (partIn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  -- the origins are the mover, its host and the host's parent
  have closing : (placed.location :: (names ++ placed.labels)).Nodup :=
    (List.perm_append_comm.cons placed.location).nodup_iff.mp placement.apart
  have locations : (placed.location :: placed.labels).Nodup :=
    placement.apart.sublist (List.sublist_append_left _ _)
  obtain ⟨_, moverHolds⟩ := hostHolds.child moverIn
  have sameMover : capabilityWorld = moverWorld := capabilityHolds.unique locations moverHolds
    (closeNamesAt_fvar_injective 0 closing (moverIs'.symm.trans moverIs))
  obtain ⟨_, hostHolds'⟩ := grandHolds.child hostIn
  have sameHost : hostWorld' = hostWorld := hostHolds'.unique locations hostHolds
    (closeNamesAt_fvar_injective 0 closing (targetIs'.symm.trans targetIs))
  have sameLabel : hostLabel' = hostLabel :=
    closeNamesAt_fvar_injective 0 closing (targetNameIs'.symm.trans targetNameIs)
  subst sameMover sameHost sameLabel
  have capabilityIn' : .apply "AOut" [.fvar hostLabel', process] ∈ capabilityWorld.atoms := by
    simpa [ambientCapability] using capabilityIn
  -- the firing
  obtain ⟨σ', placed', others, fired, sound', issued, placement', hidden', rooted, relabeled, before, after⟩ :=
    exit_fires related members placement hidden grandHolds hostIn moverIn hostNamed moverNamed capabilityIn'
  subst parentIs targetIs moverIs moverNameIs targetNameIs continuationIs
  have shown := reacted_shows sound heated sound' placement placement' rooted relabeled split typed object reads
    before after (by rw [closeNamesAt_apply]; rfl)
    (by rw [show Pattern.apply "AOut" [.fvar hostLabel', process] =
          .apply (ambientCapability "LOut") [.fvar hostLabel', process] by simp [ambientCapability],
        locate_capability (by decide), closeNamesAt_apply]
        rfl)
    (by simp only [List.map_cons, List.map_nil, closeNamesAt_apply]; rfl) (by rw [closeNamesAt_apply]; rfl) rfl
    (by rw [closeNamesAt_apply, List.map_cons, List.map_cons]; exact decompose_long locatedBlock "LAmb" _ _ _)
  exact ⟨σ', fired, sound', names, distinct, fun name => by rw [issued]; exact members name, shown.trans key⟩

/-! ## Relocating -/

/-- **A name a closed pattern does not mention leaves its index unused** once the pattern's names are closed. -/
theorem closeNamesAt_unused {pattern : Pattern} (closed : ∀ index, ¬ FreeIn index pattern) {name : String}
    (absent : name ∉ freeVars pattern) {names first second : List String} (split : names = first ++ name :: second) :
    ¬ FreeIn second.length (closeNamesAt 0 names pattern) := by
  subst split
  have kept : closeNamesAt 0 (name :: second) pattern = closeNamesAt 0 second pattern := by
    rw [closeNamesAt]
    exact closeFVar_of_not_mem name _ _ fun free => absent (mem_freeVars_of_closeNamesAt free)
  rw [closeNamesAt_append, kept]
  intro free
  rcases freeIn_closeNamesAt free with inner | ⟨outside, -⟩
  · rcases freeIn_closeNamesAt inner with original | ⟨-, below⟩
    · exact closed _ original
    · omega
  · simp at outside

/-- **Relocating keeps a closed pattern that does not mention the location**, its names closed. -/
theorem rename_relocate_unused {pattern : Pattern} (closed : ∀ index, ¬ FreeIn index pattern) {name : String}
    (absent : name ∉ freeVars pattern) {names first second : List String} (split : names = first ++ name :: second)
    (parent : Nat) :
    rename (relocateIndex second.length parent) (closeNamesAt 0 names pattern) = closeNamesAt 0 names pattern :=
  (rename_congr _ fun index used => relocate_other fun same => by
    subst same
    exact closeNamesAt_unused closed absent split used).trans (rename_id _)

/-- **An atom located at a location, relocated, is located at the parent**: once names are closed, renaming the
location's index to the parent's places the atom at the parent, when it does not mention the location. -/
theorem rename_relocate_locate {atom : Pattern} (closed : ∀ index, ¬ FreeIn index atom) {location parent : String}
    (absent : location ∉ freeVars atom) {names first second : List String} (split : names = first ++ location :: second)
    (apart : location ∉ second) {index : Nat} (parentIs : closeNamesAt 0 names (.fvar parent) = .bvar index) :
    rename (relocateIndex second.length index) (closeNamesAt 0 names (locate location atom)) =
      closeNamesAt 0 names (locate parent atom) := by
  have unused := rename_relocate_unused closed absent split index
  have locationIs : closeNamesAt 0 names (.fvar location) = .bvar second.length := by
    rw [split, closeNamesAt_fvar_split 0 first apart, Nat.zero_add]
  unfold locate
  rw [closeNamesAt_encode (relabel := id) (fun _ _ _ => rfl), closeNamesAt_encode (relabel := id) (fun _ _ _ => rfl),
    locationIs, parentIs, rename_encode _ (Nat.lt_succ_self _), rename_bvar, relocate_location, Function.comp_id]
  conv_rhs => rw [← unused]
  rw [encode_rename _ (Nat.lt_succ_self _), Function.id_comp]

/-- **A marker placed at a location, relocated, is placed at the parent**, when the marked world's location and name
do not mention the location. -/
theorem rename_relocate_marker {location parent child : String} {name : Pattern} {names first second : List String}
    (split : names = first ++ location :: second) (apart : location ∉ second) {index : Nat}
    (parentIs : closeNamesAt 0 names (.fvar parent) = .bvar index)
    (closed : ∀ index, ¬ FreeIn index (.apply "LAmb" [.fvar parent, .fvar child, name]))
    (absent : location ∉ freeVars (.apply "LAmb" [.fvar parent, .fvar child, name])) :
    rename (relocateIndex second.length index)
        (closeNamesAt 0 names (.apply "LAmb" [.fvar location, .fvar child, name])) =
      closeNamesAt 0 names (.apply "LAmb" [.fvar parent, .fvar child, name]) := by
  have childAbsent : location ∉ freeVars (Pattern.fvar child) := fun free => absent (by simp_all [freeVars])
  have nameAbsent : location ∉ freeVars name := fun free => absent (by simp [freeVars, free])
  have locationIs : closeNamesAt 0 names (.fvar location) = .bvar second.length := by
    rw [split, closeNamesAt_fvar_split 0 first apart, Nat.zero_add]
  rw [closeNamesAt_apply, closeNamesAt_apply, rename_apply]
  simp only [List.map_cons, List.map_nil, locationIs, parentIs, rename_bvar, relocate_location,
    rename_relocate_unused (fun _ free => by cases free) childAbsent split index,
    rename_relocate_unused (fun index free => closed index (.apply (by simp) free)) nameAbsent split index]

/-- **A world's located atoms placed at a location, relocated, are those placed at the parent**, when the latter are
closed and do not mention the location. -/
theorem relocated_world {names first second : List String} {location parent : String}
    (split : names = first ++ location :: second) (apart : location ∉ second) {index : Nat}
    (parentIs : closeNamesAt 0 names (.fvar parent) = .bvar index) (world : Placed)
    (facts : ∀ atom ∈ locatedAtoms parent world, (∀ index, ¬ FreeIn index atom) ∧ location ∉ freeVars atom) :
    (locatedAtoms location world).map
        (fun atom => rename (relocateIndex second.length index) (closeNamesAt 0 names atom)) =
      (locatedAtoms parent world).map (closeNamesAt 0 names) := by
  rw [locatedAtoms_marker] at facts
  rw [locatedAtoms_marker, locatedAtoms_marker, List.map_append, List.map_append]
  have inner : (rootLocated world).map (fun atom =>
      rename (relocateIndex second.length index) (closeNamesAt 0 names atom)) =
      (rootLocated world).map (closeNamesAt 0 names) :=
    List.map_congr_left fun atom member =>
      rename_relocate_unused (facts atom (List.mem_append_right _ member)).1
        (facts atom (List.mem_append_right _ member)).2 split index
  rw [inner]
  congr 1
  obtain ⟨here, boundary, atoms, worlds⟩ := world
  simp only [Placed.location_mk, Placed.boundary_mk] at facts ⊢
  rcases boundary with _ | ⟨name, _ | ⟨_, _⟩⟩
  · rfl
  · have marker := facts _ (List.mem_append_left _ (List.mem_singleton_self _))
    simp only [markerAt, List.map_cons, List.map_nil]
    rw [rename_relocate_marker split apart parentIs marker.1 marker.2]
  · rfl

/-- **Worlds' located atoms placed at a location, relocated, are those placed at the parent.** -/
theorem relocated_list {names first second : List String} {location parent : String}
    (split : names = first ++ location :: second) (apart : location ∉ second) {index : Nat}
    (parentIs : closeNamesAt 0 names (.fvar parent) = .bvar index) :
    ∀ worlds : List Placed, (∀ atom ∈ locatedAtoms.locatedList parent worlds,
        (∀ index, ¬ FreeIn index atom) ∧ location ∉ freeVars atom) →
      (locatedAtoms.locatedList location worlds).map
          (fun atom => rename (relocateIndex second.length index) (closeNamesAt 0 names atom)) =
        (locatedAtoms.locatedList parent worlds).map (closeNamesAt 0 names)
  | [], _ => rfl
  | world :: worlds, facts => by
      simp only [locatedAtoms.locatedList, List.map_append] at facts ⊢
      rw [relocated_world split apart parentIs world fun atom member => facts atom (List.mem_append_left _ member),
        relocated_list split apart parentIs worlds fun atom member => facts atom (List.mem_append_right _ member)]

/-- **Lifting past a block commutes with relocating**, the indices lifted. -/
theorem lift_relocate (owned location parent : Nat) (pattern : Pattern) :
    rename (relocateIndex (location + owned) (parent + owned)) (liftBVars 0 owned pattern) =
      liftBVars 0 owned (rename (relocateIndex location parent) pattern) := by
  rw [liftBVars_eq_rename, liftBVars_eq_rename, rename_comp, rename_comp]
  congr 1
  funext index
  simp only [Function.comp_apply, shiftAbove, Nat.not_lt_zero, ↓reduceIte]
  by_cases same : index = location
  · subst same
    rw [relocate_location, relocate_location]
  · rw [relocate_other same, relocate_other (location := location + owned) (index := index + owned) (by omega)]

/-- **A continuation that does not use the location keeps its group**: the group of its block is fixed by the
relocation lifted past the block. -/
theorem group_relocated {continuation : Pattern} {location parent : Nat} (unused : ¬ FreeIn location continuation)
    {owned : Nat} {group : List Pattern} (decomposed : decompose locatedBlock continuation = ⟨owned, group⟩) :
    group.map (rename (relocateIndex (location + owned) (parent + owned))) = group := by
  have kept : rename (relocateIndex location parent) continuation = continuation :=
    (rename_congr _ fun index used => relocate_other fun same => by
      subst same
      exact unused used).trans (rename_id _)
  have renamed := decompose_renameOuter (block := locatedBlock) (relocateIndex location parent) continuation
  rw [kept, decomposed] at renamed
  have lifted : liftIndex owned (relocateIndex location parent) = relocateIndex (location + owned) (parent + owned) := by
    funext index
    simp only [liftIndex]
    by_cases below : index < owned
    · simp only [below, ↓reduceIte]
      rw [relocate_other (location := location + owned) (index := index) (by omega)]
    · simp only [below, ↓reduceIte]
      by_cases same : index - owned = location
      · rw [same, relocate_location, show index = location + owned by omega, relocate_location]
      · rw [relocate_other same, relocate_other (location := location + owned) (index := index) (by omega)]
        omega
  have components := congrArg Prenex.components renamed
  simp only [Prenex.renameOuter, lifted] at components
  exact components.symm

/-- **A renamed atom of the located block is an atom.** -/
theorem decompose_rename_atom {pattern : Pattern} (atom : decompose locatedBlock pattern = Prenex.atom pattern)
    (relabel : Nat → Nat) : decompose locatedBlock (rename relabel pattern) = Prenex.atom (rename relabel pattern) := by
  rw [decompose_renameOuter, atom]
  simp only [Prenex.atom, Prenex.renameOuter, List.map_cons, List.map_nil, liftIndex_zero]

/-! ## Opening -/

/-- **An opening's relocated block is the block of the located atoms it leaves**: the reacted components, the opened
marker removed and the opened location's index renamed to its parent's, are, reordered, the block of the
continuation, the content placed at the parent and the other located atoms, closed under the same names. -/
theorem opened_reordered {isLoc : Pattern → Prop} {place : Pattern} {root : String} {names : List String}
    {before content content' others : List Pattern} {parentIndex locationIndex : Nat} {name continuation : Pattern}
    {rest : List Pattern}
    (well : WellLocated isLoc place ⟨names.length, before.map (closeNamesAt 0 (root :: names))⟩)
    (split : (before.map (closeNamesAt 0 (root :: names))).Perm
      ((LocRedex.open (.bvar parentIndex) (.bvar locationIndex) name continuation).parts ++ rest))
    {markerAtom capabilityAtom continuationAtom : Pattern}
    (beforeIs : before.Perm (markerAtom :: capabilityAtom :: (content ++ others)))
    (marker : closeNamesAt 0 (root :: names) markerAtom =
      .apply "LAmb" [.bvar parentIndex, .bvar locationIndex, name])
    (capability : closeNamesAt 0 (root :: names) capabilityAtom =
      .apply "LOpen" [.bvar parentIndex, name, continuation])
    (continuationIs : closeNamesAt 0 (root :: names) continuationAtom = continuation)
    (relocated : (content ++ others).map (fun atom =>
        rename (relocateIndex locationIndex parentIndex) (closeNamesAt 0 (root :: names) atom)) =
      (content' ++ others).map (closeNamesAt 0 (root :: names)))
    (unused : ¬ FreeIn locationIndex continuation)
    (atoms : ∀ atom ∈ content ++ others, decompose locatedBlock (closeNamesAt 0 (root :: names) atom) =
      Prenex.atom (closeNamesAt 0 (root :: names) atom))
    {owned : Nat} {group : List Pattern} (decomposed : decompose locatedBlock continuation = ⟨owned, group⟩) :
    Reordered ⟨names.length + owned,
        ((((reactList (LocRedex.open (.bvar parentIndex) (.bvar locationIndex) name continuation).capabilityPart
          (LocRedex.open (.bvar parentIndex) (.bvar locationIndex) name continuation).markerPart
          (LocRedex.open (.bvar parentIndex) (.bvar locationIndex) name continuation).movedPart
          (before.map (closeNamesAt 0 (root :: names)))).map (liftBVars 0 owned) ++ group).erase
            (.apply "LOpened" [.bvar (parentIndex + owned), .bvar (locationIndex + owned), liftBVars 0 owned name])).map
          (rename (relocateIndex (locationIndex + owned) (parentIndex + owned))))⟩
      (blockOf root names (continuationAtom :: (content' ++ others))) := by
  -- the rest is the content and the others, closed
  have restIs : rest.Perm ((content ++ others).map (closeNamesAt 0 (root :: names))) := by
    have closed := beforeIs.map (closeNamesAt 0 (root :: names))
    rw [List.map_cons, List.map_cons, marker, capability] at closed
    exact ((List.perm_cons _).mp ((List.perm_cons _).mp
      ((List.Perm.swap _ _ _).trans (closed.symm.trans split)))).symm
  -- the reacted components: the opened marker beside the rest and the group
  have lifted : liftBVars 0 owned (LocRedex.open (.bvar parentIndex) (.bvar locationIndex) name continuation).movedPart =
      .apply "LOpened" [.bvar (parentIndex + owned), .bvar (locationIndex + owned), liftBVars 0 owned name] := by
    simp [LocRedex.movedPart, liftBVars, liftBVarsList]
  have reacted := (((reacted_perm well split).trans (.cons _ restIs)).map (liftBVars 0 owned)).append_right group
  rw [List.map_cons, List.cons_append, lifted] at reacted
  have erased := reacted.erase (.apply "LOpened" [.bvar (parentIndex + owned), .bvar (locationIndex + owned),
    liftBVars 0 owned name])
  rw [List.erase_cons_head] at erased
  -- relocated: the content placed at the parent, the others and the group kept
  have commuted : (((content ++ others).map (closeNamesAt 0 (root :: names))).map (liftBVars 0 owned)).map
      (rename (relocateIndex (locationIndex + owned) (parentIndex + owned))) =
      ((content' ++ others).map (closeNamesAt 0 (root :: names))).map (liftBVars 0 owned) := by
    rw [← relocated]
    simp only [List.map_map]
    exact List.map_congr_left fun atom _ => lift_relocate owned locationIndex parentIndex _
  have relocatedPerm := erased.map (rename (relocateIndex (locationIndex + owned) (parentIndex + owned)))
  rw [List.map_append (f := rename (relocateIndex (locationIndex + owned) (parentIndex + owned))), commuted,
    group_relocated unused decomposed] at relocatedPerm
  -- the block of the located atoms left
  have unlifted : ∀ list : List Pattern, list.map (liftBVars 0 0) = list := fun list => by
    conv_rhs => rw [← List.map_id list]
    exact List.map_congr_left fun pattern _ => liftBVars_zero pattern 0
  have leftAtoms : decomposeList locatedBlock ((content' ++ others).map (closeNamesAt 0 (root :: names))) =
      ⟨0, (content' ++ others).map (closeNamesAt 0 (root :: names))⟩ :=
    decomposeList_atoms fun atom member => by
      have moved : atom ∈ (content ++ others).map (fun atom =>
          rename (relocateIndex locationIndex parentIndex) (closeNamesAt 0 (root :: names) atom)) := by
        rw [relocated]
        exact member
      obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp moved
      exact decompose_rename_atom (atoms source sourceMember) _
  have blockIs : blockOf root names (continuationAtom :: (content' ++ others)) =
      ⟨owned + names.length, group ++ ((content' ++ others).map (closeNamesAt 0 (root :: names))).map
        (liftBVars 0 owned)⟩ := by
    have mapped : (continuationAtom :: (content' ++ others)).map (closeNamesAt 0 (root :: names)) =
        continuation :: (content' ++ others).map (closeNamesAt 0 (root :: names)) := by
      rw [List.map_cons, continuationIs]
    rw [blockOf, mapped, decomposeList, decomposed, leftAtoms]
    simp only [Prenex.par, Prenex.restrictOuter, Nat.add_zero, unlifted]
  rw [blockIs, Nat.add_comm owned]
  exact Reordered.of_perm (relocatedPerm.trans List.perm_append_comm)

/-- **A world opened by a capability of the world holding it fires there**: the reached state is sound and placed by
the same locations but the opened world's; its located atoms are those before, the capability's continuation in place
of the capability, the opened world's marker gone and its atoms and worlds placed at the parent. -/
theorem open_fires {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {names : List String} (members : ∀ name, name ∈ names ↔ name ∈ σ.2) {placed : Placed}
    (placement : Placement names σ.1 placed)
    (hidden : ∀ location ∈ placed.location :: placed.labels, location ∉ publicNames)
    {context : PlacedContext} {parent opened : Placed} (holds : PlacedContext.Holds context parent placed)
    (openedIn : opened ∈ parent.worlds) {name : String} (openedNamed : opened.boundary = [.fvar name])
    {process : Pattern} (capabilityIn : .apply "AOpen" [.fvar name, process] ∈ parent.atoms) :
    ∃ (σ' : State) (placed' : Placed) (others : List Pattern),
      Step (AmbientRule publicNames) σ σ' ∧ Sound publicNames σ' ∧ σ'.2 = σ.2 ∧
      Placement names σ'.1 placed' ∧ (∀ location ∈ placed'.location :: placed'.labels, location ∉ publicNames) ∧
      placed'.location = placed.location ∧
      (placed.location :: placed.labels).Perm (opened.location :: (placed'.location :: placed'.labels)) ∧
      (rootLocated placed).Perm (.apply "LAmb" [.fvar parent.location, .fvar opened.location, .fvar name] ::
        locate parent.location (.apply "AOpen" [.fvar name, process]) ::
        ((opened.atoms.map (locate opened.location) ++ locatedAtoms.locatedList opened.location opened.worlds) ++
          others)) ∧
      (rootLocated placed').Perm (locate parent.location process ::
        ((opened.atoms.map (locate parent.location) ++ locatedAtoms.locatedList parent.location opened.worlds) ++
          others)) := by
  obtain ⟨worldsRest, among⟩ := exists_perm_cons openedIn
  obtain ⟨atomsRest, inside⟩ := exists_perm_cons capabilityIn
  have heldErased : context.erase.Holds parent.erase σ.1 := placement.places ▸ holds.erase
  have openedEquiv : World.Equiv opened.erase (.mk [.fvar name] opened.atoms (opened.worlds.map Placed.erase)) := by
    rw [Placed.erase_eq, openedNamed]
    exact World.Equiv.refl _
  have worldsAmong : (parent.worlds.map Placed.erase).Perm (opened.erase :: worldsRest.map Placed.erase) := by
    simpa using among.map Placed.erase
  -- the firing at the parent
  have admitted : AmbientRule publicNames
      { take := [.apply "AOpen" [.fvar name, process]]
        takeWorlds := [.mk [.fvar name] opened.atoms (opened.worlds.map Placed.erase)]
        make := process :: opened.atoms
        makeWorlds := opened.worlds.map Placed.erase } [] :=
    .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl⟩))))
  have fire : Fire (AmbientRule publicNames) σ.2 parent.erase (.mk parent.boundary
      ((process :: opened.atoms) ++ [] ++ atomsRest) (opened.worlds.map Placed.erase ++ worldsRest.map Placed.erase))
      [] := by
    rw [Placed.erase_eq]
    exact Fire.mk (boundaryRest := parent.boundary) (atomsRest := atomsRest) (taken := [opened.erase])
      (worldsRest := worldsRest.map Placed.erase) admitted List.nodup_nil
      (fun _ member => absurd member List.not_mem_nil) (.refl _) inside worldsAmong (.cons openedEquiv .nil)
  rw [List.append_nil, List.cons_append] at fire
  have step := (⟨[], fires_iff_position.mpr ⟨context.erase, _, _, heldErased, rfl, fire⟩, (issue_nil _).symm⟩ :
    Step (AmbientRule publicNames) σ (context.erase.fill _, σ.2))
  -- the reached state is sound
  have position : Arranged σ context.erase (.mk parent.boundary (.apply "AOpen" [.fvar name, process] :: atomsRest)
      (.mk [.fvar name] opened.atoms (opened.worlds.map Placed.erase) :: worldsRest.map Placed.erase)) :=
    ⟨parent.erase, heldErased, by
      rw [Placed.erase_eq]
      exact .mk (.refl _) inside worldsAmong (.cons openedEquiv (World.Equiv.refl.reflList _))⟩
  obtain ⟨_, _, related'⟩ := open_observed related position
  -- the reached placement
  let parent' : Placed := .mk parent.location parent.boundary (process :: (opened.atoms ++ atomsRest))
    (opened.worlds ++ worldsRest)
  have places' : (context.fill parent').erase = context.erase.fill (.mk parent.boundary
      (process :: (opened.atoms ++ atomsRest)) (opened.worlds.map Placed.erase ++ worldsRest.map Placed.erase)) := by
    rw [PlacedContext.erase_fill]
    simp only [parent', Placed.erase_mk, List.map_append]
  have locationSame : (context.fill parent').location = placed.location := by
    rw [holds.location_eq, PlacedContext.location_fill, PlacedContext.location_fill]
    rfl
  have labelsDropped : (placed.location :: placed.labels).Perm
      (opened.location :: ((context.fill parent').location :: (context.fill parent').labels)) := by
    refine (holds.labels_perm.trans (PlacedContext.labels_fill _ _)).trans
      (List.Perm.trans ?_ (List.Perm.cons _ (PlacedContext.labels_fill _ _).symm))
    rw [Placed.labels_eq parent, ← Multiset.coe_eq_coe]
    have worldsLabels := Multiset.coe_eq_coe.mpr (PlacedContext.labelsList_perm among)
    simp only [parent', Placed.location_mk, Placed.labels_mk, Placed.labelsList_append, ← Multiset.coe_add,
      ← Multiset.cons_coe, ← Multiset.singleton_add]
    rw [worldsLabels]
    simp only [Placed.labels.labelsList, Placed.labels_eq, ← Multiset.coe_add, ← Multiset.cons_coe, List.cons_append,
      ← Multiset.singleton_add]
    abel
  obtain ⟨placement', hidden'⟩ := placement_of_dropped (σ' := (_, σ.2)) placement hidden members related'.sound rfl
    places' (dropped := [opened.location]) labelsDropped
  -- the located atoms before and after
  have worldsLocated := Multiset.coe_eq_coe.mpr (PlacedContext.locatedList_perm parent.location among)
  have atomsLocated := Multiset.coe_eq_coe.mpr (inside.map (locate parent.location))
  refine ⟨_, context.fill parent', context.around parent.location parent.boundary ++
    atomsRest.map (locate parent.location) ++ locatedAtoms.locatedList parent.location worldsRest, step,
    related'.sound, rfl, placement', hidden', locationSame, labelsDropped, ?_, ?_⟩
  · refine holds.rootLocated_perm.trans ((PlacedContext.rootLocated_fill _ _).trans ?_)
    rw [← Multiset.coe_eq_coe, rootLocated_eq parent]
    simp only [← Multiset.coe_add]
    rw [worldsLocated, atomsLocated]
    simp only [locatedAtoms.locatedList, locatedAtoms_marker, openedNamed, markerAt, rootLocated_eq opened,
      List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe, List.cons_append, ← Multiset.singleton_add,
      List.nil_append]
    abel
  · refine (PlacedContext.rootLocated_fill _ _).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [parent', rootLocated_mk, Placed.location_mk, Placed.boundary_mk, List.map_cons, List.map_append,
      locatedList_append, ← Multiset.coe_add, ← Multiset.cons_coe, List.cons_append, ← Multiset.singleton_add]
    abel

/-- **An opening reaction of the named block fires**: its parts are a capability of a world and the marker of a world
it holds, named by the capability, so that world is opened, reaching a state related to the contractum. -/
theorem open_reaction {publicNames : Finset String} {a b : Pattern} {σ : State} (related : Related publicNames a σ)
    (heated : Heated σ) {names : List String} (distinct : names.Nodup) (members : ∀ name, name ∈ names ↔ name ∈ σ.2)
    {placed : Placed} (placement : Placement names σ.1 placed)
    (hidden : ∀ location ∈ placed.location :: placed.labels, location ∉ publicNames)
    {contractum : Pattern} (typed : HasType ambientCoreCalc nameContext [] contractum procType)
    (object : isObjectPattern contractum = true) (key : canonA contractum = b)
    {redex : LocRedex} {place location name continuation : Pattern}
    (opening : redex = .open place location name continuation)
    {rest : List Pattern} (split : (namedBlock names placed).components.Perm (redex.parts ++ rest))
    (reads : ∀ {owned : Nat} {group : List Pattern}, decompose locatedBlock redex.continuationOf = ⟨owned, group⟩ →
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock nameContext [nameType]
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar 0)
          ⟨(namedBlock names placed).count + owned,
            (reactList redex.capabilityPart redex.markerPart redex.movedPart
              (namedBlock names placed).components).map (liftBVars 0 owned) ++ group⟩))
        (rename Nat.succ contractum)) :
    ∃ σ', Step (AmbientRule publicNames) σ σ' ∧ Related publicNames b σ' := by
  subst opening
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have sound := related.sound
  obtain ⟨⟨-, well, membersBlock, objects⟩, -, blockIs, own⟩ := namedBlock_reads sound heated placement
  have facts : Facts (namedBlock names placed) := ⟨well, membersBlock, objects⟩
  rw [blockIs] at facts split reads
  obtain ⟨well, membersBlock, objects⟩ := facts
  have partIn : ∀ part ∈ (LocRedex.open place location name continuation).parts,
      part ∈ (rootLocated placed).map (closeNamesAt 0 (placed.location :: (names ++ placed.labels))) :=
    fun part member => split.symm.subset (List.mem_append_left _ member)
  -- the parts' origins
  obtain ⟨context, parentWorld, capabilityName, process, holds, capabilityIn, placeIs, nameIs, continuationIs⟩ :=
    capability_origin sound placement (label := "LOpen") (by decide) (partIn _ List.mem_cons_self)
  obtain ⟨_, parentWorld', openedWorld, openedName, holds', openedIn, openedNamed, placeIs', locationIs, nameIs'⟩ :=
    marker_origin sound placement (partIn _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- the origins are the parent and the world it holds
  have closing : (placed.location :: (names ++ placed.labels)).Nodup :=
    (List.perm_append_comm.cons placed.location).nodup_iff.mp placement.apart
  have locations : (placed.location :: placed.labels).Nodup :=
    placement.apart.sublist (List.sublist_append_left _ _)
  have sameParent : parentWorld' = parentWorld :=
    holds'.unique locations holds (closeNamesAt_fvar_injective 0 closing (placeIs'.symm.trans placeIs))
  have sameName : openedName = capabilityName :=
    closeNamesAt_fvar_injective 0 closing (nameIs'.symm.trans nameIs)
  subst sameParent sameName
  have capabilityIn' : .apply "AOpen" [.fvar openedName, process] ∈ parentWorld'.atoms := by
    simpa [ambientCapability] using capabilityIn
  -- the firing
  obtain ⟨σ', placed', others, fired, sound', issued, placement', hidden', rooted, dropped, before, after⟩ :=
    open_fires related members placement hidden holds openedIn openedNamed capabilityIn'
  -- the opened location: one of the closed names, absent after the firing
  have notAfter : openedWorld.location ∉ placed'.location :: placed'.labels :=
    (List.nodup_cons.mp (dropped.nodup_iff.mp locations)).1
  have openedLocation : openedWorld.location ∈ placed.location :: placed.labels :=
    dropped.symm.subset List.mem_cons_self
  have notRoot : openedWorld.location ≠ placed.location := fun same =>
    notAfter (by rw [same, ← rooted]; exact List.mem_cons_self)
  have openedLabel : openedWorld.location ∈ placed.labels :=
    (List.mem_cons.mp openedLocation).resolve_left notRoot
  obtain ⟨front, back, splitNames⟩ := List.append_of_mem (List.mem_append_right names openedLabel)
  have splitClosing : placed.location :: (names ++ placed.labels) =
      (placed.location :: front) ++ openedWorld.location :: back := by
    rw [splitNames, List.cons_append]
  have absentBack : openedWorld.location ∉ back := by
    have nodup := closing
    rw [splitClosing] at nodup
    exact (List.nodup_cons.mp (nodup.sublist (List.sublist_append_right _ _))).1
  have locationC : closeNamesAt 0 (placed.location :: (names ++ placed.labels)) (.fvar openedWorld.location) =
      .bvar back.length := by
    rw [splitClosing, closeNamesAt_fvar_split 0 _ absentBack, Nat.zero_add]
  obtain ⟨parentIndex, parentC⟩ : ∃ index,
      closeNamesAt 0 (placed.location :: (names ++ placed.labels)) (.fvar parentWorld'.location) = .bvar index := by
    rcases closeNamesAt_fvar 0 (placed.location :: (names ++ placed.labels)) parentWorld'.location with
      ⟨absent, -⟩ | ⟨index, -, closed⟩
    · exact absurd (List.mem_cons.mpr ((List.mem_cons.mp holds.mem_locations).imp id
        (List.mem_append_right names))) absent
    · exact ⟨0 + index, closed⟩
  have notNames : openedWorld.location ∉ names := fun named =>
    List.disjoint_of_nodup_append placement.apart openedLocation named
  have notState : openedWorld.location ∉ namesOf σ'.1 := fun named => by
    rcases sound'.known _ named with isPublic | isIssued
    · exact hidden _ openedLocation isPublic
    · rw [issued, ← members] at isIssued
      exact notNames isIssued
  have afterFacts : ∀ atom ∈ rootLocated placed',
      (∀ index, ¬ FreeIn index atom) ∧ openedWorld.location ∉ freeVars atom := by
    intro atom member
    have atomFacts := rootLocated_facts placed' (by rw [placement'.places]; exact sound'.typed)
      (by rw [placement'.places]; exact sound'.named) atom member
    refine ⟨closed_of_typed atomFacts.1, fun free => ?_⟩
    rcases atomFacts.2.2 _ free with isLocation | isName
    · exact notAfter isLocation
    · rw [placement'.places] at isName
      exact notState isName
  obtain ⟨_, openedHolds⟩ := holds.child openedIn
  have openedAtoms : ∀ atom ∈ openedWorld.atoms,
      (∀ index, ¬ FreeIn index atom) ∧ openedWorld.location ∉ freeVars atom := by
    intro atom member
    have inState : atom ∈ allAtoms σ.1 := placement.places ▸ openedHolds.mem_allAtoms member
    exact ⟨closed_of_typed (sound.typed atom inState).1,
      fun free => placement.fresh _ openedLocation (names_of_atoms σ.1 atom inState _ free)⟩
  -- the located atoms left, relocated
  have afterContent : ∀ atom ∈ (openedWorld.atoms.map (locate parentWorld'.location) ++
      locatedAtoms.locatedList parentWorld'.location openedWorld.worlds) ++ others,
      (∀ index, ¬ FreeIn index atom) ∧ openedWorld.location ∉ freeVars atom :=
    fun atom member => afterFacts atom (after.symm.subset (List.mem_cons_of_mem _ member))
  have relocated : ((openedWorld.atoms.map (locate openedWorld.location) ++
      locatedAtoms.locatedList openedWorld.location openedWorld.worlds) ++ others).map (fun atom =>
        rename (relocateIndex back.length parentIndex)
          (closeNamesAt 0 (placed.location :: (names ++ placed.labels)) atom)) =
      ((openedWorld.atoms.map (locate parentWorld'.location) ++
        locatedAtoms.locatedList parentWorld'.location openedWorld.worlds) ++ others).map
        (closeNamesAt 0 (placed.location :: (names ++ placed.labels))) := by
    simp only [List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · exact List.map_congr_left fun atom member =>
        rename_relocate_locate (openedAtoms atom member).1 (openedAtoms atom member).2 splitClosing absentBack parentC
    · exact relocated_list splitClosing absentBack parentC _ fun atom member =>
        afterContent atom (List.mem_append_left _ (List.mem_append_right _ member))
    · exact List.map_congr_left fun atom member =>
        rename_relocate_unused (afterContent atom (List.mem_append_right _ member)).1
          (afterContent atom (List.mem_append_right _ member)).2 splitClosing _
  -- the redex's parts, closed
  have placeBVar : place = .bvar parentIndex := placeIs.trans parentC
  have locationBVar : location = .bvar back.length := locationIs.trans locationC
  subst placeBVar locationBVar
  have marker : closeNamesAt 0 (placed.location :: (names ++ placed.labels))
      (.apply "LAmb" [.fvar parentWorld'.location, .fvar openedWorld.location, .fvar openedName]) =
      .apply "LAmb" [.bvar parentIndex, .bvar back.length, name] := by
    rw [closeNamesAt_apply]
    simp only [List.map_cons, List.map_nil, parentC, locationC, ← nameIs]
  have capability : closeNamesAt 0 (placed.location :: (names ++ placed.labels))
      (locate parentWorld'.location (.apply "AOpen" [.fvar openedName, process])) =
      .apply "LOpen" [.bvar parentIndex, name, continuation] := by
    rw [show Pattern.apply "AOpen" [.fvar openedName, process] =
        .apply (ambientCapability "LOpen") [.fvar openedName, process] by simp [ambientCapability],
      locate_capability (by decide), closeNamesAt_apply]
    simp only [List.map_cons, List.map_nil, parentC, ← nameIs, ← continuationIs]
  have processFacts := afterFacts _ (after.symm.subset List.mem_cons_self)
  have unused : ¬ FreeIn back.length continuation := by
    rw [continuationIs]
    exact closeNamesAt_unused processFacts.1 processFacts.2 splitClosing
  have atoms : ∀ atom ∈ (openedWorld.atoms.map (locate openedWorld.location) ++
      locatedAtoms.locatedList openedWorld.location openedWorld.worlds) ++ others,
      decompose locatedBlock (closeNamesAt 0 (placed.location :: (names ++ placed.labels)) atom) =
        Prenex.atom (closeNamesAt 0 (placed.location :: (names ++ placed.labels)) atom) :=
    fun atom member => own _ (List.mem_map_of_mem
      (before.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))))
  -- the reacted block, the opened location relocated
  obtain ⟨owned, group, decomposed⟩ : ∃ owned group, decompose locatedBlock continuation = ⟨owned, group⟩ :=
    ⟨_, _, rfl⟩
  have wellR := reacted_well well split decomposed
  have membersR := (reacted_equivalent well membersBlock split decomposed).1
  have objectsR := reacted_objects objects split decomposed
  have openedMember := List.mem_append_left group
    (List.mem_map_of_mem (f := liftBVars 0 owned) ((reacted_perm well split).symm.subset List.mem_cons_self))
  have lifted : liftBVars 0 owned
      (LocRedex.open (.bvar parentIndex) (.bvar back.length) name continuation).movedPart =
      .apply "LOpened" [.bvar (parentIndex + owned), .bvar (back.length + owned), liftBVars 0 owned name] := by
    simp [LocRedex.movedPart, liftBVars, liftBVarsList]
  rw [lifted] at openedMember
  have below : back.length + owned < (names ++ placed.labels).length + owned := by
    rw [splitNames, List.length_append, List.length_cons]
    omega
  obtain ⟨wellR', membersR', objectsR', least, opened⟩ := decode_opened wellR membersR objectsR below openedMember
  -- reordered, it is the reached named block with the opened location restricted once more
  have distinctNames : (names ++ placed.labels).Nodup :=
    List.perm_append_comm.nodup_iff.mp (List.nodup_cons.mp placement.apart).2
  have labelsPerm : placed.labels.Perm (openedWorld.location :: placed'.labels) := by
    have rearranged := dropped
    rw [rooted] at rearranged
    exact (rearranged.trans (.swap _ _ _)).cons_inv
  have namesPerm : (names ++ placed.labels).Perm ((names ++ placed'.labels) ++ [openedWorld.location]) :=
    (labelsPerm.append_left names).trans (List.perm_middle.trans (List.perm_append_singleton _ _).symm)
  have closedAfter : ∀ atom ∈ locate parentWorld'.location process ::
      ((openedWorld.atoms.map (locate parentWorld'.location) ++
        locatedAtoms.locatedList parentWorld'.location openedWorld.worlds) ++ others),
      ∀ index, ¬ FreeIn index atom :=
    fun atom member => (afterFacts atom (after.symm.subset member)).1
  have reordered := (opened_reordered well split before marker capability continuationIs.symm relocated unused atoms
    decomposed).trans (blockOf_reordered placed.location namesPerm distinctNames after.symm closedAfter)
  have typedAfter : ∀ atom ∈ rootLocated placed', HasType locatedCalc nameContext [] atom procType :=
    fun atom member => (rootLocated_facts placed' (by rw [placement'.places]; exact sound'.typed)
      (by rw [placement'.places]; exact sound'.named) atom member).1
  have dropRestriction := blockOf_fresh_equivalent (root := placed.location) (names := names ++ placed'.labels)
    typedAfter fun atom member => (afterFacts atom member).2
  have reached : blockOf placed.location (names ++ placed'.labels) (rootLocated placed') = namedBlock names placed' := by
    rw [namedBlock, rooted]
  rw [reached] at dropRestriction
  obtain ⟨least', readsR⟩ := reads decomposed
  have shown := shows_contractum sound' placement' wellR' membersR' objectsR' typed object
    ⟨max least least', fun fuel enough => .trans _ _ _ (.symm _ _ (opened fuel (le_of_max_le_left enough)))
      (readsR fuel (le_of_max_le_right enough))⟩
    (.trans _ _ _ (reordered.equivalent membersR') dropRestriction)
  exact ⟨σ', fired, sound', names, distinct, fun name => by rw [issued]; exact members name, shown.trans key⟩

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
