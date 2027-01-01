module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
public import Mettapedia.Languages.ProcessCalculi.Ambient.Reencoding
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationSubstitution

/-!
# The located form of a nested world's read-back is its named block

A world read back under names (`readback`) and located at the root (`Encoding.located`) is equivalent, in the located
calculus with the root as the one bound name of the context, to the named block of any placement of the world
(`located_readback`; `located_readback_equation` for the equational theory): the block of the world's located atoms,
with the names and the locations of the worlds inside restricted. The worlds need not be heated: atoms of any shape stay
whole on both sides.

Closing a name commutes with the located form (`closeFVar_encode`), and a closed process has one located form under
every renaming (`encode_closed`). So an ambient located at a place is the restriction of a fresh location around its
marker beside the located form of its content at that location (`ambient_located`). By induction on the placed world,
the located form of a world at a location is the restriction of the locations of the worlds inside it around the bag
of its located atoms (`located_world`): each ambient's restrictions leave the bag (`extrude_names`), its bag flattens
into the bag of its parent, and the locations are restricted in the order the placement lists them. The located form of
the read-back is the located form of the world's process at the root's location, with that location and the names
closed under the names' restrictions (`located_readback_eq`); reading the bag as its block (`decomposeList_sound`)
gives the named block.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars closeFVar liftBVars freeVars_closeFVar_iff
  liftBVars_eq_self_of_isWellScopedAt)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn liftIndex)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Block Prenex ProcEquiv Members BlockSignature
  SortedEquiv size sizeList rename rename_fvar rename_congr rename_id closeFVar_notLambda
  isObject_closeFVar bag_typed bag_fill bag_swap_equivalent restricts_typed
  restricts_congr restricts_add extrusions_equivalent equationEquiv_close_replication
  sortedEquiv_of_equationEquiv_replication decomposeList decomposeList_sound isObject_bag isObject_restricts
  bag_perm_equivalent)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (names_base)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock amb_typed)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedRepBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (encode encodeList_eq_map shiftName encode_single
  encode_single_lambda encode_pair encode_rename size_lt_of_mem' nameType procType encode_typed marker_typed located)

/-! ## Closing a name in a located form -/

/-- **Closing a name in a located form** closes it at the location and in the process, at the variable the renaming
reads the closed variable as. -/
private theorem closeFVar_encode (name : String) : ∀ (fuel : Nat) {pattern : Pattern}, size pattern < fuel →
    ∀ (relabel : Nat → Nat) (level : Nat) (here : Pattern),
      closeFVar (relabel level) name (encode relabel here pattern) =
        encode relabel (closeFVar (relabel level) name here) (closeFVar level name pattern)
  | 0, _, small, _, _, _ => absurd small (Nat.not_lt_zero _)
  | fuel + 1, pattern, small, relabel, level, here => by
      have viaRename : ∀ {original : Pattern}, encode relabel here original = rename relabel original →
          encode relabel (closeFVar (relabel level) name here) (closeFVar level name original) =
            rename relabel (closeFVar level name original) →
          closeFVar (relabel level) name (encode relabel here original) =
            encode relabel (closeFVar (relabel level) name here) (closeFVar level name original) :=
        fun left right => by rw [left, right, rename_closeFVar]
      have shiftedHere : closeFVar (relabel level + 1) name (shiftName here) =
          shiftName (closeFVar (relabel level) name here) := by
        simp only [shiftName]
        rw [rename_closeFVar]
      cases pattern with
      | bvar index => exact viaRename (by simp [encode]) (by simp [encode, closeFVar])
      | fvar other =>
          exact viaRename (by simp [encode]) (by by_cases same : other = name <;> simp [encode, closeFVar, same])
      | lambda binder body => exact viaRename (by simp [encode]) (by simp [encode, closeFVar])
      | multiLambda arity binders body => exact viaRename (by simp [encode]) (by simp [encode, closeFVar])
      | subst body replacement => exact viaRename (by simp [encode]) (by simp [encode, closeFVar])
      | collection kind elements rest =>
          cases kind with
          | hashBag =>
              simp only [encode, encodeList_eq_map, closeFVar, List.map_map]
              congr 1
              refine List.map_congr_left fun element member => ?_
              simp only [Function.comp]
              exact closeFVar_encode name fuel (by have := size_lt_of_mem' member; simp only [size] at small; omega)
                relabel level here
          | vec => exact viaRename (by simp [encode]) (by simp [encode, closeFVar])
          | hashSet => exact viaRename (by simp [encode]) (by simp [encode, closeFVar])
      | apply label arguments =>
          match arguments, small with
          | [], _ =>
              simp only [encode, closeFVar, List.map_nil]
              split_ifs <;> simp [closeFVar]
          | [argument], small =>
              have argumentSmall : size argument < fuel := by simp only [size, sizeList] at small; omega
              by_cases isLambda : ∃ binder body, argument = .lambda binder body
              · obtain ⟨binder, body, rfl⟩ := isLambda
                have bodySmall : size body < fuel := by simp only [size] at argumentSmall; omega
                have shifted : liftIndex 1 relabel (level + 1) = relabel level + 1 := by simp [liftIndex]
                have inner := closeFVar_encode name fuel bodySmall (liftIndex 1 relabel) (level + 1) (shiftName here)
                rw [shifted, shiftedHere] at inner
                have closedArgument : closeFVar level name (.apply label [.lambda binder body]) =
                    .apply label [.lambda binder (closeFVar (level + 1) name body)] := by simp [closeFVar]
                rw [closedArgument, encode_single_lambda, encode_single_lambda]
                split_ifs
                · simp only [closeFVar, List.map_cons, List.map_nil, inner]
                · simp only [closeFVar, List.map_cons, List.map_nil, inner]
                · simp only [closeFVar, List.map_cons, List.map_nil, inner]
                · rw [← closedArgument, rename_closeFVar]
              · push Not at isLambda
                have closedArgument : closeFVar level name (.apply label [argument]) =
                    .apply label [closeFVar level name argument] := by simp [closeFVar]
                rw [closedArgument, encode_single label isLambda,
                  encode_single label (closeFVar_notLambda name level isLambda)]
                split_ifs
                · simp only [closeFVar, List.map_cons, List.map_nil,
                    closeFVar_encode name fuel argumentSmall relabel level here]
                · simp only [closeFVar, List.map_cons, List.map_nil, rename_closeFVar]
                · simp only [closeFVar, List.map_cons, List.map_nil, rename_closeFVar]
                · rw [← closedArgument, rename_closeFVar]
          | [first, process], small =>
              have processSmall : size process < fuel := by simp only [size, sizeList] at small; omega
              have closedArguments : closeFVar level name (.apply label [first, process]) =
                  .apply label [closeFVar level name first, closeFVar level name process] := by simp [closeFVar]
              have inner : closeFVar (relabel level + 1) name (encode (Nat.succ ∘ relabel) (.bvar 0) process) =
                  encode (Nat.succ ∘ relabel) (.bvar 0) (closeFVar level name process) := by
                have closed := closeFVar_encode name fuel processSmall (Nat.succ ∘ relabel) level (.bvar 0)
                simpa only [Function.comp_apply, Nat.succ_eq_add_one, closeFVar] using closed
              have firstClosed : rename (Nat.succ ∘ relabel) (closeFVar level name first) =
                  closeFVar (relabel level + 1) name (rename (Nat.succ ∘ relabel) first) :=
                rename_closeFVar name first _ level
              have processClosed := closeFVar_encode name fuel processSmall relabel level here
              rw [closedArguments, encode_pair, encode_pair]
              split_ifs
              · simp only [closeFVar, List.map_cons, List.map_nil, shiftedHere, ← firstClosed, inner]
              · simp only [closeFVar, List.map_cons, List.map_nil, rename_closeFVar, processClosed]
              · simp only [closeFVar, List.map_cons, List.map_nil, rename_closeFVar, processClosed]
              · simp only [closeFVar, List.map_cons, List.map_nil, rename_closeFVar, processClosed]
              · simp only [closeFVar, List.map_cons, List.map_nil, rename_closeFVar, processClosed]
              · rw [← closedArguments, rename_closeFVar]
          | _ :: _ :: _ :: _, _ => exact viaRename (by simp [encode]) (by simp [encode, closeFVar])

/-- **A closed process has one located form under every renaming.** -/
private theorem encode_closed {pattern : Pattern} (closed : ∀ index, ¬ FreeIn index pattern) (here : Pattern)
    (relabel relabel' : Nat → Nat) : encode relabel here pattern = encode relabel' here pattern := by
  have constant : ∀ (relabel : Nat → Nat) (index : Nat),
      encode relabel here pattern = encode (fun _ => relabel index) here pattern := by
    intro relabel index
    have fixed : rename (fun _ => index) pattern = pattern :=
      (rename_congr pattern fun other used => absurd used (closed other)).trans (rename_id pattern)
    conv_lhs => rw [← fixed]
    exact encode_rename (size pattern + 1) (Nat.lt_succ_self _) relabel (fun _ => index) here
  have anyConstant : ∀ first second : Nat,
      encode (fun _ => first) here pattern = encode (fun _ => second) here pattern := by
    intro first second
    have atZero : encode (fun index => if index = 0 then first else second) here pattern =
        encode (fun _ => first) here pattern := constant _ 0
    have atOne : encode (fun index => if index = 0 then first else second) here pattern =
        encode (fun _ => second) here pattern := constant _ 1
    exact atZero.symm.trans atOne
  rw [constant relabel 0, constant relabel' 0, anyConstant]

/-- **A located form's names are its location's and its process's.** -/
theorem freeVars_encode {relabel : Nat → Nat} {here pattern : Pattern} {name : String}
    (free : name ∈ freeVars (encode relabel here pattern)) : name ∈ freeVars here ∨ name ∈ freeVars pattern := by
  by_contra neither
  rw [not_or] at neither
  have same := closeFVar_encode name (size pattern + 1) (Nat.lt_succ_self _) relabel 0 here
  rw [closeFVar_of_not_mem name here _ neither.1, closeFVar_of_not_mem name pattern _ neither.2] at same
  rw [← same] at free
  exact ((freeVars_closeFVar_iff _ _ _ _).mp free).1 rfl

/-! ## Closing lists of names -/

/-- **Closing names in a located form**, where the renaming keeps their variables, closes them at the location and in
the process. -/
theorem closeNamesAt_encode {relabel : Nat → Nat} {here pattern : Pattern} {depth : Nat} :
    ∀ {names : List String}, (∀ index, depth ≤ index → index < depth + names.length → relabel index = index) →
      closeNamesAt depth names (encode relabel here pattern) =
        encode relabel (closeNamesAt depth names here) (closeNamesAt depth names pattern)
  | [], _ => rfl
  | name :: names, fixed => by
      have inner := closeNamesAt_encode (here := here) (pattern := pattern) (names := names) fun index low high =>
        fixed index low (by simp only [List.length_cons]; omega)
      have kept : relabel (depth + names.length) = depth + names.length :=
        fixed _ (by omega) (by simp only [List.length_cons]; omega)
      have closed := closeFVar_encode name (size (closeNamesAt depth names pattern) + 1) (Nat.lt_succ_self _) relabel
        (depth + names.length) (closeNamesAt depth names here)
      rw [kept] at closed
      simp only [closeNamesAt]
      rw [inner]
      exact closed

/-! ## Names restricted around a process -/

/-- **Names restricted around a process**: each name closed to the variable of its restriction, the first name
outermost. -/
def restrictNames (block : Block) (names : List String) (process : Pattern) : Pattern :=
  Prenex.restricts block names.length (closeNamesAt 0 names process)

/-- Restricting no name leaves the process. -/
theorem restrictNames_nil (block : Block) (process : Pattern) : restrictNames block [] process = process := rfl

/-- **Restricting two lists of names** is restricting their concatenation, the first outermost. -/
theorem restrictNames_append (block : Block) (first second : List String) (process : Pattern) :
    restrictNames block (first ++ second) process = restrictNames block first (restrictNames block second process) := by
  unfold restrictNames
  rw [closeNamesAt_restricts, closeNamesAt_append, Nat.zero_add, restricts_add, List.length_append]

/-- Restricted names around a process are an object exactly when the process is. -/
theorem isObject_restrictNames (block : Block) (names : List String) (process : Pattern) :
    isObjectPattern (restrictNames block names process) = isObjectPattern process := by
  rw [restrictNames, isObject_restricts, isObject_closeNamesAt]

/-! ## Bags -/

section Bags

variable {language : LanguageDef.Source} {block : Block} [laws : BlockSignature language block]

/-- A bag at the head of a bag spreads into it. -/
private theorem bag_flatten_head {free : FreeTypeContext} {bound : List TypeExpr} {inner others : List Pattern}
    (innerMembers : Members language block free bound inner)
    (othersMembers : Members language block free bound others) :
    ProcEquiv language block free bound (.collection .hashBag (.collection .hashBag inner none :: others) none)
      (.collection .hashBag (inner ++ others) none) := by
  have typed : HasType language free bound
      (.collection .hashBag ([] ++ .collection .hashBag inner none :: others) none) (.base block.proc) :=
    bag_typed (Members.cons (bag_typed innerMembers) othersMembers)
  have flattened := laws.flatten (pre := []) (inner := inner) (post := others) typed
  simp only [List.nil_append] at flattened typed
  exact SortedEquiv.ofDerived flattened typed (bag_typed (innerMembers.append othersMembers))

end Bags

/-! ## Chains under closed and restricted names, in the located calculus -/

/-- **Closing names carries a chain through processes**: equivalent typed objects over free names stay equivalent once
names become variables of the context. -/
theorem closeNamesAt_equiv {first second : Pattern}
    (firstTyped : HasType locatedCalc nameContext [] first procType)
    (secondTyped : HasType locatedCalc nameContext [] second procType)
    (firstObject : isObjectPattern first = true) (secondObject : isObjectPattern second = true)
    (equivalent : ProcEquiv locatedCalc locatedBlock nameContext [] first second) : ∀ names : List String,
      ProcEquiv locatedCalc locatedBlock nameContext (List.replicate names.length nameType)
        (closeNamesAt 0 names first) (closeNamesAt 0 names second)
  | [] => equivalent
  | name :: names => by
      have inner := closeNamesAt_equiv firstTyped secondTyped firstObject secondObject equivalent names
      have firstObject' : isObjectPattern (closeNamesAt 0 names first) = true := by
        rw [isObject_closeNamesAt]; exact firstObject
      have secondObject' : isObjectPattern (closeNamesAt 0 names second) = true := by
        rw [isObject_closeNamesAt]; exact secondObject
      have base := names_base nameContext_names names.length
      have closed := equationEquiv_close_replication (block := locatedRepBlock) base (name := name)
        (nameSort := "Name") rfl (closeNamesAt_typed firstTyped (fun _ => rfl) names) (closeNamesAt_typed secondTyped (fun _ => rfl) names)
        firstObject' secondObject' inner.toEquationEquiv
      have context :
          List.replicate (name :: names).length nameType = List.replicate names.length nameType ++ [nameType] := by
        simp [List.replicate_succ']
      have firstIs : closeNamesAt 0 (name :: names) first =
          closeFVar (List.replicate names.length nameType).length name (closeNamesAt 0 names first) := by
        simp [closeNamesAt]
      have secondIs : closeNamesAt 0 (name :: names) second =
          closeFVar (List.replicate names.length nameType).length name (closeNamesAt 0 names second) := by
        simp [closeNamesAt]
      have firstTyped' := closeNamesAt_typed firstTyped (fun _ => rfl) (name :: names)
      have secondTyped' := closeNamesAt_typed secondTyped (fun _ => rfl) (name :: names)
      rw [firstIs, context] at firstTyped'
      rw [secondIs, context] at secondTyped'
      rw [firstIs, secondIs, context]
      exact sortedEquiv_of_equationEquiv_replication (block := locatedRepBlock) (base.snoc "Name") firstTyped'
        secondTyped' (by rw [isObject_closeFVar]; exact firstObject') (by rw [isObject_closeFVar]; exact secondObject')
        closed

/-- Restricted names around a typed process over free names make a typed process. -/
theorem restrictNames_typed {process : Pattern} (typed : HasType locatedCalc nameContext [] process procType)
    (names : List String) : HasType locatedCalc nameContext [] (restrictNames locatedBlock names process) procType := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  exact restricts_typed names.length (by rw [List.append_nil]; exact closeNamesAt_typed typed (fun _ => rfl) names)

/-- **Restricting names carries a chain through processes.** -/
theorem restrictNames_equiv {first second : Pattern}
    (firstTyped : HasType locatedCalc nameContext [] first procType)
    (secondTyped : HasType locatedCalc nameContext [] second procType)
    (firstObject : isObjectPattern first = true) (secondObject : isObjectPattern second = true)
    (equivalent : ProcEquiv locatedCalc locatedBlock nameContext [] first second) (names : List String) :
    ProcEquiv locatedCalc locatedBlock nameContext [] (restrictNames locatedBlock names first)
      (restrictNames locatedBlock names second) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  exact restricts_congr names.length (by
    rw [List.append_nil]; exact closeNamesAt_equiv firstTyped secondTyped firstObject secondObject equivalent names)

/-- **Restricted names leave a bag** over members that do not hold them. -/
theorem extrude_names {names : List String} {process : Pattern} {others : List Pattern}
    (processTyped : HasType locatedCalc nameContext [] process procType)
    (othersTyped : Members locatedCalc locatedBlock nameContext [] others)
    (apart : ∀ other ∈ others, ∀ name ∈ names, name ∉ freeVars other) :
    ProcEquiv locatedCalc locatedBlock nameContext []
      (.collection .hashBag (restrictNames locatedBlock names process :: others) none)
      (restrictNames locatedBlock names (.collection .hashBag (process :: others) none)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have extruded := extrusions_equivalent names.length (bound := []) (body := closeNamesAt 0 names process)
    (others := others) (by rw [List.append_nil]; exact closeNamesAt_typed processTyped (fun _ => rfl) names) othersTyped
  have lifted : others.map (liftBVars 0 names.length) = others := by
    conv_rhs => rw [← List.map_id others]
    exact List.map_congr_left fun other member =>
      liftBVars_eq_self_of_isWellScopedAt (othersTyped other member).isWellScopedAt
  have closedOthers : others.map (closeNamesAt 0 names) = others := by
    conv_rhs => rw [← List.map_id others]
    exact List.map_congr_left fun other member =>
      closeNamesAt_of_not_mem fun name inNames => apart other member name inNames
  rw [lifted] at extruded
  unfold restrictNames
  rw [closeNamesAt_collection, List.map_cons, closedOthers]
  exact extruded

/-! ## A world's process and its located atoms -/

/-- The name on a world's boundary is a name of the world. -/
theorem boundary_names {world : World Pattern} {name : String} (boundaryIs : world.boundary = [.fvar name]) :
    name ∈ namesOf world := by
  obtain ⟨boundary, atoms, worlds⟩ := world
  simp only [World.boundary_mk] at boundaryIs
  subst boundaryIs
  simp [namesOf, freeVars]

mutual
  /-- **The process of a world is a typed object over the world's names**, when its atoms are typed objects and the
  worlds inside it are named. -/
  theorem toProcess_facts : ∀ (world : World Pattern),
      (∀ atom ∈ allAtoms world, HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true) →
      (∀ inside ∈ inner world, ∃ name : String, inside.boundary = [.fvar name]) →
      HasType ambientCoreCalc nameContext [] (toProcess world) procType ∧ isObjectPattern (toProcess world) = true ∧
        ∀ name ∈ freeVars (toProcess world), name ∈ namesOf world
    | .mk boundary atoms worlds, typed, named => by
        have ambients := ambientsOf_facts worlds
          (fun atom member => typed atom (by simp only [allAtoms]; exact List.mem_append_right _ member))
          (fun inside member => named inside (by simpa only [inner] using member))
        have atomFacts : ∀ atom ∈ atoms,
            HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true :=
          fun atom member => typed atom (by simp only [allAtoms]; exact List.mem_append_left _ member)
        have elementFacts : ∀ element ∈ atoms ++ toProcess.ambientsOf worlds,
            HasType ambientCoreCalc nameContext [] element procType ∧ isObjectPattern element = true := by
          intro element member
          rcases List.mem_append.mp member with inAtoms | inAmbients
          · exact atomFacts element inAtoms
          · exact ⟨(ambients element inAmbients).1, (ambients element inAmbients).2.1⟩
        simp only [toProcess]
        refine ⟨bag_typed (block := ambientBlock) fun element member => (elementFacts element member).1,
          isObject_bag.mpr fun element member => (elementFacts element member).2, fun name free => ?_⟩
        simp only [freeVars, List.mem_flatMap, List.mem_append] at free
        obtain ⟨element, inAtoms | inAmbients, inElement⟩ := free
        · simp only [namesOf, List.mem_append, List.mem_flatMap]
          exact .inl (.inr ⟨element, inAtoms, inElement⟩)
        · simp only [namesOf, List.mem_append]
          exact .inr ((ambients element inAmbients).2.2 name inElement)

  /-- The ambients a list of worlds are: typed objects over the worlds' names. -/
  theorem ambientsOf_facts : ∀ (worlds : List (World Pattern)),
      (∀ atom ∈ allAtoms.allAtomsList worlds,
        HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true) →
      (∀ inside ∈ inner.innerList worlds, ∃ name : String, inside.boundary = [.fvar name]) →
      ∀ ambient ∈ toProcess.ambientsOf worlds, HasType ambientCoreCalc nameContext [] ambient procType ∧
        isObjectPattern ambient = true ∧ ∀ name ∈ freeVars ambient, name ∈ namesOf.namesList worlds
    | [], _, _ => by simp [toProcess.ambientsOf]
    | world :: worlds, typed, named => by
        have head := toProcess_facts world
          (fun atom member => typed atom (by simp only [allAtoms.allAtomsList]; exact List.mem_append_left _ member))
          (fun inside member => named inside (by simp [inner.innerList, member]))
        have rest := ambientsOf_facts worlds
          (fun atom member => typed atom (by simp only [allAtoms.allAtomsList]; exact List.mem_append_right _ member))
          (fun inside member => named inside (by simp [inner.innerList, member]))
        obtain ⟨name, boundaryIs⟩ := named world (by simp [inner.innerList])
        intro ambient member
        simp only [toProcess.ambientsOf, List.mem_cons] at member
        rcases member with rfl | member
        · rw [boundaryIs, List.headD_cons]
          refine ⟨amb_typed (.fvar rfl) head.1, ?_, fun other free => ?_⟩
          · simp [isObjectPattern, Mettapedia.GSLT.LanguageDef.WellSorted.isObjectPatternList, head.2.1]
          · simp only [freeVars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
              List.mem_singleton] at free
            simp only [namesOf.namesList, List.mem_append]
            rcases free with rfl | inProcess
            · exact .inl (boundary_names boundaryIs)
            · exact .inl (head.2.2 other inProcess)
        · obtain ⟨ambientTyped, ambientObject, ambientNames⟩ := rest ambient member
          exact ⟨ambientTyped, ambientObject, fun other free => by
            simp only [namesOf.namesList, List.mem_append]
            exact .inr (ambientNames other free)⟩
end

/-- **A typed object process located at a name** is a typed object over the location and the process's names. -/
theorem locate_facts {location : String} {process : Pattern}
    (typed : HasType ambientCoreCalc nameContext [] process procType) (object : isObjectPattern process = true) :
    HasType locatedCalc nameContext [] (encode id (.fvar location) process) procType ∧
      isObjectPattern (encode id (.fvar location) process) = true ∧
      ∀ name ∈ freeVars (encode id (.fvar location) process), name = location ∨ name ∈ freeVars process := by
  refine ⟨encode_typed nameContext_names (size process + 1) (count := 0) (count' := 0) (Nat.lt_succ_self _)
      (fun _ below => absurd below (Nat.not_lt_zero _)) (.fvar rfl) rfl typed object,
    Mettapedia.Languages.ProcessCalculi.Ambient.Steps.encode_object' rfl object, fun name free => ?_⟩
  rcases freeVars_encode free with atLocation | inProcess
  · simp only [freeVars, List.mem_singleton] at atLocation
    exact .inl atLocation
  · exact .inr inProcess

/-- The located atoms of a placed world at a parent: its marker, then the located atoms of its root. -/
theorem locatedAtoms_eq (parent : String) (world : Placed) :
    locatedAtoms parent world = markerAt parent world.location world.erase.boundary ++ rootLocated world := by
  obtain ⟨location, boundary, atoms, worlds⟩ := world
  simp [locatedAtoms, rootLocated, Placed.location, Placed.erase, List.append_assoc]

mutual
  /-- **The located atoms of a root are typed objects over the root's locations and names**, when its atoms are typed
  objects and the worlds inside it are named. -/
  theorem rootLocated_facts : ∀ (world : Placed),
      (∀ atom ∈ allAtoms world.erase,
        HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true) →
      (∀ inside ∈ inner world.erase, ∃ name : String, inside.boundary = [.fvar name]) →
      ∀ atom ∈ rootLocated world, HasType locatedCalc nameContext [] atom procType ∧ isObjectPattern atom = true ∧
        ∀ name ∈ freeVars atom, name ∈ world.location :: world.labels ∨ name ∈ namesOf world.erase
    | .mk location boundary atoms worlds, typed, named => by
        have below := locatedList_facts location worlds
          (fun atom member => typed atom (by
            simp only [Placed.erase, allAtoms]; exact List.mem_append_right _ member))
          (fun inside member => named inside (by simpa only [Placed.erase, inner] using member))
        intro atom member
        simp only [rootLocated, List.mem_append, List.mem_map] at member
        rcases member with ⟨original, originalMember, rfl⟩ | member
        · have originalFacts := typed original (by
            simp only [Placed.erase, allAtoms]; exact List.mem_append_left _ originalMember)
          obtain ⟨atomTyped, atomObject, atomNames⟩ := locate_facts (location := location) originalFacts.1
            originalFacts.2
          refine ⟨atomTyped, atomObject, fun name free => ?_⟩
          rcases atomNames name free with rfl | inOriginal
          · exact .inl (by simp [Placed.location])
          · refine .inr ?_
            simp only [Placed.erase, namesOf, List.mem_append, List.mem_flatMap]
            exact .inl (.inr ⟨original, originalMember, inOriginal⟩)
        · obtain ⟨atomTyped, atomObject, atomNames⟩ := below atom member
          refine ⟨atomTyped, atomObject, fun name free => ?_⟩
          rcases atomNames name free with rfl | inLabels | inNames
          · exact .inl (by simp [Placed.location])
          · exact .inl (by simp [Placed.location, Placed.labels, inLabels])
          · refine .inr ?_
            simp only [Placed.erase, namesOf, List.mem_append]
            exact .inr inNames

  /-- The located atoms of a list of placed worlds at a parent: typed objects over the parent, the worlds' locations
  and the worlds' names. -/
  theorem locatedList_facts (parent : String) : ∀ (worlds : List Placed),
      (∀ atom ∈ allAtoms.allAtomsList (Placed.erase.eraseList worlds),
        HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true) →
      (∀ inside ∈ inner.innerList (Placed.erase.eraseList worlds), ∃ name : String, inside.boundary = [.fvar name]) →
      ∀ atom ∈ locatedAtoms.locatedList parent worlds, HasType locatedCalc nameContext [] atom procType ∧
        isObjectPattern atom = true ∧ ∀ name ∈ freeVars atom, name = parent ∨
          name ∈ Placed.labels.labelsList worlds ∨ name ∈ namesOf.namesList (Placed.erase.eraseList worlds)
    | [], _, _ => by simp [locatedAtoms.locatedList]
    | world :: worlds, typed, named => by
        have head := rootLocated_facts world
          (fun atom member => typed atom (by
            simp only [Placed.erase.eraseList, allAtoms.allAtomsList]; exact List.mem_append_left _ member))
          (fun inside member => named inside (by simp [Placed.erase.eraseList, inner.innerList, member]))
        have rest := locatedList_facts parent worlds
          (fun atom member => typed atom (by
            simp only [Placed.erase.eraseList, allAtoms.allAtomsList]; exact List.mem_append_right _ member))
          (fun inside member => named inside (by simp [Placed.erase.eraseList, inner.innerList, member]))
        obtain ⟨name, boundaryIs⟩ := named world.erase (by simp [Placed.erase.eraseList, inner.innerList])
        intro atom member
        simp only [locatedAtoms.locatedList, List.mem_append] at member
        rcases member with inWorld | inRest
        · rw [locatedAtoms_eq, boundaryIs, List.mem_append] at inWorld
          rcases inWorld with isMarker | inRoot
          · simp only [markerAt, List.mem_singleton] at isMarker
            subst isMarker
            refine ⟨marker_typed (.fvar rfl) (.fvar rfl) (.fvar rfl), rfl, fun other free => ?_⟩
            simp only [freeVars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
              List.mem_singleton] at free
            rcases free with rfl | rfl | rfl
            · exact .inl rfl
            · exact .inr (.inl (by simp [Placed.labels.labelsList]))
            · refine .inr (.inr ?_)
              simp only [Placed.erase.eraseList, namesOf.namesList, List.mem_append]
              exact .inl (boundary_names boundaryIs)
          · obtain ⟨atomTyped, atomObject, atomNames⟩ := head atom inRoot
            refine ⟨atomTyped, atomObject, fun other free => ?_⟩
            rcases atomNames other free with inLabels | inNames
            · refine .inr (.inl ?_)
              simp only [Placed.labels.labelsList, List.mem_cons, List.mem_append] at inLabels ⊢
              tauto
            · refine .inr (.inr ?_)
              simp only [Placed.erase.eraseList, namesOf.namesList, List.mem_append]
              exact .inl inNames
        · obtain ⟨atomTyped, atomObject, atomNames⟩ := rest atom inRest
          refine ⟨atomTyped, atomObject, fun other free => ?_⟩
          rcases atomNames other free with rfl | inLabels | inNames
          · exact .inl rfl
          · exact .inr (.inl (by simp [Placed.labels.labelsList, inLabels]))
          · refine .inr (.inr ?_)
            simp only [Placed.erase.eraseList, namesOf.namesList, List.mem_append]
            exact .inr inNames
end

/-! ## The located form of a placed world -/

/-- **An ambient located at a place is restrictions around its located atoms**: the ambient of a placed world, located
at its parent, is the world's location and the locations inside it restricted around the bag of the world's located
atoms, given that the located form of its content at its location is the locations inside it restricted around the bag
of its root's located atoms. -/
theorem ambient_located {parent name : String} {world : Placed}
    (boundaryIs : world.erase.boundary = [.fvar name])
    (contentTyped : HasType ambientCoreCalc nameContext [] (toProcess world.erase) procType)
    (contentObject : isObjectPattern (toProcess world.erase) = true)
    (contentNames : ∀ other ∈ freeVars (toProcess world.erase), other ∈ namesOf world.erase)
    (atomsFacts : ∀ atom ∈ rootLocated world, HasType locatedCalc nameContext [] atom procType ∧
      isObjectPattern atom = true ∧
        ∀ other ∈ freeVars atom, other ∈ world.location :: world.labels ∨ other ∈ namesOf world.erase)
    (apart : (parent :: world.location :: world.labels).Nodup)
    (fresh : ∀ location ∈ world.location :: world.labels, location ∉ namesOf world.erase)
    (content : ProcEquiv locatedCalc locatedBlock nameContext []
      (encode id (.fvar world.location) (toProcess world.erase))
      (restrictNames locatedBlock world.labels (.collection .hashBag (rootLocated world) none))) :
    ProcEquiv locatedCalc locatedBlock nameContext []
      (encode id (.fvar parent) (.apply "AAmb" [world.erase.boundary.headD (.apply "AZero" []), toProcess world.erase]))
      (restrictNames locatedBlock (world.location :: world.labels)
        (.collection .hashBag (locatedAtoms parent world) none)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have parentApart : parent ∉ world.location :: world.labels := (List.nodup_cons.mp apart).1
  have parentNotLocation : parent ≠ world.location := fun same => parentApart (by simp [same])
  have parentNotLabel : parent ∉ world.labels := fun member => parentApart (by simp [member])
  have locationNotLabel : world.location ∉ world.labels := (List.nodup_cons.mp (List.nodup_cons.mp apart).2).1
  have nameNamed : name ∈ namesOf world.erase := boundary_names boundaryIs
  have nameNotLocation : name ≠ world.location := fun same => fresh world.location (by simp) (same ▸ nameNamed)
  have nameNotLabel : name ∉ world.labels := fun member => fresh name (by simp [member]) nameNamed
  have locationAbsent : world.location ∉ freeVars (toProcess world.erase) := fun free =>
    fresh world.location (by simp) (contentNames _ free)
  -- the ambient is a fresh location restricted around its marker and its content located there
  have closedContent : closeFVar 0 world.location (encode id (.fvar world.location) (toProcess world.erase)) =
      encode Nat.succ (.bvar 0) (toProcess world.erase) := by
    have closing := closeFVar_encode world.location (size (toProcess world.erase) + 1) (Nat.lt_succ_self _) id 0
      (.fvar world.location)
    rw [id_eq, closeFVar_of_not_mem _ _ _ locationAbsent] at closing
    rw [closing]
    simp only [closeFVar, beq_self_eq_true, ite_true]
    exact encode_closed (closed_of_typed contentTyped) _ id Nat.succ
  have identity : encode id (.fvar parent)
      (.apply "AAmb" [world.erase.boundary.headD (.apply "AZero" []), toProcess world.erase]) =
      restrictNames locatedBlock [world.location] (.collection .hashBag
        [.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name],
          encode id (.fvar world.location) (toProcess world.erase)] none) := by
    rw [boundaryIs, List.headD_cons, Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_amb]
    show _ = Pattern.apply "LNu" [.lambda none (closeFVar 0 world.location (.collection .hashBag
        [.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name],
          encode id (.fvar world.location) (toProcess world.erase)] none))]
    simp [closeFVar, shiftName, rename_fvar, parentNotLocation, nameNotLocation, closedContent]
  -- the facts of the members
  have markerTyped : HasType locatedCalc nameContext []
      (.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name]) procType :=
    marker_typed (.fvar rfl) (.fvar rfl) (.fvar rfl)
  have markerObject : isObjectPattern (.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name]) = true := rfl
  have contentFacts := locate_facts (location := world.location) contentTyped contentObject
  have rootMembers : Members locatedCalc locatedBlock nameContext [] (rootLocated world) :=
    fun atom member => (atomsFacts atom member).1
  have rootObjects : ∀ atom ∈ rootLocated world, isObjectPattern atom = true :=
    fun atom member => (atomsFacts atom member).2.1
  have rootTyped : HasType locatedCalc nameContext [] (.collection .hashBag (rootLocated world) none) procType :=
    bag_typed rootMembers
  have restrictedTyped := restrictNames_typed rootTyped world.labels
  have markedMembers : Members locatedCalc locatedBlock nameContext []
      (.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name] :: rootLocated world) :=
    Members.cons markerTyped rootMembers
  have markedObject : isObjectPattern (.collection .hashBag
      (.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name] :: rootLocated world) none) = true :=
    isObject_bag.mpr fun atom member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact markerObject
      · exact rootObjects atom member
  -- the content's locations leave the bag of the marker and the content
  have filled : ProcEquiv locatedCalc locatedBlock nameContext []
      (.collection .hashBag [.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name],
        encode id (.fvar world.location) (toProcess world.erase)] none)
      (.collection .hashBag [.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name],
        restrictNames locatedBlock world.labels (.collection .hashBag (rootLocated world) none)] none) :=
    bag_fill (before := [_]) (after := []) (Members.cons markerTyped Members.nil) Members.nil content
  have swapped := bag_swap_equivalent (block := locatedBlock) markerTyped restrictedTyped
  have extruded := extrude_names (names := world.labels) (others := [.apply "LAmb" [.fvar parent, .fvar world.location,
    .fvar name]]) rootTyped (Members.cons markerTyped Members.nil) (by
      intro other member label inLabels free
      rw [List.mem_singleton] at member
      subst member
      simp only [freeVars, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        List.mem_singleton] at free
      rcases free with rfl | rfl | rfl
      · exact parentNotLabel inLabels
      · exact locationNotLabel inLabels
      · exact nameNotLabel inLabels)
  have spread : ProcEquiv locatedCalc locatedBlock nameContext []
      (.collection .hashBag [.collection .hashBag (rootLocated world) none,
        .apply "LAmb" [.fvar parent, .fvar world.location, .fvar name]] none)
      (.collection .hashBag
        (.apply "LAmb" [.fvar parent, .fvar world.location, .fvar name] :: rootLocated world) none) :=
    .trans _ _ _ (bag_flatten_head rootMembers (Members.cons markerTyped Members.nil))
      (bag_perm_equivalent (block := locatedRepBlock) (rootMembers.append (Members.cons markerTyped Members.nil))
        (List.perm_append_singleton _ _))
  have spreadInside := restrictNames_equiv
    (bag_typed (block := locatedBlock) (Members.cons rootTyped (Members.cons markerTyped Members.nil)))
    (bag_typed markedMembers)
    (isObject_bag.mpr fun atom member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact isObject_bag.mpr rootObjects
      · exact markerObject)
    markedObject spread world.labels
  have inside := filled.trans _ _ _ (swapped.trans _ _ _ (extruded.trans _ _ _ spreadInside))
  -- the ambient's own location is restricted around them
  have outside := restrictNames_equiv
    (bag_typed (block := locatedBlock) (Members.cons markerTyped (Members.cons contentFacts.1 Members.nil)))
    (restrictNames_typed (bag_typed markedMembers) world.labels)
    (isObject_bag.mpr fun atom member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact markerObject
      · exact contentFacts.2.1)
    (by rw [isObject_restrictNames]; exact markedObject) inside [world.location]
  rw [← restrictNames_append] at outside
  rw [identity, locatedAtoms_eq, boundaryIs]
  exact outside

mutual
  /-- **The located form of a placed world at its location** is the locations of the worlds inside it restricted
  around the bag of its root's located atoms. -/
  theorem located_world : ∀ (world : Placed),
      (∀ atom ∈ allAtoms world.erase,
        HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true) →
      (∀ inside ∈ inner world.erase, ∃ name : String, inside.boundary = [.fvar name]) →
      (world.location :: world.labels).Nodup →
      (∀ location ∈ world.location :: world.labels, location ∉ namesOf world.erase) →
      ProcEquiv locatedCalc locatedBlock nameContext [] (encode id (.fvar world.location) (toProcess world.erase))
        (restrictNames locatedBlock world.labels (.collection .hashBag (rootLocated world) none))
    | .mk location boundary atoms worlds, typed, named, apart, fresh => by
        have atomFacts : ∀ atom ∈ atoms,
            HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true :=
          fun atom member => typed atom (by simp only [Placed.erase, allAtoms]; exact List.mem_append_left _ member)
        have below := located_worlds location worlds
          (fun atom member => typed atom (by
            simp only [Placed.erase, allAtoms]; exact List.mem_append_right _ member))
          (fun inside member => named inside (by simpa only [Placed.erase, inner] using member))
          (by simpa only [Placed.location, Placed.labels] using apart)
          (fun label member => by
            have outside := fresh label (by simp [Placed.labels, member])
            simp only [Placed.erase, namesOf, List.mem_append, not_or] at outside
            exact outside.2)
          (atoms.map (locate location))
          (fun atom member => by
            obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
            exact (locate_facts (atomFacts original originalMember).1 (atomFacts original originalMember).2).1)
          (fun atom member => by
            obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
            exact (locate_facts (atomFacts original originalMember).1 (atomFacts original originalMember).2).2.1)
          (fun atom member label inLabels free => by
            obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
            rcases (locate_facts (location := location) (atomFacts original originalMember).1
              (atomFacts original originalMember).2).2.2 label free with rfl | inOriginal
            · exact (List.nodup_cons.mp apart).1 (by simpa [Placed.labels, Placed.location] using inLabels)
            · refine fresh label (by simp [Placed.labels, inLabels]) ?_
              simp only [Placed.erase, namesOf, List.mem_append, List.mem_flatMap]
              exact .inl (.inr ⟨original, originalMember, inOriginal⟩))
        simp only [Placed.erase, Placed.location, Placed.labels, rootLocated, toProcess]
        rw [Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_bag, List.map_append]
        exact below

  /-- **The located forms of the ambients of placed worlds beside members** are the worlds' locations restricted
  around the members and the worlds' located atoms at the parent, when the members hold none of the locations. -/
  theorem located_worlds (parent : String) : ∀ (worlds : List Placed),
      (∀ atom ∈ allAtoms.allAtomsList (Placed.erase.eraseList worlds),
        HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true) →
      (∀ inside ∈ inner.innerList (Placed.erase.eraseList worlds), ∃ name : String, inside.boundary = [.fvar name]) →
      (parent :: Placed.labels.labelsList worlds).Nodup →
      (∀ location ∈ Placed.labels.labelsList worlds, location ∉ namesOf.namesList (Placed.erase.eraseList worlds)) →
      ∀ before : List Pattern, Members locatedCalc locatedBlock nameContext [] before →
        (∀ atom ∈ before, isObjectPattern atom = true) →
        (∀ atom ∈ before, ∀ location ∈ Placed.labels.labelsList worlds, location ∉ freeVars atom) →
        ProcEquiv locatedCalc locatedBlock nameContext []
          (.collection .hashBag
            (before ++ (toProcess.ambientsOf (Placed.erase.eraseList worlds)).map (encode id (.fvar parent))) none)
          (restrictNames locatedBlock (Placed.labels.labelsList worlds)
            (.collection .hashBag (before ++ locatedAtoms.locatedList parent worlds) none))
    | [], _, _, _, _, before, _, _, _ => by
        simp only [Placed.erase.eraseList, toProcess.ambientsOf, List.map_nil, Placed.labels.labelsList,
          locatedAtoms.locatedList, restrictNames_nil]
        exact .refl _
    | world :: worlds, typed, named, apart, fresh, before, beforeTyped, beforeObjects, beforeApart => by
        have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
        -- the hypotheses, for the world and for the others
        have worldTyped : ∀ atom ∈ allAtoms world.erase,
            HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true :=
          fun atom member => typed atom (by
            simp only [Placed.erase.eraseList, allAtoms.allAtomsList]; exact List.mem_append_left _ member)
        have worldsTyped : ∀ atom ∈ allAtoms.allAtomsList (Placed.erase.eraseList worlds),
            HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true :=
          fun atom member => typed atom (by
            simp only [Placed.erase.eraseList, allAtoms.allAtomsList]; exact List.mem_append_right _ member)
        have worldNamed : ∀ inside ∈ inner world.erase, ∃ name : String, inside.boundary = [.fvar name] :=
          fun inside member => named inside (by simp [Placed.erase.eraseList, inner.innerList, member])
        have worldsNamed : ∀ inside ∈ inner.innerList (Placed.erase.eraseList worlds),
            ∃ name : String, inside.boundary = [.fvar name] :=
          fun inside member => named inside (by simp [Placed.erase.eraseList, inner.innerList, member])
        obtain ⟨name, boundaryIs⟩ := named world.erase (by simp [Placed.erase.eraseList, inner.innerList])
        have labelsIs : Placed.labels.labelsList (world :: worlds) =
            (world.location :: world.labels) ++ Placed.labels.labelsList worlds := by
          simp [Placed.labels.labelsList]
        have namesIs : namesOf.namesList (Placed.erase.eraseList (world :: worlds)) =
            namesOf world.erase ++ namesOf.namesList (Placed.erase.eraseList worlds) := by
          simp [Placed.erase.eraseList, namesOf.namesList]
        rw [labelsIs] at apart fresh beforeApart
        rw [namesIs] at fresh
        have labelsApart := (List.nodup_cons.mp apart).2
        have worldApart : (world.location :: world.labels).Nodup :=
          labelsApart.sublist (List.sublist_append_left _ _)
        have parentApart : (parent :: world.location :: world.labels).Nodup :=
          apart.sublist ((List.sublist_append_left _ _).cons_cons parent)
        have restApart : (parent :: Placed.labels.labelsList worlds).Nodup :=
          apart.sublist ((List.sublist_append_right _ _).cons_cons parent)
        have disjoint := List.disjoint_of_nodup_append labelsApart
        have parentOut : parent ∉ (world.location :: world.labels) ++ Placed.labels.labelsList worlds :=
          (List.nodup_cons.mp apart).1
        have worldFresh : ∀ location ∈ world.location :: world.labels, location ∉ namesOf world.erase :=
          fun location member inNames => fresh location (List.mem_append_left _ member) (List.mem_append_left _ inNames)
        have worldFreshRest : ∀ location ∈ world.location :: world.labels,
            location ∉ namesOf.namesList (Placed.erase.eraseList worlds) :=
          fun location member inNames =>
            fresh location (List.mem_append_left _ member) (List.mem_append_right _ inNames)
        have restFresh : ∀ location ∈ Placed.labels.labelsList worlds,
            location ∉ namesOf.namesList (Placed.erase.eraseList worlds) :=
          fun location member inNames =>
            fresh location (List.mem_append_right _ member) (List.mem_append_right _ inNames)
        have restFreshWorld : ∀ location ∈ Placed.labels.labelsList worlds, location ∉ namesOf world.erase :=
          fun location member inNames =>
            fresh location (List.mem_append_right _ member) (List.mem_append_left _ inNames)
        -- the world's ambient, located
        have process := toProcess_facts world.erase worldTyped worldNamed
        have content := located_world world worldTyped worldNamed worldApart worldFresh
        have rootFacts := rootLocated_facts world worldTyped worldNamed
        have child := ambient_located boundaryIs process.1 process.2.1 process.2.2 rootFacts parentApart worldFresh
          content
        -- the facts of the world's located atoms, of the other ambients and of the others' located atoms
        have worldAtoms := locatedList_facts parent [world]
          (fun atom member => worldTyped atom (by simpa [Placed.erase.eraseList, allAtoms.allAtomsList] using member))
          (fun inside member => by
            simp only [Placed.erase.eraseList, inner.innerList, List.append_nil, List.mem_cons] at member
            rcases member with rfl | member
            · exact ⟨name, boundaryIs⟩
            · exact worldNamed inside member)
        simp only [locatedAtoms.locatedList, List.append_nil, Placed.labels.labelsList, Placed.erase.eraseList,
          namesOf.namesList] at worldAtoms
        have worldMembers : Members locatedCalc locatedBlock nameContext [] (locatedAtoms parent world) :=
          fun atom member => (worldAtoms atom member).1
        have worldObjects : ∀ atom ∈ locatedAtoms parent world, isObjectPattern atom = true :=
          fun atom member => (worldAtoms atom member).2.1
        have restFacts : ∀ encoded ∈ (toProcess.ambientsOf (Placed.erase.eraseList worlds)).map
            (encode id (.fvar parent)), HasType locatedCalc nameContext [] encoded procType ∧
              isObjectPattern encoded = true ∧ ∀ other ∈ freeVars encoded, other = parent ∨
                other ∈ namesOf.namesList (Placed.erase.eraseList worlds) := by
          intro encoded member
          obtain ⟨ambient, ambientMember, rfl⟩ := List.mem_map.mp member
          obtain ⟨ambientTyped, ambientObject, ambientNames⟩ :=
            ambientsOf_facts _ worldsTyped worldsNamed ambient ambientMember
          obtain ⟨encodedTyped, encodedObject, encodedNames⟩ :=
            locate_facts (location := parent) ambientTyped ambientObject
          exact ⟨encodedTyped, encodedObject,
            fun other free => (encodedNames other free).imp_right (ambientNames other)⟩
        have restMembers : Members locatedCalc locatedBlock nameContext []
            ((toProcess.ambientsOf (Placed.erase.eraseList worlds)).map (encode id (.fvar parent))) :=
          fun encoded member => (restFacts encoded member).1
        have laterFacts := locatedList_facts parent worlds worldsTyped worldsNamed
        have laterMembers : Members locatedCalc locatedBlock nameContext [] (locatedAtoms.locatedList parent worlds) :=
          fun atom member => (laterFacts atom member).1
        -- the others, beside the members and the world's located atoms
        have later := located_worlds parent worlds worldsTyped worldsNamed restApart restFresh
          (before ++ locatedAtoms parent world) (beforeTyped.append worldMembers)
          (fun atom member => by
            rcases List.mem_append.mp member with inBefore | inWorld
            · exact beforeObjects atom inBefore
            · exact worldObjects atom inWorld)
          (fun atom member location inLabels free => by
            rcases List.mem_append.mp member with inBefore | inWorld
            · exact beforeApart atom inBefore location (List.mem_append_right _ inLabels) free
            · rcases (worldAtoms atom inWorld).2.2 location free with rfl | inWorldLabels | inNames
              · exact parentOut (List.mem_append_right _ inLabels)
              · exact disjoint inWorldLabels inLabels
              · exact restFreshWorld location inLabels inNames)
        -- the chain
        simp only [Placed.erase.eraseList, toProcess.ambientsOf, List.map_cons, locatedAtoms.locatedList]
        rw [labelsIs, restrictNames_append]
        have objectsOf : ∀ elements : List Pattern, (∀ element ∈ elements, isObjectPattern element = true) →
            isObjectPattern (.collection .hashBag elements none) = true := fun _ objects => isObject_bag.mpr objects
        have filled := bag_fill (rest := none) beforeTyped restMembers child
        have moved := bag_perm_equivalent (block := locatedRepBlock)
          (beforeTyped.append (Members.cons (restrictNames_typed (bag_typed worldMembers) _) restMembers))
          (List.perm_middle (a := restrictNames locatedBlock (world.location :: world.labels)
            (.collection .hashBag (locatedAtoms parent world) none)) (l₁ := before)
            (l₂ := (toProcess.ambientsOf (Placed.erase.eraseList worlds)).map (encode id (.fvar parent))))
        have othersApart : ∀ other ∈ before ++ (toProcess.ambientsOf (Placed.erase.eraseList worlds)).map
            (encode id (.fvar parent)), ∀ location ∈ world.location :: world.labels, location ∉ freeVars other := by
          intro other member location inLabels free
          rcases List.mem_append.mp member with inBefore | inRest
          · exact beforeApart other inBefore location (List.mem_append_left _ inLabels) free
          · rcases (restFacts other inRest).2.2 location free with isParent | inNames
            · exact parentOut (by rw [← isParent]; exact List.mem_append_left _ inLabels)
            · exact worldFreshRest location inLabels inNames
        have extruded : ProcEquiv locatedCalc locatedBlock nameContext []
            (.collection .hashBag (restrictNames locatedBlock (world.location :: world.labels)
              (.collection .hashBag (locatedAtoms parent world) none) ::
                (before ++ (toProcess.ambientsOf (Placed.erase.eraseList worlds)).map (encode id (.fvar parent)))) none)
            (restrictNames locatedBlock (world.location :: world.labels) (.collection .hashBag
              (.collection .hashBag (locatedAtoms parent world) none ::
                (before ++ (toProcess.ambientsOf (Placed.erase.eraseList worlds)).map (encode id (.fvar parent))))
              none)) :=
          extrude_names (bag_typed worldMembers) (beforeTyped.append restMembers) othersApart
        have spread : ProcEquiv locatedCalc locatedBlock nameContext []
            (.collection .hashBag (.collection .hashBag (locatedAtoms parent world) none ::
              (before ++ (toProcess.ambientsOf (Placed.erase.eraseList worlds)).map (encode id (.fvar parent)))) none)
            (.collection .hashBag ((before ++ locatedAtoms parent world) ++
              (toProcess.ambientsOf (Placed.erase.eraseList worlds)).map (encode id (.fvar parent))) none) :=
          .trans _ _ _ (bag_flatten_head worldMembers (beforeTyped.append restMembers))
            (bag_perm_equivalent (block := locatedRepBlock) (worldMembers.append (beforeTyped.append restMembers)) (by
              rw [← List.append_assoc]
              exact List.perm_append_comm.append_right _))
        have spreadInside := restrictNames_equiv
          (bag_typed (Members.cons (bag_typed worldMembers) (beforeTyped.append restMembers)))
          (bag_typed ((beforeTyped.append worldMembers).append restMembers))
          (objectsOf _ fun element member => by
            rcases List.mem_cons.mp member with rfl | member
            · exact objectsOf _ worldObjects
            · rcases List.mem_append.mp member with inBefore | inRest
              · exact beforeObjects element inBefore
              · exact (restFacts element inRest).2.1)
          (objectsOf _ fun element member => by
            rcases List.mem_append.mp member with member | inRest
            · rcases List.mem_append.mp member with inBefore | inWorld
              · exact beforeObjects element inBefore
              · exact worldObjects element inWorld
            · exact (restFacts element inRest).2.1)
          spread (world.location :: world.labels)
        have laterInside := restrictNames_equiv
          (bag_typed ((beforeTyped.append worldMembers).append restMembers))
          (restrictNames_typed (bag_typed ((beforeTyped.append worldMembers).append laterMembers)) _)
          (objectsOf _ fun element member => by
            rcases List.mem_append.mp member with member | inRest
            · rcases List.mem_append.mp member with inBefore | inWorld
              · exact beforeObjects element inBefore
              · exact worldObjects element inWorld
            · exact (restFacts element inRest).2.1)
          (by
            rw [isObject_restrictNames]
            exact objectsOf _ fun element member => by
              rcases List.mem_append.mp member with member | inLater
              · rcases List.mem_append.mp member with inBefore | inWorld
                · exact beforeObjects element inBefore
                · exact worldObjects element inWorld
              · exact (laterFacts element inLater).2.1)
          later (world.location :: world.labels)
        rw [← List.append_assoc]
        exact filled.trans _ _ _ (moved.trans _ _ _ (extruded.trans _ _ _ (spreadInside.trans _ _ _ laterInside)))
end

/-! ## The located form of a readback -/

/-- **Closing names outside restricted names** closes them after the restricted ones, under the restrictions. -/
theorem closeNamesAt_restrictNames (block : Block) (outer inner : List String) (process : Pattern) :
    closeNamesAt 0 outer (restrictNames block inner process) =
      Prenex.restricts block inner.length (closeNamesAt 0 (outer ++ inner) process) := by
  unfold restrictNames
  rw [closeNamesAt_restricts, closeNamesAt_append 0 process outer inner]

/-- **The located form of a readback** is the names restricted around the located form of the world's process at a
location, with the location and the names closed, when the location is not a name and the process does not hold it. -/
theorem located_readback_eq {names : List String} {world : World Pattern} {location : String}
    (absent : location ∉ names) (fresh : location ∉ freeVars (toProcess world))
    (closed : ∀ index, ¬ FreeIn index (toProcess world)) :
    located (readback names world) = Prenex.restricts locatedBlock names.length
      (closeNamesAt 0 (location :: names) (encode id (.fvar location) (toProcess world))) := by
  unfold located readback
  rw [Mettapedia.Languages.ProcessCalculi.Ambient.Steps.encode_restricts]
  have lifted : liftBVars 0 names.length (.bvar 0) = .bvar names.length := by simp [liftBVars]
  have kept : ∀ index, 0 ≤ index → index < 0 + names.length → liftIndex names.length Nat.succ index = index :=
    fun index _ below => by simp [liftIndex, show index < names.length by omega]
  have opened := closeNamesAt_encode (relabel := liftIndex names.length Nat.succ) (here := .bvar names.length)
    (pattern := toProcess world) (depth := 0) (names := names) kept
  rw [closeNamesAt_bvar] at opened
  have atRoot := closeFVar_encode location (size (toProcess world) + 1) (Nat.lt_succ_self _) id names.length
    (.fvar location)
  have rootClosed : closeFVar names.length location (.fvar location) = .bvar names.length := by simp [closeFVar]
  rw [id_eq, closeFVar_of_not_mem _ _ _ fresh, rootClosed] at atRoot
  have consIs : closeNamesAt 0 (location :: names) (encode id (.fvar location) (toProcess world)) =
      closeFVar names.length location (closeNamesAt 0 names (encode id (.fvar location) (toProcess world))) := by
    simp only [closeNamesAt, Nat.zero_add]
  rw [lifted, ← opened, encode_closed closed (.bvar names.length) (liftIndex names.length Nat.succ) id, consIs,
    closeFVar_closeNamesAt absent, atRoot]

/-- **The located form of a readback is its named block**: a world read back under names and located at the root is
equivalent, in the located calculus with the root as the one bound name of the context, to the named block of a
placement of the world, when the world's atoms are typed objects and the worlds inside it are named. -/
theorem located_readback {names : List String} {world : World Pattern} {placed : Placed}
    (placement : Placement names world placed)
    (typed : ∀ atom ∈ allAtoms world, HasType ambientCoreCalc nameContext [] atom procType ∧
      isObjectPattern atom = true)
    (named : ∀ w ∈ inner world, ∃ name : String, w.boundary = [.fvar name]) :
    ProcEquiv locatedCalc locatedBlock nameContext [nameType] (located (readback names world))
      (Prenex.toPattern locatedBlock (namedBlock names placed)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  obtain ⟨places, apart, fresh⟩ := placement
  subst places
  rw [List.cons_append, List.nodup_cons] at apart
  have locationNotName : placed.location ∉ names := fun member => apart.1 (List.mem_append_right _ member)
  have worldApart : (placed.location :: placed.labels).Nodup :=
    List.nodup_cons.mpr ⟨fun member => apart.1 (List.mem_append_left _ member),
      apart.2.sublist (List.sublist_append_left _ _)⟩
  have process := toProcess_facts placed.erase typed named
  have locationFresh : placed.location ∉ freeVars (toProcess placed.erase) := fun free =>
    fresh placed.location (by simp) (process.2.2 _ free)
  have rootFacts := rootLocated_facts placed typed named
  have rootMembers : Members locatedCalc locatedBlock nameContext [] (rootLocated placed) :=
    fun atom member => (rootFacts atom member).1
  have rootObjects : ∀ atom ∈ rootLocated placed, isObjectPattern atom = true :=
    fun atom member => (rootFacts atom member).2.1
  have locatedFacts := locate_facts (location := placed.location) process.1 process.2.1
  -- the located form of the world's process at the root, with the root's location and the names closed
  have content := located_world placed typed named worldApart fresh
  have closedContent := closeNamesAt_equiv locatedFacts.1 (restrictNames_typed (bag_typed rootMembers) placed.labels)
    locatedFacts.2.1 (by rw [isObject_restrictNames]; exact isObject_bag.mpr rootObjects) content
    (placed.location :: names)
  have context : List.replicate (placed.location :: names).length nameType =
      List.replicate names.length nameType ++ [nameType] := by
    rw [List.length_cons, List.replicate_succ']
  rw [context] at closedContent
  have restricted := restricts_congr names.length (bound := [nameType]) closedContent
  -- the bag of the located atoms, read as its block
  have elementsTyped : Members locatedCalc locatedBlock nameContext
      (List.replicate (names ++ placed.labels).length nameType ++ [nameType])
      ((rootLocated placed).map (closeNamesAt 0 (placed.location :: (names ++ placed.labels)))) :=
    fun element member => by
      obtain ⟨atom, atomMember, rfl⟩ := List.mem_map.mp member
      have closedAtom := closeNamesAt_typed (rootFacts atom atomMember).1 (fun _ => rfl) (placed.location :: (names ++ placed.labels))
      rw [List.length_cons, List.replicate_succ'] at closedAtom
      exact closedAtom
  have decomposed := restricts_congr (names ++ placed.labels).length (bound := [nameType])
    (decomposeList_sound elementsTyped).2
  have blockIs : Prenex.toPattern locatedBlock (namedBlock names placed) =
      Prenex.restricts locatedBlock (names ++ placed.labels).length
        (Prenex.toPattern locatedBlock (decomposeList locatedBlock
          ((rootLocated placed).map (closeNamesAt 0 (placed.location :: (names ++ placed.labels)))))) := by
    simp only [namedBlock, blockOf, Prenex.restrictOuter, Prenex.toPattern]
    rw [restricts_add, Nat.add_comm]
  rw [located_readback_eq locationNotName locationFresh (closed_of_typed process.1), blockIs]
  refine restricted.trans _ _ _ ?_
  rw [closeNamesAt_restrictNames, List.cons_append, closeNamesAt_collection, restricts_add, ← List.length_append]
  exact decomposed

/-- **The located form of a readback is equationally equivalent to its named block** in the located calculus. -/
theorem located_readback_equation {names : List String} {world : World Pattern} {placed : Placed}
    (placement : Placement names world placed)
    (typed : ∀ atom ∈ allAtoms world, HasType ambientCoreCalc nameContext [] atom procType ∧
      isObjectPattern atom = true)
    (named : ∀ w ∈ inner world, ∃ name : String, w.boundary = [.fvar name]) :
    EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc (located (readback names world))
      (Prenex.toPattern locatedBlock (namedBlock names placed)) :=
  (located_readback placement typed named).toEquationEquiv

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

#print axioms Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients.located_readback
#print axioms Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients.located_readback_equation
