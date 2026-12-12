module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Realization
public import Mettapedia.Languages.ProcessCalculi.Ambient.DecomposeEncode
public import Mettapedia.Languages.ProcessCalculi.Ambient.EncodingRename
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationSubstitution
public import Mettapedia.GSLT.LanguageDef.WellSortedClosing

/-!
# The named block of a heated state

Under a placement, a sound state of mobile ambients on nested worlds no atom of which heating takes apart reads back at
the root (`namedBlock_reads`): its located atoms (`rootLocated`) have no free variable, and with the root's location,
the names and the worlds' locations closed, their block (`namedBlock`) has the facts of a block at the root
(`Nested.Reads`). Its components are plain.

Each located atom is one component of the block. An atom heating does not take apart is a capability, a prefix by a
capability term, an input or an output; located at its world's location, with the names closed, it is the atom with
the names closed, located at that location's variable, and its block is well-located there
(`Ambient.Decoding.decompose_encode`). The marker of a world sits at the root's location or at the location of the
world it is inside, which comes earlier in the order of the locations, so the locations nest. Every world is named, so
every location is marked, and by one marker.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (closeFVar liftBVars freeVars liftBVars_zero
  liftBVars_eq_self_of_isWellScopedAt)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex decompose decomposeList_atoms rename size labels
  liftBVars_eq_rename shiftAbove)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc commTerms capRule)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (terms prefixRule)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType encode encode_rename encode_in encode_out
  encode_open encode_cap encode_inName encode_inCap encode_outName encode_outCap encode_typed marker_typed)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (markers capabilities inputs isVariable isMessage
  messageVariables nameOf messageOf childOf placeAt Marked insideLoc underName ComponentKind WellLocated
  LocVariables Plain plain_apply_iff plain_of_isVariable decompose_long decompose_encode placeAt_marker
  childOf_marker)

/-! ## A closed name -/

/-- A name closed or not is a variable. -/
private theorem isVariable_closeNamesAt (depth : Nat) (name : String) (names : List String) :
    isVariable (closeNamesAt depth names (.fvar name)) = true := by
  rcases closeNamesAt_fvar depth names name with ⟨-, same⟩ | ⟨_, _, same⟩ <;> rw [same] <;> rfl

/-! ## A heated atom, located, is one component -/

/-- **The located form of a closed ambient process heating does not take apart is one component**, of two arguments or
more and no marker: a capability, a prefix by a capability term, an input or an output. -/
private theorem encode_cold {process : Pattern} (typed : HasType ambientCoreCalc nameContext [] process procType)
    (object : isObjectPattern process = true) (notRep : "ARep" ∉ labels process) (cold : ¬ Heatable process)
    (relabel : Nat → Nat) (here : Pattern) :
    ∃ label first second rest, label ∉ markers ∧
      encode relabel here process = .apply label (first :: second :: rest) := by
  cases process with
  | bvar index => cases typed with | bvar found => simp at found
  | fvar name => cases typed with | fvar found => exact absurd (nameContext_names.free _ _ found) (by decide)
  | lambda _ _ => cases typed
  | multiLambda _ _ _ => cases typed
  | subst _ _ => simp [isObjectPattern] at object
  | collection kind elements rest =>
      rcases hasType_collection_inversion typed with ⟨_, typeIs, _⟩ |
        ⟨rule, parameterName, elementType, member, shape, typeIs, _⟩
      · cases typeIs
      · simp only [ambientCoreCalc, terms, commTerms, prefixRule, capRule, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> simp [GrammarRule.bareParams] at shape
        obtain ⟨rfl, rfl, rfl⟩ := shape
        exact (cold (by simp [Heatable])).elim
  | apply label arguments =>
      obtain ⟨rule, member, rfl, notBare, typeIs, argumentsTyped⟩ := hasType_apply_inversion typed
      simp only [ambientCoreCalc, terms, commTerms, prefixRule, capRule, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        simp only [procType, TypeExpr.base.injEq] at typeIs <;> try (exact absurd typeIs (by decide))
      · -- inaction
        cases argumentsTyped
        exact (cold (by simp [Heatable])).elim
      · exact absurd ⟨"ps", .hashBag, .base "Proc", rfl⟩ notBare
      · -- a restriction
        cases argumentsTyped with
        | cons representation _ _ rest =>
            cases rest
            obtain ⟨_, _, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
            exact (cold (by simp [Heatable])).elim
      · exact absurd (by simp [labels]) notRep
      · -- an ambient
        cases argumentsTyped with
        | cons _ _ _ rest =>
            cases rest with
            | cons _ _ _ last =>
                cases last
                exact (cold (by simp [Heatable])).elim
      · cases argumentsTyped with
        | cons _ _ _ rest =>
            cases rest with
            | cons _ _ _ last =>
                cases last
                exact ⟨_, _, _, _, by decide, encode_in relabel here _ _⟩
      · cases argumentsTyped with
        | cons _ _ _ rest =>
            cases rest with
            | cons _ _ _ last =>
                cases last
                exact ⟨_, _, _, _, by decide, encode_out relabel here _ _⟩
      · cases argumentsTyped with
        | cons _ _ _ rest =>
            cases rest with
            | cons _ _ _ last =>
                cases last
                exact ⟨_, _, _, _, by decide, encode_open relabel here _ _⟩
      · cases argumentsTyped with
        | cons _ _ _ rest =>
            cases rest with
            | cons _ _ _ last =>
                cases last
                exact ⟨_, _, _, _, by decide, encode_cap relabel here _ _⟩
      · cases argumentsTyped with
        | cons representation _ _ rest =>
            cases rest
            obtain ⟨binder, body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
            exact ⟨_, _, _, _, by decide, encode_inName relabel here binder body⟩
      · cases argumentsTyped with
        | cons _ found messageTyped rest =>
            cases rest
            exact ⟨_, _, _, _, by decide, encode_outName relabel here fun _ _ same => by
              subst same; cases messageTyped; simp [parameterType?] at found⟩
      · cases argumentsTyped with
        | cons representation _ _ rest =>
            cases rest
            obtain ⟨binder, body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
            exact ⟨_, _, _, _, by decide, encode_inCap relabel here binder body⟩
      · cases argumentsTyped with
        | cons _ found messageTyped rest =>
            cases rest
            exact ⟨_, _, _, _, by decide, encode_outCap relabel here fun _ _ same => by
              subst same; cases messageTyped; simp [parameterType?] at found⟩

/-! ## Components of a block at the root -/

private theorem childOf_closeFVar (level : Nat) (name : String) (pattern : Pattern) :
    childOf (closeFVar level name pattern) = (childOf pattern).map (closeFVar level name) := by
  cases pattern with
  | apply label arguments =>
      match arguments with
      | [] => simp [closeFVar, childOf]
      | [_] => simp [closeFVar, childOf]
      | [_, _] => simp [closeFVar, childOf]
      | [_, _, _] =>
          simp only [closeFVar, List.map_cons, List.map_nil, childOf]
          split_ifs <;> rfl
      | _ :: _ :: _ :: _ :: _ => simp [closeFVar, childOf]
  | fvar other =>
      simp only [closeFVar]
      split_ifs <;> rfl
  | _ => simp [closeFVar, childOf]

/-- The ambient a pattern with names closed places is the one the pattern places, with the names closed. -/
private theorem childOf_closeNamesAt (depth : Nat) (pattern : Pattern) : ∀ names : List String,
    childOf (closeNamesAt depth names pattern) = (childOf pattern).map (closeNamesAt depth names)
  | [] => Option.map_id'.symm
  | name :: names => by
      simp only [closeNamesAt]
      rw [childOf_closeFVar, childOf_closeNamesAt depth pattern names, Option.map_map]
      rfl

private theorem nameOf_marker (parent child name : Pattern) :
    nameOf (.apply "LAmb" [parent, child, name]) = some name := by
  simp [nameOf, markers]

private theorem messageOf_marker (parent child name : Pattern) :
    messageOf (.apply "LAmb" [parent, child, name]) = none := by
  simp [messageOf]

/-- A constructor applied to two arguments or more that is no marker places no ambient. -/
private theorem childOf_long {label : String} (notMarker : label ∉ markers) (first second : Pattern) :
    ∀ rest : List Pattern, childOf (.apply label (first :: second :: rest)) = none
  | [] => rfl
  | [_] => by simp [childOf, notMarker]
  | _ :: _ :: _ => rfl

private theorem componentKind_of_zero {count : Nat} {component : Pattern} (kind : ComponentKind 0 component) :
    ComponentKind count component := by
  cases kind with
  | marker _ below => exact absurd below (Nat.not_lt_zero _)
  | capability listed => exact .capability listed
  | replication => exact .replication
  | cap => exact .cap
  | input listed => exact .input listed
  | output listed => exact .output listed

private theorem insideLoc_zero_eq {isLoc : Pattern → Prop} {count : Nat} {components others : List Pattern} :
    insideLoc (insideLoc isLoc count components) 0 others = insideLoc isLoc count components := by
  funext pattern
  cases pattern <;> simp [insideLoc]

/-- **What a block at the root asks of each of its components**, over `count` restrictions: what `WellLocated` asks of
one component, the depth of a restriction being `count` less its index, and the component typed in the context of the
restrictions and the root, an object pattern, and plain. -/
private structure Fits (count : Nat) (components : List Pattern) (component : Pattern) : Prop where
  kind : ComponentKind count component
  placed : ∀ at', placeAt component = some at' →
    at' = .bvar count ∨ ∃ index < count, at' = .bvar index ∧ Marked components index
  names : ∀ name, nameOf component = some name →
    isVariable name = true ∧ ¬ insideLoc (· = Pattern.bvar 0) count components name
  caps : ∀ label at' name continuation, component = .apply label [at', name, continuation] → label ∈ capabilities →
    WellLocated (insideLoc (· = Pattern.bvar 0) count components) at' (decompose locatedBlock continuation)
  reps : ∀ argument at', component = .apply "LRep" [argument] → placeAt component = some at' →
    WellLocated (insideLoc (· = Pattern.bvar 0) count components) at' (decompose locatedBlock argument)
  repsPlaced : ∀ argument, component = .apply "LRep" [argument] → (placeAt component).isSome = true
  nested : ∀ index child, index < count → child < count → placeAt component = some (.bvar index) →
    childOf component = some (.bvar child) → count - index < count - child
  messages : ∀ message, messageOf component = some message → isMessage message = true ∧
    ∀ name ∈ messageVariables message, ¬ insideLoc (· = Pattern.bvar 0) count components name
  capConts : ∀ at' message continuation, component = .apply "LCap" [at', message, continuation] →
    WellLocated (insideLoc (· = Pattern.bvar 0) count components) at' (decompose locatedBlock continuation)
  bodies : ∀ label at' binder body, component = .apply label [at', .lambda binder body] → label ∈ inputs →
    WellLocated (underName (insideLoc (· = Pattern.bvar 0) count components)) (liftBVars 0 1 at')
      (decompose locatedBlock body)
  typed : HasType locatedCalc nameContext (List.replicate count nameType ++ [nameType]) component
    (.base locatedBlock.proc)
  object : isObjectPattern component = true
  plain : Plain component

/-- **Components each fitting a block at the root, no two placing an ambient at one restriction, make a block at the
root.** -/
private theorem facts_of_fits {count : Nat} {components : List Pattern}
    (fits : ∀ component ∈ components, Fits count components component)
    (unique : ∀ index, (components.filter fun component => childOf component == some (.bvar index)).length ≤ 1) :
    Facts ⟨count, components⟩ := by
  refine ⟨.intro rfl (fun c m => (fits c m).kind) (fun c m at' found => ?_) unique (fun c m => (fits c m).names)
    (fun c m => (fits c m).caps) (fun c m => (fits c m).reps) (fun c m => (fits c m).repsPlaced)
    ⟨fun index => count - index, fun c m => (fits c m).nested⟩ (fun c m => (fits c m).messages)
    (fun c m => (fits c m).capConts) (fun c m => (fits c m).bodies), fun c m => (fits c m).typed,
    fun c m => (fits c m).object⟩
  rcases (fits c m).placed at' found with same | other
  · exact .inl (by rw [same]; simp [liftBVars])
  · exact .inr other

/-- **A component well-located alone at a location of a block fits the block**, when it places no ambient. -/
private theorem fits_single {count here : Nat} {components : List Pattern} {component : Pattern}
    (well : WellLocated (insideLoc (· = Pattern.bvar 0) count components) (.bvar here) ⟨0, [component]⟩)
    (herePlaced : here = count ∨ here < count ∧ Marked components here) (noChild : childOf component = none)
    (typed : HasType locatedCalc nameContext (List.replicate (count + 1) nameType) component (.base locatedBlock.proc))
    (object : isObjectPattern component = true) (plain : Plain component) :
    Fits count components component := by
  rcases well with ⟨-, kinds, placed, -, names, caps, reps, repsPlaced, -, messages, capConts, bodies⟩
  simp only [insideLoc_zero_eq] at names caps reps messages capConts bodies
  have self : component ∈ [component] := List.mem_singleton_self _
  refine ⟨componentKind_of_zero (kinds component self), fun at' found => ?_, names component self,
    caps component self, reps component self, repsPlaced component self, fun _ _ _ _ _ isChild => ?_,
    messages component self, capConts component self, bodies component self, ?_, object, plain⟩
  · rcases placed component self at' found with same | ⟨_, below, -⟩
    · rw [liftBVars_zero] at same
      subst same
      rcases herePlaced with rfl | ⟨below, marked⟩
      · exact .inl rfl
      · exact .inr ⟨here, below, rfl, marked⟩
    · exact absurd below (Nat.not_lt_zero _)
  · rw [noChild] at isChild
    cases isChild
  · rwa [List.replicate_succ'] at typed

/-- **A marker fits a block** when it sits at the root or at a marked restriction, places its ambient at a restriction
deeper than where it sits, and its name is a variable apart from the locations. -/
private theorem fits_marker {count : Nat} {components : List Pattern} {parent child name : Pattern}
    (parentPlaced : parent = .bvar count ∨ ∃ index < count, parent = .bvar index ∧ Marked components index)
    (childBelow : ∃ index < count, child = .bvar index)
    (nested : ∀ index child', index < count → child' < count → parent = .bvar index → child = .bvar child' →
      count - index < count - child')
    (nameVariable : isVariable name = true) (nameApart : ¬ insideLoc (· = Pattern.bvar 0) count components name)
    (typed : HasType locatedCalc nameContext (List.replicate (count + 1) nameType) (.apply "LAmb" [parent, child, name])
      (.base locatedBlock.proc))
    (object : isObjectPattern (.apply "LAmb" [parent, child, name]) = true) :
    Fits count components (.apply "LAmb" [parent, child, name]) := by
  obtain ⟨childIndex, childBelow, rfl⟩ := childBelow
  have parentVariable : isVariable parent = true := by
    rcases parentPlaced with rfl | ⟨_, _, rfl, _⟩ <;> rfl
  refine ⟨.marker (by simp [markers]) childBelow, fun at' found => ?_, fun name' found => ?_,
    fun label at' name' continuation same listed => ?_, fun argument at' same => ?_, fun argument same => ?_,
    fun index child' below below' atParent isChild => ?_, fun message found => ?_,
    fun at' message continuation same => ?_, fun label at' binder body same => ?_, ?_, object, ?_⟩
  · rw [placeAt_marker] at found
    cases found
    exact parentPlaced
  · rw [nameOf_marker] at found
    cases found
    exact ⟨nameVariable, nameApart⟩
  · simp only [Pattern.apply.injEq] at same
    rw [← same.1] at listed
    simp [capabilities] at listed
  · simp at same
  · simp at same
  · rw [placeAt_marker] at atParent
    rw [childOf_marker] at isChild
    exact nested index child' below below' (Option.some.inj atParent) (Option.some.inj isChild)
  · rw [messageOf_marker] at found
    cases found
  · simp at same
  · simp at same
  · rwa [List.replicate_succ'] at typed
  · exact plain_apply_iff.mpr ⟨by simp, by simp, fun argument member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact plain_of_isVariable parentVariable
      · exact plain_of_isVariable rfl
      · exact plain_of_isVariable nameVariable⟩

/-- **Components placing distinct ambients place at most one at each restriction.** -/
private theorem unique_of_nodup : ∀ {components : List Pattern}, (components.filterMap childOf).Nodup →
    ∀ index : Nat, (components.filter fun component => childOf component == some (.bvar index)).length ≤ 1
  | [], _, _ => by simp
  | component :: components, nodup, index => by
      cases found : childOf component with
      | none =>
          simp only [List.filterMap_cons, found] at nodup
          simpa [List.filter_cons, found] using unique_of_nodup nodup index
      | some child =>
          simp only [List.filterMap_cons, found, List.nodup_cons] at nodup
          by_cases same : child = .bvar index
          · subst same
            have empty : components.filter (fun other => childOf other == some (.bvar index)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro other member equal
              simp only [beq_iff_eq] at equal
              exact nodup.1 (List.mem_filterMap.mpr ⟨other, member, equal⟩)
            simp [found, empty]
          · simpa [List.filter_cons, found, same] using unique_of_nodup nodup.2 index

/-! ## The worlds of a placement -/

/-- **The worlds inside a placed world**, every depth in preorder, each beside the location of the world it sits in. -/
private def sites : Placed → List (String × Placed)
  | .mk location _ _ worlds => sitesList location worlds
where
  /-- The worlds of a list of placed worlds sitting at `parent`, and the worlds inside them. -/
  sitesList (parent : String) : List Placed → List (String × Placed)
    | [] => []
    | world :: worlds => (parent, world) :: sites world ++ sitesList parent worlds

/-- The located atoms a world brings beside the world it sits in: its marker and its atoms at its location. -/
private def siteLocated : String × Placed → List Pattern
  | (parent, .mk location boundary atoms _) => markerAt parent location boundary ++ atoms.map (locate location)

mutual
private theorem locatedAtoms_sites (parent : String) : ∀ world : Placed,
    locatedAtoms parent world = siteLocated (parent, world) ++ (sites world).flatMap siteLocated
  | .mk location boundary atoms worlds => by
      simp only [locatedAtoms, siteLocated, sites, locatedList_sites location worlds, List.append_assoc]

private theorem locatedList_sites (parent : String) : ∀ worlds : List Placed,
    locatedAtoms.locatedList parent worlds = (sites.sitesList parent worlds).flatMap siteLocated
  | [] => rfl
  | world :: worlds => by
      simp only [locatedAtoms.locatedList, sites.sitesList, locatedAtoms_sites parent world,
        locatedList_sites parent worlds, List.cons_append, List.flatMap_cons, List.flatMap_append, List.append_assoc]
end

mutual
private theorem labels_sites : ∀ world : Placed, world.labels = (sites world).map (·.2.location)
  | .mk location _ _ worlds => by simp only [Placed.labels, sites, labelsList_sites location worlds]

private theorem labelsList_sites (parent : String) : ∀ worlds : List Placed,
    Placed.labels.labelsList worlds = (sites.sitesList parent worlds).map (·.2.location)
  | [] => rfl
  | world :: worlds => by
      simp only [Placed.labels.labelsList, sites.sitesList, labels_sites world, labelsList_sites parent worlds,
        List.cons_append, List.map_cons, List.map_append]
end

mutual
private theorem sites_inner : ∀ world : Placed, ∀ site ∈ sites world, site.2.erase ∈ inner world.erase
  | .mk location _ _ worlds => fun site member => sitesList_inner location worlds site member

private theorem sitesList_inner (parent : String) : ∀ worlds : List Placed,
    ∀ site ∈ sites.sitesList parent worlds, site.2.erase ∈ inner.innerList (Placed.erase.eraseList worlds)
  | [] => fun _ member => by simp [sites.sitesList] at member
  | world :: worlds => fun site member => by
      simp only [sites.sitesList, List.cons_append, List.mem_cons, List.mem_append] at member
      simp only [Placed.erase.eraseList, inner.innerList, List.cons_append, List.mem_cons, List.mem_append]
      rcases member with rfl | inside | inside
      · exact .inl rfl
      · exact .inr (.inl (sites_inner world site inside))
      · exact .inr (.inr (sitesList_inner parent worlds site inside))
end

mutual
/-- Every world inside a placed world sits at its location or at the location of a world listed before it. -/
private theorem sites_parents : ∀ world : Placed, ∀ site ∈ sites world, site.1 = world.location ∨
    ∃ before between after earlier, sites world = before ++ earlier :: (between ++ site :: after) ∧
      earlier.2.location = site.1
  | .mk location _ _ worlds => fun site member => sitesList_parents location worlds site member

private theorem sitesList_parents (parent : String) : ∀ worlds : List Placed,
    ∀ site ∈ sites.sitesList parent worlds, site.1 = parent ∨ ∃ before between after earlier,
      sites.sitesList parent worlds = before ++ earlier :: (between ++ site :: after) ∧ earlier.2.location = site.1
  | [] => fun _ member => by simp [sites.sitesList] at member
  | world :: worlds => fun site member => by
      simp only [sites.sitesList, List.cons_append, List.mem_cons, List.mem_append] at member
      rcases member with rfl | inside | inside
      · exact .inl rfl
      · rcases sites_parents world site inside with same | ⟨before, between, after, earlier, split, located⟩
        · obtain ⟨between, after, split⟩ :=
            List.append_of_mem (List.mem_append_left (sites.sitesList parent worlds) inside)
          exact .inr ⟨[], between, after, (parent, world), by simp [sites.sitesList, split], same.symm⟩
        · exact .inr ⟨(parent, world) :: before, between, after ++ sites.sitesList parent worlds, earlier,
            by simp [sites.sitesList, split], located⟩
      · rcases sitesList_parents parent worlds site inside with same | ⟨before, between, after, earlier, split, located⟩
        · exact .inl same
        · exact .inr ⟨(parent, world) :: (sites world ++ before), between, after, earlier,
            by simp [sites.sitesList, split], located⟩
end

mutual
/-- The atoms and names of a world inside a world are atoms and names of the outer world. -/
private theorem inner_within : ∀ world : World Pattern, ∀ other ∈ inner world,
    (∀ atom ∈ allAtoms other, atom ∈ allAtoms world) ∧ ∀ name ∈ namesOf other, name ∈ namesOf world
  | .mk _ _ worlds => fun other member => by
      have within := innerList_within worlds other member
      exact ⟨fun atom inside => by simp only [allAtoms, List.mem_append]; exact .inr (within.1 atom inside),
        fun name inside => by simp only [namesOf, List.mem_append]; exact .inr (within.2 name inside)⟩

private theorem innerList_within : ∀ worlds : List (World Pattern), ∀ other ∈ inner.innerList worlds,
    (∀ atom ∈ allAtoms other, atom ∈ allAtoms.allAtomsList worlds) ∧
      ∀ name ∈ namesOf other, name ∈ namesOf.namesList worlds
  | [] => fun _ member => by simp [inner.innerList] at member
  | world :: worlds => fun other member => by
      simp only [inner.innerList, List.cons_append, List.mem_cons, List.mem_append] at member
      simp only [allAtoms.allAtomsList, namesOf.namesList, List.mem_append]
      rcases member with rfl | inside | inside
      · exact ⟨fun _ inside => .inl inside, fun _ inside => .inl inside⟩
      · have within := inner_within world other inside
        exact ⟨fun atom inside => .inl (within.1 atom inside), fun name inside => .inl (within.2 name inside)⟩
      · have within := innerList_within worlds other inside
        exact ⟨fun atom inside => .inr (within.1 atom inside), fun name inside => .inr (within.2 name inside)⟩
end

mutual
/-- The free names of an atom of a world are names of the world. -/
theorem names_of_atoms : ∀ world : World Pattern, ∀ atom ∈ allAtoms world, ∀ name ∈ freeVars atom,
    name ∈ namesOf world
  | .mk _ _ worlds => fun atom member name free => by
      simp only [allAtoms, List.mem_append] at member
      simp only [namesOf, List.mem_append, List.mem_flatMap]
      rcases member with inside | inside
      · exact .inl (.inr ⟨atom, inside, free⟩)
      · exact .inr (namesList_of_atoms worlds atom inside name free)

theorem namesList_of_atoms : ∀ worlds : List (World Pattern), ∀ atom ∈ allAtoms.allAtomsList worlds,
    ∀ name ∈ freeVars atom, name ∈ namesOf.namesList worlds
  | [] => fun _ member => by simp [allAtoms.allAtomsList] at member
  | world :: worlds => fun atom member name free => by
      simp only [allAtoms.allAtomsList, List.mem_append] at member
      simp only [namesOf.namesList, List.mem_append]
      rcases member with inside | inside
      · exact .inl (names_of_atoms world atom inside name free)
      · exact .inr (namesList_of_atoms worlds atom inside name free)
end

/-- **What a located atom of a placed world is**: an atom of the world located at the root's location or at the
location of a world inside, or the marker of a world inside, sitting at the root's location or at the location of a
world listed before it, and named by a name of the world. -/
theorem mem_rootLocated {placed : Placed}
    (named : ∀ world ∈ inner placed.erase, ∃ name : String, world.boundary = [.fvar name])
    {located : Pattern} (member : located ∈ rootLocated placed) :
    (∃ location atom, located = locate location atom ∧ (location = placed.location ∨ location ∈ placed.labels) ∧
        atom ∈ allAtoms placed.erase) ∨
      ∃ parent location name, located = .apply "LAmb" [.fvar parent, .fvar location, .fvar name] ∧
        ((parent = placed.location ∧ location ∈ placed.labels) ∨
          ∃ before between after, placed.labels = before ++ parent :: (between ++ location :: after)) ∧
        name ∈ namesOf placed.erase := by
  obtain ⟨root, boundary, atoms, worlds⟩ := placed
  have labelsIs : (Placed.mk root boundary atoms worlds).labels = (sites.sitesList root worlds).map (·.2.location) :=
    labelsList_sites root worlds
  simp only [rootLocated, locatedList_sites root worlds, List.mem_append, List.mem_map, List.mem_flatMap] at member
  rcases member with ⟨atom, inside, rfl⟩ | ⟨⟨parent, location, boundary', atoms', worlds'⟩, siteMember, inSite⟩
  · exact .inl ⟨root, atom, rfl, .inl rfl, by simp [Placed.erase, allAtoms, inside]⟩
  · have innerMember := sitesList_inner root worlds _ siteMember
    have within := inner_within (Placed.erase (.mk root boundary atoms worlds)) _ innerMember
    have locationMember : location ∈ (Placed.mk root boundary atoms worlds).labels := by
      rw [labelsIs]
      exact List.mem_map.mpr ⟨_, siteMember, rfl⟩
    simp only [siteLocated, List.mem_append, List.mem_map] at inSite
    rcases inSite with marker | ⟨atom, inside, rfl⟩
    · obtain ⟨name, boundaryIs⟩ := named _ innerMember
      simp only [Placed.erase, World.boundary] at boundaryIs
      subst boundaryIs
      simp only [markerAt, List.mem_singleton] at marker
      subst marker
      refine .inr ⟨parent, location, name, rfl, ?_, within.2 name (by simp [Placed.erase, namesOf, freeVars])⟩
      rcases sitesList_parents root worlds _ siteMember with same | ⟨before, between, after, earlier, split, located⟩
      · exact .inl ⟨same, locationMember⟩
      · refine .inr ⟨before.map (·.2.location), between.map (·.2.location), after.map (·.2.location), ?_⟩
        rw [labelsIs, split]
        simp only [List.map_append, List.map_cons]
        rw [located]
        rfl
    · exact .inl ⟨location, atom, rfl, .inr locationMember,
        within.1 atom (by simp [Placed.erase, allAtoms, inside])⟩

/-- **Every world inside a placed world is marked** among its located atoms, when every world is named. -/
private theorem marker_of_label {placed : Placed}
    (named : ∀ world ∈ inner placed.erase, ∃ name : String, world.boundary = [.fvar name])
    {location : String} (member : location ∈ placed.labels) :
    ∃ parent name, Pattern.apply "LAmb" [.fvar parent, .fvar location, .fvar name] ∈ rootLocated placed := by
  obtain ⟨root, boundary, atoms, worlds⟩ := placed
  have labelsIs : (Placed.mk root boundary atoms worlds).labels = (sites.sitesList root worlds).map (·.2.location) :=
    labelsList_sites root worlds
  rw [labelsIs, List.mem_map] at member
  obtain ⟨⟨parent, location', boundary', atoms', worlds'⟩, siteMember, rfl⟩ := member
  obtain ⟨name, boundaryIs⟩ := named _ (sitesList_inner root worlds _ siteMember)
  simp only [Placed.erase, World.boundary] at boundaryIs
  subst boundaryIs
  refine ⟨parent, name, ?_⟩
  simp only [rootLocated, locatedList_sites root worlds, List.mem_append, List.mem_flatMap]
  exact .inr ⟨_, siteMember, by simp [siteLocated, markerAt, Placed.location]⟩

private theorem flatMap_sublist_map {α β : Type} {list : List α} {parts : α → List β} {key : α → β}
    (each : ∀ a ∈ list, (parts a).Sublist [key a]) : (list.flatMap parts).Sublist (list.map key) := by
  induction list with
  | nil => simp
  | cons a list ih =>
      simp only [List.flatMap_cons, List.map_cons]
      exact (each a List.mem_cons_self).append (ih fun b member => each b (List.mem_cons_of_mem _ member))

/-- **The ambients the located atoms of a placed world place are among its locations, in their order**, when no
located atom of its atoms places one. -/
private theorem children_sublist {placed : Placed}
    (cold : ∀ location atom, atom ∈ allAtoms placed.erase → childOf (locate location atom) = none) :
    ((rootLocated placed).filterMap childOf).Sublist (placed.labels.map .fvar) := by
  obtain ⟨root, boundary, atoms, worlds⟩ := placed
  have rootCold : (atoms.map (locate root)).filterMap childOf = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro located member
    obtain ⟨atom, atomMember, rfl⟩ := List.mem_map.mp member
    exact cold root atom (by simp [Placed.erase, allAtoms, atomMember])
  rw [rootLocated, locatedList_sites root worlds, List.filterMap_append, rootCold, List.nil_append,
    List.filterMap_flatMap, labels_sites, sites, List.map_map]
  refine flatMap_sublist_map ?_
  rintro ⟨parent, location, boundary', atoms', worlds'⟩ siteMember
  have within := inner_within (Placed.erase (.mk root boundary atoms worlds)) _
    (sitesList_inner root worlds _ siteMember)
  have atomsCold : (atoms'.map (locate location)).filterMap childOf = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro located member
    obtain ⟨atom, atomMember, rfl⟩ := List.mem_map.mp member
    exact cold location atom (within.1 atom (by simp [Placed.erase, allAtoms, atomMember]))
  simp only [siteLocated, List.filterMap_append, atomsCold, List.append_nil]
  match boundary' with
  | [] => simp [markerAt]
  | [_] => simp [markerAt, childOf, markers, Placed.location]
  | _ :: _ :: _ => simp [markerAt]

/-! ## The block of the located atoms -/

/-- **An atom heating does not take apart, located at a location of the block, fits the block**: with the names closed
it is the atom with the names closed, located at the location's variable, whose block is well-located there. -/
private theorem fits_located {root : String} {names locations : List String} {components : List Pattern}
    (closeRoot : closeNamesAt 0 (root :: (names ++ locations)) (.fvar root) = .bvar (names ++ locations).length)
    (locationsMarked : ∀ location ∈ locations, ∃ index < locations.length,
      closeNamesAt 0 (root :: (names ++ locations)) (.fvar location) = .bvar index ∧ Marked components index)
    (unmarked : ∀ index, locations.length ≤ index → index < (names ++ locations).length → ¬ Marked components index)
    {location : String} (placedAt : location = root ∨ location ∈ locations)
    {process : Pattern} (typed : HasType ambientCoreCalc nameContext [] process procType)
    (object : isObjectPattern process = true) (notRep : "ARep" ∉ labels process) (cold : ¬ Heatable process)
    (apart : ∀ name ∈ root :: locations, name ∉ freeVars process) :
    Fits (names ++ locations).length components
      (closeNamesAt 0 (root :: (names ++ locations)) (locate location process)) := by
  -- the process with the names closed, under the locations
  have closedProcess : closeNamesAt 0 (root :: (names ++ locations)) process =
      rename (shiftAbove 0 locations.length) (closeNamesAt 0 names process) := by
    rw [← liftBVars_eq_rename, liftBVars_closeNamesAt,
      liftBVars_eq_self_of_isWellScopedAt (cutoff := 0) typed.isWellScopedAt,
      ← List.cons_append, closeNamesAt_append,
      closeNamesAt_of_not_mem fun name member => apart name (List.mem_cons_of_mem _ member), Nat.zero_add]
    simp only [closeNamesAt]
    exact closeFVar_of_not_mem root _ _ fun inside =>
      apart root List.mem_cons_self (mem_freeVars_of_closeNamesAt inside)
  -- the location's variable
  obtain ⟨here, hereIs, herePlaced⟩ : ∃ here,
      closeNamesAt 0 (root :: (names ++ locations)) (.fvar location) = .bvar here ∧
        (here = (names ++ locations).length ∨ here < (names ++ locations).length ∧ Marked components here) := by
    rcases placedAt with rfl | inside
    · exact ⟨_, closeRoot, .inl rfl⟩
    · obtain ⟨index, below, same, marked⟩ := locationsMarked location inside
      exact ⟨index, same, .inr ⟨by simp only [List.length_append]; omega, marked⟩⟩
  have component : closeNamesAt 0 (root :: (names ++ locations)) (locate location process) =
      encode (shiftAbove 0 locations.length) (.bvar here) (closeNamesAt 0 names process) := by
    rw [locate, closeNamesAt_encode (relabel := id) (fun _ _ _ => rfl), hereIs, closedProcess,
      encode_rename _ (Nat.lt_succ_self (size (closeNamesAt 0 names process)))]
    rfl
  -- one component, placing no ambient
  obtain ⟨label, first, second, rest, notMarker, shape⟩ := encode_cold typed object notRep cold id (.fvar location)
  have atomIs : decompose locatedBlock (closeNamesAt 0 (root :: (names ++ locations)) (locate location process)) =
      Prenex.atom (closeNamesAt 0 (root :: (names ++ locations)) (locate location process)) := by
    rw [locate, shape, closeNamesAt_apply, List.map_cons, List.map_cons]
    exact decompose_long locatedBlock label _ _ _
  have noChild : childOf (closeNamesAt 0 (root :: (names ++ locations)) (locate location process)) = none := by
    rw [childOf_closeNamesAt, locate, shape, childOf_long notMarker]
    rfl
  -- the located block of the process
  have locVariables : LocVariables (insideLoc (· = Pattern.bvar 0) (names ++ locations).length components) := by
    intro pattern holds
    cases pattern with
    | bvar _ => rfl
    | fvar _ => rfl
    | _ => exact (holds : False).elim
  have read := decompose_encode nameContext_names (count := names.length)
    (count' := (names ++ locations).length + 1) (relabel := shiftAbove 0 locations.length) (here := here)
    (isLoc := insideLoc (· = Pattern.bvar 0) (names ++ locations).length components)
    (fun index below => by rw [shiftAbove, ite_eq_right (Nat.not_lt_zero _), List.length_append]; omega)
    (by rcases herePlaced with same | ⟨below, -⟩ <;> omega)
    locVariables
    (by
      rcases herePlaced with same | ⟨below, marked⟩
      · subst same
        simp [insideLoc]
      · rw [insideLoc, ite_eq_left below]
        exact marked)
    (fun index below isLoc => by
      have bound : index + locations.length < (names ++ locations).length := by
        simp only [List.length_append]; omega
      rw [shiftAbove, ite_eq_right (Nat.not_lt_zero _), insideLoc, ite_eq_left bound] at isLoc
      exact unmarked _ (Nat.le_add_left _ _) bound isLoc)
    (fun name => by simp [insideLoc])
    (closeNamesAt_typed typed (fun _ => rfl) names)
    ((isObject_closeNamesAt 0 names process).trans object)
    (by rw [labels_closeNamesAt]; exact notRep)
  rw [← component, atomIs] at read
  obtain ⟨⟨well, members, -⟩, plainObject⟩ := read
  obtain ⟨object', plain⟩ := plainObject _ (List.mem_singleton_self _)
  exact fits_single well herePlaced noChild (members _ (List.mem_singleton_self _)) object' plain

/-- **Located atoms read back at the root over names and locations**: each the located form of an atom heating does not
take apart, at the root's location or at a location, or the marker of a location, sitting at the root's location or at
a location earlier in the order, named apart from the locations; every location marked, the marked locations in their
order. -/
private theorem reads_of_located {root : String} {names locations : List String} {atoms : List Pattern}
    (nodup : (root :: (names ++ locations)).Nodup)
    (kinds : ∀ atom ∈ atoms,
      (∃ location process, atom = locate location process ∧ (location = root ∨ location ∈ locations) ∧
          HasType ambientCoreCalc nameContext [] process procType ∧ isObjectPattern process = true ∧
          "ARep" ∉ labels process ∧ ¬ Heatable process ∧ ∀ name ∈ root :: locations, name ∉ freeVars process) ∨
        ∃ parent location name, atom = .apply "LAmb" [.fvar parent, .fvar location, .fvar name] ∧
          ((parent = root ∧ location ∈ locations) ∨
            ∃ before between after, locations = before ++ parent :: (between ++ location :: after)) ∧
          name ∉ root :: locations)
    (marked : ∀ location ∈ locations, ∃ parent name,
      Pattern.apply "LAmb" [.fvar parent, .fvar location, .fvar name] ∈ atoms)
    (children : (atoms.filterMap childOf).Sublist (locations.map .fvar)) :
    Reads root (names ++ locations) atoms ∧
      (∀ component ∈ (blockOf root (names ++ locations) atoms).components, Plain component) ∧
      blockOf root (names ++ locations) atoms =
        ⟨(names ++ locations).length, atoms.map (closeNamesAt 0 (root :: (names ++ locations)))⟩ ∧
      ∀ component ∈ atoms.map (closeNamesAt 0 (root :: (names ++ locations))),
        decompose locatedBlock component = Prenex.atom component := by
  obtain ⟨components, componentsIs⟩ : ∃ components,
      components = atoms.map (closeNamesAt 0 (root :: (names ++ locations))) := ⟨_, rfl⟩
  -- the variables of the root and of the locations
  have closeRoot : closeNamesAt 0 (root :: (names ++ locations)) (.fvar root) = .bvar (names ++ locations).length := by
    simpa using closeNamesAt_fvar_split 0 [] (List.nodup_cons.mp nodup).1
  have closeSplit : ∀ {before after : List String} {location : String}, locations = before ++ location :: after →
      closeNamesAt 0 (root :: (names ++ locations)) (.fvar location) = .bvar after.length := by
    intro before after location split
    have distinct := (List.nodup_cons.mp nodup).2.of_append_right
    rw [split] at distinct
    have closed := closeNamesAt_fvar_split 0 (root :: (names ++ before))
      (List.nodup_cons.mp distinct.of_append_right).1
    rw [split]
    simpa using closed
  have locationsMarked : ∀ location ∈ locations, ∃ index < locations.length,
      closeNamesAt 0 (root :: (names ++ locations)) (.fvar location) = .bvar index ∧ Marked components index := by
    intro location member
    obtain ⟨before, after, split⟩ := List.append_of_mem member
    refine ⟨after.length, by rw [split, List.length_append, List.length_cons]; omega, closeSplit split, ?_⟩
    obtain ⟨parent, name, markerMember⟩ := marked location member
    refine ⟨_, componentsIs ▸ List.mem_map_of_mem markerMember, ?_⟩
    rw [closeNamesAt_apply]
    simp only [List.map_cons, List.map_nil, childOf_marker, closeSplit split]
  -- the marked restrictions are the locations
  have markedOf : ∀ index, Marked components index → ∃ location ∈ locations,
      closeNamesAt 0 (root :: (names ++ locations)) (.fvar location) = .bvar index := by
    rintro index ⟨component, member, isChild⟩
    rw [componentsIs] at member
    obtain ⟨atom, atomMember, rfl⟩ := List.mem_map.mp member
    rw [childOf_closeNamesAt] at isChild
    obtain ⟨child, childIs, same⟩ := Option.map_eq_some_iff.mp isChild
    rcases kinds atom atomMember with ⟨location, process, rfl, -, typed, object, notRep, cold, -⟩ |
      ⟨parent, location, name, rfl, family, -⟩
    · obtain ⟨label, first, second, rest, notMarker, shape⟩ := encode_cold typed object notRep cold id (.fvar location)
      rw [locate, shape, childOf_long notMarker] at childIs
      cases childIs
    · rw [childOf_marker] at childIs
      cases childIs
      refine ⟨location, ?_, same⟩
      rcases family with ⟨-, inside⟩ | ⟨before, between, after, split⟩
      · exact inside
      · rw [split]; simp
  have unmarked : ∀ index, locations.length ≤ index → index < (names ++ locations).length →
      ¬ Marked components index := by
    intro index low _ isMarked
    obtain ⟨location, member, same⟩ := markedOf index isMarked
    obtain ⟨other, below, same', -⟩ := locationsMarked location member
    have equal := Pattern.bvar.inj (same.symm.trans same')
    omega
  have apartName : ∀ name, name ∉ root :: locations →
      ¬ insideLoc (· = Pattern.bvar 0) (names ++ locations).length components
        (closeNamesAt 0 (root :: (names ++ locations)) (.fvar name)) := by
    intro name outside
    rcases closeNamesAt_fvar 0 (root :: (names ++ locations)) name with ⟨-, same⟩ | ⟨index, below, same⟩
    · rw [same]
      simp [insideLoc]
    · rw [same, Nat.zero_add, insideLoc]
      split_ifs with inside
      · intro isMarked
        obtain ⟨location, member, same'⟩ := markedOf index isMarked
        have equal := closeNamesAt_fvar_injective 0 nodup (same'.trans (by rw [same, Nat.zero_add]))
        subst equal
        exact outside (List.mem_cons_of_mem _ member)
      · intro _
        have rootIndex : index = (names ++ locations).length := by
          simp only [List.length_cons] at below
          omega
        have equal := closeNamesAt_fvar_injective 0 nodup (same.trans (by rw [Nat.zero_add, rootIndex, closeRoot]))
        subst equal
        exact outside List.mem_cons_self
  -- every component fits
  have fits : ∀ component ∈ components, Fits (names ++ locations).length components component := by
    intro component member
    rw [componentsIs] at member
    obtain ⟨atom, atomMember, rfl⟩ := List.mem_map.mp member
    rcases kinds atom atomMember with ⟨location, process, rfl, placedAt, typed, object, notRep, cold, apart⟩ |
      ⟨parent, location, name, rfl, family, outside⟩
    · exact fits_located closeRoot locationsMarked unmarked placedAt typed object notRep cold apart
    · have locationMember : location ∈ locations := by
        rcases family with ⟨-, inside⟩ | ⟨before, between, after, split⟩
        · exact inside
        · rw [split]; simp
      obtain ⟨childIndex, childBelow, childIs, -⟩ := locationsMarked location locationMember
      have typed := closeNamesAt_typed
        (marker_typed (free := nameContext) (bound := []) (.fvar rfl) (.fvar rfl) (.fvar rfl) :
          HasType locatedCalc nameContext [] (.apply "LAmb" [.fvar parent, .fvar location, .fvar name]) procType)
        (fun _ => rfl) (root :: (names ++ locations))
      have object := isObject_closeNamesAt 0 (root :: (names ++ locations))
        (.apply "LAmb" [.fvar parent, .fvar location, .fvar name])
      rw [closeNamesAt_apply] at typed object ⊢
      simp only [List.map_cons, List.map_nil, List.length_cons] at typed object ⊢
      refine fits_marker ?_ ⟨childIndex, by simp only [List.length_append]; omega, childIs⟩ ?_
        (isVariable_closeNamesAt 0 name _) (apartName name outside) typed (object.trans rfl)
      · rcases family with ⟨rfl, -⟩ | ⟨before, between, after, split⟩
        · exact .inl closeRoot
        · obtain ⟨index, below, same, isMarked⟩ := locationsMarked parent (by rw [split]; simp)
          exact .inr ⟨index, by simp only [List.length_append]; omega, same, isMarked⟩
      · intro index child' below _ atParent isChild
        rcases family with ⟨rfl, -⟩ | ⟨before, between, after, split⟩
        · rw [closeRoot] at atParent
          have equal := Pattern.bvar.inj atParent
          omega
        · rw [closeSplit split] at atParent
          rw [closeSplit (before := before ++ parent :: between) (after := after) (by rw [split]; simp)] at isChild
          have parentIndex := Pattern.bvar.inj atParent
          have childIndex' := Pattern.bvar.inj isChild
          simp only [List.length_append, List.length_cons] at parentIndex
          omega
  -- no two components place an ambient at one restriction
  have unique : ∀ index, (components.filter fun component => childOf component == some (.bvar index)).length ≤ 1 := by
    apply unique_of_nodup
    rw [componentsIs, List.filterMap_map]
    have mapped : atoms.filterMap (childOf ∘ closeNamesAt 0 (root :: (names ++ locations))) =
        (atoms.filterMap childOf).map (closeNamesAt 0 (root :: (names ++ locations))) := by
      rw [List.map_filterMap]
      exact List.filterMap_congr fun atom _ => childOf_closeNamesAt 0 atom _
    rw [mapped]
    have locationsNodup : (locations.map Pattern.fvar).Nodup :=
      ((List.nodup_cons.mp nodup).2.of_append_right).map fun _ _ same => Pattern.fvar.inj same
    refine List.Nodup.map_on ?_ (locationsNodup.sublist children)
    intro first firstMember second secondMember same
    obtain ⟨first, -, rfl⟩ := List.mem_map.mp (children.subset firstMember)
    obtain ⟨second, -, rfl⟩ := List.mem_map.mp (children.subset secondMember)
    rw [closeNamesAt_fvar_injective 0 nodup same]
  -- the block
  have decomposed : ∀ component ∈ components, decompose locatedBlock component = Prenex.atom component := by
    intro component member
    rw [componentsIs] at member
    obtain ⟨atom, atomMember, rfl⟩ := List.mem_map.mp member
    rcases kinds atom atomMember with ⟨location, process, rfl, -, typed, object, notRep, cold, -⟩ |
      ⟨parent, location, name, rfl, -, -⟩
    · obtain ⟨label, first, second, rest, -, shape⟩ := encode_cold typed object notRep cold id (.fvar location)
      rw [locate, shape, closeNamesAt_apply, List.map_cons, List.map_cons]
      exact decompose_long locatedBlock label _ _ _
    · rw [closeNamesAt_apply, List.map_cons, List.map_cons]
      exact decompose_long locatedBlock "LAmb" _ _ _
  have block : blockOf root (names ++ locations) atoms = ⟨(names ++ locations).length, components⟩ := by
    rw [blockOf, ← componentsIs, decomposeList_atoms decomposed]
    simp only [Prenex.restrictOuter, Nat.zero_add]
  refine ⟨⟨fun atom member => ?_, block ▸ facts_of_fits fits unique⟩, fun component member => ?_, by
    rw [block, componentsIs], componentsIs ▸ decomposed⟩
  · rcases kinds atom member with ⟨location, process, rfl, -, typed, object, -, -, -⟩ |
      ⟨parent, location, name, rfl, -, -⟩
    · exact closed_of_typed (encode_typed nameContext_names (size process + 1) (count := 0) (count' := 0)
        (Nat.lt_succ_self _) (fun _ below => absurd below (Nat.not_lt_zero _)) (.fvar rfl) rfl typed object)
    · exact closed_of_typed (marker_typed (free := nameContext) (bound := []) (.fvar rfl) (.fvar rfl) (.fvar rfl))
  · rw [block] at member
    exact (fits component member).plain

/-- **The named block of a heated sound state is a block at the root.** Under a placement of a sound state no atom of
which heating takes apart, the located atoms have no free variable, and with the root's location, the names and the
worlds' locations closed, their block has the facts of a block at the root: well-located at the root, its components
typed in the context of its restrictions and the root, and object patterns. Its components are plain, and they are
the located atoms with the names closed, one component each and each its own block, under one restriction per name
and location. -/
theorem namedBlock_reads {publicNames : Finset String} {σ : State} (sound : Sound publicNames σ) (heated : Heated σ)
    {names : List String} {placed : Placed} (placement : Placement names σ.1 placed) :
    Reads placed.location (names ++ placed.labels) (rootLocated placed) ∧
      (∀ component ∈ (namedBlock names placed).components, Plain component) ∧
      namedBlock names placed = ⟨(names ++ placed.labels).length,
        (rootLocated placed).map (closeNamesAt 0 (placed.location :: (names ++ placed.labels)))⟩ ∧
      ∀ component ∈ (rootLocated placed).map (closeNamesAt 0 (placed.location :: (names ++ placed.labels))),
        decompose locatedBlock component = Prenex.atom component := by
  obtain ⟨world, issuedNames⟩ := σ
  obtain ⟨places, apart, fresh⟩ := placement
  subst places
  have apart' : (placed.location :: (placed.labels ++ names)).Nodup := apart
  have nodup : (placed.location :: (names ++ placed.labels)).Nodup :=
    ((List.perm_append_comm (l₁ := placed.labels) (l₂ := names)).cons placed.location).nodup_iff.mp apart'
  have cold : ∀ location atom, atom ∈ allAtoms placed.erase → childOf (locate location atom) = none := by
    intro location atom member
    obtain ⟨label, first, second, rest, notMarker, shape⟩ :=
      encode_cold (sound.typed atom member).1 (sound.typed atom member).2 (sound.plain atom member)
        (heated atom member) id (.fvar location)
    rw [locate, shape, childOf_long notMarker]
  refine reads_of_located nodup (fun atom member => ?_) (fun location member => marker_of_label sound.named member)
    (children_sublist cold)
  rcases mem_rootLocated sound.named member with ⟨location, process, rfl, placedAt, inside⟩ |
    ⟨parent, location, name, rfl, family, known⟩
  · exact .inl ⟨location, process, rfl, placedAt, (sound.typed process inside).1, (sound.typed process inside).2,
      sound.plain process inside, heated process inside,
      fun name listed free => fresh name listed (names_of_atoms _ process inside name free)⟩
  · exact .inr ⟨parent, location, name, rfl, family, fun listed => fresh name listed known⟩

#print axioms namedBlock_reads

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
