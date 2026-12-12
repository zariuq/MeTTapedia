module

public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingSettle

/-!
# Well-located blocks

The located form of an ambient process at a place is a block rooted there, shaped like a tree of ambients
(`WellLocated`):

- every component is a marker, a capability, a prefix by a capability term, an input, an output or a replication;
- every component sits at the place or at one of the block's **locations**, the restrictions some marker places an
  ambient at, and every location has one marker;
- a name position holds a variable that is no location, and a message's variables are no locations: places and
  names never mix;
- a capability's continuation, a prefix's continuation and a replication's argument are well-located blocks at the
  component's place, and an input's body is one at that place under the input's binder (`underName`).

Locations outside a block are given (`isLoc`); inside, a restriction is a location when a marker places an ambient at it
(`insideLoc`).

## References
- L. Cardelli & A. D. Gordon (2000), *Mobile Ambients*, Theoretical Computer Science 240(1), 177–213
  (ambient tree hierarchy, capability/communication structure, and restriction scope).
- L. Cardelli & A. D. Gordon (1999), *Types for Mobile Ambients*, POPL '99, 79–92
  (well-formedness separation between ambient locations, names, and capability messages).
- M. Fiore, G. Plotkin & D. Turi (1999), *Abstract Syntax and Variable Binding*, LICS '99, 193–202
  (functoriality of de Bruijn renaming and scope weakening over prenex restriction blocks).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex decompose)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedBlock)

/-- Whether a restriction of a block is a location: some marker places an ambient at it. -/
def Marked (components : List Pattern) (index : Nat) : Prop :=
  ∃ component ∈ components, childOf component = some (.bvar index)

/-- **How locations are read inside a block**: one of its restrictions when it is marked, an outer variable as
outside. -/
def insideLoc (isLoc : Pattern → Prop) (count : Nat) (components : List Pattern) : Pattern → Prop
  | .bvar index => if index < count then Marked components index else isLoc (.bvar (index - count))
  | .fvar name => isLoc (.fvar name)
  | _ => False

/-- Locations under one more binder that is a name. -/
def underName (isLoc : Pattern → Prop) : Pattern → Prop
  | .bvar 0 => False
  | .bvar (index + 1) => isLoc (.bvar index)
  | .fvar name => isLoc (.fvar name)
  | _ => False

/-- The kinds of a block's components: markers of a variable location, opened or not, capabilities, prefixes by a
capability term, inputs over an abstraction, outputs, replications. -/
inductive ComponentKind (count : Nat) : Pattern → Prop
  | marker {label : String} {parent name : Pattern} {index : Nat} : label ∈ markers → index < count →
      ComponentKind count (.apply label [parent, .bvar index, name])
  | capability {label : String} {place name continuation : Pattern} : label ∈ capabilities →
      ComponentKind count (.apply label [place, name, continuation])
  | replication {argument : Pattern} : ComponentKind count (.apply "LRep" [argument])
  | cap {place message continuation : Pattern} : ComponentKind count (.apply "LCap" [place, message, continuation])
  | input {label : String} {place : Pattern} {binder : Option String} {body : Pattern} : label ∈ inputs →
      ComponentKind count (.apply label [place, .lambda binder body])
  | output {label : String} {place message : Pattern} : label ∈ outputs →
      ComponentKind count (.apply label [place, message])

/-- The name a component holds: a marker's ambient name, a capability's name. -/
def nameOf : Pattern → Option Pattern
  | .apply label [_, second, third] =>
      if label ∈ markers then some third else if label ∈ capabilities then some second else none
  | _ => none

/-- The message a component holds: a prefix's capability term, an output's message. -/
def messageOf : Pattern → Option Pattern
  | .apply label [_, second, _] => if label = "LCap" then some second else none
  | .apply label [_, second] => if label ∈ outputs then some second else none
  | _ => none

/-- The variables of a message. -/
def messageVariables : Pattern → List Pattern
  | .bvar index => [.bvar index]
  | .fvar name => [.fvar name]
  | .apply _ [name] => messageVariables name
  | .apply _ [first, second] => messageVariables first ++ messageVariables second
  | _ => []

/-- **The locations of a block nest**: a depth on its restrictions grows from the place of every marker sitting at a
restriction to the restriction it places its ambient at, so no ambient sits inside itself. -/
def Nested (count : Nat) (components : List Pattern) : Prop :=
  ∃ depth : Nat → Nat, ∀ component ∈ components, ∀ index child, index < count → child < count →
    placeAt component = some (.bvar index) → childOf component = some (.bvar child) → depth index < depth child

/-- **A well-located block at a place.** -/
inductive WellLocated : (Pattern → Prop) → Pattern → Prenex → Prop
  | intro {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern} :
      isLoc place →
      (∀ component ∈ components, ComponentKind count component) →
      (∀ component ∈ components, ∀ at', placeAt component = some at' →
        at' = liftBVars 0 count place ∨ ∃ index < count, at' = .bvar index ∧ Marked components index) →
      (∀ index, (components.filter fun component => childOf component == some (.bvar index)).length ≤ 1) →
      (∀ component ∈ components, ∀ name, nameOf component = some name →
        isVariable name = true ∧ ¬ insideLoc isLoc count components name) →
      (∀ component ∈ components, ∀ label at' name continuation, component = .apply label [at', name, continuation] →
        label ∈ capabilities → WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock continuation)) →
      (∀ component ∈ components, ∀ argument at', component = .apply "LRep" [argument] → placeAt component = some at' →
        WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock argument)) →
      (∀ component ∈ components, ∀ argument, component = .apply "LRep" [argument] → (placeAt component).isSome = true) →
      Nested count components →
      (∀ component ∈ components, ∀ message, messageOf component = some message →
        isMessage message = true ∧ ∀ name ∈ messageVariables message, ¬ insideLoc isLoc count components name) →
      (∀ component ∈ components, ∀ at' message continuation, component = .apply "LCap" [at', message, continuation] →
        WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock continuation)) →
      (∀ component ∈ components, ∀ label at' binder body, component = .apply label [at', .lambda binder body] →
        label ∈ inputs →
        WellLocated (underName (insideLoc isLoc count components)) (liftBVars 0 1 at') (decompose locatedBlock body)) →
      WellLocated isLoc place ⟨count, components⟩

namespace WellLocated

variable {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex}

theorem placeIsLoc : WellLocated isLoc place form → isLoc place
  | .intro h _ _ _ _ _ _ _ _ _ _ _ => h

theorem kinds : WellLocated isLoc place form → ∀ component ∈ form.components, ComponentKind form.count component
  | .intro _ h _ _ _ _ _ _ _ _ _ _ => h

theorem placed : WellLocated isLoc place form → ∀ component ∈ form.components, ∀ at', placeAt component = some at' →
    at' = liftBVars 0 form.count place ∨ ∃ index < form.count, at' = .bvar index ∧ Marked form.components index
  | .intro _ _ h _ _ _ _ _ _ _ _ _ => h

theorem unique : WellLocated isLoc place form → ∀ index,
    (form.components.filter fun component => childOf component == some (.bvar index)).length ≤ 1
  | .intro _ _ _ h _ _ _ _ _ _ _ _ => h

theorem names : WellLocated isLoc place form → ∀ component ∈ form.components, ∀ name,
    nameOf component = some name → isVariable name = true ∧ ¬ insideLoc isLoc form.count form.components name
  | .intro _ _ _ _ h _ _ _ _ _ _ _ => h

theorem repsPlaced : WellLocated isLoc place form → ∀ component ∈ form.components, ∀ argument,
    component = .apply "LRep" [argument] → (placeAt component).isSome = true
  | .intro _ _ _ _ _ _ _ h _ _ _ _ => h

theorem nested : WellLocated isLoc place form → Nested form.count form.components
  | .intro _ _ _ _ _ _ _ _ h _ _ _ => h

theorem messages : WellLocated isLoc place form → ∀ component ∈ form.components, ∀ message,
    messageOf component = some message → isMessage message = true ∧
      ∀ name ∈ messageVariables message, ¬ insideLoc isLoc form.count form.components name
  | .intro _ _ _ _ _ _ _ _ _ h _ _ => h

theorem capConts : WellLocated isLoc place form → ∀ component ∈ form.components, ∀ at' message continuation,
    component = .apply "LCap" [at', message, continuation] →
    WellLocated (insideLoc isLoc form.count form.components) at' (decompose locatedBlock continuation)
  | .intro _ _ _ _ _ _ _ _ _ _ h _ => h

theorem bodies : WellLocated isLoc place form → ∀ component ∈ form.components, ∀ label at' binder body,
    component = .apply label [at', .lambda binder body] → label ∈ inputs →
    WellLocated (underName (insideLoc isLoc form.count form.components)) (liftBVars 0 1 at')
      (decompose locatedBlock body)
  | .intro _ _ _ _ _ _ _ _ _ _ _ h => h

/-- **A well-located block is rooted at its place.** -/
theorem rooted (well : WellLocated isLoc place form) : Rooted place form := by
  refine ⟨fun component member at' found => ?_, fun component member child isChild => ?_⟩
  · rcases well.placed component member at' found with same | ⟨index, below, same, -⟩
    · exact .inl same
    · exact .inr ⟨index, below, same⟩
  · cases well.kinds component member with
    | marker isMarker below => simp [childOf, isMarker] at isChild; exact ⟨_, below, isChild.symm⟩
    | capability listed =>
        simp only [childOf] at isChild
        split_ifs at isChild with isMarker
        exact absurd listed (not_capability_of_marker isMarker)
    | _ => simp [childOf, markers] at isChild

end WellLocated

/-! ## Renaming a well-located block -/

open Mettapedia.OSLF.MeTTaIL.CanonicalBags (liftIndex)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (rename rename_bvar rename_fvar rename_apply rename_lambda
  rename_multiLambda rename_subst rename_collection rename_comp rename_id liftBVars_eq_rename shiftAbove
  decompose_renameOuter rename_injective liftIndex_injective)

/-- Locations are read only off variables. -/
def LocVariables (isLoc : Pattern → Prop) : Prop := ∀ pattern, isLoc pattern → isVariable pattern = true

private theorem rename_eq_apply {relabel : Nat → Nat} {pattern : Pattern} {label : String} {arguments : List Pattern}
    (same : rename relabel pattern = .apply label arguments) :
    ∃ original, pattern = .apply label original ∧ original.map (rename relabel) = arguments := by
  cases pattern with
  | apply l args =>
      simp only [rename_apply, Pattern.apply.injEq] at same
      exact ⟨args, by rw [same.1], same.2⟩
  | _ => simp [rename_bvar, rename_fvar, rename_lambda, rename_multiLambda, rename_subst, rename_collection] at same

private theorem rename_eq_lambda {relabel : Nat → Nat} {pattern : Pattern} {binder : Option String} {body : Pattern}
    (same : rename relabel pattern = .lambda binder body) :
    ∃ originalBody, pattern = .lambda binder originalBody ∧ rename (liftIndex 1 relabel) originalBody = body := by
  cases pattern with
  | lambda b bd =>
      simp only [rename_lambda, Pattern.lambda.injEq] at same
      exact ⟨bd, by rw [same.1], same.2⟩
  | _ => simp [rename_bvar, rename_fvar, rename_apply, rename_multiLambda, rename_subst, rename_collection] at same

private theorem rename_eq_apply3 {relabel : Nat → Nat} {pattern : Pattern} {label : String} {a b c : Pattern}
    (same : rename relabel pattern = .apply label [a, b, c]) :
    ∃ a' b' c', pattern = .apply label [a', b', c'] ∧
      rename relabel a' = a ∧ rename relabel b' = b ∧ rename relabel c' = c := by
  obtain ⟨args, rfl, hmap⟩ := rename_eq_apply same
  match args, hmap with
  | [a', b', c'], h =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      exact ⟨a', b', c', rfl, h.1, h.2.1, h.2.2⟩

private theorem rename_eq_apply1 {relabel : Nat → Nat} {pattern : Pattern} {label : String} {a : Pattern}
    (same : rename relabel pattern = .apply label [a]) :
    ∃ a', pattern = .apply label [a'] ∧ rename relabel a' = a := by
  obtain ⟨args, rfl, hmap⟩ := rename_eq_apply same
  match args, hmap with
  | [a'], h =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      exact ⟨a', rfl, h⟩

private theorem rename_eq_apply_lambda {relabel : Nat → Nat} {pattern : Pattern} {label : String}
    {at' : Pattern} {binder : Option String} {body : Pattern}
    (same : rename relabel pattern = .apply label [at', .lambda binder body]) :
    ∃ at₀ body₀, pattern = .apply label [at₀, .lambda binder body₀] ∧
      rename relabel at₀ = at' ∧ rename (liftIndex 1 relabel) body₀ = body := by
  obtain ⟨args, rfl, hmap⟩ := rename_eq_apply same
  match args, hmap with
  | [at₀, second], h =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      obtain ⟨body₀, rfl, hbody⟩ := rename_eq_lambda h.2
      exact ⟨at₀, body₀, rfl, h.1, hbody⟩
  | _ :: _ :: _ :: _, h => simp at h

private theorem map_rename_id (components : List Pattern) : components.map (rename id) = components := by
  simpa using List.map_congr_left (l := components) (f := rename id) (g := id) fun c _ => rename_id c

theorem nameOf_rename (relabel : Nat → Nat) (component : Pattern) :
    nameOf (rename relabel component) = (nameOf component).map (rename relabel) := by
  cases component with
  | apply label arguments =>
      match arguments with
      | [_, _, _] => simp only [rename_apply, List.map_cons, List.map_nil, nameOf]; split_ifs <;> rfl
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [rename_apply, nameOf]
  | _ => simp [rename_bvar, rename_fvar, rename_lambda, rename_multiLambda, rename_subst, rename_collection, nameOf]

theorem rename_eq_bvar {relabel : Nat → Nat} {pattern : Pattern} {index : Nat}
    (same : rename relabel pattern = .bvar index) : ∃ original, pattern = .bvar original ∧ relabel original = index := by
  cases pattern with
  | bvar original => simp only [rename_bvar, Pattern.bvar.injEq] at same; exact ⟨original, rfl, same⟩
  | _ => simp [rename_fvar, rename_apply, rename_lambda, rename_multiLambda, rename_subst, rename_collection] at same

theorem liftIndex_below {count index target : Nat} {relabel : Nat → Nat}
    (same : liftIndex count relabel index = target) (below : target < count) : index = target := by
  simp only [liftIndex] at same
  split_ifs at same with small
  · exact same
  · omega

theorem marked_rename {count : Nat} {relabel : Nat → Nat} {components : List Pattern} {index : Nat}
    (below : index < count) :
    Marked (components.map (rename (liftIndex count relabel))) index ↔ Marked components index := by
  constructor
  · rintro ⟨component, member, isChild⟩
    obtain ⟨original, inComponents, rfl⟩ := List.mem_map.mp member
    rw [childOf_rename] at isChild
    obtain ⟨child, found, hchild⟩ := Option.map_eq_some_iff.mp isChild
    obtain ⟨other, rfl, hmoved⟩ := rename_eq_bvar hchild
    rw [liftIndex_below hmoved below] at found
    exact ⟨original, inComponents, found⟩
  · rintro ⟨component, member, isChild⟩
    refine ⟨rename (liftIndex count relabel) component, List.mem_map.mpr ⟨component, member, rfl⟩, ?_⟩
    simp [childOf_rename, isChild, rename_bvar, liftIndex, below]

theorem insideLoc_locVariables (isLoc : Pattern → Prop) (count : Nat) (components : List Pattern) :
    LocVariables (insideLoc isLoc count components) := by
  intro pattern isLocation
  cases pattern <;> simp_all [insideLoc, isVariable]

/-- Locations inside a renamed block are the renamed locations. -/
theorem insideLoc_rename {relabel : Nat → Nat} {isLoc isLoc' : Pattern → Prop}
    (compat : ∀ pattern, isVariable pattern = true → (isLoc' (rename relabel pattern) ↔ isLoc pattern))
    (count : Nat) (components : List Pattern) (pattern : Pattern) (isVar : isVariable pattern = true) :
    insideLoc isLoc' count (components.map (rename (liftIndex count relabel)))
        (rename (liftIndex count relabel) pattern) ↔ insideLoc isLoc count components pattern := by
  cases pattern with
  | bvar index =>
      simp only [rename_bvar, insideLoc, liftIndex]
      by_cases below : index < count
      · simp only [below, ite_true]; exact marked_rename below
      · have notBelow : ¬ relabel (index - count) + count < count := by omega
        simp only [below, ite_false, notBelow]
        simpa [rename_bvar, show relabel (index - count) + count - count = relabel (index - count) by omega] using
          compat (.bvar (index - count)) rfl
  | fvar name => simpa [rename_fvar, insideLoc] using compat (.fvar name) rfl
  | _ => simp [isVariable] at isVar

theorem rename_liftBVars_place (relabel : Nat → Nat) (count : Nat) (place : Pattern) :
    rename (liftIndex count relabel) (liftBVars 0 count place) = liftBVars 0 count (rename relabel place) := by
  rw [liftBVars_eq_rename, liftBVars_eq_rename, rename_comp, rename_comp]
  congr 1; funext index; simp [Function.comp, shiftAbove, liftIndex]

theorem underName_locVariables (isLoc : Pattern → Prop) : LocVariables (underName isLoc) := by
  intro pattern isLocation
  cases pattern <;> simp_all [underName, isVariable]

/-- Locations under a name binder, renamed past it. -/
theorem underName_compat {relabel : Nat → Nat} {isLoc isLoc' : Pattern → Prop}
    (compat : ∀ pattern, isVariable pattern = true → (isLoc' (rename relabel pattern) ↔ isLoc pattern)) :
    ∀ pattern, isVariable pattern = true →
      (underName isLoc' (rename (liftIndex 1 relabel) pattern) ↔ underName isLoc pattern) := by
  intro pattern isVar
  cases pattern with
  | bvar index =>
      cases index with
      | zero => simp [rename_bvar, liftIndex, underName]
      | succ index =>
          simpa [rename_bvar, liftIndex, underName] using compat (.bvar index) rfl
  | fvar name => simpa [rename_fvar, underName] using compat (.fvar name) rfl
  | _ => simp [isVariable] at isVar

theorem childOf_bvar_of_kind {count : Nat} {component child : Pattern} (kind : ComponentKind count component)
    (isChild : childOf component = some child) : ∃ index < count, child = .bvar index := by
  cases kind with
  | marker isMarker below => simp [childOf, isMarker] at isChild; exact ⟨_, below, isChild.symm⟩
  | capability listed =>
      simp only [childOf] at isChild
      split_ifs at isChild with isMarker
      exact absurd listed (not_capability_of_marker isMarker)
  | _ => simp [childOf, markers] at isChild

theorem messageOf_rename (relabel : Nat → Nat) (component : Pattern) :
    messageOf (rename relabel component) = (messageOf component).map (rename relabel) := by
  cases component with
  | apply label arguments =>
      match arguments with
      | [_, _, _] | [_, _] => simp only [rename_apply, List.map_cons, List.map_nil, messageOf]; split_ifs <;> rfl
      | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [rename_apply, messageOf]
  | _ => simp [rename_bvar, rename_fvar, rename_lambda, rename_multiLambda, rename_subst, rename_collection, messageOf]

theorem messageVariables_rename (relabel : Nat → Nat) : ∀ message : Pattern,
    messageVariables (rename relabel message) = (messageVariables message).map (rename relabel)
  | .bvar _ => by simp [messageVariables, rename_bvar]
  | .fvar _ => by simp [messageVariables, rename_fvar]
  | .apply _ [name] => by simp [messageVariables, rename_apply, messageVariables_rename relabel name]
  | .apply _ [first, second] => by
      simp [messageVariables, rename_apply, messageVariables_rename relabel first,
        messageVariables_rename relabel second]
  | .apply _ [] | .apply _ (_ :: _ :: _ :: _) => by simp [messageVariables, rename_apply]
  | .lambda _ _ | .multiLambda _ _ _ | .subst _ _ | .collection _ _ _ => by
      simp [messageVariables, rename_lambda, rename_multiLambda, rename_subst, rename_collection]

/-- The variables of a message are variables. -/
theorem isVariable_of_messageVariables : ∀ {message name : Pattern}, name ∈ messageVariables message →
    isVariable name = true
  | .bvar _, _, member => by simp [messageVariables] at member; subst member; rfl
  | .fvar _, _, member => by simp [messageVariables] at member; subst member; rfl
  | .apply _ [name], _, member => isVariable_of_messageVariables (message := name) (by simpa [messageVariables] using member)
  | .apply _ [first, second], _, member =>
      (List.mem_append.mp (by simpa [messageVariables] using member)).elim
        isVariable_of_messageVariables isVariable_of_messageVariables
  | .apply _ [], _, member | .apply _ (_ :: _ :: _ :: _), _, member
  | .lambda _ _, _, member | .multiLambda _ _ _, _, member
  | .subst _ _, _, member | .collection _ _ _, _, member => by simp [messageVariables] at member

/-- A message renamed apart from renamed locations stays apart from them. -/
theorem messages_rename {relabel : Nat → Nat} {isLoc isLoc' : Pattern → Prop}
    (compat : ∀ pattern, isVariable pattern = true → (isLoc' (rename relabel pattern) ↔ isLoc pattern))
    {message : Pattern} :
    ((∀ name ∈ messageVariables (rename relabel message), ¬ isLoc' name) ↔
      ∀ name ∈ messageVariables message, ¬ isLoc name) := by
  rw [messageVariables_rename]
  constructor
  · intro apart name member inside
    exact apart _ (List.mem_map_of_mem member) ((compat name (isVariable_of_messageVariables member)).mpr inside)
  · intro apart name member inside
    obtain ⟨original, inOriginal, rfl⟩ := List.mem_map.mp member
    exact apart original inOriginal ((compat original (isVariable_of_messageVariables inOriginal)).mp inside)

/-! ## Nested locations -/

namespace Nested

theorem sublist {count : Nat} {components smaller : List Pattern} (nested : Nested count components)
    (within : ∀ component ∈ smaller, component ∈ components) : Nested count smaller := by
  obtain ⟨depth, grows⟩ := nested
  exact ⟨depth, fun component member => grows component (within component member)⟩

/-- Renaming a block's outside keeps its locations nested. -/
theorem renameOuter {count : Nat} {components : List Pattern} (nested : Nested count components)
    (relabel : Nat → Nat) : Nested count (components.map (rename (liftIndex count relabel))) := by
  obtain ⟨depth, grows⟩ := nested
  refine ⟨depth, fun component member index child below childBelow isPlaced isChild => ?_⟩
  obtain ⟨original, inComponents, rfl⟩ := List.mem_map.mp member
  rw [placeAt_rename] at isPlaced; rw [childOf_rename] at isChild
  obtain ⟨_, placeFound, placeIs⟩ := Option.map_eq_some_iff.mp isPlaced
  obtain ⟨_, childFound, childIs⟩ := Option.map_eq_some_iff.mp isChild
  obtain ⟨_, rfl, placeMoved⟩ := rename_eq_bvar placeIs
  obtain ⟨_, rfl, childMoved⟩ := rename_eq_bvar childIs
  rw [liftIndex_below placeMoved below] at placeFound
  rw [liftIndex_below childMoved childBelow] at childFound
  exact grows original inComponents index child below childBelow placeFound childFound

/-- A block whose outside renamed has nested locations has them. -/
theorem unrename {count : Nat} {components : List Pattern} {relabel : Nat → Nat}
    (nested : Nested count (components.map (rename (liftIndex count relabel)))) : Nested count components := by
  obtain ⟨depth, grows⟩ := nested
  refine ⟨depth, fun component member index child below childBelow isPlaced isChild =>
    grows _ (List.mem_map.mpr ⟨component, member, rfl⟩) index child below childBelow
      (by simp [placeAt_rename, isPlaced, rename_bvar, liftIndex, below])
      (by simp [childOf_rename, isChild, rename_bvar, liftIndex, childBelow])⟩

/-- Blocks side by side keep their locations nested: each keeps its own. -/
theorem par {outer inner : Nat} {first second : List Pattern} (firstNested : Nested outer first)
    (secondNested : Nested inner second) :
    Nested (outer + inner) (first.map (liftBVars 0 inner) ++ second.map (liftBVars inner outer)) := by
  obtain ⟨firstDepth, firstGrows⟩ := firstNested
  obtain ⟨secondDepth, secondGrows⟩ := secondNested
  refine ⟨fun index => if index < inner then secondDepth index else firstDepth (index - inner),
    fun component member index child below childBelow isPlaced isChild => ?_⟩
  rcases List.mem_append.mp member with inSide | inSide
  all_goals
    obtain ⟨original, inComponents, rfl⟩ := List.mem_map.mp inSide
    rw [liftBVars_eq_rename, placeAt_rename] at isPlaced
    rw [liftBVars_eq_rename, childOf_rename] at isChild
    obtain ⟨_, placeFound, placeIs⟩ := Option.map_eq_some_iff.mp isPlaced
    obtain ⟨_, childFound, childIs⟩ := Option.map_eq_some_iff.mp isChild
    obtain ⟨placeIndex, rfl, placeMoved⟩ := rename_eq_bvar placeIs
    obtain ⟨childIndex, rfl, childMoved⟩ := rename_eq_bvar childIs
  · simp only [shiftAbove, Nat.not_lt_zero, ite_false] at placeMoved childMoved
    have grows := firstGrows original inComponents placeIndex childIndex (by omega) (by omega) placeFound childFound
    simp only [show ¬ index < inner by omega, show ¬ child < inner by omega, ite_false]
    rwa [show index - inner = placeIndex by omega, show child - inner = childIndex by omega]
  · simp only [shiftAbove] at placeMoved childMoved
    split_ifs at placeMoved childMoved with placeSmall childSmall childSmall
    · have grows := secondGrows original inComponents placeIndex childIndex placeSmall childSmall placeFound childFound
      simp only [show index < inner by omega, show child < inner by omega, ite_true]
      rwa [← placeMoved, ← childMoved]
    all_goals omega

/-- Closing a restriction no marker places an ambient at keeps a block's locations nested. -/
theorem close {count : Nat} {components : List Pattern} (nested : Nested count components)
    (childrenBelow : ∀ component ∈ components, ∀ child, childOf component = some (.bvar child) → child < count) :
    Nested (count + 1) components := by
  obtain ⟨depth, grows⟩ := nested
  refine ⟨fun index => if index < count then depth index + 1 else 0,
    fun component member index child below childBelow isPlaced isChild => ?_⟩
  have childSmall := childrenBelow component member child isChild
  simp only [childSmall, ite_true]
  split_ifs with placeSmall
  · exact Nat.succ_lt_succ (grows component member index child placeSmall childSmall isPlaced isChild)
  · exact Nat.succ_pos _

/-- A component sitting at no restriction keeps a block's locations nested. -/
theorem cons_outside {count : Nat} {components : List Pattern} {component : Pattern}
    (nested : Nested count components)
    (outside : ∀ index, placeAt component = some (.bvar index) → count ≤ index) :
    Nested count (component :: components) := by
  obtain ⟨depth, grows⟩ := nested
  refine ⟨depth, fun other member index child below childBelow isPlaced isChild => ?_⟩
  rcases List.mem_cons.mp member with rfl | inComponents
  · exact absurd (outside index isPlaced) (by omega)
  · exact grows other inComponents index child below childBelow isPlaced isChild

end Nested

/-! ## Component-level transport and renaming -/

private theorem WellLocated.of_component_ok {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} (placeLoc : isLoc place)
    (unique : ∀ index, (components.filter fun component => childOf component == some (.bvar index)).length ≤ 1)
    (nested : Nested count components)
    (allOk : ∀ component ∈ components,
      ComponentKind count component ∧
      (∀ at', placeAt component = some at' →
        at' = liftBVars 0 count place ∨ ∃ index < count, at' = .bvar index ∧ Marked components index) ∧
      (∀ name, nameOf component = some name → isVariable name = true ∧ ¬ insideLoc isLoc count components name) ∧
      (∀ label at' name continuation, component = .apply label [at', name, continuation] → label ∈ capabilities →
        WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock continuation)) ∧
      (∀ argument at', component = .apply "LRep" [argument] → placeAt component = some at' →
        WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock argument)) ∧
      (∀ argument, component = .apply "LRep" [argument] → (placeAt component).isSome = true) ∧
      (∀ message, messageOf component = some message →
        isMessage message = true ∧ ∀ name ∈ messageVariables message, ¬ insideLoc isLoc count components name) ∧
      (∀ at' message continuation, component = .apply "LCap" [at', message, continuation] →
        WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock continuation)) ∧
      (∀ label at' binder body, component = .apply label [at', .lambda binder body] → label ∈ inputs →
        WellLocated (underName (insideLoc isLoc count components)) (liftBVars 0 1 at')
          (decompose locatedBlock body))) :
    WellLocated isLoc place ⟨count, components⟩ :=
  .intro placeLoc (fun c h => (allOk c h).1) (fun c h => (allOk c h).2.1) unique
    (fun c h => (allOk c h).2.2.1) (fun c h => (allOk c h).2.2.2.1) (fun c h => (allOk c h).2.2.2.2.1)
    (fun c h => (allOk c h).2.2.2.2.2.1) nested (fun c h => (allOk c h).2.2.2.2.2.2.1)
    (fun c h => (allOk c h).2.2.2.2.2.2.2.1) (fun c h => (allOk c h).2.2.2.2.2.2.2.2)

/-- Unified component-level transport under a renaming: shared between `WellLocated.renameOuter`
(instantiated with the structural induction hypotheses) and `WellLocated.embed`
(instantiated with `WellLocated.renameOuter`). -/
private theorem embed_component_aux {isLoc isLocBig : Pattern → Prop} {place placeBig : Pattern}
    {count total : Nat} {components bigger : List Pattern} {relabel : Nat → Nat}
    (kinds : ∀ component ∈ components, ComponentKind count component)
    (placed : ∀ component ∈ components, ∀ at', placeAt component = some at' →
      at' = liftBVars 0 count place ∨ ∃ index < count, at' = .bvar index ∧ Marked components index)
    (names : ∀ component ∈ components, ∀ name, nameOf component = some name →
      isVariable name = true ∧ ¬ insideLoc isLoc count components name)
    (repsPlaced : ∀ component ∈ components, ∀ argument, component = .apply "LRep" [argument] →
      (placeAt component).isSome = true)
    (messages : ∀ component ∈ components, ∀ message, messageOf component = some message →
      isMessage message = true ∧ ∀ name ∈ messageVariables message, ¬ insideLoc isLoc count components name)
    (liftCap : ∀ component ∈ components, ∀ label at' name continuation,
      component = .apply label [at', name, continuation] → label ∈ capabilities →
      WellLocated (insideLoc isLocBig total bigger) (rename relabel at')
        (decompose locatedBlock (rename relabel continuation)))
    (liftRep : ∀ component ∈ components, ∀ argument at',
      component = .apply "LRep" [argument] → placeAt component = some at' →
      WellLocated (insideLoc isLocBig total bigger) (rename relabel at')
        (decompose locatedBlock (rename relabel argument)))
    (liftCapCont : ∀ component ∈ components, ∀ at' message continuation,
      component = .apply "LCap" [at', message, continuation] →
      WellLocated (insideLoc isLocBig total bigger) (rename relabel at')
        (decompose locatedBlock (rename relabel continuation)))
    (liftBody : ∀ component ∈ components, ∀ label at' binder body,
      component = .apply label [at', .lambda binder body] → label ∈ inputs →
      WellLocated (underName (insideLoc isLocBig total bigger)) (liftBVars 0 1 (rename relabel at'))
        (decompose locatedBlock (rename (liftIndex 1 relabel) body)))
    (placeMoved : rename relabel (liftBVars 0 count place) = liftBVars 0 total placeBig ∨
      ∃ index < total, rename relabel (liftBVars 0 count place) = .bvar index ∧ Marked bigger index)
    (inside : ∀ index < count, relabel index < total)
    (markedMoved : ∀ index < count, Marked bigger (relabel index) ↔ Marked components index)
    (locMoved : ∀ pattern, isVariable pattern = true →
      (insideLoc isLocBig total bigger (rename relabel pattern) ↔ insideLoc isLoc count components pattern)) :
    ∀ component ∈ components.map (rename relabel),
      ComponentKind total component ∧
      (∀ at', placeAt component = some at' →
        at' = liftBVars 0 total placeBig ∨ ∃ index < total, at' = .bvar index ∧ Marked bigger index) ∧
      (∀ name, nameOf component = some name → isVariable name = true ∧ ¬ insideLoc isLocBig total bigger name) ∧
      (∀ label at' name continuation, component = .apply label [at', name, continuation] → label ∈ capabilities →
        WellLocated (insideLoc isLocBig total bigger) at' (decompose locatedBlock continuation)) ∧
      (∀ argument at', component = .apply "LRep" [argument] → placeAt component = some at' →
        WellLocated (insideLoc isLocBig total bigger) at' (decompose locatedBlock argument)) ∧
      (∀ argument, component = .apply "LRep" [argument] → (placeAt component).isSome = true) ∧
      (∀ message, messageOf component = some message →
        isMessage message = true ∧ ∀ name ∈ messageVariables message, ¬ insideLoc isLocBig total bigger name) ∧
      (∀ at' message continuation, component = .apply "LCap" [at', message, continuation] →
        WellLocated (insideLoc isLocBig total bigger) at' (decompose locatedBlock continuation)) ∧
      (∀ label at' binder body, component = .apply label [at', .lambda binder body] → label ∈ inputs →
        WellLocated (underName (insideLoc isLocBig total bigger)) (liftBVars 0 1 at')
          (decompose locatedBlock body)) := by
  intro component member
  obtain ⟨original, inComponents, rfl⟩ := List.mem_map.mp member
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases kinds original inComponents with
    | marker isMarker below =>
        simp only [rename_apply, List.map_cons, List.map_nil, rename_bvar]
        exact .marker isMarker (inside _ below)
    | capability listed => simp only [rename_apply, List.map_cons, List.map_nil]; exact .capability listed
    | replication => simp only [rename_apply, List.map_cons, List.map_nil]; exact .replication
    | cap => simp only [rename_apply, List.map_cons, List.map_nil]; exact .cap
    | input listed => simp only [rename_apply, List.map_cons, List.map_nil, rename_lambda]; exact .input listed
    | output listed => simp only [rename_apply, List.map_cons, List.map_nil]; exact .output listed
  · intro at' isPlaced
    rw [placeAt_rename] at isPlaced
    obtain ⟨originalPlace, found, rfl⟩ := Option.map_eq_some_iff.mp isPlaced
    rcases placed original inComponents originalPlace found with rfl | ⟨index, below, rfl, isMarked⟩
    · exact placeMoved
    · exact .inr ⟨relabel index, inside index below, rename_bvar _ _, (markedMoved index below).mpr isMarked⟩
  · intro name isName
    rw [nameOf_rename] at isName
    obtain ⟨originalName, found, rfl⟩ := Option.map_eq_some_iff.mp isName
    obtain ⟨isVar, apart⟩ := names original inComponents originalName found
    exact ⟨by rw [isVariable_rename]; exact isVar, fun inside => apart ((locMoved originalName isVar).mp inside)⟩
  · intro label at' name continuation isCap listed
    obtain ⟨a', n', c', rfl, rfl, rfl, rfl⟩ := rename_eq_apply3 isCap
    exact liftCap _ inComponents label a' n' c' rfl listed
  · intro argument at' isRep isPlaced
    rw [placeAt_rename] at isPlaced
    obtain ⟨originalPlace, found, rfl⟩ := Option.map_eq_some_iff.mp isPlaced
    obtain ⟨arg', rfl, rfl⟩ := rename_eq_apply1 isRep
    exact liftRep _ inComponents arg' originalPlace rfl found
  · intro argument isRep
    rw [placeAt_rename]
    obtain ⟨arg', rfl, _⟩ := rename_eq_apply1 isRep
    simpa [Option.isSome_map] using repsPlaced _ inComponents arg' rfl
  · intro message isMsgOf
    rw [messageOf_rename] at isMsgOf
    obtain ⟨originalMessage, found, rfl⟩ := Option.map_eq_some_iff.mp isMsgOf
    obtain ⟨isMsg, apart⟩ := messages original inComponents originalMessage found
    exact ⟨by rw [isMessage_rename]; exact isMsg, (messages_rename locMoved).mpr apart⟩
  · intro at' message continuation isCapComponent
    obtain ⟨a', m', c', rfl, rfl, rfl, rfl⟩ := rename_eq_apply3 isCapComponent
    exact liftCapCont _ inComponents a' m' c' rfl
  · intro label at' binder body isInput listed
    obtain ⟨a', b', rfl, rfl, rfl⟩ := rename_eq_apply_lambda isInput
    exact liftBody _ inComponents label a' binder b' rfl listed

/-- **A well-located block renamed injectively from outside is well-located**, its locations read through the
renaming. -/
theorem WellLocated.renameOuter {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex}
    (well : WellLocated isLoc place form) :
    ∀ {relabel : Nat → Nat}, Function.Injective relabel → ∀ {isLoc' : Pattern → Prop},
      (∀ pattern, isVariable pattern = true → (isLoc' (rename relabel pattern) ↔ isLoc pattern)) →
      LocVariables isLoc → WellLocated isLoc' (rename relabel place) (form.renameOuter relabel) := by
  induction well with
  | @intro isLoc place count components placeLoc kinds placed unique names _ _ repsPlaced nested messages _
      _ capsIH repsIH capContsIH bodiesIH =>
      intro relabel injective isLoc' compat locVariables
      have lifted := liftIndex_injective injective count
      have compat' := insideLoc_rename (isLoc := isLoc) (isLoc' := isLoc') compat count components
      simp only [Prenex.renameOuter]
      refine WellLocated.of_component_ok ((compat place (locVariables place placeLoc)).mpr placeLoc)
        (fun index => ?_) (nested.renameOuter relabel)
        (embed_component_aux kinds placed names repsPlaced messages
          (fun c h l a n k hc hl => by
            rw [decompose_renameOuter]
            exact capsIH c h l a n k hc hl lifted compat' (insideLoc_locVariables isLoc count components))
          (fun c h arg a hc hp => by
            rw [decompose_renameOuter]
            exact repsIH c h arg a hc hp lifted compat' (insideLoc_locVariables isLoc count components))
          (fun c h a m k hc => by
            rw [decompose_renameOuter]
            exact capContsIH c h a m k hc lifted compat' (insideLoc_locVariables isLoc count components))
          (fun c h l a b bd hc hl => by
            rw [decompose_renameOuter, ← rename_liftBVars_place]
            exact bodiesIH c h l a b bd hc hl (liftIndex_injective lifted 1) (underName_compat compat')
              (underName_locVariables _))
          (.inl (rename_liftBVars_place relabel count place))
          (fun _ below => by simp [liftIndex, below])
          (fun _ below => by simp [liftIndex, below]; exact marked_rename below)
          compat')
      rw [List.filter_map, List.length_map]
      refine le_trans (le_of_eq (congrArg List.length (List.filter_congr fun component member => ?_))) (unique index)
      simp only [Function.comp, childOf_rename]
      cases found : childOf component with
      | none => simp
      | some child =>
          obtain ⟨childIndex, childBelow, rfl⟩ := childOf_bvar_of_kind (kinds component member) found
          simp [rename_bvar, liftIndex, childBelow]

/-! ## Blocks side by side -/

theorem ComponentKind.triple_inv {count : Nat} {label : String} {first second third : Pattern}
    (kind : ComponentKind count (.apply label [first, second, third])) :
    (label ∈ markers ∧ ∃ index < count, second = .bvar index) ∨ label ∈ capabilities ∨ label = "LCap" := by
  cases kind with
  | marker isMarker below => exact .inl ⟨isMarker, _, below, rfl⟩
  | capability listed => exact .inr (.inl listed)
  | cap => exact .inr (.inr rfl)

theorem ComponentKind.pair_inv {count : Nat} {label : String} {first second : Pattern}
    (kind : ComponentKind count (.apply label [first, second])) :
    (label ∈ inputs ∧ ∃ binder body, second = .lambda binder body) ∨ label ∈ outputs := by
  cases kind with
  | input listed => exact .inl ⟨listed, _, _, rfl⟩
  | output listed => exact .inr listed

theorem ComponentKind.single_inv {count : Nat} {label : String} {argument : Pattern}
    (kind : ComponentKind count (.apply label [argument])) : label = "LRep" := by
  cases kind; rfl

theorem ComponentKind.apply_inv {count : Nat} {component : Pattern} (kind : ComponentKind count component) :
    ∃ label arguments, component = .apply label arguments ∧
      (arguments.length = 3 ∨ arguments.length = 2 ∨ arguments.length = 1) := by
  cases kind <;> exact ⟨_, _, rfl, by simp⟩

/-- **A block whose injective renaming is well-located is well-located**, its locations read back through the
renaming. -/
theorem WellLocated.unrename {isLoc' : Pattern → Prop} {renamedPlace : Pattern} {renamed : Prenex}
    (well : WellLocated isLoc' renamedPlace renamed) :
    ∀ {relabel : Nat → Nat}, Function.Injective relabel → ∀ {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex},
      (∀ pattern, isVariable pattern = true → (isLoc' (rename relabel pattern) ↔ isLoc pattern)) →
      LocVariables isLoc' → renamedPlace = rename relabel place → renamed = form.renameOuter relabel →
      WellLocated isLoc place form := by
  induction well with
  | @intro isLoc' renamedPlace count renamedComponents placeLoc kinds placed unique names _ _ repsPlaced nested
      messages _ _ capsIH repsIH capContsIH bodiesIH =>
      intro relabel injective isLoc place form compat locVariables placeIs formIs
      obtain ⟨formCount, components⟩ := form
      simp only [Prenex.renameOuter, Prenex.mk.injEq] at formIs
      obtain ⟨rfl, rfl⟩ := formIs
      subst placeIs
      have lifted := liftIndex_injective injective count
      have renamedInjective := rename_injective lifted
      have compat' := insideLoc_rename (isLoc := isLoc) (isLoc' := isLoc') compat count components
      have member : ∀ {component}, component ∈ components →
          rename (liftIndex count relabel) component ∈ components.map (rename (liftIndex count relabel)) :=
        fun inComponents => List.mem_map.mpr ⟨_, inComponents, rfl⟩
      have liftLoc : LocVariables (insideLoc isLoc' count (components.map (rename (liftIndex count relabel)))) :=
        insideLoc_locVariables isLoc' count _
      refine .intro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ nested.unrename ?_ ?_ ?_
      · have isVar := locVariables _ placeLoc
        rw [isVariable_rename] at isVar
        exact (compat place isVar).mp placeLoc
      · intro component inComponents
        have kind := kinds _ (member inComponents)
        obtain ⟨label', arguments', same, arity⟩ := ComponentKind.apply_inv kind
        obtain ⟨arguments, rfl, argumentsIs⟩ := rename_eq_apply same
        have arityHere : arguments.length = 3 ∨ arguments.length = 2 ∨ arguments.length = 1 := by
          rw [← argumentsIs, List.length_map] at arity; exact arity
        match arguments, arityHere, kind with
        | [parent, child, name], _, kind =>
            simp only [rename_apply, List.map_cons, List.map_nil] at kind
            rcases ComponentKind.triple_inv kind with ⟨isMarker, index, below, isChild⟩ | listed | rfl
            · obtain ⟨original, rfl, mapped⟩ := rename_eq_bvar isChild
              rw [liftIndex_below mapped below]
              exact .marker isMarker below
            · exact .capability listed
            · exact .cap
        | [first, second], _, kind =>
            simp only [rename_apply, List.map_cons, List.map_nil] at kind
            rcases ComponentKind.pair_inv kind with ⟨listed, binder, body, isLambda⟩ | listed
            · obtain ⟨_, rfl, _⟩ := rename_eq_lambda isLambda
              exact .input listed
            · exact .output listed
        | [argument], _, kind =>
            simp only [rename_apply, List.map_cons, List.map_nil] at kind
            obtain rfl := ComponentKind.single_inv kind
            exact .replication
      · intro component inComponents at' isPlaced
        rcases placed _ (member inComponents) (rename (liftIndex count relabel) at')
            (by rw [placeAt_rename, isPlaced, Option.map_some]) with same | ⟨index, below, same, isMarked⟩
        · rw [← rename_liftBVars_place] at same
          exact .inl (renamedInjective same)
        · obtain ⟨original, rfl, mapped⟩ := rename_eq_bvar same
          have h := liftIndex_below mapped below
          subst h
          exact .inr ⟨original, below, rfl, (marked_rename below).mp isMarked⟩
      · intro index
        refine le_trans (le_of_eq ?_) (unique index)
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun component inComponents => ?_
        simp only [Function.comp, childOf_rename]
        cases found : childOf component with
        | none => simp
        | some child =>
            simp only [Option.map_some]
            obtain ⟨childIndex, childBelow, isIndex⟩ := childOf_bvar_of_kind (kinds _ (member inComponents))
              (by rw [childOf_rename, found, Option.map_some])
            obtain ⟨original, rfl, mapped⟩ := rename_eq_bvar isIndex
            have h := liftIndex_below mapped childBelow
            subst h
            simp [rename_bvar, liftIndex, childBelow]
      · intro component inComponents name isName
        obtain ⟨isVar, apart⟩ := names _ (member inComponents) (rename (liftIndex count relabel) name)
          (by rw [nameOf_rename, isName, Option.map_some])
        rw [isVariable_rename] at isVar
        exact ⟨isVar, fun inside => apart ((compat' name isVar).mpr inside)⟩
      · intro component inComponents label at' name continuation isCap listed
        subst isCap
        exact capsIH _ (member inComponents) label (rename (liftIndex count relabel) at')
          (rename (liftIndex count relabel) name) (rename (liftIndex count relabel) continuation)
          (by simp [rename_apply]) listed lifted compat' liftLoc rfl
          (decompose_renameOuter _ continuation)
      · intro component inComponents argument at' isRep isPlaced
        subst isRep
        exact repsIH _ (member inComponents) (rename (liftIndex count relabel) argument)
          (rename (liftIndex count relabel) at') (by simp [rename_apply])
          (by rw [placeAt_rename, isPlaced, Option.map_some]) lifted compat' liftLoc rfl
          (decompose_renameOuter _ argument)
      · intro component inComponents argument isRep
        subst isRep
        have renamedPlaced := repsPlaced _ (member inComponents) (rename (liftIndex count relabel) argument)
          (by simp [rename_apply])
        simpa [placeAt_rename, Option.isSome_map] using renamedPlaced
      · intro component inComponents message isMsgOf
        obtain ⟨isMsg, apart⟩ := messages _ (member inComponents) (rename (liftIndex count relabel) message)
          (by rw [messageOf_rename, isMsgOf, Option.map_some])
        rw [isMessage_rename] at isMsg
        exact ⟨isMsg, (messages_rename compat').mp apart⟩
      · intro component inComponents at' message continuation isCapComponent
        subst isCapComponent
        exact capContsIH _ (member inComponents) (rename (liftIndex count relabel) at')
          (rename (liftIndex count relabel) message) (rename (liftIndex count relabel) continuation)
          (by simp [rename_apply]) lifted compat' liftLoc rfl
          (decompose_renameOuter _ continuation)
      · intro component inComponents label at' binder body isInput listed
        subst isInput
        exact bodiesIH _ (member inComponents) label (rename (liftIndex count relabel) at') binder
          (rename (liftIndex 1 (liftIndex count relabel)) body)
          (by simp [rename_apply, rename_lambda]) listed
          (liftIndex_injective lifted 1) (underName_compat compat') (underName_locVariables _)
          (rename_liftBVars_place _ 1 at').symm (decompose_renameOuter _ body)

/-- The restrictions marked in two blocks side by side: those of each, moved where the juxtaposition puts them. -/
theorem marked_par {outer inner : Nat} {first second : List Pattern}
    (firstKinds : ∀ component ∈ first, ComponentKind outer component)
    (secondKinds : ∀ component ∈ second, ComponentKind inner component) (index : Nat) :
    Marked (first.map (liftBVars 0 inner) ++ second.map (liftBVars inner outer)) index ↔
      (inner ≤ index ∧ Marked first (index - inner)) ∨ (index < inner ∧ Marked second index) := by
  constructor
  · rintro ⟨component, member, isChild⟩
    rcases List.mem_append.mp member with inSide | inSide
    all_goals
      obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp inSide
      rw [liftBVars_eq_rename, childOf_rename] at isChild
      obtain ⟨child, found, hchild⟩ := Option.map_eq_some_iff.mp isChild
    · obtain ⟨childIndex, _, rfl⟩ := childOf_bvar_of_kind (firstKinds original originalMember) found
      simp only [rename_bvar, shiftAbove, Nat.not_lt_zero, ite_false, Pattern.bvar.injEq] at hchild
      subst hchild
      exact .inl ⟨by omega, original, originalMember, by simpa using found⟩
    · obtain ⟨childIndex, below, rfl⟩ := childOf_bvar_of_kind (secondKinds original originalMember) found
      simp only [rename_bvar, shiftAbove, below, ite_true, Pattern.bvar.injEq] at hchild
      subst hchild
      exact .inr ⟨below, original, originalMember, found⟩
  · rintro (⟨above, component, member, isChild⟩ | ⟨below, component, member, isChild⟩)
    · refine ⟨liftBVars 0 inner component, List.mem_append_left _ (List.mem_map.mpr ⟨component, member, rfl⟩), ?_⟩
      rw [liftBVars_eq_rename, childOf_rename, isChild, Option.map_some, rename_bvar]
      simp only [shiftAbove, Nat.not_lt_zero, ite_false]; congr 2; omega
    · refine ⟨liftBVars inner outer component, List.mem_append_right _ (List.mem_map.mpr ⟨component, member, rfl⟩), ?_⟩
      simp [liftBVars_eq_rename, childOf_rename, isChild, rename_bvar, shiftAbove, below]

/-- **One half of blocks side by side**: the components of a well-located block, moved by an injective renaming
into a bigger block that reads its locations alike, are components of a well-located block there. -/
theorem WellLocated.embed {isLoc isLocBig : Pattern → Prop} {place placeBig : Pattern}
    {count total : Nat} {components bigger : List Pattern} {relabel : Nat → Nat}
    (well : WellLocated isLoc place ⟨count, components⟩) (injective : Function.Injective relabel)
    (placeMoved : rename relabel (liftBVars 0 count place) = liftBVars 0 total placeBig ∨
      ∃ index < total, rename relabel (liftBVars 0 count place) = .bvar index ∧ Marked bigger index)
    (inside : ∀ index < count, relabel index < total)
    (markedMoved : ∀ index < count, Marked bigger (relabel index) ↔ Marked components index)
    (locMoved : ∀ pattern, isVariable pattern = true →
      (insideLoc isLocBig total bigger (rename relabel pattern) ↔ insideLoc isLoc count components pattern)) :
    ∀ component ∈ components.map (rename relabel),
      ComponentKind total component ∧
      (∀ at', placeAt component = some at' →
        at' = liftBVars 0 total placeBig ∨ ∃ index < total, at' = .bvar index ∧ Marked bigger index) ∧
      (∀ name, nameOf component = some name → isVariable name = true ∧ ¬ insideLoc isLocBig total bigger name) ∧
      (∀ label at' name continuation, component = .apply label [at', name, continuation] → label ∈ capabilities →
        WellLocated (insideLoc isLocBig total bigger) at' (decompose locatedBlock continuation)) ∧
      (∀ argument at', component = .apply "LRep" [argument] → placeAt component = some at' →
        WellLocated (insideLoc isLocBig total bigger) at' (decompose locatedBlock argument)) ∧
      (∀ argument, component = .apply "LRep" [argument] → (placeAt component).isSome = true) ∧
      (∀ message, messageOf component = some message →
        isMessage message = true ∧ ∀ name ∈ messageVariables message, ¬ insideLoc isLocBig total bigger name) ∧
      (∀ at' message continuation, component = .apply "LCap" [at', message, continuation] →
        WellLocated (insideLoc isLocBig total bigger) at' (decompose locatedBlock continuation)) ∧
      (∀ label at' binder body, component = .apply label [at', .lambda binder body] → label ∈ inputs →
        WellLocated (underName (insideLoc isLocBig total bigger)) (liftBVars 0 1 at') (decompose locatedBlock body)) := by
  cases well with
  | intro _ kinds placed _ names caps reps repsPlaced _ messages capConts bodies =>
      exact embed_component_aux kinds placed names repsPlaced messages
        (fun c h l a n k hc hl => by
          rw [decompose_renameOuter]
          exact (caps c h l a n k hc hl).renameOuter injective locMoved (insideLoc_locVariables isLoc count components))
        (fun c h arg a hc hp => by
          rw [decompose_renameOuter]
          exact (reps c h arg a hc hp).renameOuter injective locMoved (insideLoc_locVariables isLoc count components))
        (fun c h a m k hc => by
          rw [decompose_renameOuter]
          exact (capConts c h a m k hc).renameOuter injective locMoved (insideLoc_locVariables isLoc count components))
        (fun c h l a b bd hc hl => by
          rw [decompose_renameOuter, ← rename_liftBVars_place]
          exact (bodies c h l a b bd hc hl).renameOuter (liftIndex_injective injective 1) (underName_compat locMoved)
            (underName_locVariables _))
        placeMoved inside markedMoved locMoved

/-- Locations read through blocks side by side. -/
theorem insideLoc_par {isLoc : Pattern → Prop} {outer inner : Nat} {first second : List Pattern}
    (firstKinds : ∀ component ∈ first, ComponentKind outer component)
    (secondKinds : ∀ component ∈ second, ComponentKind inner component) :
    (∀ pattern, isVariable pattern = true →
      (insideLoc isLoc (outer + inner) (first.map (liftBVars 0 inner) ++ second.map (liftBVars inner outer))
        (rename (shiftAbove 0 inner) pattern) ↔ insideLoc isLoc outer first pattern)) ∧
    (∀ pattern, isVariable pattern = true →
      (insideLoc isLoc (outer + inner) (first.map (liftBVars 0 inner) ++ second.map (liftBVars inner outer))
        (rename (shiftAbove inner outer) pattern) ↔ insideLoc isLoc inner second pattern)) := by
  have marked := marked_par (first := first) (second := second) firstKinds secondKinds
  constructor
  · intro pattern isVar
    cases pattern with
    | bvar index =>
        simp only [rename_bvar, shiftAbove, Nat.not_lt_zero, ite_false, insideLoc]
        by_cases below : index < outer
        · simp only [show index + inner < outer + inner by omega, below, ite_true, marked]
          exact ⟨fun h => h.elim (fun h => by simpa using h.2) (fun h => by omega),
            fun h => .inl ⟨by omega, by simpa using h⟩⟩
        · simp only [show ¬ index + inner < outer + inner by omega, below, ite_false]
          rw [show index + inner - (outer + inner) = index - outer by omega]
    | fvar name => simp [rename_fvar, insideLoc]
    | _ => simp [isVariable] at isVar
  · intro pattern isVar
    cases pattern with
    | bvar index =>
        simp only [rename_bvar, shiftAbove, insideLoc]
        by_cases below : index < inner
        · simp only [below, ite_true, show index < outer + inner by omega, marked]
          exact ⟨fun h => h.elim (fun h => by omega) (fun h => h.2), fun h => .inr ⟨trivial, h⟩⟩
        · simp only [below, ite_false, show ¬ index + outer < outer + inner by omega]
          rw [show index + outer - (outer + inner) = index - inner by omega]
    | fvar name => simp [rename_fvar, insideLoc]
    | _ => simp [isVariable] at isVar

private theorem childFilter_map_shift {count : Nat} {components : List Pattern}
    (kinds : ∀ component ∈ components, ComponentKind count component)
    (cutoff shift index : Nat)
    (inRange : Bool) (target : Nat)
    (hmatch : ∀ c < count, (shiftAbove cutoff shift c == index) = (inRange && (c == target))) :
    ((components.map (liftBVars cutoff shift)).filter
      fun component => childOf component == some (.bvar index)).length =
      if inRange then (components.filter fun component => childOf component == some (.bvar target)).length else 0 := by
  have liftIs : liftBVars cutoff shift = rename (shiftAbove cutoff shift) := funext (liftBVars_eq_rename cutoff shift)
  rw [List.filter_map, List.length_map]
  cases inRange
  · simp only [Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc hch
    simp only [Function.comp, liftIs, childOf_rename, beq_iff_eq] at hch
    obtain ⟨ch, found, hmap⟩ := Option.map_eq_some_iff.mp hch
    obtain ⟨ci, below, rfl⟩ := childOf_bvar_of_kind (kinds c hc) found
    simp only [rename_bvar, Pattern.bvar.injEq] at hmap
    have := hmatch ci below
    simp [hmap] at this
  · simp only [↓reduceIte]
    refine congrArg List.length (List.filter_congr fun c hc => ?_)
    simp only [Function.comp, liftIs, childOf_rename]
    cases found : childOf c with
    | none => simp
    | some ch =>
        obtain ⟨ci, below, rfl⟩ := childOf_bvar_of_kind (kinds c hc) found
        simpa [rename_bvar] using hmatch ci below

/-- **Well-located blocks side by side at one place are well-located.** -/
theorem WellLocated.par {isLoc : Pattern → Prop} {place : Pattern} {first second : Prenex}
    (firstWell : WellLocated isLoc place first) (secondWell : WellLocated isLoc place second) :
    WellLocated isLoc place (first.par second) := by
  obtain ⟨outer, firstComponents⟩ := first
  obtain ⟨inner, secondComponents⟩ := second
  have firstKinds : ∀ component ∈ firstComponents, ComponentKind outer component := firstWell.kinds
  have secondKinds : ∀ component ∈ secondComponents, ComponentKind inner component := secondWell.kinds
  obtain ⟨firstLoc, secondLoc⟩ := insideLoc_par (isLoc := isLoc) firstKinds secondKinds
  have marked := marked_par (first := firstComponents) (second := secondComponents) firstKinds secondKinds
  have liftIs : ∀ cutoff shift, liftBVars cutoff shift = rename (shiftAbove cutoff shift) :=
    fun cutoff shift => funext (liftBVars_eq_rename cutoff shift)
  have firstHalf := WellLocated.embed (total := outer + inner)
    (bigger := firstComponents.map (liftBVars 0 inner) ++ secondComponents.map (liftBVars inner outer))
    firstWell (shiftAbove_injective 0 inner) (.inl (by rw [← liftIs, liftBVars_par_outer]))
    (fun _ below => by simp [shiftAbove]; omega)
    (fun index _ => by
      simp only [shiftAbove, Nat.not_lt_zero, ite_false, marked]
      exact ⟨fun h => h.elim (fun h => by simpa using h.2) (fun h => by omega),
        fun h => .inl ⟨by omega, by simpa using h⟩⟩) firstLoc
  have secondHalf := WellLocated.embed (total := outer + inner)
    (bigger := firstComponents.map (liftBVars 0 inner) ++ secondComponents.map (liftBVars inner outer))
    secondWell (shiftAbove_injective inner outer) (.inl (by rw [← liftIs, liftBVars_par_inner]))
    (fun _ below => by simp [shiftAbove, below]; omega)
    (fun index below => by
      simp only [shiftAbove, below, ite_true, marked]
      exact ⟨fun h => h.elim (fun h => by omega) (fun h => h.2), fun h => .inr ⟨trivial, h⟩⟩) secondLoc
  simp only [← liftIs] at firstHalf secondHalf
  simp only [Prenex.par]
  refine WellLocated.of_component_ok firstWell.placeIsLoc (fun index => ?_)
    (Nested.par firstWell.nested secondWell.nested)
    (fun component member => (List.mem_append.mp member).elim (firstHalf component) (secondHalf component))
  rw [List.filter_append, List.length_append,
    childFilter_map_shift firstKinds 0 inner index (decide (inner ≤ index)) (index - inner) (fun c _ => by
      rw [Bool.eq_iff_iff]
      simp only [shiftAbove, Nat.not_lt_zero, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega),
    childFilter_map_shift secondKinds inner outer index (decide (index < inner)) index (fun c hc => by
      rw [Bool.eq_iff_iff]
      simp only [shiftAbove, hc, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega)]
  split_ifs with h1 h2 h2
  · simp only [decide_eq_true_eq] at h1 h2; omega
  · simpa using firstWell.unique (index - inner)
  · simpa using secondWell.unique index
  · simp

/-! ## Closing a restriction -/

theorem underName_rename (isLoc : Pattern → Prop) (pattern : Pattern) (isVar : isVariable pattern = true) :
    underName isLoc (rename Nat.succ pattern) ↔ isLoc pattern := by
  cases pattern <;> simp_all [rename_bvar, rename_fvar, underName, isVariable]

theorem marked_ge {count : Nat} {components : List Pattern} (kinds : ∀ component ∈ components,
    ComponentKind count component) {index : Nat} (above : count ≤ index) : ¬ Marked components index := by
  rintro ⟨component, member, isChild⟩
  obtain ⟨childIndex, below, same⟩ := childOf_bvar_of_kind (kinds component member) isChild
  simp only [Pattern.bvar.injEq] at same
  omega

/-- Locations under one more binder that is a location. -/
def underLocation (isLoc : Pattern → Prop) : Pattern → Prop
  | .bvar 0 => True
  | .bvar (index + 1) => isLoc (.bvar index)
  | .fvar name => isLoc (.fvar name)
  | _ => False

theorem underLocation_locVariables (isLoc : Pattern → Prop) : LocVariables (underLocation isLoc) := by
  intro pattern isLocation
  cases pattern <;> simp_all [underLocation, isVariable]

private theorem nested_close_of_kinds {count : Nat} {components : List Pattern}
    (nested : Nested count components) (kinds : ∀ component ∈ components, ComponentKind count component) :
    Nested (count + 1) components :=
  nested.close fun component member child isChild => by
    obtain ⟨childIndex, below, same⟩ := childOf_bvar_of_kind (kinds component member) isChild
    injection same with eq; omega

private theorem insideLoc_succ_under {isLoc under : Pattern → Prop} {count : Nat}
    {components bigger : List Pattern}
    (hbelow : ∀ index < count, Marked bigger index ↔ Marked components index)
    (htop : Marked bigger count ↔ under (.bvar 0))
    (hsucc : ∀ r, isLoc (.bvar r) ↔ under (.bvar (r + 1)))
    (hfvar : ∀ name, isLoc (.fvar name) ↔ under (.fvar name))
    (pattern : Pattern) (isVar : isVariable pattern = true) :
    insideLoc isLoc (count + 1) bigger pattern ↔ insideLoc under count components pattern := by
  cases pattern with
  | bvar index =>
      simp only [insideLoc]
      by_cases below : index < count
      · simp [below, show index < count + 1 by omega, hbelow index below]
      · by_cases equal : index = count
        · subst equal; simp [htop]
        · have above : ¬ index < count + 1 := by omega
          obtain ⟨rest, restIs⟩ : ∃ rest, index - count = rest + 1 := ⟨index - count - 1, by omega⟩
          simp only [above, below, ite_false, restIs]
          rw [show index - (count + 1) = rest by omega]
          exact hsucc rest
  | fvar name => exact hfvar name
  | _ => simp [isVariable] at isVar

/-- **Closing a name over a well-located block keeps it well-located.** -/
theorem WellLocated.close_name {isLoc : Pattern → Prop} {here : Pattern} {form : Prenex}
    (well : WellLocated (underName isLoc) (Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.shiftName here) form) :
    WellLocated isLoc here form.close := by
  obtain ⟨count, components⟩ := form
  have kinds : ∀ component ∈ components, ComponentKind count component := well.kinds
  by_cases used : components.any (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.mentions count) = true
  · rw [show (Prenex.mk count components).close = ⟨count + 1, components⟩ by simp [Prenex.close, used, Prenex.restrict]]
    have half := WellLocated.embed (relabel := id) (total := count + 1) (bigger := components) (placeBig := here)
      (isLocBig := isLoc) well (fun _ _ same => same)
      (.inl (by rw [rename_id, shiftName_eq, liftBVars_par_outer, Nat.add_comm]))
      (fun _ below => by simp; omega) (fun _ _ => Iff.rfl)
      (fun pattern isVar => by
        rw [rename_id]
        exact insideLoc_succ_under (under := underName isLoc) (fun _ _ => Iff.rfl)
          (by simp [marked_ge kinds (Nat.le_refl _), underName])
          (fun _ => Iff.rfl) (fun _ => Iff.rfl) pattern isVar)
    rw [map_rename_id] at half
    have hereVar : isVariable here = true := by
      have := underName_locVariables isLoc _ well.placeIsLoc
      rwa [Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.shiftName, isVariable_rename] at this
    exact WellLocated.of_component_ok ((underName_rename isLoc here hereVar).mp well.placeIsLoc)
      well.unique (nested_close_of_kinds well.nested kinds) half
  · have unused : components.any (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.mentions count) = false := by
      simpa using used
    rw [show (Prenex.mk count components).close =
        ⟨count, components.map (rename (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.dropIndex count))⟩ by
      simp [Prenex.close, unused]]
    exact well.unrename Nat.succ_injective (underName_rename isLoc) (underName_locVariables isLoc) rfl
      (by simp only [Prenex.renameOuter, drop_lift_unused unused])

/-- **Closing an ambient's location over its marker, opened or not, and its content keeps them well-located.** -/
theorem WellLocated.close_marker {markerLabel : String} (isMarker : markerLabel ∈ markers) {isLoc : Pattern → Prop}
    {here name : Pattern} {form : Prenex} (hereLoc : isLoc here)
    (nameVar : isVariable name = true) (nameApart : ¬ underLocation isLoc name)
    (well : WellLocated (underLocation isLoc) (.bvar 0) form) :
    WellLocated isLoc here ((Prenex.atom (.apply markerLabel
      [Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.shiftName here, .bvar 0, name])).par form).close := by
  obtain ⟨count, components⟩ := form
  have kinds : ∀ component ∈ components, ComponentKind count component := well.kinds
  set marker : Pattern := .apply markerLabel [liftBVars 0 count (Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.shiftName
    here), .bvar count, liftBVars 0 count name] with markerIs
  have parIs : (Prenex.atom (.apply markerLabel [Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.shiftName here,
      .bvar 0, name])).par ⟨count, components⟩ = ⟨count, marker :: components⟩ := by
    have compId : components.map (liftBVars count 0) = components := by
      simpa using List.map_congr_left (l := components) (f := liftBVars count 0) (g := id) fun c _ =>
        Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero c count
    simp [Prenex.par, Prenex.atom, markerIs, liftBVars,
      Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map, compId]
  have used : (marker :: components).any (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.mentions count) = true := by
    simp [markerIs, Mettapedia.GSLT.LanguageDef.RestrictionBlocks.mentions,
      Mettapedia.GSLT.LanguageDef.RestrictionBlocks.mentionsList]
  rw [parIs, show (Prenex.mk count (marker :: components)).close = ⟨count + 1, marker :: components⟩ by
    simp [Prenex.close, used, Prenex.restrict]]
  have markerChild : childOf marker = some (.bvar count) := by simp [markerIs, childOf, isMarker]
  have markedTop : Marked (marker :: components) count := ⟨marker, List.mem_cons_self, markerChild⟩
  have markedBelow : ∀ index < count, (Marked (marker :: components) index ↔ Marked components index) := by
    intro index below
    refine ⟨?_, fun ⟨c, hc, hch⟩ => ⟨c, List.mem_cons_of_mem _ hc, hch⟩⟩
    rintro ⟨c, hc, hch⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · rw [markerChild] at hch; simp at hch; omega
    · exact ⟨c, hmem, hch⟩
  have half := WellLocated.embed (relabel := id) (total := count + 1) (bigger := marker :: components)
    (placeBig := here) (isLocBig := isLoc) well (fun _ _ same => same)
    (.inr ⟨count, Nat.lt_succ_self _, by simp [rename_id, liftBVars], markedTop⟩)
    (fun _ below => by simp; omega) markedBelow
    (fun pattern isVar => by
      rw [rename_id]
      exact insideLoc_succ_under (under := underLocation isLoc) markedBelow (by simp [markedTop, underLocation])
        (fun _ => Iff.rfl) (fun _ => Iff.rfl) pattern isVar)
  rw [map_rename_id] at half
  have markerPlace : placeAt marker = some (liftBVars 0 (count + 1) here) := by
    rw [markerIs, placeAt_ofMarker isMarker, shiftName_eq, liftBVars_par_outer, Nat.add_comm]
  have wellNested : Nested count components := well.nested
  refine WellLocated.of_component_ok hereLoc (fun index => ?_)
    ((nested_close_of_kinds wellNested kinds).cons_outside fun index isPlaced => by
      rw [markerPlace, Option.some.injEq] at isPlaced
      by_contra small; exact liftBVars_ne_bvar count here (by omega) isPlaced)
    (fun component member => ?_)
  · rw [List.filter_cons]
    by_cases equal : index = count
    · subst equal
      rw [ite_eq_left (by simp [markerChild]), List.length_cons, List.filter_eq_nil_iff.mpr]
      · simp
      intro c hc hch
      obtain ⟨_, below, same⟩ := childOf_bvar_of_kind (kinds c hc) (by simpa using hch)
      simp at same; omega
    · rw [ite_eq_right (by simp [markerChild, Ne.symm equal])]
      exact well.unique index
  · rcases List.mem_cons.mp member with rfl | inComponents
    · refine ⟨.marker isMarker (Nat.lt_succ_self _),
        fun at' h => .inl ((Option.some.inj (markerPlace.symm.trans h)).symm),
        fun found isName => ?_,
        fun _ _ _ _ isCap listed => by
          obtain ⟨rfl, -⟩ := Pattern.apply.inj (markerIs.symm.trans isCap)
          exact absurd listed (not_capability_of_marker isMarker),
        fun _ _ isRep _ => by simp [markerIs] at isRep,
        fun _ isRep => by simp [markerIs] at isRep,
        fun _ isMsg => by simp only [markerIs, messageOf] at isMsg; split_ifs at isMsg with h; subst h; simp [markers] at isMarker,
        fun _ _ _ isCap => by obtain ⟨rfl, -⟩ := Pattern.apply.inj (markerIs.symm.trans isCap); simp [markers] at isMarker,
        fun _ _ _ _ isIn _ => by simp [markerIs] at isIn⟩
      simp only [markerIs, nameOf, ite_eq_left isMarker, Option.some.injEq] at isName
      subst isName
      refine ⟨by cases name <;> simp_all [isVariable, liftBVars], fun inside => nameApart ?_⟩
      cases name with
      | bvar index =>
          simp only [liftBVars, Nat.zero_le, ite_true, insideLoc] at inside
          cases index with
          | zero => trivial
          | succ rest =>
              split_ifs at inside with tooSmall
              · omega
              · simpa [underLocation, show rest + 1 + count - (count + 1) = rest by omega] using inside
      | fvar _ => simpa [liftBVars, insideLoc, underLocation] using inside
      | _ => simp [isVariable] at nameVar
    · exact half component inComponents

/-! ## What a well-located block uses from outside -/

open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn freeIn_bvar freeIn_apply freeIn_lambda)

theorem not_freeIn_fvar {index : Nat} {name : String} : ¬ FreeIn index (.fvar name) := by
  intro free; cases free

/-- **A message's bound variables are ones it uses.** -/
theorem freeIn_of_messageVariables : ∀ {message : Pattern} {index : Nat},
    Pattern.bvar index ∈ messageVariables message → FreeIn index message
  | .bvar _, _, member => by
      simp only [messageVariables, List.mem_singleton, Pattern.bvar.injEq] at member
      subst member; exact .bvar _
  | .apply _ [name], _, member =>
      freeIn_apply.mpr ⟨name, List.mem_singleton_self _,
        freeIn_of_messageVariables (by simpa [messageVariables] using member)⟩
  | .apply _ [first, second], _, member =>
      (List.mem_append.mp (by simpa [messageVariables] using member)).elim
        (fun h => freeIn_apply.mpr ⟨first, by simp, freeIn_of_messageVariables h⟩)
        (fun h => freeIn_apply.mpr ⟨second, by simp, freeIn_of_messageVariables h⟩)
  | .fvar _, _, member | .apply _ [], _, member | .apply _ (_ :: _ :: _ :: _), _, member
  | .lambda _ _, _, member | .multiLambda _ _ _, _, member
  | .subst _ _, _, member | .collection _ _ _, _, member => by simp [messageVariables] at member

/-- **A renamed scoped message keeps apart from locations** when the renamed variables in scope and the free names
are no locations. -/
theorem messageVariables_apart {isLoc : Pattern → Prop} {relabel : Nat → Nat} {depth : Nat}
    (namesApart : ∀ index < depth, ¬ isLoc (.bvar (relabel index))) (fvarsApart : ∀ name, ¬ isLoc (.fvar name))
    {message : Pattern} (inScope : message.isWellScopedAt depth = true) :
    ∀ name ∈ messageVariables (rename relabel message), ¬ isLoc name := by
  intro name member
  rw [messageVariables_rename] at member
  obtain ⟨original, inOriginal, rfl⟩ := List.mem_map.mp member
  cases original with
  | bvar index => simpa [rename_bvar] using namesApart index ((freeIn_of_messageVariables inOriginal).lt_of_scoped inScope)
  | fvar name => simpa [rename_fvar] using fvarsApart name
  | _ => exact absurd (isVariable_of_messageVariables inOriginal) (by simp [isVariable])

/-- **A variable a message uses is one of its variables.** -/
theorem freeIn_messageVariables : ∀ {message : Pattern} {index : Nat}, isMessage message = true →
    FreeIn index message → Pattern.bvar index ∈ messageVariables message
  | .bvar _, _, _, free => by rw [freeIn_bvar] at free; subst free; simp [messageVariables]
  | .fvar _, _, _, free => absurd free not_freeIn_fvar
  | .apply _ [], _, _, free => by obtain ⟨_, member, _⟩ := freeIn_apply.mp free; simp at member
  | .apply _ [name], _, isMsg, free => by
      simp only [isMessage, Bool.and_eq_true] at isMsg
      obtain ⟨argument, member, freeArgument⟩ := freeIn_apply.mp free
      simp only [List.mem_singleton] at member; subst member
      cases argument with
      | bvar _ => rw [freeIn_bvar] at freeArgument; subst freeArgument; simp [messageVariables]
      | fvar _ => exact absurd freeArgument not_freeIn_fvar
      | _ => simp [isVariable] at isMsg
  | .apply _ [first, second], _, isMsg, free => by
      simp only [isMessage, Bool.and_eq_true] at isMsg
      obtain ⟨argument, member, freeArgument⟩ := freeIn_apply.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      simp only [messageVariables, List.mem_append]
      exact member.elim (fun h => .inl (freeIn_messageVariables isMsg.1.2 (h ▸ freeArgument)))
        (fun h => .inr (freeIn_messageVariables isMsg.2 (h ▸ freeArgument)))
  | .apply _ (_ :: _ :: _ :: _), _, isMsg, _ | .lambda _ _, _, isMsg, _
  | .multiLambda _ _ _, _, isMsg, _ | .subst _ _, _, isMsg, _ | .collection _ _ _, _, isMsg, _ => by
      simp [isMessage] at isMsg

/-- **A well-located block uses from outside only its place and names that are no locations.** -/
theorem WellLocated.freeIn_outer {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex}
    (well : WellLocated isLoc place form) : LocVariables isLoc →
    ∀ component ∈ form.components, ∀ index, FreeIn index component → form.count ≤ index →
      Pattern.bvar (index - form.count) = place ∨ ¬ isLoc (.bvar (index - form.count)) := by
  induction well with
  | @intro isLoc place count components placeLoc kinds placed _ names _ _ repsPlaced _ messages _
      _ capsIH repsIH capContsIH bodiesIH =>
      intro locVariables component member index free above
      change count ≤ index at above
      change Pattern.bvar (index - count) = place ∨ ¬ isLoc (.bvar (index - count))
      have notBelow : ¬ index < count := by omega
      have atPlace : ∀ at', placeAt component = some at' → FreeIn index at' →
          Pattern.bvar (index - count) = place ∨ ¬ isLoc (.bvar (index - count)) := by
        intro at' found freeAt
        rcases placed component member at' found with rfl | ⟨_, _, rfl, -⟩
        · have isVar := locVariables place placeLoc
          cases place with
          | bvar outer =>
              simp only [liftBVars, Nat.zero_le, ite_true, freeIn_bvar] at freeAt
              exact .inl (congrArg Pattern.bvar (by omega))
          | fvar _ => simp [liftBVars] at freeAt; exact absurd freeAt not_freeIn_fvar
          | _ => simp [isVariable] at isVar
        · rw [freeIn_bvar] at freeAt; omega
      have atName : ∀ name, nameOf component = some name → FreeIn index name → ¬ isLoc (.bvar (index - count)) := by
        intro name found freeName
        obtain ⟨isVar, apart⟩ := names component member name found
        cases name with
        | bvar _ => rw [freeIn_bvar] at freeName; subst freeName; simpa [insideLoc, notBelow] using apart
        | fvar _ => exact absurd freeName not_freeIn_fvar
        | _ => simp [isVariable] at isVar
      have atMessage : ∀ message, messageOf component = some message → FreeIn index message →
          ¬ isLoc (.bvar (index - count)) := fun message found freeMessage => by
        obtain ⟨isMsg, apart⟩ := messages component member message found
        simpa [insideLoc, notBelow] using apart _ (freeIn_messageVariables isMsg freeMessage)
      have inner : ∀ at' block, placeAt component = some at' →
          (∀ c' ∈ (decompose locatedBlock block).components, ∀ i', FreeIn i' c' →
            (decompose locatedBlock block).count ≤ i' →
            Pattern.bvar (i' - (decompose locatedBlock block).count) = at' ∨
              ¬ insideLoc isLoc count components (.bvar (i' - (decompose locatedBlock block).count))) →
          FreeIn index block → Pattern.bvar (index - count) = place ∨ ¬ isLoc (.bvar (index - count)) := by
        intro at' block found recurse freeBlock
        obtain ⟨c', hc', hf'⟩ :=
          (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.freeIn_decompose (block := locatedBlock) block index).mp freeBlock
        rcases recurse c' hc' _ hf' (Nat.le_add_left _ _) with same | apart
        · rw [Nat.add_sub_cancel] at same
          exact atPlace at' found (same ▸ .bvar index)
        · rw [Nat.add_sub_cancel] at apart
          exact .inr (by simpa [insideLoc, notBelow] using apart)
      have innerBody : ∀ at' body, placeAt component = some at' →
          (∀ c' ∈ (decompose locatedBlock body).components, ∀ i', FreeIn i' c' →
            (decompose locatedBlock body).count ≤ i' →
            Pattern.bvar (i' - (decompose locatedBlock body).count) = liftBVars 0 1 at' ∨
              ¬ underName (insideLoc isLoc count components) (.bvar (i' - (decompose locatedBlock body).count))) →
          FreeIn (index + 1) body → Pattern.bvar (index - count) = place ∨ ¬ isLoc (.bvar (index - count)) := by
        intro at' body found recurse freeBody
        obtain ⟨c', hc', hf'⟩ :=
          (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.freeIn_decompose (block := locatedBlock) body (index + 1)).mp freeBody
        rcases recurse c' hc' _ hf' (Nat.le_add_left _ _) with same | apart
        · rw [Nat.add_sub_cancel] at same
          have atIs : at' = .bvar index := by
            cases at' with
            | bvar _ => simp only [liftBVars, Nat.zero_le, ite_true, Pattern.bvar.injEq] at same; exact congrArg _ (by omega)
            | _ => simp [liftBVars] at same
          exact atPlace at' found (atIs ▸ .bvar index)
        · rw [Nat.add_sub_cancel] at apart
          exact .inr (by simpa [underName, insideLoc, notBelow] using apart)
      cases kinds component member with
      | @marker label parent name childIndex isMarker below =>
          obtain ⟨argument, inArguments, freeArgument⟩ := freeIn_apply.mp free
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
          rcases inArguments with rfl | rfl | rfl
          · exact atPlace _ (placeAt_ofMarker isMarker _ _ _) freeArgument
          · rw [freeIn_bvar] at freeArgument; omega
          · exact .inr (atName _ (by simp [nameOf, isMarker]) freeArgument)
      | @capability label at' name continuation listed =>
          obtain ⟨argument, inArguments, freeArgument⟩ := freeIn_apply.mp free
          have found : placeAt (.apply label [at', name, continuation]) = some at' := by
            simp only [capabilities, List.mem_cons, List.not_mem_nil, or_false] at listed
            rcases listed with rfl | rfl | rfl <;> rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
          rcases inArguments with rfl | rfl | rfl
          · exact atPlace _ found freeArgument
          · exact .inr (atName _ (by simp [nameOf, not_marker_of_capability listed, listed]) freeArgument)
          · exact inner at' _ found (capsIH _ member label at' name _ rfl listed
              (insideLoc_locVariables isLoc count components)) freeArgument
      | @replication arg =>
          obtain ⟨argument, inArguments, freeArgument⟩ := freeIn_apply.mp free
          simp only [List.mem_singleton] at inArguments; subst inArguments
          have hasPlace := repsPlaced _ member argument rfl
          cases found : placeAt (Pattern.apply "LRep" [argument]) with
          | none => simp [found] at hasPlace
          | some at' =>
              exact inner at' _ found (repsIH _ member argument at' rfl found
                (insideLoc_locVariables isLoc count components)) freeArgument
      | @cap at' message continuation =>
          obtain ⟨argument, inArguments, freeArgument⟩ := freeIn_apply.mp free
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
          rcases inArguments with rfl | rfl | rfl
          · exact atPlace _ (by rfl) freeArgument
          · exact .inr (atMessage _ (by simp [messageOf]) freeArgument)
          · exact inner at' _ (by rfl) (capContsIH _ member at' message _ rfl
              (insideLoc_locVariables isLoc count components)) freeArgument
      | @input label at' binder body listed =>
          obtain ⟨argument, inArguments, freeArgument⟩ := freeIn_apply.mp free
          have found : placeAt (.apply label [at', .lambda binder body]) = some at' := by
            simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at listed
            rcases listed with rfl | rfl <;> rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
          rcases inArguments with rfl | rfl
          · exact atPlace _ found freeArgument
          · exact innerBody at' body found (bodiesIH _ member label at' binder body rfl listed
              (underName_locVariables _)) (freeIn_lambda.mp freeArgument)
      | @output label at' message listed =>
          obtain ⟨argument, inArguments, freeArgument⟩ := freeIn_apply.mp free
          have found : placeAt (.apply label [at', message]) = some at' := by
            simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at listed
            rcases listed with rfl | rfl <;> rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
          rcases inArguments with rfl | rfl
          · exact atPlace _ found freeArgument
          · exact .inr (atMessage _ (by simp [messageOf, listed]) freeArgument)

end Mettapedia.Languages.ProcessCalculi.Ambient.Decoding
