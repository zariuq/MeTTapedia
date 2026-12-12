module

public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingSubstitution

/-!
# A well-located block receiving an assignment

A well-located block whose outside receives an assignment stays well-located (`WellLocated.substituteOuter`), when the
assignment sends names to variables and messages to messages, sends a variable to a location exactly when the
variable is one, and sends a variable that is no location to terms whose variables are no locations. Inside the block
its own restrictions are untouched, so the locations its markers place ambients at stay its locations
(`marked_substitute`), and locations, names and messages read through the assignment as they read before
(`insideLoc_substitute`, `insideLoc_apart`).

In particular an input's body, receiving a message whose variables are no locations, is a well-located block at the
input's place (`WellLocated.instantiate`).

## References

- Luca Cardelli and Andrew D. Gordon, "Mobile Ambients", *Theoretical Computer Science*
  240(1):177–213 (2000), §4 (objective/subjective communication and substitution into input bodies).
- L. Gregory Meredith and Matthias Radestock, "Namespace Logic: A Logic for a Reflective
  Higher-Order Calculus", *ENTCS* 141(5):49–67 (2005).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (capType)

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVar)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment substitute lift lift_zero substituteList_eq_map
  substitute_liftBVars single substitute_single_eq_instantiateBVar)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex Members decompose liftBVars_eq_rename
  decompose_substitute decompose_sound)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType single_messages shiftName_eq_liftBVars
  substitute_single_shiftName)

/-! ## Names, messages and children under substitution -/

theorem lift_apply_below {assignment : Assignment} {count index : Nat} (below : index < count) :
    lift count assignment index = .bvar index := substitute_lift_below below

/-- Names receive variables past a block's restrictions. -/
theorem names_liftN {bound : List TypeExpr} {assignment : Assignment}
    (names : ∀ index, bound[index]? = some nameType → isVariable (assignment index) = true) (count : Nat) :
    ∀ index, (List.replicate count nameType ++ bound)[index]? = some nameType →
      isVariable (lift count assignment index) = true := by
  intro index found
  unfold Mettapedia.OSLF.MeTTaIL.ContextSubstitution.lift
  split_ifs with below
  · rfl
  · rw [isVariable_lift]
    apply names
    rwa [List.getElem?_append_right (by simp; omega), List.length_replicate] at found

/-- Names receive variables past a binder. -/
theorem names_cons {bound : List TypeExpr} {assignment : Assignment}
    (names : ∀ index, bound[index]? = some nameType → isVariable (assignment index) = true) (sort : TypeExpr) :
    ∀ index, (sort :: bound)[index]? = some nameType → isVariable (lift 1 assignment index) = true := by
  intro index found
  cases index with
  | zero => rfl
  | succ index =>
      unfold Mettapedia.OSLF.MeTTaIL.ContextSubstitution.lift
      rw [ite_eq_right (by omega), isVariable_lift, Nat.add_sub_cancel]
      exact names index (by simpa using found)

/-- A message places no ambient. -/
theorem childOf_message {message : Pattern} (isMsg : isMessage message = true) : childOf message = none := by
  match message, isMsg with
  | .bvar _, _ | .fvar _, _ | .apply _ [], _ | .apply _ [_], _ | .apply _ [_, _], _ => rfl

/-- **A substituted marker places its ambient at the substituted location.** -/
theorem childOf_substitute {assignment : Assignment} (messages : ∀ index, isMessage (assignment index) = true)
    (component : Pattern) : childOf (substitute assignment component) = (childOf component).map (substitute assignment) := by
  cases component with
  | bvar index => exact childOf_message (messages index)
  | apply _ arguments =>
      match arguments with
      | [_, _, _] => simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil, childOf]; split_ifs <;> rfl
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [substitute, substituteList_eq_map, childOf]
  | _ => simp [substitute, childOf]

/-- A message holds no name. -/
theorem nameOf_message {message : Pattern} (isMsg : isMessage message = true) : nameOf message = none := by
  match message, isMsg with
  | .bvar _, _ | .fvar _, _ | .apply _ [], _ | .apply _ [_], _ | .apply _ [_, _], _ => rfl

theorem nameOf_substitute {assignment : Assignment} (messages : ∀ index, isMessage (assignment index) = true)
    (component : Pattern) : nameOf (substitute assignment component) = (nameOf component).map (substitute assignment) := by
  cases component with
  | bvar index => exact nameOf_message (messages index)
  | apply _ arguments =>
      match arguments with
      | [_, _, _] => simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil, nameOf]; split_ifs <;> rfl
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [substitute, substituteList_eq_map, nameOf]
  | _ => simp [substitute, nameOf]

/-- A message holds no message of a component. -/
theorem messageOf_message {message : Pattern} (isMsg : isMessage message = true) : messageOf message = none := by
  match message, isMsg with
  | .bvar _, _ | .fvar _, _ | .apply _ [], _ | .apply _ [_], _ => rfl
  | .apply _ [_, _], isMsg =>
      simp only [isMessage, Bool.and_eq_true, beq_iff_eq] at isMsg
      obtain ⟨⟨rfl, -⟩, -⟩ := isMsg
      simp [messageOf, outputs]

theorem messageOf_substitute {assignment : Assignment} (messages : ∀ index, isMessage (assignment index) = true)
    (component : Pattern) :
    messageOf (substitute assignment component) = (messageOf component).map (substitute assignment) := by
  cases component with
  | bvar index => exact messageOf_message (messages index)
  | apply _ arguments =>
      match arguments with
      | [_, _, _] | [_, _] => simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil, messageOf]; split_ifs <;> rfl
      | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [substitute, substituteList_eq_map, messageOf]
  | _ => simp [substitute, messageOf]

/-- **The variables of a substituted message are the variables of what its variables receive.** -/
theorem messageVariables_substitute {assignment : Assignment} : ∀ (message : Pattern) {name : Pattern},
    name ∈ messageVariables (substitute assignment message) →
      ∃ held ∈ messageVariables message, name ∈ messageVariables (substitute assignment held)
  | .bvar index, _, member => ⟨.bvar index, by simp [messageVariables], member⟩
  | .fvar other, _, member => ⟨.fvar other, by simp [messageVariables], member⟩
  | .apply _ [inner], _, member => by
      simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil, messageVariables] at member
      obtain ⟨held, inInner, inImage⟩ := messageVariables_substitute inner member
      exact ⟨held, by simpa [messageVariables] using inInner, inImage⟩
  | .apply _ [first, second], _, member => by
      simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil, messageVariables, List.mem_append] at member
      rcases member with inFirst | inSecond
      · obtain ⟨held, inOrig, inImg⟩ := messageVariables_substitute first inFirst
        exact ⟨held, by simp [messageVariables, inOrig], inImg⟩
      · obtain ⟨held, inOrig, inImg⟩ := messageVariables_substitute second inSecond
        exact ⟨held, by simp [messageVariables, inOrig], inImg⟩
  | .apply _ [], _, member | .apply _ (_ :: _ :: _ :: _), _, member
  | .lambda _ _, _, member | .multiLambda _ _ _, _, member | .subst _ _, _, member
  | .collection _ _ _, _, member => by simp [substitute, substituteList_eq_map, messageVariables] at member

/-- The variables of a lifted message are its variables, lifted. -/
theorem messageVariables_lift (count : Nat) (message : Pattern) :
    messageVariables (liftBVars 0 count message) = (messageVariables message).map (liftBVars 0 count) := by
  rw [liftBVars_eq_rename, messageVariables_rename]
  simp only [List.map_inj_left]
  intro _ _; rw [liftBVars_eq_rename]

/-! ## Locations under substitution -/

/-- **A block's locations stay its locations**: its markers place ambients at its own restrictions, which the
assignment past them does not reach. -/
theorem marked_substitute {count : Nat} {assignment : Assignment}
    (messages : ∀ index, isMessage (assignment index) = true) {components : List Pattern}
    (kinds : ∀ component ∈ components, ComponentKind count component) {index : Nat} :
    Marked (components.map (substitute (lift count assignment))) index ↔ Marked components index := by
  constructor
  · rintro ⟨_, member, isChild⟩
    obtain ⟨original, inComponents, rfl⟩ := List.mem_map.mp member
    rw [childOf_substitute (messages_liftN messages count)] at isChild
    obtain ⟨_, found, eqChild⟩ := Option.map_eq_some_iff.mp isChild
    obtain ⟨_, childBelow, rfl⟩ := childOf_bvar_of_kind (kinds original inComponents) found
    rw [substitute_lift_below childBelow] at eqChild
    exact ⟨original, inComponents, eqChild ▸ found⟩
  · rintro ⟨component, member, isChild⟩
    refine ⟨substitute (lift count assignment) component, List.mem_map.mpr ⟨component, member, rfl⟩, ?_⟩
    obtain ⟨_, childBelow, same⟩ := childOf_bvar_of_kind (kinds component member) isChild
    have hlt : index < count := Pattern.bvar.inj same ▸ childBelow
    rw [childOf_substitute (messages_liftN messages count), isChild, Option.map_some, substitute_lift_below hlt]

/-- A lifted pattern is a location inside a block exactly when it is one outside, for locations that are variables. -/
theorem insideLoc_lift_iff {isLoc : Pattern → Prop} (locVariables : LocVariables isLoc) (count : Nat)
    (components : List Pattern) (pattern : Pattern) :
    insideLoc isLoc count components (liftBVars 0 count pattern) ↔ isLoc pattern := by
  cases pattern with
  | bvar _ => simp only [liftBVars, Nat.zero_le, ite_true, insideLoc]; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  | fvar _ => rfl
  | _ => exact ⟨by simp [liftBVars, insideLoc], fun h => by have := locVariables _ h; simp [isVariable] at this⟩

/-- A lifted variable is a location inside a block exactly when it is one outside. -/
theorem insideLoc_lift_variable {isLoc : Pattern → Prop} (count : Nat) (components : List Pattern)
    {pattern : Pattern} (isVar : isVariable pattern = true) :
    insideLoc isLoc count components (liftBVars 0 count pattern) ↔ isLoc pattern := by
  cases pattern with
  | bvar _ => simp only [liftBVars, Nat.zero_le, ite_true, insideLoc]; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  | fvar _ => rfl
  | _ => simp [isVariable] at isVar

/-- A variable is one of a block's restrictions or a lifted variable from outside it. -/
theorem variable_inside_or_outer {pattern : Pattern} (isVar : isVariable pattern = true) (count : Nat) :
    (∃ index < count, pattern = .bvar index) ∨
      ∃ outer, isVariable outer = true ∧ pattern = liftBVars 0 count outer := by
  cases pattern with
  | bvar index =>
      by_cases below : index < count
      · exact .inl ⟨index, below, rfl⟩
      · exact .inr ⟨.bvar (index - count), rfl, by simp [liftBVars]; omega⟩
  | fvar name => exact .inr ⟨.fvar name, rfl, rfl⟩
  | _ => simp [isVariable] at isVar

/-- **Locations inside a block read through an assignment of its outside** as they read before. -/
theorem insideLoc_substitute {isLoc isLoc' : Pattern → Prop} {assignment : Assignment}
    (compat : ∀ pattern, isVariable pattern = true → (isLoc' (substitute assignment pattern) ↔ isLoc pattern))
    (locVariables' : LocVariables isLoc') {count : Nat} {components : List Pattern}
    (sameMarked : ∀ index, Marked (components.map (substitute (lift count assignment))) index ↔
      Marked components index) :
    ∀ pattern, isVariable pattern = true →
      (insideLoc isLoc' count (components.map (substitute (lift count assignment)))
          (substitute (lift count assignment) pattern) ↔ insideLoc isLoc count components pattern) := by
  intro pattern isVar
  rcases variable_inside_or_outer isVar count with ⟨index, below, rfl⟩ | ⟨outer, outerVar, rfl⟩
  · rw [substitute_lift_below below]; simp only [insideLoc, ite_eq_left below]; exact sameMarked index
  · rw [substitute_lift_outer, insideLoc_lift_iff locVariables', insideLoc_lift_variable count components outerVar]
    exact compat outer outerVar

/-- **What no location inside a block receives holds no location**, read through an assignment of the outside. -/
theorem insideLoc_apart {isLoc isLoc' : Pattern → Prop} {assignment : Assignment}
    (apart : ∀ pattern, isVariable pattern = true → ¬ isLoc pattern →
      ∀ name ∈ messageVariables (substitute assignment pattern), ¬ isLoc' name)
    {count : Nat} {components : List Pattern}
    (sameMarked : ∀ index, Marked (components.map (substitute (lift count assignment))) index ↔
      Marked components index) :
    ∀ pattern, isVariable pattern = true → ¬ insideLoc isLoc count components pattern →
      ∀ name ∈ messageVariables (substitute (lift count assignment) pattern),
        ¬ insideLoc isLoc' count (components.map (substitute (lift count assignment))) name := by
  intro pattern isVar notInside name member inside
  rcases variable_inside_or_outer isVar count with ⟨index, below, rfl⟩ | ⟨outer, outerVar, rfl⟩
  · rw [substitute_lift_below below] at member
    simp only [messageVariables, List.mem_singleton] at member; subst member
    simp only [insideLoc, ite_eq_left below] at inside notInside
    exact notInside ((sameMarked index).mp inside)
  · rw [substitute_lift_outer, messageVariables_lift] at member
    obtain ⟨inner, innerIn, rfl⟩ := List.mem_map.mp member
    rw [insideLoc_lift_variable count _ (isVariable_of_messageVariables innerIn)] at inside
    rw [insideLoc_lift_variable count components outerVar] at notInside
    exact apart outer outerVar notInside inner innerIn inside

/-- A lifted pattern is a location under a name binder exactly when it is one outside. -/
theorem underName_lift_iff {isLoc : Pattern → Prop} (locVariables : LocVariables isLoc) (pattern : Pattern) :
    underName isLoc (liftBVars 0 1 pattern) ↔ isLoc pattern := by
  cases pattern with
  | bvar _ => simp [liftBVars, underName]
  | fvar _ => rfl
  | _ => exact ⟨by simp [liftBVars, underName], fun h => by have := locVariables _ h; simp [isVariable] at this⟩

/-- **Locations under a name binder read through an assignment lifted past it** as they read before. -/
theorem underName_substitute {isLoc isLoc' : Pattern → Prop} {assignment : Assignment}
    (compat : ∀ pattern, isVariable pattern = true → (isLoc' (substitute assignment pattern) ↔ isLoc pattern))
    (locVariables' : LocVariables isLoc') :
    ∀ pattern, isVariable pattern = true →
      (underName isLoc' (substitute (lift 1 assignment) pattern) ↔ underName isLoc pattern) := by
  intro pattern isVar
  cases pattern with
  | bvar index =>
      cases index with
      | zero => simp [substitute, Mettapedia.OSLF.MeTTaIL.ContextSubstitution.lift, underName]
      | succ index =>
          show underName isLoc' (lift 1 assignment (index + 1)) ↔ isLoc (.bvar index)
          unfold Mettapedia.OSLF.MeTTaIL.ContextSubstitution.lift
          rw [ite_eq_right (by omega), Nat.add_sub_cancel, underName_lift_iff locVariables']
          exact compat (.bvar index) rfl
  | fvar name => exact compat (.fvar name) rfl
  | _ => simp [isVariable] at isVar

/-- **What no location under a name binder receives holds no location**, through an assignment lifted past it. -/
theorem underName_apart {isLoc isLoc' : Pattern → Prop} {assignment : Assignment}
    (apart : ∀ pattern, isVariable pattern = true → ¬ isLoc pattern →
      ∀ name ∈ messageVariables (substitute assignment pattern), ¬ isLoc' name)
    (locVariables' : LocVariables isLoc') :
    ∀ pattern, isVariable pattern = true → ¬ underName isLoc pattern →
      ∀ name ∈ messageVariables (substitute (lift 1 assignment) pattern), ¬ underName isLoc' name := by
  intro pattern isVar notUnder name member under
  cases pattern with
  | bvar index =>
      cases index with
      | zero =>
          simp [substitute, Mettapedia.OSLF.MeTTaIL.ContextSubstitution.lift, messageVariables] at member
          subst member; simp [underName] at under
      | succ index =>
          have moved : substitute (lift 1 assignment) (.bvar (index + 1)) =
              liftBVars 0 1 (substitute assignment (.bvar index)) := by
            show lift 1 assignment (index + 1) = _
            unfold Mettapedia.OSLF.MeTTaIL.ContextSubstitution.lift
            rw [ite_eq_right (by omega), Nat.add_sub_cancel]; rfl
          rw [moved, messageVariables_lift] at member
          obtain ⟨inner, innerIn, rfl⟩ := List.mem_map.mp member
          rw [underName_lift_iff locVariables'] at under
          exact apart (.bvar index) rfl notUnder inner innerIn under
  | fvar fname =>
      rw [show substitute (lift 1 assignment) (.fvar fname) = liftBVars 0 1 (substitute assignment (.fvar fname)) from rfl,
        messageVariables_lift] at member
      obtain ⟨inner, innerIn, rfl⟩ := List.mem_map.mp member
      rw [underName_lift_iff locVariables'] at under
      exact apart (.fvar fname) rfl notUnder inner innerIn under
  | _ => simp [isVariable] at isVar

/-! ## Typing of what a component holds -/

/-- **A name a typed component holds is a name.** -/
theorem nameOf_typed {free : FreeTypeContext} {bound : List TypeExpr} {component name : Pattern}
    (typed : HasType locatedCalc free bound component procType) (isName : nameOf component = some name) :
    HasType locatedCalc free bound name nameType := by
  cases component with
  | apply _ arguments =>
      match arguments, isName with
      | [_, _, _], isName =>
          simp only [nameOf] at isName
          rcases triple_inv typed with ⟨isMarker, -, thirdTyped⟩ | ⟨listed, secondTyped, -⟩ | ⟨rfl, -, -⟩
          · rw [ite_eq_left isMarker, Option.some.injEq] at isName; exact isName ▸ thirdTyped
          · rw [ite_eq_right (not_marker_of_capability listed), ite_eq_left listed, Option.some.injEq] at isName; exact isName ▸ secondTyped
          · simp [markers, capabilities] at isName
      | [], isName | [_], isName | [_, _], isName | _ :: _ :: _ :: _ :: _, isName => simp [nameOf] at isName
  | _ => simp [nameOf] at isName

/-- **A message a typed component holds is of a sort a communication sends.** -/
theorem messageOf_typed {free : FreeTypeContext} {bound : List TypeExpr} {component message : Pattern}
    (typed : HasType locatedCalc free bound component procType) (isMessageOf : messageOf component = some message) :
    ∃ sort : String, (sort = "Name" ∨ sort = "Cap") ∧ HasType locatedCalc free bound message (.base sort) := by
  cases component with
  | apply _ arguments =>
      match arguments, isMessageOf with
      | [_, _, _], isMessageOf =>
          simp only [messageOf] at isMessageOf
          split_ifs at isMessageOf with isCap
          rw [Option.some.injEq] at isMessageOf; subst isMessageOf isCap
          rcases triple_inv typed with ⟨isMarker, -, -⟩ | ⟨listed, -, -⟩ | ⟨-, secondTyped, -⟩
          · simp [markers] at isMarker
          · simp [capabilities] at listed
          · exact ⟨"Cap", .inr rfl, secondTyped⟩
      | [_, _], isMessageOf =>
          simp only [messageOf] at isMessageOf
          split_ifs at isMessageOf with isOutput
          rw [Option.some.injEq] at isMessageOf; subst isMessageOf
          rcases (pair_inv typed).2 with ⟨_, _, _, listed, -, -⟩ | ⟨_, listed, messageTyped⟩
          · exact absurd isOutput (not_output_of_input (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
              rcases listed with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [inputs]))
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
            rcases listed with ⟨-, rfl⟩ | ⟨-, rfl⟩
            · exact ⟨_, .inl rfl, messageTyped⟩
            · exact ⟨_, .inr rfl, messageTyped⟩
      | [], isMessageOf | [_], isMessageOf | _ :: _ :: _ :: _ :: _, isMessageOf => simp [messageOf] at isMessageOf
  | _ => simp [messageOf] at isMessageOf

/-- What the assignment past a block's restrictions sends to one of them was that restriction. -/
theorem substitute_lift_eq_below {assignment : Assignment} {count index : Nat} {pattern : Pattern}
    (same : substitute (lift count assignment) pattern = .bvar index) (below : index < count) :
    pattern = .bvar index := by
  cases pattern with
  | bvar other =>
      by_cases otherBelow : other < count
      · rwa [substitute_lift_below otherBelow] at same
      · exfalso
        change lift count assignment other = .bvar index at same
        unfold Mettapedia.OSLF.MeTTaIL.ContextSubstitution.lift at same
        rw [ite_eq_right otherBelow] at same
        exact lift_ne_below below same
  | fvar _ => cases same
  | _ => simp [substitute] at same

/-- **A block's locations stay nested** when its outside receives an assignment. -/
theorem Nested.substituteOuter {count : Nat} {components : List Pattern} {assignment : Assignment}
    (messages : ∀ index, isMessage (assignment index) = true) (nested : Nested count components)
    (placesVariables : ∀ component ∈ components, ∀ index, placeAt component = some (.bvar index) →
      isVariable (lift count assignment index) = true) :
    Nested count (components.map (substitute (lift count assignment))) := by
  obtain ⟨depth, grows⟩ := nested
  refine ⟨depth, fun _ member index child below childBelow isPlaced isChild => ?_⟩
  obtain ⟨original, inComponents, rfl⟩ := List.mem_map.mp member
  rw [placeAt_substitute (messages_liftN messages count) (placesVariables original inComponents)] at isPlaced
  rw [childOf_substitute (messages_liftN messages count)] at isChild
  obtain ⟨_, placeFound, placeIs⟩ := Option.map_eq_some_iff.mp isPlaced
  obtain ⟨_, childFound, childIs⟩ := Option.map_eq_some_iff.mp isChild
  rw [substitute_lift_eq_below placeIs below] at placeFound
  rw [substitute_lift_eq_below childIs childBelow] at childFound
  exact grows original inComponents index child below childBelow placeFound childFound

private theorem substitute_eq_apply_inv {count : Nat} {assignment : Assignment} {original : Pattern}
    {label : String} {args : List Pattern} (kind : ComponentKind count original)
    (h : substitute assignment original = .apply label args) :
    ∃ origArgs, original = .apply label origArgs ∧ origArgs.map (substitute assignment) = args := by
  obtain ⟨origLabel, origArgs, rfl, -⟩ := ComponentKind.apply_inv kind
  simp only [substitute, substituteList_eq_map, Pattern.apply.injEq] at h
  exact ⟨origArgs, h.1 ▸ rfl, h.2⟩

variable {free : FreeTypeContext}

/-- **A well-located block whose outside receives an assignment is well-located**, when the assignment sends names
to variables and messages to messages, a variable to a location exactly when the variable is one, and a variable that
is no location to terms whose variables are no locations. -/
theorem WellLocated.substituteOuter {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex}
    (well : WellLocated isLoc place form) :
    ∀ {assignment : Assignment} {isLoc' : Pattern → Prop} {bound : List TypeExpr},
      Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ bound) form.components →
      (∀ index, isMessage (assignment index) = true) →
      (∀ index, bound[index]? = some nameType → isVariable (assignment index) = true) →
      (∀ pattern, isVariable pattern = true → (isLoc' (substitute assignment pattern) ↔ isLoc pattern)) →
      (∀ pattern, isVariable pattern = true → ¬ isLoc pattern →
        ∀ name ∈ messageVariables (substitute assignment pattern), ¬ isLoc' name) →
      LocVariables isLoc' → LocVariables isLoc →
      WellLocated isLoc' (substitute assignment place) (form.substituteOuter assignment) := by
  have signature : Mettapedia.GSLT.LanguageDef.RestrictionBlocks.BlockSignature locatedCalc locatedBlock :=
    Mettapedia.Languages.ProcessCalculi.Ambient.Located.locatedLanguage.toBlockSignature
  induction well with
  | @intro isLoc place count components placeLoc kinds placed unique names caps reps repsPlaced nested messages
      capConts bodies capsIH repsIH capContsIH bodiesIH =>
      intro assignment isLoc' bound typed messagesOf namesOf compat apart locVariables' locVariables
      have messagesL := messages_liftN messagesOf count
      have namesL := names_liftN namesOf count
      have sameMarked : ∀ index, Marked (components.map (substitute (lift count assignment))) index ↔
          Marked components index := fun _ => marked_substitute messagesOf kinds
      have compat' := insideLoc_substitute compat locVariables' sameMarked
      have apart' := insideLoc_apart apart sameMarked
      have innerVariables := insideLoc_locVariables isLoc count components
      have innerVariables' := insideLoc_locVariables isLoc' count (components.map (substitute (lift count assignment)))
      have placesVariables : ∀ component ∈ components, ∀ at', placeAt component = some at' →
          isVariable (substitute (lift count assignment) at') = true := fun c m _ sits => by
        rcases placed c m _ sits with same | ⟨_, below, rfl, -⟩
        · rw [same, substitute_lift_outer, isVariable_lift]
          exact locVariables' _ ((compat place (locVariables place placeLoc)).mpr placeLoc)
        · rw [substitute_lift_below below]; rfl
      have placesOf : ∀ component ∈ components, placeAt (substitute (lift count assignment) component) =
          (placeAt component).map (substitute (lift count assignment)) := fun c m =>
        placeAt_substitute messagesL fun _ sits => placesVariables c m _ sits
      simp only [Prenex.substituteOuter]
      refine .intro ((compat place (locVariables place placeLoc)).mpr placeLoc) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (Nested.substituteOuter messagesOf nested fun c m _ sits => placesVariables c m _ sits) ?_ ?_ ?_
      · intro _ member
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        cases kinds original inC with
        | marker isMarker below =>
            simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil, lift_apply_below below]
            exact .marker isMarker below
        | capability l => simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil]; exact .capability l
        | replication => simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil]; exact .replication
        | cap => simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil]; exact .cap
        | input l => simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil]; exact .input l
        | output l => simp only [substitute, substituteList_eq_map, List.map_cons, List.map_nil]; exact .output l
      · intro _ member _ isPlaced
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        rw [placesOf original inC] at isPlaced
        obtain ⟨originalPlace, found, rfl⟩ := Option.map_eq_some_iff.mp isPlaced
        rcases placed original inC originalPlace found with rfl | ⟨index, below, rfl, isMarked⟩
        · exact .inl (substitute_lift_outer assignment count place)
        · exact .inr ⟨index, below, substitute_lift_below below, (sameMarked index).mpr isMarked⟩
      · intro index
        rw [List.filter_map, List.length_map]
        refine le_trans (le_of_eq ?_) (unique index)
        congr 1
        refine List.filter_congr fun component member => ?_
        simp only [Function.comp, childOf_substitute messagesL]
        cases found : childOf component with
        | none => simp
        | some _ =>
            obtain ⟨_, childBelow, rfl⟩ := childOf_bvar_of_kind (kinds component member) found
            simp only [Option.map_some, substitute_lift_below childBelow]
      · intro _ member _ isName
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        rw [nameOf_substitute messagesL] at isName
        obtain ⟨originalName, found, rfl⟩ := Option.map_eq_some_iff.mp isName
        obtain ⟨isVar, apartName⟩ := names original inC originalName found
        exact ⟨name_substitute namesL (nameOf_typed (typed original inC) found) isVar,
          fun inside => apartName ((compat' originalName isVar).mp inside)⟩
      · intro _ member label _ _ _ isCap listed
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        obtain ⟨origArgs, rfl, hargs⟩ := substitute_eq_apply_inv (kinds _ inC) isCap
        rcases origArgs with _ | ⟨oAt, _ | ⟨oName, _ | ⟨oCont, _ | _⟩⟩⟩ <;> simp at hargs
        obtain ⟨rfl, rfl, rfl⟩ := hargs
        have contTyped : HasType locatedCalc free (List.replicate count nameType ++ bound) oCont procType := by
          rcases triple_inv (typed _ inC) with ⟨isMarker, -, -⟩ | ⟨-, -, third⟩ | ⟨-, -, third⟩
          · exact absurd listed (not_capability_of_marker isMarker)
          · exact third
          · exact third
        rw [decompose_substitute (messages_atomic messagesL)]
        exact capsIH _ inC _ _ _ _ rfl listed (decompose_sound contTyped).1 messagesL namesL compat' apart'
          innerVariables' innerVariables
      · intro _ member _ _ isRep isPlaced
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        rw [placesOf original inC] at isPlaced
        obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp isPlaced
        obtain ⟨origArgs, rfl, hargs⟩ := substitute_eq_apply_inv (kinds _ inC) isRep
        rcases origArgs with _ | ⟨oArg, _ | _⟩ <;> simp at hargs
        subst hargs
        rw [decompose_substitute (messages_atomic messagesL)]
        exact repsIH _ inC _ _ rfl found (decompose_sound (rep_inv (typed _ inC))).1 messagesL namesL
          compat' apart' innerVariables' innerVariables
      · intro _ member _ isRep
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        rw [placesOf original inC]
        obtain ⟨origArgs, rfl, hargs⟩ := substitute_eq_apply_inv (kinds _ inC) isRep
        rcases origArgs with _ | ⟨oArg, _ | _⟩ <;> simp at hargs
        have isSome := repsPlaced _ inC oArg rfl
        cases found : placeAt (Pattern.apply "LRep" [oArg]) with
        | none => rw [found] at isSome; cases isSome
        | some _ => rfl
      · intro _ member _ isMsgOf
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        rw [messageOf_substitute messagesL] at isMsgOf
        obtain ⟨originalMessage, found, rfl⟩ := Option.map_eq_some_iff.mp isMsgOf
        obtain ⟨isMsg, apartMessage⟩ := messages original inC originalMessage found
        obtain ⟨_, sorted, messageTyped⟩ := messageOf_typed (typed original inC) found
        exact ⟨message_substitute messagesL namesL sorted messageTyped isMsg, fun name inVars =>
          let ⟨held, inOrig, inImg⟩ := messageVariables_substitute originalMessage inVars
          apart' held (isVariable_of_messageVariables inOrig) (apartMessage held inOrig) name inImg⟩
      · intro _ member _ _ _ isCapComponent
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        obtain ⟨origArgs, rfl, hargs⟩ := substitute_eq_apply_inv (kinds _ inC) isCapComponent
        rcases origArgs with _ | ⟨oAt, _ | ⟨oMsg, _ | ⟨oCont, _ | _⟩⟩⟩ <;> simp at hargs
        obtain ⟨rfl, rfl, rfl⟩ := hargs
        have contTyped : HasType locatedCalc free (List.replicate count nameType ++ bound) oCont procType := by
          rcases triple_inv (typed _ inC) with ⟨isMarker, -, -⟩ | ⟨listed, -, -⟩ | ⟨-, -, third⟩
          · simp [markers] at isMarker
          · simp [capabilities] at listed
          · exact third
        rw [decompose_substitute (messages_atomic messagesL)]
        exact capContsIH _ inC _ _ _ rfl (decompose_sound contTyped).1 messagesL namesL compat' apart'
          innerVariables' innerVariables
      · intro _ member _ _ _ _ isInput listed
        obtain ⟨original, inC, rfl⟩ := List.mem_map.mp member
        obtain ⟨origArgs, rfl, hargs⟩ := substitute_eq_apply_inv (kinds _ inC) isInput
        rcases origArgs with _ | ⟨oAt, _ | ⟨oSecond, _ | _⟩⟩ <;> simp at hargs
        obtain ⟨rfl, hSec⟩ := hargs
        cases oSecond with
        | lambda _ oBody =>
            simp only [substitute, Pattern.lambda.injEq] at hSec; obtain ⟨rfl, rfl⟩ := hSec
            obtain ⟨_, bodyTyped⟩ : ∃ sort : String, HasType locatedCalc free
                (.base sort :: (List.replicate count nameType ++ bound)) oBody procType := by
              rcases (pair_inv (typed _ inC)).2 with ⟨sort, _, _, -, same, typed'⟩ | ⟨_, listed', -⟩
              · obtain ⟨-, rfl⟩ := Pattern.lambda.inj same; exact ⟨sort, typed'⟩
              · exact absurd listed (not_input_of_output (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed'
                  rcases listed' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [outputs]))
            rw [decompose_substitute (messages_atomic (messages_liftN messagesL 1)),
              ← substitute_lift_outer (lift count assignment) 1 oAt]
            exact bodiesIH _ inC _ _ _ _ rfl listed (decompose_sound bodyTyped).1
              (messages_liftN messagesL 1) (names_cons namesL _) (underName_substitute compat' innerVariables')
              (underName_apart apart' innerVariables') (underName_locVariables _) (underName_locVariables _)
        | bvar other =>
            exact absurd hSec (Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.message_notLambda (messagesL other) _ _)
        | _ => simp [substitute] at hSec

/-- **An input's body, receiving a message whose variables are no locations, is a well-located block at the input's
place.** -/
theorem WellLocated.instantiate {isLoc : Pattern → Prop} {bound : List TypeExpr} {sort : TypeExpr}
    {place body message : Pattern}
    (well : WellLocated (underName isLoc) (liftBVars 0 1 place) (decompose locatedBlock body))
    (typed : HasType locatedCalc free (sort :: bound) body procType)
    (isMsg : isMessage message = true) (nameVar : sort = nameType → isVariable message = true)
    (apartMessage : ∀ name ∈ messageVariables message, ¬ isLoc name) (locVariables : LocVariables isLoc) :
    WellLocated isLoc place (decompose locatedBlock (instantiateBVar message body)) := by
  have signature : Mettapedia.GSLT.LanguageDef.RestrictionBlocks.BlockSignature locatedCalc locatedBlock :=
    Mettapedia.Languages.ProcessCalculi.Ambient.Located.locatedLanguage.toBlockSignature
  have assigned := single_located (isLoc := isLoc) (bound := bound) isMsg nameVar
  have shaped := well.substituteOuter (assignment := single message) (isLoc' := isLoc) (bound := sort :: bound)
    (decompose_sound typed).1 assigned.messages assigned.names
    (fun pattern isVar => by
      cases pattern with
      | bvar index =>
          cases index with
          | zero =>
              simp only [underName, iff_false]
              intro (isLocation : isLoc message)
              have messageVar := locVariables _ isLocation
              refine apartMessage message ?_ isLocation
              cases message <;> simp [messageVariables, isVariable] at messageVar ⊢
          | succ _ => exact Iff.rfl
      | fvar _ => exact Iff.rfl
      | _ => simp [isVariable] at isVar)
    (fun pattern isVar notLocation name member => by
      cases pattern with
      | bvar index =>
          cases index with
          | zero => exact apartMessage name member
          | succ _ =>
              simp only [substitute, single, messageVariables, List.mem_singleton] at member
              exact member ▸ notLocation
      | fvar _ =>
          simp only [substitute, messageVariables, List.mem_singleton] at member
          exact member ▸ notLocation
      | _ => simp [isVariable] at isVar)
    locVariables (underName_locVariables isLoc)
  rw [show substitute (single message) (liftBVars 0 1 place) = place by
    rw [← shiftName_eq_liftBVars, substitute_single_shiftName]] at shaped
  rwa [← substitute_single_eq_instantiateBVar, decompose_substitute (messages_atomic assigned.messages)]

/-- **A sublist of a well-located block's components keeping every location is well-located.** -/
theorem WellLocated.sublist_marked {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components smaller : List Pattern} (well : WellLocated isLoc place ⟨count, components⟩)
    (sub : smaller.Sublist components) (markedSame : ∀ index, Marked smaller index ↔ Marked components index) :
    WellLocated isLoc place ⟨count, smaller⟩ := by
  have locSame : insideLoc isLoc count smaller = insideLoc isLoc count components := by
    funext pattern
    cases pattern with
    | bvar index => simp only [insideLoc]; split_ifs <;> [exact propext (markedSame index); rfl]
    | _ => rfl
  have within : ∀ component ∈ smaller, component ∈ components := fun _ m => sub.subset m
  cases well with
  | intro placeLoc kinds placed unique names caps reps repsPlaced nested messages capConts bodies =>
      exact .intro placeLoc (fun c m => kinds c (within c m))
        (fun c m at' sits => (placed c (within c m) at' sits).imp_right
          fun ⟨i, b, s, mk⟩ => ⟨i, b, s, (markedSame i).mpr mk⟩)
        (fun index => le_trans (sub.filter _).length_le (unique index))
        (fun c m n h => locSame ▸ names c (within c m) n h)
        (fun c m l a n k hc hl => locSame ▸ caps c (within c m) l a n k hc hl)
        (fun c m arg a hr hs => locSame ▸ reps c (within c m) arg a hr hs)
        (fun c m arg hr => repsPlaced c (within c m) arg hr)
        (nested.sublist within)
        (fun c m msg h => locSame ▸ messages c (within c m) msg h)
        (fun c m a msg k hc => locSame ▸ capConts c (within c m) a msg k hc)
        (fun c m l a b bd hi hl => locSame ▸ bodies c (within c m) l a b bd hi hl)

end Mettapedia.Languages.ProcessCalculi.Ambient.Decoding
