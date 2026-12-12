module

public import Mettapedia.Languages.ProcessCalculi.Ambient.ReadMoves
public import Mettapedia.Languages.ProcessCalculi.Ambient.Presentations

/-!
# A reaction read back from the root

A reaction of a well-located block reads back, from the block's root, as a step: the bag of the padded items read at
the root steps to what the reacted components read as there, under the continuation's restrictions. Every place of a
well-located block is reached from its root (`WellLocated.reached`), and the reaction's parts are the capability, the
marker it rewrites and the parts it leaves (`LocRedex.parts_perm`), so the path down to the reaction
(`path_step`) ends in the reaction's step at its place (`open_local`, `enter_local`, `exit_local`).

## References

- Luca Cardelli and Andrew D. Gordon, "Mobile Ambients", *Theoretical Computer Science*
  240(1):177–213 (2000), §2–§3 (reduction rules for `in`, `out`, `open` and structural congruence).
- L. Gregory Meredith and Matthias Radestock, "Namespace Logic: A Logic for a Reflective
  Higher-Order Calculus", *ENTCS* 141(5):49–67 (2005) (spatial/located process presentations).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Steps

open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex Members ProcEquiv sizeList size decompose)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (AmbNuRawStep ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (isVariable Reaches placedAt placeAt childOf readPlaced
  markers capabilities placeAt_ofMarker placeAt_capability triple_inv WellLocated ComponentKind Marked nameOf
  insideLoc childOf_eq_some childOf_bvar_of_kind)

variable {free : FreeTypeContext}

/-! ## Reaching the places of a well-located block -/

/-- **Reaching a marker's place reaches its location.** -/
theorem Reaches.extend {marker child : Pattern} : ∀ {components : List Pattern} {start place : Pattern},
    Reaches components start place → marker ∈ components → placeAt marker = some place →
    childOf marker = some child → Reaches components start child := by
  intro components start place reached
  induction reached with
  | here =>
      intro member isPlaced isChild
      exact .down member (by simp [placedAt, isPlaced]) isChild .here
  | @down components start child' place marker' member' isPlaced' isChild' below recurse =>
      intro member isPlaced isChild
      by_cases same : start = place
      · subst same
        exact .down member (by simp [placedAt, isPlaced]) isChild .here
      · exact .down member' isPlaced' isChild'
          (recurse (List.mem_filter.mpr ⟨member, by simp [placedAt, isPlaced, Ne.symm same]⟩) isPlaced isChild)

/-- **Every place of a well-located block is reached from its root.** -/
theorem WellLocated.reached {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
    (well : WellLocated isLoc place ⟨count, components⟩) :
    ∀ component ∈ components, ∀ at', placeAt component = some at' →
      Reaches components (liftBVars 0 count place) at' := by
  obtain ⟨depth, grows⟩ := well.nested
  have marked : ∀ bound, ∀ index < count, depth index < bound → Marked components index →
      Reaches components (liftBVars 0 count place) (.bvar index) := by
    intro bound
    induction bound with
    | zero => intro _ _ small; omega
    | succ bound recurse =>
        intro index below small ⟨marker, member, isChild⟩
        obtain ⟨label, parent, name, isMarker, rfl⟩ := childOf_eq_some isChild
        have markerPlaced : placeAt (.apply label [parent, .bvar index, name]) = some parent :=
          placeAt_ofMarker isMarker _ _ _
        rcases well.placed _ member parent markerPlaced with atRoot | ⟨parentIndex, parentBelow, rfl, parentMarked⟩
        · exact Reaches.extend (atRoot ▸ .here) member markerPlaced isChild
        · have deeper := grows _ member parentIndex index parentBelow below markerPlaced isChild
          exact Reaches.extend (recurse parentIndex parentBelow (by omega) parentMarked) member markerPlaced isChild
  intro component member at' sits
  rcases well.placed component member at' sits with atRoot | ⟨index, below, rfl, isMarked⟩
  · exact atRoot ▸ .here
  · exact marked _ index below (Nat.lt_succ_self _) isMarked

/-- **A marker of a well-located block holds a variable name.** -/
theorem WellLocated.markersOf {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
    (well : WellLocated isLoc place ⟨count, components⟩) :
    ∀ component ∈ components, ∀ child, childOf component = some child →
      ∃ label parent name, label ∈ markers ∧ component = .apply label [parent, child, name] ∧
        isVariable name = true := by
  intro component member child isChild
  obtain ⟨label, parent, name, isMarker, rfl⟩ := childOf_eq_some isChild
  exact ⟨label, parent, name, isMarker, rfl, (well.names _ member name (by simp [nameOf, isMarker])).1⟩

/-- **A capability of a well-located block holds a variable name.** -/
theorem WellLocated.capabilityName {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} (well : WellLocated isLoc place ⟨count, components⟩) {label : String}
    {at' name continuation : Pattern} (member : .apply label [at', name, continuation] ∈ components)
    (listed : label ∈ capabilities) : isVariable name = true :=
  (well.names _ member name (by
    simp [nameOf, listed, Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.not_marker_of_capability listed])).1

/-- **A capability's continuation in a well-located block is well-located at the capability's place.** -/
theorem WellLocated.continuation {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} (well : WellLocated isLoc place ⟨count, components⟩) {label : String}
    {at' name continuation : Pattern} (member : .apply label [at', name, continuation] ∈ components)
    (listed : label ∈ capabilities) :
    WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock continuation) := by
  cases well with
  | intro _ _ _ _ _ caps _ _ _ _ _ _ => exact caps _ member label at' name continuation rfl listed

/-- A filter keeping at most one keeps no two members of a list. -/
theorem two_kept_absurd {keep : Pattern → Bool} {list rest : List Pattern} {first second : Pattern}
    (atMostOne : (list.filter keep).length ≤ 1) (split : list.Perm (first :: second :: rest))
    (firstKept : keep first = true) (secondKept : keep second = true) : False := by
  have counted := (split.filter keep).length_eq
  rw [List.filter_cons_of_pos firstKept, List.filter_cons_of_pos secondKept] at counted
  simp only [List.length_cons] at counted
  omega

/-! ## The shape of a located reaction -/

namespace LocRedex

/-- **The capability a redex fires.** -/
def capabilityPart : LocRedex → Pattern
  | .move entering _ mover _ _ targetName continuation => .apply (capability entering) [mover, targetName, continuation]
  | .open place _ name continuation => .apply "LOpen" [place, name, continuation]

/-- **The marker a redex rewrites.** -/
def markerPart : LocRedex → Pattern
  | .move entering parent mover target moverName _ _ => .apply "LAmb" [before entering parent target, mover, moverName]
  | .open place location name _ => .apply "LAmb" [place, location, name]

/-- **What the rewritten marker becomes.** -/
def movedPart : LocRedex → Pattern
  | .move entering parent mover target moverName _ _ => .apply "LAmb" [after entering parent target, mover, moverName]
  | .open place location name _ => .apply "LOpened" [place, location, name]

/-- **The parts a redex leaves as they are.** -/
def keptParts : LocRedex → List Pattern
  | .move _ parent _ target _ targetName _ => [.apply "LAmb" [parent, target, targetName]]
  | .open _ _ _ _ => []

/-- **The continuation a redex leaves.** -/
def continuationOf : LocRedex → Pattern
  | .move _ _ _ _ _ _ continuation => continuation
  | .open _ _ _ continuation => continuation

theorem parts_perm (redex : LocRedex) :
    redex.parts.Perm (redex.capabilityPart :: redex.markerPart :: redex.keptParts) := by
  cases redex with
  | move => exact .swap _ _ _
  | «open» => exact .refl _

theorem result_perm (redex : LocRedex) :
    redex.result.Perm (redex.continuationOf :: redex.movedPart :: redex.keptParts) := by
  cases redex with
  | move => exact .swap _ _ _
  | «open» => exact .refl _

end LocRedex

/-! ## The reaction read from the root -/

private theorem mem_filter_not_placedAt {list : List Pattern} {item place place' : Pattern}
    (member : item ∈ list) (sits : placeAt item = some place) (apart : place' ≠ place) :
    item ∈ list.filter fun other => !placedAt place' other :=
  List.mem_filter.mpr ⟨member, by simp [placedAt, sits, Ne.symm apart]⟩

private theorem placeAt_in_touched {item place : Pattern} {touched : List Pattern}
    (sits : placeAt item = some place) (inTouched : place ∈ touched) :
    ∀ x, placeAt item = some x → x ∈ touched := by
  intro x hx; rw [sits, Option.some.injEq] at hx; exact hx ▸ inTouched

/-- **A reaction of a well-located block reads, from the root, as a step**: the bag of the padded items read at the
root steps to what the reacted components read as there, under the continuation's restrictions. -/
theorem root_reacts {isLoc : Pattern → Prop} {place : Pattern} {bound : List TypeExpr} {count : Nat}
    {components : List Pattern} (well : WellLocated isLoc place ⟨count, components⟩)
    (typed : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) components)
    {redex : LocRedex} {rest : List Pattern} (split : components.Perm (redex.parts ++ rest))
    {owned : Nat} {group : List Pattern} (decomposed : decompose locatedBlock redex.continuationOf = ⟨owned, group⟩)
    (fuel : Nat) (enough : 3 * sizeList components + 9 ≤ fuel) :
    ∃ result, AmbNuRawStep
        (.collection .hashBag ((readPlaced fuel (liftBVars 0 count place) components).map padA) none) result ∧
      ProcEquiv ambientCoreCalc ambientBlock free (List.replicate count nameType ++ bound) result
        (Prenex.restricts ambientBlock owned (Prenex.body ambientBlock
          (readPlaced fuel (liftBVars 0 owned (liftBVars 0 count place))
            ((reactList redex.capabilityPart redex.markerPart redex.movedPart components).map (liftBVars 0 owned) ++
              group)))) := by
  have signature : Mettapedia.GSLT.LanguageDef.RestrictionBlocks.BlockSignature locatedCalc locatedBlock :=
    Mettapedia.Languages.ProcessCalculi.Ambient.Located.locatedLanguage.toBlockSignature
  obtain ⟨depth, grows⟩ := well.nested
  have children : ∀ component ∈ components, ∀ child, childOf component = some child →
      ∃ index < count, child = .bvar index := fun component member _ isChild =>
    childOf_bvar_of_kind (well.kinds component member) isChild
  have unique := well.unique_any
  have markersOf := WellLocated.markersOf well
  have partsIn : ∀ part ∈ redex.capabilityPart :: redex.markerPart :: redex.keptParts, part ∈ components :=
    fun part member => split.symm.subset (List.mem_append_left _ ((LocRedex.parts_perm redex).symm.subset member))
  have capabilityIn := partsIn _ List.mem_cons_self
  have markerIn := partsIn _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have keptIn : ∀ part ∈ redex.keptParts, part ∈ components := fun part member =>
    partsIn part (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
  have twoParts : components.Perm (redex.markerPart :: redex.capabilityPart :: (redex.keptParts ++ rest)) :=
    split.trans (((LocRedex.parts_perm redex).append_right rest).trans (.swap _ _ _))
  have continuationFacts : ∀ {label : String} {at' name : Pattern},
      redex.capabilityPart = .apply label [at', name, redex.continuationOf] → label ∈ capabilities →
      (∀ component ∈ group, ∀ at'', placeAt component = some at'' →
        at'' = liftBVars 0 owned at' ∨ ∃ index < owned, at'' = .bvar index) ∧
      (∀ component ∈ group, ∀ child, childOf component = some child → ∃ index < owned, child = .bvar index) ∧
      Members locatedCalc locatedBlock free (List.replicate owned nameType ++ (List.replicate count nameType ++ bound))
        group := by
    intro label at' name shape listed
    rw [shape] at capabilityIn
    have inner := WellLocated.continuation well capabilityIn listed
    rw [decomposed] at inner
    have continuationTyped : HasType locatedCalc free (List.replicate count nameType ++ bound) redex.continuationOf
        procType := by
      rcases triple_inv (typed _ capabilityIn) with ⟨isMarker, -, -⟩ | ⟨-, -, third⟩ | ⟨-, -, third⟩
      · exact absurd listed (Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.not_capability_of_marker isMarker)
      · exact third
      · exact third
    have sound := (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.decompose_sound (language := locatedCalc)
      (block := locatedBlock) continuationTyped).1
    rw [decomposed] at sound
    exact ⟨fun c m a s => (inner.placed c m a s).imp_right fun ⟨i, b, e, _⟩ => ⟨i, b, e⟩,
      fun c m _ h => childOf_bvar_of_kind (inner.kinds c m) h, sound⟩
  have placeTyped : ∀ {label : String} {first second third : Pattern},
      Pattern.apply label [first, second, third] ∈ components →
      HasType locatedCalc free (List.replicate count nameType ++ bound) first nameType := fun member =>
    triple_first (typed _ member)
  have namesTyped : ∀ {label : String} {first second third : Pattern},
      Pattern.apply label [first, second, third] ∈ components → label ∈ markers →
      HasType locatedCalc free (List.replicate count nameType ++ bound) second nameType ∧
        HasType locatedCalc free (List.replicate count nameType ++ bound) third nameType := by
    intro label first second third member isMarker
    rcases triple_inv (typed _ member) with ⟨-, second', third'⟩ | ⟨listed, -, -⟩ | ⟨rfl, -, -⟩
    · exact ⟨second', third'⟩
    · exact absurd listed (Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.not_capability_of_marker isMarker)
    · simp [markers] at isMarker
  have ambMarker : "LAmb" ∈ markers := by simp [markers]
  have openedMarker : "LOpened" ∈ markers := by simp [markers]
  cases redex with
  | «open» at' location name continuation =>
      simp only [LocRedex.capabilityPart, LocRedex.markerPart, LocRedex.movedPart, LocRedex.continuationOf]
        at capabilityIn markerIn decomposed continuationFacts ⊢
      have openListed : "LOpen" ∈ capabilities := by simp [capabilities]
      obtain ⟨groupPlaced, groupChildren, groupTyped⟩ := continuationFacts rfl openListed
      have nameVar : isVariable name = true := (well.names _ markerIn name (by simp [nameOf, markers])).1
      obtain ⟨locationTyped, nameTyped⟩ := namesTyped markerIn ambMarker
      have marker'Typed := Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.opened_typed
        (placeTyped markerIn) locationTyped nameTyped
      have capabilityAt := placeAt_capability openListed at' name continuation
      have markerAt := placeAt_ofMarker ambMarker at' location name
      exact path_step (redexPlace := at') (touched := [at']) (home := at')
        (Holds := fun list => Pattern.apply "LOpen" [at', name, continuation] ∈ list ∧
          Pattern.apply "LAmb" [at', location, name] ∈ list) (extra := 6)
        children grows unique markersOf typed groupPlaced groupTyped marker'Typed List.mem_cons_self
        (placeAt_in_touched capabilityAt (by simp)) (placeAt_in_touched markerAt (by simp))
        (placeAt_in_touched (placeAt_ofMarker openedMarker at' location name) (by simp))
        (fun list place' holds notTouched => by
          have apart : place' ≠ at' := fun same => notTouched (same ▸ List.mem_cons_self)
          exact ⟨mem_filter_not_placedAt holds.1 capabilityAt apart,
            mem_filter_not_placedAt holds.2 markerAt apart⟩)
        (fun list holds start reached' x inTouched => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inTouched; exact inTouched ▸ reached')
        (fun list holds => ⟨_, holds.1, by simp [placedAt, capabilityAt]⟩)
        (fun list holds sub fuel' enough' => open_local children grows unique typed nameVar decomposed
          groupPlaced groupChildren groupTyped sub holds.1 holds.2 fuel' (by omega))
        (WellLocated.reached well _ capabilityIn at' capabilityAt) rfl (List.Sublist.refl _)
        ⟨capabilityIn, markerIn⟩ fuel (by omega)
  | move entering parent mover target moverName targetName continuation =>
      cases entering with
      | true =>
          simp only [LocRedex.capabilityPart, LocRedex.markerPart, LocRedex.movedPart, LocRedex.continuationOf,
            LocRedex.keptParts, LocRedex.capability, LocRedex.before, LocRedex.after, ite_true]
            at capabilityIn markerIn keptIn twoParts decomposed continuationFacts ⊢
          have inListed : "LIn" ∈ capabilities := by simp [capabilities]
          obtain ⟨groupPlaced, groupChildren, groupTyped⟩ := continuationFacts rfl inListed
          have destinationIn := keptIn _ List.mem_cons_self
          have moverNameVar : isVariable moverName = true :=
            (well.names _ markerIn moverName (by simp [nameOf, markers])).1
          have targetNameVar := WellLocated.capabilityName well capabilityIn inListed
          have apartTargets : mover ≠ target := fun same =>
            two_kept_absurd (keep := fun component => childOf component == some mover) (unique mover)
              (twoParts.trans (.cons _ (.swap _ _ _))) (by simp [childOf, markers]) (by simp [same, childOf, markers])
          obtain ⟨moverTyped, moverNameTyped⟩ := namesTyped markerIn ambMarker
          obtain ⟨targetTyped, -⟩ := namesTyped destinationIn ambMarker
          have marker'Typed := Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.marker_typed
            targetTyped moverTyped moverNameTyped
          have capabilityAt := placeAt_capability inListed mover targetName continuation
          have destinationAt := placeAt_ofMarker ambMarker parent target targetName
          have markerAt := placeAt_ofMarker ambMarker parent mover moverName
          exact path_step (redexPlace := parent) (touched := [parent, mover, target]) (home := mover)
            (Holds := fun list => Pattern.apply "LAmb" [parent, mover, moverName] ∈ list ∧
              Pattern.apply "LIn" [mover, targetName, continuation] ∈ list ∧
              Pattern.apply "LAmb" [parent, target, targetName] ∈ list) (extra := 6)
            children grows unique markersOf typed groupPlaced groupTyped marker'Typed (by simp)
            (placeAt_in_touched capabilityAt (by simp)) (placeAt_in_touched markerAt (by simp))
            (placeAt_in_touched (placeAt_ofMarker ambMarker target mover moverName) (by simp))
            (fun list place' holds notTouched => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at notTouched
              exact ⟨mem_filter_not_placedAt holds.1 markerAt notTouched.1,
                mem_filter_not_placedAt holds.2.1 capabilityAt notTouched.2.1,
                mem_filter_not_placedAt holds.2.2 destinationAt notTouched.1⟩)
            (fun list holds start reached' x inTouched => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at inTouched
              rcases inTouched with rfl | rfl | rfl
              · exact reached'
              · exact Reaches.extend reached' holds.1 markerAt (by simp [childOf, markers])
              · exact Reaches.extend reached' holds.2.2 destinationAt (by simp [childOf, markers]))
            (fun list holds => ⟨_, holds.2.2, by simp [placedAt, destinationAt]⟩)
            (fun list holds sub fuel' enough' => enter_local children grows unique typed moverNameVar targetNameVar
              decomposed groupPlaced groupChildren groupTyped sub holds.1 holds.2.1 holds.2.2 apartTargets fuel'
              enough')
            (WellLocated.reached well _ destinationIn parent destinationAt) rfl (List.Sublist.refl _)
            ⟨markerIn, capabilityIn, destinationIn⟩ fuel (by omega)
      | false =>
          simp only [LocRedex.capabilityPart, LocRedex.markerPart, LocRedex.movedPart, LocRedex.continuationOf,
            LocRedex.keptParts, LocRedex.capability, LocRedex.before, LocRedex.after, Bool.false_eq_true, ite_false]
            at capabilityIn markerIn keptIn twoParts decomposed continuationFacts ⊢
          have outListed : "LOut" ∈ capabilities := by simp [capabilities]
          obtain ⟨groupPlaced, groupChildren, groupTyped⟩ := continuationFacts rfl outListed
          have destinationIn := keptIn _ List.mem_cons_self
          have moverNameVar : isVariable moverName = true :=
            (well.names _ markerIn moverName (by simp [nameOf, markers])).1
          have targetNameVar := WellLocated.capabilityName well capabilityIn outListed
          obtain ⟨moverTyped, moverNameTyped⟩ := namesTyped markerIn ambMarker
          have marker'Typed := Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.marker_typed
            (placeTyped destinationIn) moverTyped moverNameTyped
          have capabilityAt := placeAt_capability outListed mover targetName continuation
          have destinationAt := placeAt_ofMarker ambMarker parent target targetName
          have markerAt := placeAt_ofMarker ambMarker target mover moverName
          exact path_step (redexPlace := parent) (touched := [parent, target, mover]) (home := mover)
            (Holds := fun list => Pattern.apply "LAmb" [target, mover, moverName] ∈ list ∧
              Pattern.apply "LOut" [mover, targetName, continuation] ∈ list ∧
              Pattern.apply "LAmb" [parent, target, targetName] ∈ list) (extra := 6)
            children grows unique markersOf typed groupPlaced groupTyped marker'Typed (by simp)
            (placeAt_in_touched capabilityAt (by simp)) (placeAt_in_touched markerAt (by simp))
            (placeAt_in_touched (placeAt_ofMarker ambMarker parent mover moverName) (by simp))
            (fun list place' holds notTouched => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at notTouched
              exact ⟨mem_filter_not_placedAt holds.1 markerAt notTouched.2.1,
                mem_filter_not_placedAt holds.2.1 capabilityAt notTouched.2.2,
                mem_filter_not_placedAt holds.2.2 destinationAt notTouched.1⟩)
            (fun list holds start reached' x inTouched => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at inTouched
              have toTarget : Reaches list start target :=
                Reaches.extend reached' holds.2.2 destinationAt (by simp [childOf, markers])
              rcases inTouched with rfl | rfl | rfl
              · exact reached'
              · exact toTarget
              · exact Reaches.extend toTarget holds.1 markerAt (by simp [childOf, markers]))
            (fun list holds => ⟨_, holds.2.2, by simp [placedAt, destinationAt]⟩)
            (fun list holds sub fuel' enough' => exit_local children grows unique typed moverNameVar targetNameVar
              decomposed groupPlaced groupChildren groupTyped sub holds.1 holds.2.1 holds.2.2 fuel' enough')
            (WellLocated.reached well _ destinationIn parent destinationAt) rfl (List.Sublist.refl _)
            ⟨markerIn, capabilityIn, destinationIn⟩ fuel (by omega)

/-! ## Padding, renaming and restrictions -/

open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (rename rename_apply rename_lambda rename_multiLambda rename_subst
  rename_collection rename_bvar rename_fvar)
open Mettapedia.Languages.ProcessCalculi.Ambient.Mobile (amb)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn)

theorem asBag_rename (relabel : Nat → Nat) (process : Pattern) :
    asBag (rename relabel process) = rename relabel (asBag process) := by
  cases process with
  | collection kind _ rest => cases kind <;> cases rest <;> simp [asBag, rename_collection]
  | _ => simp [asBag, rename_collection, rename_bvar, rename_fvar, rename_apply, rename_lambda,
      rename_multiLambda, rename_subst]

/-- A padded content uses no variable the content does not. -/
theorem freeIn_of_asBag {process : Pattern} {index : Nat} (free : FreeIn index (asBag process)) :
    FreeIn index process := by
  have single : FreeIn index (.collection .hashBag [process] none) → FreeIn index process := fun inSingle => by
    obtain ⟨_, member, elementFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection.mp inSingle
    exact (List.mem_singleton.mp member) ▸ elementFree
  cases process with
  | collection kind _ rest => cases kind <;> cases rest <;> first | exact free | exact single free
  | _ => exact single free

theorem padApply_rename (relabel : Nat → Nat) (label : String) (arguments : List Pattern) :
    padApply label (arguments.map (rename relabel)) = rename relabel (padApply label arguments) := by
  match arguments with
  | [name, content] =>
      simp only [List.map_cons, List.map_nil, padApply]
      split_ifs
      · rw [rename_apply, List.map_cons, List.map_cons, List.map_nil, asBag_rename]
      · simp [rename_apply]
  | [] | [_] | _ :: _ :: _ :: _ => simp [padApply, rename_apply]

/-- **Padding commutes with renaming.** -/
theorem padA_rename (pattern : Pattern) : ∀ relabel : Nat → Nat,
    padA (rename relabel pattern) = rename relabel (padA pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ | hfvar _ => intro _; rfl
  | happly label arguments recurse =>
      intro relabel
      rw [rename_apply]
      simp only [padA, padAList_eq_map, List.map_map]
      rw [show arguments.map (padA ∘ rename relabel) = (arguments.map padA).map (rename relabel) by
        rw [List.map_map]; exact List.map_congr_left fun argument member => recurse argument member relabel]
      exact padApply_rename relabel label (arguments.map padA)
  | hlambda _ _ recurse => intro _; simp only [rename_lambda, padA, recurse]
  | hmultiLambda _ _ _ recurse => intro _; simp only [rename_multiLambda, padA, recurse]
  | hsubst _ _ recurseBody recurseRepl => intro _; simp only [rename_subst, padA, recurseBody, recurseRepl]
  | hcollection _ elements _ recurse =>
      intro relabel
      simp only [rename_collection, padA, padAList_eq_map, List.map_map]
      congr 1
      exact List.map_congr_left fun element member => recurse element member relabel

/-- **Padding commutes with restrictions.** -/
theorem padA_restricts : ∀ (count : Nat) (process : Pattern),
    padA (Prenex.restricts ambientBlock count process) = Prenex.restricts ambientBlock count (padA process)
  | 0, _ => rfl
  | count + 1, process => by
      simp only [Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Prenex.restricts_succ,
        padA, padAList_eq_map, List.map_cons, List.map_nil, padApply, padA_restricts count process]

/-- **Padding uses no variable the process does not.** -/
theorem freeIn_of_padA (pattern : Pattern) : ∀ {index : Nat}, FreeIn index (padA pattern) → FreeIn index pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ | hfvar _ => intro _ free; exact free
  | happly label arguments recurse =>
      intro index free
      simp only [padA, padAList_eq_map] at free
      rw [Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_apply]
      have fromPadded : ∀ argument ∈ arguments.map padA, FreeIn index argument →
          ∃ original ∈ arguments, FreeIn index original := fun _ member argumentFree => by
        obtain ⟨original, inArguments, rfl⟩ := List.mem_map.mp member
        exact ⟨original, inArguments, recurse original inArguments argumentFree⟩
      unfold padApply at free
      split at free
      · rename_i name content same
        split_ifs at free
        · obtain ⟨_, member, argumentFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_apply.mp free
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact fromPadded _ (by rw [same]; simp) argumentFree
          · exact fromPadded _ (by rw [same]; simp) (freeIn_of_asBag argumentFree)
        · obtain ⟨argument, member, argumentFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_apply.mp free
          exact fromPadded argument (by rw [same]; exact member) argumentFree
      · obtain ⟨argument, member, argumentFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_apply.mp free
        exact fromPadded argument member argumentFree
  | hlambda _ _ recurse =>
      intro _ free
      simpa only [padA, Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_lambda] using recurse (by
        simpa only [padA, Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_lambda] using free)
  | hmultiLambda _ _ _ recurse =>
      intro _ free; simp only [padA] at free
      cases free with | multiLambda inner => exact .multiLambda (recurse inner)
  | hsubst _ _ recurseBody recurseRepl =>
      intro _ free; simp only [padA] at free
      cases free with
      | substBody inner => exact .substBody (recurseBody inner)
      | substReplacement inner => exact .substReplacement (recurseRepl inner)
  | hcollection _ _ _ recurse =>
      intro _ free
      simp only [padA, padAList_eq_map, Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection] at free ⊢
      obtain ⟨_, member, elementFree⟩ := free
      obtain ⟨original, inElements, rfl⟩ := List.mem_map.mp member
      exact ⟨original, inElements, recurse original inElements elementFree⟩

/-! ## Steps under renaming, and the variables they use -/

theorem rename_amb (relabel : Nat → Nat) (name content : Pattern) :
    rename relabel (amb name content) = amb (rename relabel name) (rename relabel content) := by
  simp [amb, rename_apply]

/-- **A step renamed is a step.** -/
theorem AmbNuRawStep.rename_step {source target : Pattern} (step : AmbNuRawStep source target) :
    ∀ relabel : Nat → Nat, AmbNuRawStep (rename relabel source) (rename relabel target) := by
  induction step with
  | @«open» elements tail i hi j hj name process content capability boundary =>
      intro relabel
      rw [rename_collection, rename_collection, List.map_cons, List.map_cons, ← List.eraseIdx_map, ← List.eraseIdx_map]
      refine .open (tail := tail) i (by simpa using hi) j (by simpa [List.eraseIdx_map] using hj)
        (rename relabel name) (rename relabel process) (rename relabel content)
        (by rw [List.getElem_map, capability, rename_apply]; rfl)
        (by rw [List.getElem_of_eq (List.eraseIdx_map _ _ _) (by simpa [List.eraseIdx_map] using hj),
          List.getElem_map, boundary, rename_amb])
  | @enter elements tail i hi j hj name target process host inner innerTail k hk mover capability destination =>
      intro relabel
      rw [rename_collection, rename_collection, List.map_cons, rename_amb, rename_collection, List.map_cons,
        List.map_cons, List.map_nil, rename_amb, rename_collection, List.map_cons, ← List.eraseIdx_map,
        ← List.eraseIdx_map, ← List.eraseIdx_map]
      refine .enter (tail := tail) (inner := inner.map (rename relabel)) (innerTail := innerTail) i
        (by simpa using hi) j (by simpa [List.eraseIdx_map] using hj) (rename relabel name) (rename relabel target)
        (rename relabel process) (rename relabel host) k (by simpa using hk)
        (by rw [List.getElem_map, mover, rename_amb, rename_collection])
        (by rw [List.getElem_map, capability, rename_apply]; rfl)
        (by rw [List.getElem_of_eq (List.eraseIdx_map _ _ _) (by simpa [List.eraseIdx_map] using hj),
          List.getElem_map, destination, rename_amb])
  | @exit contents tail i hi name parent process inner innerTail k hk mover capability =>
      intro relabel
      rw [rename_amb, rename_collection, rename_collection, List.map_cons, List.map_cons, List.map_nil, rename_amb,
        rename_collection, List.map_cons, rename_amb, rename_collection, ← List.eraseIdx_map, ← List.eraseIdx_map]
      refine .exit (tail := tail) (inner := inner.map (rename relabel)) (innerTail := innerTail) i
        (by simpa using hi) (rename relabel name) (rename relabel parent) (rename relabel process) k
        (by simpa using hk)
        (by rw [List.getElem_map, mover, rename_amb, rename_collection])
        (by rw [List.getElem_map, capability, rename_apply]; rfl)
  | @par elements tail i hi target inner recurse =>
      intro relabel
      rw [rename_collection, rename_collection, List.map_cons, ← List.eraseIdx_map]
      exact .par (tail := tail) i (by simpa using hi) (by rw [List.getElem_map]; exact recurse relabel)
  | res binder _ recurse =>
      intro relabel
      simp only [rename_apply, List.map_cons, List.map_nil, rename_lambda]
      exact .res binder (recurse _)
  | ambient _ _ recurse =>
      intro relabel
      rw [rename_amb, rename_amb]
      exact .ambient _ (recurse relabel)

private theorem freeIn_of_amb_inner {index : Nat} {label : String} {name capArg process : Pattern}
    {inner : List Pattern} {innerTail resultTail : Option String} {k : Nat} (hk : k < inner.length)
    (capability : inner[k] = .apply label [capArg, process])
    (free : FreeIn index (amb name (.collection .hashBag (process :: inner.eraseIdx k) resultTail))) :
    FreeIn index (amb name (.collection .hashBag inner innerTail)) := by
  obtain ⟨_, member, argFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_apply.mp free
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .apply List.mem_cons_self argFree
  · obtain ⟨piece, pieceIn, pieceFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection.mp argFree
    refine .apply (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    rcases List.mem_cons.mp pieceIn with rfl | inErased
    · exact .element (List.getElem_mem hk) (by rw [capability]; exact .apply (List.mem_cons_of_mem _ List.mem_cons_self) pieceFree)
    · exact .element (List.mem_of_mem_eraseIdx inErased) pieceFree

/-- **A step uses no variable its source does not.** -/
theorem AmbNuRawStep.freeIn_source {source target : Pattern} (step : AmbNuRawStep source target) :
    ∀ {index : Nat}, FreeIn index target → FreeIn index source := by
  have inAmb : ∀ {name content : Pattern} {index : Nat}, (FreeIn index name ∨ FreeIn index content) →
      FreeIn index (amb name content) := fun free =>
    free.elim (.apply List.mem_cons_self) (.apply (List.mem_cons_of_mem _ List.mem_cons_self))
  have fromAmb : ∀ {name content : Pattern} {index : Nat}, FreeIn index (amb name content) →
      FreeIn index name ∨ FreeIn index content := fun free => by
    obtain ⟨_, member, argFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_apply.mp free
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .inl argFree
    · exact .inr argFree
  induction step with
  | @«open» elements tail i hi j hj name process content capability boundary =>
      intro index free
      obtain ⟨_, member, elementFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection.mp free
      simp only [List.mem_cons] at member
      rcases member with rfl | rfl | inRest
      · exact .element (List.getElem_mem hi) (by rw [capability]; exact .apply (List.mem_cons_of_mem _ List.mem_cons_self) elementFree)
      · exact .element (List.mem_of_mem_eraseIdx (List.getElem_mem hj)) (by rw [boundary]; exact inAmb (.inr elementFree))
      · exact .element (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx inRest)) elementFree
  | @enter elements tail i hi j hj name target process host inner innerTail k hk mover capability destination =>
      intro index free
      obtain ⟨_, member, elementFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection.mp free
      rcases List.mem_cons.mp member with rfl | inRest
      · rcases fromAmb elementFree with targetFree | contentFree
        · exact .element (List.mem_of_mem_eraseIdx (List.getElem_mem hj)) (by rw [destination]; exact inAmb (.inl targetFree))
        · obtain ⟨_, itemIn, itemFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection.mp contentFree
          simp only [List.mem_cons, List.not_mem_nil, or_false] at itemIn
          rcases itemIn with rfl | rfl
          · exact .element (List.getElem_mem hi) (by rw [mover]; exact freeIn_of_amb_inner hk capability itemFree)
          · exact .element (List.mem_of_mem_eraseIdx (List.getElem_mem hj)) (by rw [destination]; exact inAmb (.inr itemFree))
      · exact .element (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx inRest)) elementFree
  | @exit contents tail i hi name parent process inner innerTail k hk mover capability =>
      intro index free
      obtain ⟨_, member, elementFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact inAmb (.inr (.element (List.getElem_mem hi) (by rw [mover]; exact freeIn_of_amb_inner hk capability elementFree)))
      · rcases fromAmb elementFree with parentFree | contentFree
        · exact inAmb (.inl parentFree)
        · obtain ⟨_, pieceIn, pieceFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection.mp contentFree
          exact inAmb (.inr (.element (List.mem_of_mem_eraseIdx pieceIn) pieceFree))
  | @par elements tail i hi _ _ recurse =>
      intro index free
      obtain ⟨_, member, elementFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_collection.mp free
      rcases List.mem_cons.mp member with rfl | inRest
      · exact .element (List.getElem_mem hi) (recurse elementFree)
      · exact .element (List.mem_of_mem_eraseIdx inRest) elementFree
  | res _ _ recurse =>
      intro _ free
      obtain ⟨_, member, argFree⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_apply.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      rw [Mettapedia.OSLF.MeTTaIL.CanonicalBags.freeIn_lambda] at argFree
      exact .apply List.mem_cons_self (.lambda (recurse argFree))
  | ambient _ _ recurse =>
      intro _ free
      exact inAmb ((fromAmb free).imp_right recurse)

/-! ## The step of a presentation -/

open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (dropIndex rename_comp rename_congr rename_id liftBVars_eq_rename
  shiftAbove restricts_congr restricts_add restricts_typed body_typed bag_body_equivalent)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (decodeForm decode_typed decode_object decode_unread
  readPlaced_succ)

/-- A bag of nothing does not step. -/
theorem bag_nil_no_step {tail : Option String} {result : Pattern}
    (step : AmbNuRawStep (.collection .hashBag [] tail) result) : False := by
  cases step with
  | «open» _ hi | enter _ hi | par _ hi => simp at hi

/-- **A reaction of a well-located block steps the block's presentation**, to a process that, lifted past the root,
is the reacted block read back at the root. -/
theorem present_reacts {count : Nat} {components : List Pattern}
    (well : WellLocated (· = Pattern.bvar 0) (.bvar 0) ⟨count, components⟩)
    (typed : Members locatedCalc locatedBlock free (List.replicate count nameType ++ [nameType]) components)
    {redex : LocRedex} {rest : List Pattern} (split : components.Perm (redex.parts ++ rest))
    {owned : Nat} {group : List Pattern} (decomposed : decompose locatedBlock redex.continuationOf = ⟨owned, group⟩)
    (fuel : Nat) (enough : 3 * sizeList components + 9 ≤ fuel) :
    ∃ contractum, AmbNuRawStep (presentBlock ⟨count, components⟩) contractum ∧
      ProcEquiv ambientCoreCalc ambientBlock free [nameType] (liftBVars 0 1 contractum)
        (Prenex.toPattern ambientBlock (decodeForm (fuel + 1) (.bvar 0)
          ⟨count + owned, (reactList redex.capabilityPart redex.markerPart redex.movedPart components).map
            (liftBVars 0 owned) ++ group⟩)) := by
  set root := liftBVars 0 count (Pattern.bvar 0) with rootIs
  set reacted := reactList redex.capabilityPart redex.markerPart redex.movedPart components
  obtain ⟨result, step, equivalent⟩ := root_reacts (bound := [nameType]) well typed split decomposed fuel enough
  have settled : readPlaced (3 * (Prenex.mk count components).mass + 2) root components =
      readPlaced fuel root components :=
    readPlaced_settled root components
      (by simp only [Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Prenex.mass]; omega) (by omega)
  have presentIs : presentBlock ⟨count, components⟩ = rename (dropIndex 0)
      (Prenex.restricts ambientBlock count (padA (Prenex.body ambientBlock (readPlaced fuel root components)))) := by
    unfold presentBlock
    simp only [decodeForm, Prenex.toPattern]
    rw [padA_rename, padA_restricts, settled]
  have nonempty : readPlaced fuel root components ≠ [] := fun empty =>
    bag_nil_no_step (empty ▸ step)
  obtain ⟨result', bodyStep, related⟩ := body_step nonempty step
  have restricted := restricts_step count bodyStep
  refine ⟨_, presentIs ▸ AmbNuRawStep.rename_step restricted (dropIndex 0), ?_⟩
  have unused : ¬ FreeIn 0 (Prenex.restricts ambientBlock count result') := fun used => by
    have sourceUsed := AmbNuRawStep.freeIn_source restricted used
    rw [← padA_restricts] at sourceUsed
    exact (decode_unread (fuel + 1)).1 well 0 (freeIn_of_padA _ sourceUsed) rfl
  have liftIs : liftBVars 0 1 (rename (dropIndex 0) (Prenex.restricts ambientBlock count result')) =
      Prenex.restricts ambientBlock count result' := by
    rw [liftBVars_eq_rename, rename_comp]
    conv_rhs => rw [← rename_id (Prenex.restricts ambientBlock count result')]
    refine rename_congr _ fun index used => ?_
    have positive : index ≠ 0 := fun same => unused (same ▸ used)
    simp only [Function.comp, shiftAbove, dropIndex, id]
    split_ifs <;> omega
  rw [liftIs]
  have bodyTyped := body_typed ((decode_typed fuel).2.1 root components typed)
  have bodyObject : isObjectPattern (Prenex.body ambientBlock (readPlaced fuel root components)) = true :=
    Mettapedia.GSLT.LanguageDef.RestrictionBlocks.isObject_toPattern (form := ⟨0, readPlaced fuel root components⟩)
      ((decode_object fuel).2.1 root components)
  obtain ⟨result'Typed, -⟩ := step_typed bodyStep (padA_typed bodyTyped bodyObject) (padA_object _ bodyObject)
  have result'Equivalent : ProcEquiv ambientCoreCalc ambientBlock free (List.replicate count nameType ++ [nameType])
      result' result :=
    related.elim (fun h => h ▸ .refl _) fun isBag =>
      isBag ▸ Relation.EqvGen.symm _ _ (bag_body_equivalent (language := ambientCoreCalc) (block := ambientBlock)
        (Members.cons result'Typed Members.nil))
  have targetIs : Prenex.restricts ambientBlock count (Prenex.restricts ambientBlock owned (Prenex.body ambientBlock
      (readPlaced fuel (liftBVars 0 owned root) (reacted.map (liftBVars 0 owned) ++ group)))) =
      Prenex.toPattern ambientBlock (decodeForm (fuel + 1) (.bvar 0)
        ⟨count + owned, reacted.map (liftBVars 0 owned) ++ group⟩) := by
    rw [restricts_add, show liftBVars 0 owned root = liftBVars 0 (count + owned) (Pattern.bvar 0) by
      simp [rootIs, liftBVars]]
    simp only [decodeForm, Prenex.toPattern]
  rw [← targetIs]
  exact .trans _ _ _ (restricts_congr (language := ambientCoreCalc) (block := ambientBlock) count result'Equivalent)
    (restricts_congr (language := ambientCoreCalc) (block := ambientBlock) count equivalent)

end Mettapedia.Languages.ProcessCalculi.Ambient.Steps
