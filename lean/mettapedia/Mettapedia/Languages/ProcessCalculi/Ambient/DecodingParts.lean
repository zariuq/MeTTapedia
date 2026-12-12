module

public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingCopies

/-!
# Parts of well-located blocks

Well-locatedness carries over to the blocks a reading takes apart:

- to fewer locations, when the place stays one (`WellLocated.mono`);
- to the components left after dropping some, when no ambient of the dropped ones holds a component left
  (`WellLocated.drop`);
- back through a reindexing of a block's restrictions (`WellLocated.comap`);
- to a block's innermost restrictions and the components using them, read at their own place
  (`WellLocated.innerPart`).

## References

- Luca Cardelli and Andrew D. Gordon, "Mobile Ambients", *Theoretical Computer Science*
  240(1):177–213 (2000), §2.2 (ambient containment and restriction scoping).
- L. Gregory Meredith and Matthias Radestock, "Namespace Logic: A Logic for a Reflective
  Higher-Order Calculus", *ENTCS* 141(5):49–67 (2005) (spatial block decomposition).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn liftIndex)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex decompose rename rename_bvar rename_fvar rename_apply
  liftBVars_eq_rename shiftAbove decompose_renameOuter rename_injective)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedBlock)

/-- The place of a block, lifted past its restrictions, is a location inside it. -/
theorem insideLoc_lift_place {isLoc : Pattern → Prop} {place : Pattern} (placeVar : isVariable place = true)
    (count : Nat) (components : List Pattern) :
    insideLoc isLoc count components (liftBVars 0 count place) ↔ isLoc place := by
  cases place with
  | bvar outer =>
      simp only [liftBVars, Nat.zero_le, ite_true, insideLoc, show ¬ outer + count < count by omega, ite_false,
        show outer + count - count = outer by omega]
  | fvar _ => simp [liftBVars, insideLoc]
  | _ => simp [isVariable] at placeVar

private theorem insideLoc_of_placed {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} (placeVar : isVariable place = true) (placeLoc : isLoc place) {at' : Pattern}
    (h : at' = liftBVars 0 count place ∨ ∃ index < count, at' = .bvar index ∧ Marked components index) :
    insideLoc isLoc count components at' := by
  rcases h with rfl | ⟨_, below, rfl, isMarked⟩
  · exact (insideLoc_lift_place placeVar count components).mpr placeLoc
  · simpa [insideLoc, below] using isMarked

/-- **The place of a component of a well-located block is a location there.** -/
theorem WellLocated.placeInside {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
    (well : WellLocated isLoc place ⟨count, components⟩) (locVariables : LocVariables isLoc) :
    ∀ component ∈ components, ∀ at', placeAt component = some at' → insideLoc isLoc count components at' :=
  fun component member at' isPlaced =>
    insideLoc_of_placed (locVariables place well.placeIsLoc) well.placeIsLoc
      (well.placed component member at' isPlaced)

/-- A capability's place, read off the capability. -/
theorem placeAt_capability {label : String} (listed : label ∈ capabilities) (at' name continuation : Pattern) :
    placeAt (.apply label [at', name, continuation]) = some at' := by
  simp [placeAt, placeOf, listed]

/-- A prefix's place, read off the prefix. -/
theorem placeAt_cap (at' message continuation : Pattern) :
    placeAt (.apply "LCap" [at', message, continuation]) = some at' := by
  simp [placeAt, placeOf]

/-- An input's place, read off the input. -/
theorem placeAt_input {label : String} (listed : label ∈ inputs) (at' second : Pattern) :
    placeAt (.apply label [at', second]) = some at' := by
  simp [placeAt, placeOf, listed]

/-- An output's place, read off the output. -/
theorem placeAt_output {label : String} (listed : label ∈ outputs) (at' message : Pattern) :
    placeAt (.apply label [at', message]) = some at' := by
  simp [placeAt, placeOf, listed]

/-- A place read under a name binder is a location there when it is one outside. -/
theorem underName_liftBVars {isLoc : Pattern → Prop} {pattern : Pattern} (isVar : isVariable pattern = true) :
    underName isLoc (liftBVars 0 1 pattern) ↔ isLoc pattern := by
  cases pattern with
  | bvar _ | fvar _ => simp [liftBVars, underName]
  | _ => simp [isVariable] at isVar

/-- Fewer locations outside a name binder are fewer locations under it. -/
theorem underName_mono {isLoc isLoc' : Pattern → Prop} (smaller : ∀ pattern, isLoc' pattern → isLoc pattern) :
    ∀ pattern, underName isLoc' pattern → underName isLoc pattern
  | .bvar 0, h => h.elim
  | .bvar (_ + 1), h | .fvar _, h => smaller _ h
  | .apply _ _, h | .lambda _ _, h | .multiLambda _ _ _, h | .subst _ _, h | .collection _ _ _, h => h.elim

/-- **Fewer locations, the place still one, keep a block well-located.** -/
theorem WellLocated.mono {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex}
    (well : WellLocated isLoc place form) (locVariables : LocVariables isLoc) :
    ∀ {isLoc' : Pattern → Prop}, (∀ pattern, isLoc' pattern → isLoc pattern) → isLoc' place →
      WellLocated isLoc' place form := by
  induction well with
  | @intro isLoc place count components placeLoc kinds placed unique names caps reps repsPlaced nested messages
      capConts bodies capsIH repsIH capContsIH bodiesIH =>
      intro isLoc' smaller placeLoc'
      have insideSmaller : ∀ pattern, insideLoc isLoc' count components pattern →
          insideLoc isLoc count components pattern := fun pattern inside => by
        cases pattern with
        | bvar _ => simp only [insideLoc] at inside ⊢; split_ifs at inside ⊢ <;> [exact inside; exact smaller _ inside]
        | fvar _ => exact smaller _ inside
        | _ => simp [insideLoc] at inside
      have placeInside' : ∀ component ∈ components, ∀ at', placeAt component = some at' →
          insideLoc isLoc' count components at' := fun c m a s =>
        insideLoc_of_placed (locVariables place placeLoc) placeLoc' (placed c m a s)
      exact .intro placeLoc' kinds placed unique
        (fun c m name h => let ⟨v, ap⟩ := names c m name h; ⟨v, fun ins => ap (insideSmaller _ ins)⟩)
        (fun c m l a n k hc hl => capsIH c m l a n k hc hl (insideLoc_locVariables isLoc count components)
          insideSmaller (placeInside' c m a (hc ▸ placeAt_capability hl _ _ _)))
        (fun c m arg a hr hs => repsIH c m arg a hr hs (insideLoc_locVariables isLoc count components)
          insideSmaller (placeInside' c m a hs))
        repsPlaced nested
        (fun c m msg h => let ⟨im, ap⟩ := messages c m msg h; ⟨im, fun n iv ins => ap n iv (insideSmaller _ ins)⟩)
        (fun c m a msg k hc => capContsIH c m a msg k hc (insideLoc_locVariables isLoc count components)
          insideSmaller (placeInside' c m a (hc ▸ placeAt_cap _ _ _)))
        (fun c m l a b bd hi hl =>
          let atInside := placeInside' c m a (hi ▸ placeAt_input hl _ _)
          bodiesIH c m l a b bd hi hl (underName_locVariables _) (underName_mono insideSmaller)
            ((underName_liftBVars (insideLoc_locVariables isLoc' count components a atInside)).mpr atInside))

/-- Locations inside a block are marked by fewer components only fewer. -/
theorem insideLoc_sub {isLoc : Pattern → Prop} {count : Nat} {smaller components : List Pattern}
    (sub : ∀ component ∈ smaller, component ∈ components) :
    ∀ pattern, insideLoc isLoc count smaller pattern → insideLoc isLoc count components pattern := by
  intro pattern inside
  cases pattern with
  | bvar _ =>
      simp only [insideLoc] at inside ⊢
      split_ifs at inside ⊢
      · obtain ⟨marker, member, isChild⟩ := inside; exact ⟨marker, sub marker member, isChild⟩
      · exact inside
  | fvar _ => exact inside
  | _ => simp [insideLoc] at inside

/-- **Dropping components no ambient left needs keeps a block well-located**: the components left sit at the place or
at locations whose markers are left. -/
theorem WellLocated.drop {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components dropped kept : List Pattern}
    (well : WellLocated isLoc place ⟨count, components⟩) (locVariables : LocVariables isLoc)
    (split : components.Perm (dropped ++ kept))
    (holds : ∀ component ∈ kept, ∀ index, placeAt component = some (.bvar index) → ∀ marker ∈ dropped,
      childOf marker ≠ some (.bvar index)) :
    WellLocated isLoc place ⟨count, kept⟩ := by
  have inComponents : ∀ component ∈ kept, component ∈ components :=
    fun _ member => split.symm.subset (List.mem_append_right _ member)
  have placedKept : ∀ component ∈ kept, ∀ at', placeAt component = some at' →
      at' = liftBVars 0 count place ∨ ∃ index < count, at' = .bvar index ∧ Marked kept index := by
    intro component member at' isPlaced
    refine (well.placed component (inComponents component member) at' isPlaced).imp_right fun ⟨index, below, h, mk⟩ => ?_
    subst h
    obtain ⟨marker, markerMember, isChild⟩ := mk
    exact ⟨index, below, rfl, (List.mem_append.mp (split.subset markerMember)).elim
      (fun inDropped => absurd isChild (holds component member index isPlaced marker inDropped))
      (fun inKept => ⟨marker, inKept, isChild⟩)⟩
  have placeInside : ∀ component ∈ kept, ∀ at', placeAt component = some at' → insideLoc isLoc count kept at' :=
    fun c m a s => insideLoc_of_placed (locVariables place well.placeIsLoc) well.placeIsLoc (placedKept c m a s)
  have insideSmaller := insideLoc_sub (isLoc := isLoc) (count := count) inComponents
  cases well with
  | intro placeLoc kinds _ unique names caps reps repsPlaced nested messages capConts bodies =>
      refine .intro placeLoc (fun c m => kinds c (inComponents c m)) placedKept
        (fun index => by
          have whole := unique index
          have counted := (split.filter fun component => childOf component == some (.bvar index)).length_eq
          rw [List.filter_append, List.length_append] at counted; omega)
        (fun c m name h => let ⟨v, ap⟩ := names c (inComponents c m) name h; ⟨v, fun ins => ap (insideSmaller _ ins)⟩)
        (fun c m l a n k hc hl => (caps c (inComponents c m) l a n k hc hl).mono
          (insideLoc_locVariables isLoc count components) insideSmaller (placeInside c m a (hc ▸ placeAt_capability hl _ _ _)))
        (fun c m arg a hr hs => (reps c (inComponents c m) arg a hr hs).mono
          (insideLoc_locVariables isLoc count components) insideSmaller (placeInside c m a hs))
        (fun c m => repsPlaced c (inComponents c m))
        (nested.sublist inComponents)
        (fun c m msg h => let ⟨im, ap⟩ := messages c (inComponents c m) msg h; ⟨im, fun n iv ins => ap n iv (insideSmaller _ ins)⟩)
        (fun c m a msg k hc => (capConts c (inComponents c m) a msg k hc).mono
          (insideLoc_locVariables isLoc count components) insideSmaller (placeInside c m a (hc ▸ placeAt_cap _ _ _)))
        (fun c m l a b bd hi hl =>
          let atInside := placeInside c m a (hi ▸ placeAt_input hl _ _)
          (bodies c (inComponents c m) l a b bd hi hl).mono (underName_locVariables _) (underName_mono insideSmaller)
            ((underName_liftBVars (insideLoc_locVariables isLoc count kept a atInside)).mpr atInside))

/-- **One marker places an ambient at any one location**, whatever is asked of a child. -/
theorem WellLocated.unique_any {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
    (well : WellLocated isLoc place ⟨count, components⟩) :
    ∀ child, (components.filter fun component => childOf component == some child).length ≤ 1 := by
  intro child
  cases child with
  | bvar index => exact well.unique index
  | _ =>
      rw [List.filter_eq_nil_iff.mpr fun component member isChild => by
        obtain ⟨_, -, same⟩ := childOf_bvar_of_kind (well.kinds component member) (beq_iff_eq.mp isChild)
        cases same]
      simp

/-! ## Reindexing restrictions -/

/-- Markers of reindexed components mark the reindexed restrictions. -/
theorem marked_comap {relabel : Nat → Nat} (injective : Function.Injective relabel) {components : List Pattern}
    (index : Nat) : Marked (components.map (rename relabel)) (relabel index) ↔ Marked components index := by
  constructor
  · rintro ⟨_, member, isChild⟩
    obtain ⟨original, inComponents, rfl⟩ := List.mem_map.mp member
    rw [childOf_rename] at isChild
    obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.mp isChild
    obtain ⟨_, rfl, mapped⟩ := rename_eq_bvar same
    exact ⟨original, inComponents, by rw [found, injective mapped]⟩
  · rintro ⟨component, member, isChild⟩
    exact ⟨rename relabel component, List.mem_map.mpr ⟨component, member, rfl⟩,
      by rw [childOf_rename, isChild, Option.map_some, rename_bvar]⟩

/-- Locations inside a reindexed block are the reindexed locations. -/
theorem insideLoc_comap {isLoc : Pattern → Prop} {count count' : Nat} {relabel : Nat → Nat}
    (injective : Function.Injective relabel) (inside : ∀ index < count', relabel index < count)
    (outside : ∀ offset, relabel (count' + offset) = count + offset) (components : List Pattern) (pattern : Pattern)
    (isVar : isVariable pattern = true) :
    insideLoc isLoc count (components.map (rename relabel)) (rename relabel pattern) ↔
      insideLoc isLoc count' components pattern := by
  cases pattern with
  | bvar index =>
      simp only [rename_bvar, insideLoc]
      by_cases below : index < count'
      · simp only [inside index below, below, ite_true]; exact marked_comap injective index
      · obtain ⟨offset, rfl⟩ : ∃ offset, index = count' + offset := ⟨index - count', by omega⟩
        rw [outside offset]
        simp only [show ¬ count + offset < count by omega, below, ite_false]
        rw [show count + offset - count = count' + offset - count' by omega]
  | fvar _ => simp [rename_fvar, insideLoc]
  | _ => simp [isVariable] at isVar

/-- **A block whose reindexing is well-located is well-located**: its restrictions read back through an injective
reindexing that keeps the outside in place. -/
theorem WellLocated.comap {isLoc : Pattern → Prop} {place : Pattern} {count count' : Nat} {components : List Pattern}
    {relabel : Nat → Nat} (injective : Function.Injective relabel) (inside : ∀ index < count', relabel index < count)
    (outside : ∀ offset, relabel (count' + offset) = count + offset)
    (well : WellLocated isLoc place ⟨count, components.map (rename relabel)⟩) (locVariables : LocVariables isLoc) :
    WellLocated isLoc place ⟨count', components⟩ := by
  have renamedInjective := rename_injective injective
  have member : ∀ {component}, component ∈ components →
      rename relabel component ∈ components.map (rename relabel) :=
    fun inComponents => List.mem_map.mpr ⟨_, inComponents, rfl⟩
  have backInside : ∀ {index : Nat}, relabel index < count → index < count' := fun {index} below => by
    by_contra notBelow
    obtain ⟨offset, rfl⟩ : ∃ offset, index = count' + offset := ⟨index - count', by omega⟩
    rw [outside offset] at below; omega
  have placeLifted : rename relabel (liftBVars 0 count' place) = liftBVars 0 count place := by
    have placeVar := locVariables place well.placeIsLoc
    cases place with
    | bvar outer =>
        simp only [liftBVars, Nat.zero_le, ite_true, rename_bvar]
        rw [show outer + count' = count' + outer by omega, outside outer, Nat.add_comm]
    | fvar _ => simp [liftBVars, rename_fvar]
    | _ => simp [isVariable] at placeVar
  have compat := insideLoc_comap (isLoc := isLoc) injective inside outside components
  have kindBack : ∀ {component}, component ∈ components → ComponentKind count' component := fun {component} inC => by
    have kind := well.kinds _ (member inC)
    cases component with
    | apply label arguments =>
        obtain ⟨_, _, same, arity⟩ := ComponentKind.apply_inv kind
        simp only [rename_apply, Pattern.apply.injEq] at same
        obtain ⟨rfl, argumentsIs⟩ := same
        have arityHere : arguments.length = 3 ∨ arguments.length = 2 ∨ arguments.length = 1 := by
          rwa [← argumentsIs, List.length_map] at arity
        match arguments, arityHere, kind with
        | [_, _, _], _, kind =>
            simp only [rename_apply, List.map_cons, List.map_nil] at kind
            rcases ComponentKind.triple_inv kind with ⟨isMarker, _, below, isChild⟩ | listed | rfl
            · obtain ⟨_, rfl, mapped⟩ := rename_eq_bvar isChild
              exact .marker isMarker (backInside (mapped ▸ below))
            · exact .capability listed
            · exact .cap
        | [_, second], _, kind =>
            simp only [rename_apply, List.map_cons, List.map_nil] at kind
            rcases ComponentKind.pair_inv kind with ⟨listed, _, _, isLambda⟩ | listed
            · cases second with
              | lambda _ _ => exact .input listed
              | _ => simp [rename_bvar, rename_fvar, rename_apply,
                  Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_multiLambda,
                  Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_subst,
                  Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_collection] at isLambda
            · exact .output listed
        | [_], _, kind =>
            simp only [rename_apply, List.map_cons, List.map_nil] at kind
            exact ComponentKind.single_inv kind ▸ .replication
    | _ =>
        obtain ⟨_, _, same, -⟩ := ComponentKind.apply_inv kind
        simp [rename_bvar, rename_fvar, Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_lambda,
          Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_multiLambda,
          Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_subst,
          Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_collection] at same
  cases well with
  | intro placeLoc _ placed unique names caps reps repsPlaced nested messages capConts bodies =>
      refine .intro placeLoc (fun _ inC => kindBack inC) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro _ inC at' isPlaced
        rcases placed _ (member inC) (rename relabel at') (by rw [placeAt_rename, isPlaced, Option.map_some])
          with same | ⟨_, below, same, isMarked⟩
        · exact .inl (renamedInjective (same.trans placeLifted.symm))
        · obtain ⟨original, rfl, mapped⟩ := rename_eq_bvar same
          subst mapped
          exact .inr ⟨original, backInside below, rfl, (marked_comap injective original).mp isMarked⟩
      · intro index
        refine le_trans (le_of_eq ?_) (unique (relabel index))
        rw [List.filter_map, List.length_map]; congr 1
        refine List.filter_congr fun component inC => ?_
        simp only [Function.comp, childOf_rename]
        cases found : childOf component with
        | none => simp
        | some child =>
            obtain ⟨_, -, rfl⟩ := childOf_bvar_of_kind (kindBack inC) found
            rw [Bool.eq_iff_iff]
            simp only [Option.map_some, rename_bvar, beq_iff_eq, Option.some.injEq, Pattern.bvar.injEq]
            exact ⟨congrArg relabel, fun s => injective s⟩
      · intro _ inC name isName
        obtain ⟨isVar, apart⟩ := names _ (member inC) (rename relabel name)
          (by rw [nameOf_rename, isName, Option.map_some])
        rw [isVariable_rename] at isVar
        exact ⟨isVar, fun insideHere => apart ((compat name isVar).mpr insideHere)⟩
      · intro _ inC label at' name continuation isCap listed
        subst isCap
        have inner := caps _ (member inC) label (rename relabel at') (rename relabel name)
          (rename relabel continuation) (by simp [rename_apply]) listed
        rw [decompose_renameOuter] at inner
        exact inner.unrename injective compat (insideLoc_locVariables isLoc count _) rfl rfl
      · intro _ inC argument at' isRep isPlaced
        subst isRep
        have inner := reps _ (member inC) (rename relabel argument) (rename relabel at')
          (by simp [rename_apply]) (by rw [placeAt_rename, isPlaced, Option.map_some])
        rw [decompose_renameOuter] at inner
        exact inner.unrename injective compat (insideLoc_locVariables isLoc count _) rfl rfl
      · intro _ inC argument isRep
        subst isRep
        have renamedPlaced := repsPlaced _ (member inC) (rename relabel argument) (by simp [rename_apply])
        rw [placeAt_rename] at renamedPlaced
        cases found : placeAt (Pattern.apply "LRep" [argument]) with
        | none => rw [found] at renamedPlaced; cases renamedPlaced
        | some _ => rfl
      · obtain ⟨depth, grows⟩ := nested
        exact ⟨depth ∘ relabel, fun _ inC i ch b cb isPlaced isChild =>
          grows _ (member inC) (relabel i) (relabel ch) (inside i b) (inside ch cb)
            (by rw [placeAt_rename, isPlaced, Option.map_some, rename_bvar])
            (by rw [childOf_rename, isChild, Option.map_some, rename_bvar])⟩
      · intro _ inC message isMsgOf
        obtain ⟨isMsg, apart⟩ := messages _ (member inC) (rename relabel message)
          (by rw [messageOf_rename, isMsgOf, Option.map_some])
        rw [isMessage_rename] at isMsg
        exact ⟨isMsg, (messages_rename compat).mp apart⟩
      · intro _ inC at' message continuation isCapComponent
        subst isCapComponent
        have inner := capConts _ (member inC) (rename relabel at') (rename relabel message)
          (rename relabel continuation) (by simp [rename_apply])
        rw [decompose_renameOuter] at inner
        exact inner.unrename injective compat (insideLoc_locVariables isLoc count _) rfl rfl
      · intro _ inC label at' binder body isInput listed
        subst isInput
        have inner := bodies _ (member inC) label (rename relabel at') binder (rename (liftIndex 1 relabel) body)
          (by simp [rename_apply, Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_lambda]) listed
        rw [decompose_renameOuter] at inner
        exact inner.unrename (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.liftIndex_injective injective 1)
          (underName_compat compat) (underName_locVariables _) (rename_liftBVars_place relabel 1 at').symm rfl

/-! ## The innermost restrictions -/

/-- **The innermost restrictions of a block and the components using them, read at their own place, are a
well-located block**, its outside the rest of the block. -/
theorem WellLocated.innerPart {isLoc : Pattern → Prop} {place home : Pattern} {count owned : Nat}
    {rest part : List Pattern} (well : WellLocated isLoc place ⟨count, rest ++ part⟩) (ownedBelow : owned ≤ count)
    (restApart : ∀ component ∈ rest, ∀ index < owned, ¬ FreeIn index component)
    (partPlaced : ∀ component ∈ part, ∀ at', placeAt component = some at' →
      at' = liftBVars 0 owned home ∨ ∃ index < owned, at' = .bvar index)
    (partChildren : ∀ component ∈ part, ∀ child, childOf component = some child →
      ∃ index < owned, child = .bvar index)
    (homeLoc : insideLoc isLoc count (rest ++ part) (liftBVars 0 owned home)) :
    WellLocated (fun pattern => insideLoc isLoc count (rest ++ part) (liftBVars 0 owned pattern)) home
      ⟨owned, part⟩ := by
  have inWhole : ∀ component ∈ part, component ∈ rest ++ part := fun _ m => List.mem_append_right _ m
  have markedPart : ∀ index < owned, (Marked part index ↔ Marked (rest ++ part) index) := fun index below =>
    ⟨fun ⟨m, hm, hc⟩ => ⟨m, inWhole m hm, hc⟩, fun ⟨m, hm, hc⟩ =>
      (List.mem_append.mp hm).elim (fun h => absurd (freeIn_child hc) (restApart m h index below))
        fun h => ⟨m, h, hc⟩⟩
  have insideSame : insideLoc (fun pattern => insideLoc isLoc count (rest ++ part) (liftBVars 0 owned pattern)) owned
      part = insideLoc isLoc count (rest ++ part) := by
    funext pattern; apply propext
    cases pattern with
    | bvar index =>
        by_cases below : index < owned
        · simp only [insideLoc, below, ite_true, show index < count by omega]; exact markedPart index below
        · simp only [insideLoc, below, ite_false, liftBVars, Nat.zero_le, ite_true]
          rw [show index - owned + owned = index by omega]
    | fvar _ => simp [insideLoc, liftBVars]
    | _ => simp [insideLoc]
  cases well with
  | intro _ kinds placed unique names caps reps repsPlaced nested messages capConts bodies =>
      refine .intro homeLoc
        (fun c m => by
          cases kinds c (inWhole c m) with
          | marker isMarker _ =>
              obtain ⟨_, indexBelow, same⟩ := partChildren _ m _ (childOf_ofMarker isMarker _ _ _)
              exact .marker isMarker (Pattern.bvar.inj same ▸ indexBelow)
          | capability l => exact .capability l
          | replication => exact .replication
          | cap => exact .cap
          | input l => exact .input l
          | output l => exact .output l)
        (fun c m at' isPlaced => (partPlaced c m at' isPlaced).imp_right fun ⟨index, below, h⟩ => by
          subst h
          refine ⟨index, below, rfl, (markedPart index below).mpr ?_⟩
          rcases placed c (inWhole c m) _ isPlaced with same | ⟨_, -, same, isMarked⟩
          · cases place <;> simp [liftBVars] at same; omega
          · exact Pattern.bvar.inj same ▸ isMarked)
        (fun index => by
          have whole := unique index
          rw [List.filter_append, List.length_append] at whole; omega)
        (fun c m n h => let ⟨v, ap⟩ := names c (inWhole c m) n h; ⟨v, insideSame.symm ▸ ap⟩)
        (fun c m l a n k hc hl => insideSame.symm ▸ caps c (inWhole c m) l a n k hc hl)
        (fun c m arg a hr hs => insideSame.symm ▸ reps c (inWhole c m) arg a hr hs)
        (fun c m => repsPlaced c (inWhole c m))
        (let ⟨depth, grows⟩ := nested
         ⟨depth, fun c m i ch b cb hp hc => grows c (inWhole c m) i ch (by omega) (by omega) hp hc⟩)
        (fun c m msg h => let ⟨im, ap⟩ := messages c (inWhole c m) msg h; ⟨im, insideSame.symm ▸ ap⟩)
        (fun c m a msg k hc => insideSame.symm ▸ capConts c (inWhole c m) a msg k hc)
        (fun c m l a b bd hi hl => insideSame.symm ▸ bodies c (inWhole c m) l a b bd hi hl)

end Mettapedia.Languages.ProcessCalculi.Ambient.Decoding
