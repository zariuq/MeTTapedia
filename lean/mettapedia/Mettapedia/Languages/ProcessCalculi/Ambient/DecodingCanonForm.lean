module

public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingRoot
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationMultisets

/-!
# Reading back a block's canonical form in the located calculus

A well-located block reads back as the canonical form of its process in the located calculus does
(`decode_canonForm`): the canonical form reads every capability's continuation canonically, splits every replication
into one replication per molecule of its block, and normalizes; the read-back keeps each of these, by induction on the
weight of the block.

This file holds:

- a replication replaced, at its place, by replications reading as it does (`readPlaced_replace_replication`).

## References

- L. Cardelli and A. D. Gordon, *Mobile Ambients*, Theoretical Computer Science 240(1), 177–213, 2000
  (structural congruence and replication laws `!P ≡ P | !P`, `!(P | Q) ≡ !P | !Q`, `!0 ≡ 0`).
- M. Merro and F. Zappa Nardelli, *Behavioral Theory for Mobile Ambients*, Journal of the ACM 52(6), 961–1023, 2005.
- L. G. Meredith and M. Radestock, *A Reflective Higher-Order Calculus*, ENTCS 141(5), 49–67, 2005.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc capType)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVars_zero)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex Members ProcEquiv BlockSignature BaseContext SortedEquiv
  body_typed body_congr body_pair_equivalent bag_body_equivalent bag_perm_equivalent restricts_congr restricts_typed
  canonP canonR normal canonicalOf replicatedOf decompose decompose_toPattern canonFacts canonR_sound canonR_complete
  restrictionsBind_of_typed isObject_canonR normal_objects replicatedOf_objects objects_of_decompose decompose_sound
  normal_count_zero canonP_replicate canonP_many objectArgument normal_sound isReplicated isReplicated_recanon
  isReplicated_rename normal_mem_read isObject_toPattern isObject_bag isObject_restricts isReplicated_shape
  replicatedOf_replicated objects_canonP_and recanon rename sizeList size mass_decompose replicate_fill
  canonP_restricts_bag)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock ambientRepBlock prefix_fill acap_fill input_fill)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedRepBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType)

variable {free : FreeTypeContext}

/-! ## A replication replaced at its place -/

/-- **A replication replaced by replications reading as it does at its place reads equivalently**, wherever the block
is read. -/
theorem readPlaced_replace_replication {argument at' : Pattern} {group : List Pattern} {low : Nat}
    {bound : List TypeExpr} (sits : placeAt (.apply "LRep" [argument]) = some at')
    (groupSits : ∀ member ∈ group, placeAt member = some at')
    (groupReads : ∀ fuel, low ≤ fuel → ∀ elsewhere : List Pattern,
      ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.body ambientBlock (group.map fun member => readComponent fuel at' member elsewhere))
        (readComponent fuel at' (.apply "LRep" [argument]) elsewhere))
    (groupMembers : Members locatedCalc locatedBlock free bound group)
    (typed : HasType locatedCalc free bound (.apply "LRep" [argument]) procType) :
    ∀ (fuel : Nat) {components : List Pattern} (place : Pattern), low + 2 * components.length + 2 ≤ fuel →
      Members locatedCalc locatedBlock free bound components →
      ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.body ambientBlock (readPlaced fuel place (group ++ components)))
        (Prenex.body ambientBlock (readPlaced fuel place (.apply "LRep" [argument] :: components)))
  | 0, _, _, enough, _ => absurd enough (by omega)
  | fuel + 1, components, place, enough, members => by
      have restMembers : Members locatedCalc locatedBlock free bound
          (components.filter fun other => !placedAt place other) :=
        fun e he => members e (List.mem_filter.mp he).1
      rw [readPlaced_succ, readPlaced_succ]
      by_cases here : at' = place
      · subst here
        have groupHere : group.filter (placedAt at') = group :=
          List.filter_eq_self.mpr fun m hm => by simp [placedAt, groupSits m hm]
        have groupAway : group.filter (fun o => !placedAt at' o) = [] :=
          List.filter_eq_nil_iff.mpr fun m hm => by simp [placedAt, groupSits m hm]
        have repHere : placedAt at' (.apply "LRep" [argument]) = true := by simp [placedAt, sits]
        rw [List.filter_append, List.filter_append, groupHere, groupAway, List.nil_append,
          List.filter_cons_of_pos repHere, List.filter_cons_of_neg (by simp [repHere]),
          List.map_append, List.map_cons]
        set elsewhere := components.filter fun o => !placedAt at' o
        have itemsMembers : Members ambientCoreCalc ambientBlock free bound
            ((components.filter (placedAt at')).map fun c => readComponent fuel at' c elsewhere) := fun _ h => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
          exact (decode_typed fuel).2.2 at' c elsewhere (members c (List.mem_filter.mp hc).1) restMembers
        have groupItemsMembers : Members ambientCoreCalc ambientBlock free bound
            (group.map fun m => readComponent fuel at' m elsewhere) := fun _ h => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
          exact (decode_typed fuel).2.2 at' c elsewhere (groupMembers c hc) restMembers
        have repTyped : HasType ambientCoreCalc free bound
            (readComponent fuel at' (.apply "LRep" [argument]) elsewhere) procType :=
          (decode_typed fuel).2.2 at' _ elsewhere typed restMembers
        exact .trans _ _ _ (.symm _ _ (body_pair_equivalent groupItemsMembers itemsMembers))
          (.trans _ _ _ (body_congr (first := [_, _]) (second := [_, _])
            (Members.cons (body_typed groupItemsMembers) (Members.cons (body_typed itemsMembers) Members.nil))
            (.cons (groupReads fuel (by omega) elsewhere) (.cons (.refl _) .nil)))
            (body_pair_equivalent (first := [_]) (Members.cons repTyped Members.nil) itemsMembers))
      · have groupHere : group.filter (placedAt place) = [] :=
          List.filter_eq_nil_iff.mpr fun m hm => by simp [placedAt, groupSits m hm, here]
        have groupAway : group.filter (fun o => !placedAt place o) = group :=
          List.filter_eq_self.mpr fun m hm => by simp [placedAt, groupSits m hm, here]
        have repAway : placedAt place (.apply "LRep" [argument]) = false := by simp [placedAt, sits, here]
        rw [List.filter_append, List.filter_append, groupHere, groupAway, List.nil_append,
          List.filter_cons_of_neg (p := placedAt place) (by simp [repAway]),
          List.filter_cons_of_pos (p := fun o => !placedAt place o) (by simp [repAway])]
        refine body_congr (fun _ h => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
            exact (decode_typed fuel).2.2 place c _ (members c (List.mem_filter.mp hc).1)
              (groupMembers.append restMembers))
          (forall₂_map_map fun component inFiltered => ?_)
        obtain ⟨inComponents, isHere⟩ := List.mem_filter.mp inFiltered
        have shorter : (components.filter fun o => !placedAt place o).length + 1 ≤ components.length := by
          have := List.length_eq_length_filter_add (l := components) (placedAt place)
          have := List.length_pos_of_mem (List.mem_filter.mpr ⟨inComponents, isHere⟩)
          omega
        cases fuel with
        | zero => exact .refl _
        | succ fuel =>
            refine readComponent_equivalent (members component inComponents) fun child _ => ?_
            exact readPlaced_replace_replication sits groupSits groupReads groupMembers typed fuel child
              (by omega) restMembers

/-! ## Canonical forms of components -/

private theorem insideLoc_eq_of_marked {isLoc : Pattern → Prop} {count : Nat} {a b : List Pattern}
    (h : ∀ idx, Marked a idx ↔ Marked b idx) : insideLoc isLoc count a = insideLoc isLoc count b := by
  funext p; apply propext
  cases p with
  | bvar idx => simp only [insideLoc]; split_ifs; exact h idx; exact Iff.rfl
  | _ => exact Iff.rfl

private theorem liftBVars_zero_eq_id : liftBVars 0 0 = id :=
  funext fun p => liftBVars_zero p 0

private theorem isObject_third {a b c : Pattern} {s : String}
    (h : isObjectPattern (.apply s [a, b, c]) = true) : isObjectPattern c = true := by
  simp only [isObjectPattern, isObjectPatternList, Bool.and_eq_true] at h; exact h.2.2.1

private theorem isObject_input_body {s : String} {a : Pattern} {binder : Option String} {body : Pattern}
    (h : isObjectPattern (.apply s [a, .lambda binder body]) = true) : isObjectPattern body = true := by
  simp only [isObjectPattern, isObjectPatternList, Bool.and_eq_true, Bool.and_true] at h; exact h.2

private theorem canonP_eq_of_equiv {bound : List TypeExpr} {first second : Pattern}
    (t1 : HasType locatedCalc free bound first procType) (t2 : HasType locatedCalc free bound second procType)
    (o1 : isObjectPattern first = true) (o2 : isObjectPattern second = true)
    (eqv : Mettapedia.GSLT.LanguageDef.EquationSemantics.EquationEquiv (engineBasePremises RelationEnv.empty)
      locatedCalc first second) :
    canonP locatedRepBlock first = canonP locatedRepBlock second := by
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  have same := canonR_complete (block := locatedRepBlock) (base := engineBasePremises RelationEnv.empty)
    o1 o2 (restrictionsBind_of_typed (block := locatedRepBlock) _ t1) eqv
  have f1 := canonFacts fresh restrictFresh o1 (restrictionsBind_of_typed (block := locatedRepBlock) _ t1)
  have f2 := canonFacts fresh restrictFresh o2 (restrictionsBind_of_typed (block := locatedRepBlock) _ t2)
  have dec := congrArg (decompose locatedRepBlock.toBlock) same
  unfold canonR at dec
  rwa [decompose_toPattern f1.atomic f1.used, decompose_toPattern f2.atomic f2.used] at dec

theorem variable_object {pattern : Pattern} (isVar : isVariable pattern = true) : isObjectPattern pattern = true := by
  cases pattern with
  | bvar _ | fvar _ => rfl
  | _ => simp [isVariable] at isVar

/-- **A pattern's block, written out, has the pattern's canonical block.** -/
theorem canonP_toPattern_decompose {bound : List TypeExpr} {pattern : Pattern}
    (typed : HasType locatedCalc free bound pattern procType) (object : isObjectPattern pattern = true) :
    canonP locatedRepBlock (Prenex.toPattern locatedBlock (decompose locatedBlock pattern)) =
      canonP locatedRepBlock pattern := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  obtain ⟨-, sound⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) typed
  exact canonP_eq_of_equiv ((SortedEquiv.typed_iff sound).mp typed) typed
    (isObject_toPattern (objects_of_decompose object)) object (SortedEquiv.toEquationEquiv (.symm _ _ sound))

/-- A replication reads alike among any other components. -/
theorem readComponent_replication (fuel : Nat) (place argument : Pattern) (first second : List Pattern) :
    readComponent fuel place (.apply "LRep" [argument]) first =
      readComponent fuel place (.apply "LRep" [argument]) second := by
  cases fuel <;> simp [readComponent]

/-! ## What reading a block's canonical form keeps -/

/-- **What reading a block's canonical form keeps**: a well-located typed block of object components has, in the
located calculus, a well-located canonical form of typed components, which reads back as the block. -/
def CanonFormFacts (free : FreeTypeContext) (form : Prenex) : Prop :=
  ∀ {isLoc : Pattern → Prop} {outer : Nat} {bound : List TypeExpr},
    WellLocated isLoc (.bvar outer) form → LocVariables isLoc → BaseContext free bound →
    Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ bound) form.components →
    (∀ component ∈ form.components, isObjectPattern component = true) →
    WellLocated isLoc (.bvar outer) (canonP locatedRepBlock (Prenex.toPattern locatedBlock form)) ∧
      Members locatedCalc locatedBlock free
        (List.replicate (canonP locatedRepBlock (Prenex.toPattern locatedBlock form)).count nameType ++ bound)
        (canonP locatedRepBlock (Prenex.toPattern locatedBlock form)).components ∧
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar outer)
          (canonP locatedRepBlock (Prenex.toPattern locatedBlock form))))
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar outer) form))

/-- What reading canonical forms keeps, for the blocks lighter than a weight. -/
def CanonFormBelow (free : FreeTypeContext) (weight : Nat) : Prop :=
  ∀ (form : Prenex), form.mass < weight → CanonFormFacts free form

/-! ## A replication's canonical form -/

/-- **A replication's canonical form reads at its place as the replication**: one replication per molecule of its
block, read canonically, each at the replication's place, read together as the replication. -/
theorem replication_canonForm {bound : List TypeExpr} {isLoc : Pattern → Prop} {place : Nat} {argument : Pattern}
    (argumentWell : WellLocated isLoc (.bvar place) (decompose locatedBlock argument))
    (locVariables : LocVariables isLoc) (context : BaseContext free bound)
    (argumentTyped : HasType locatedCalc free bound argument procType) (argumentObject : isObjectPattern argument = true)
    (facts : CanonFormFacts free (decompose locatedBlock argument)) :
    (canonP locatedRepBlock (.apply "LRep" [argument])).count = 0 ∧
      WellLocated isLoc (.bvar place) (canonP locatedRepBlock (.apply "LRep" [argument])) ∧
      Members locatedCalc locatedBlock free bound (canonP locatedRepBlock (.apply "LRep" [argument])).components ∧
      (∀ component ∈ (canonP locatedRepBlock (.apply "LRep" [argument])).components,
        isObjectPattern component = true ∧ placeAt component = some (.bvar place) ∧
          ∃ inner, component = .apply "LRep" [inner]) ∧
      ∃ least, ∀ fuel, least ≤ fuel → ∀ elsewhere : List Pattern, ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.body ambientBlock ((canonP locatedRepBlock (.apply "LRep" [argument])).components.map
          fun component => readComponent fuel (.bvar place) component elsewhere))
        (readComponent fuel (.bvar place) (.apply "LRep" [argument]) elsewhere) := by
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  rw [canonP_replicate (by rintro _ _ rfl; cases argumentTyped)]
  obtain ⟨argumentMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) argumentTyped
  obtain ⟨canonWell, canonMembers, least₀, reads₀⟩ := facts argumentWell locVariables context argumentMembers
    (objects_of_decompose argumentObject)
  rw [canonP_toPattern_decompose argumentTyped argumentObject] at canonWell canonMembers reads₀
  set inner := canonP locatedRepBlock argument
  obtain ⟨moleculesWell, moleculesMembers, least₁, reads₁⟩ :=
    decode_replicatedOf (count := inner.count) (components := inner.components) canonWell locVariables context
      canonMembers
  set molecules := replicatedOf locatedRepBlock (canonicalOf locatedRepBlock) inner
  obtain ⟨normalWell, normalReads⟩ :=
    decode_normal (free := free) ⟨0, molecules⟩ moleculesWell locVariables context moleculesMembers
  have normalMembers := (normal_sound (language := locatedCalc) (block := locatedRepBlock) context
    (form := ⟨0, molecules⟩) moleculesMembers).1
  have countIs := normal_count_zero (block := locatedRepBlock) molecules
  set normalized := normal locatedRepBlock ⟨0, molecules⟩
  have normalizedObjects : ∀ c ∈ normalized.components, isObjectPattern c = true :=
    normal_objects (replicatedOf_objects ((objects_canonP_and (block := locatedRepBlock) argument).1 argumentObject))
  have moleculesAtomic : (Prenex.mk 0 molecules).Atomic locatedRepBlock.toBlock := fun c hc =>
    ComponentKind.decompose_atom (moleculesWell.kinds c hc)
  have shape : ∀ c ∈ normalized.components, ∃ inner', c = .apply "LRep" [inner'] := fun c hc => by
    obtain ⟨relabel, orig, origIn, rfl⟩ := normal_mem_read fresh restrictFresh moleculesAtomic c hc
    have hRep : isReplicated locatedRepBlock (recanon locatedRepBlock (rename relabel orig)) = true := by
      rw [isReplicated_recanon, isReplicated_rename]; exact replicatedOf_replicated orig origIn
    exact isReplicated_shape hRep
  have placedHere : ∀ c ∈ normalized.components, placeAt c = some (.bvar place) := fun c hc => by
    obtain ⟨inner', rfl⟩ := shape c hc
    obtain ⟨at', sits⟩ := Option.isSome_iff_exists.mp (normalWell.repsPlaced _ hc inner' rfl)
    rcases normalWell.placed _ hc at' sits with atRoot | ⟨_, below, -, -⟩
    · rw [sits, atRoot, countIs, liftBVars_zero]
    · rw [countIs] at below; omega
  refine ⟨countIs, normalWell, by rw [countIs] at normalMembers; simpa using normalMembers,
    fun c hc => ⟨normalizedObjects c hc, placedHere c hc, shape c hc⟩,
    max (max least₀ (least₁ + 1)) (max (3 * (Prenex.mk 0 molecules).mass + 3)
      (max (3 * normalized.mass + 3) (3 * (decompose locatedBlock argument).mass + 4))),
    fun fuel enough elsewhere => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have allHere : normalized.components.filter (placedAt (.bvar place)) = normalized.components :=
    List.filter_eq_self.mpr fun c hc => by simp [placedAt, placedHere c hc]
  have noneElse : normalized.components.filter (fun o => !placedAt (.bvar place) o) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by simp [placedAt, placedHere c hc]
  have readingIs : Prenex.toPattern ambientBlock (decodeForm (f + 3) (.bvar place) normalized) =
      Prenex.body ambientBlock (normalized.components.map fun c => readComponent (f + 1) (.bvar place) c elsewhere) := by
    simp only [decodeForm, Prenex.toPattern]
    rw [countIs, liftBVars_zero, readPlaced_succ, allHere, noneElse]
    simp only [Prenex.restricts]
    exact congrArg _ (List.map_congr_left fun c hc => by obtain ⟨_, rfl⟩ := shape c hc; exact readComponent_replication _ _ _ _ _)
  rw [← readingIs]
  have settled : decodeForm (f + 1) (.bvar place) (decompose locatedBlock argument) =
      decodeForm f (.bvar place) (decompose locatedBlock argument) := decodeForm_settled _ _ (by omega) (by omega)
  have repIs : readComponent (f + 1) (.bvar place) (.apply "LRep" [argument]) elsewhere =
      .apply "ARep" [Prenex.toPattern ambientBlock (decodeForm f (.bvar place) (decompose locatedBlock argument))] := by
    simp [readComponent]
  rw [repIs, ← settled]
  exact .trans _ _ _ (normalReads (f + 3) (by omega) (by omega))
    (.trans _ _ _ (reads₁ f (by omega))
      (replicate_fill (language := ambientCoreCalc) (block := ambientRepBlock) (reads₀ (f + 1) (by omega))))

/-! ## Continuations read canonically -/

/-- **The part of a component its canonical form reads canonically**: a capability's continuation; markers and
replications stay as they are. -/
def canonPart (component : Pattern) : Pattern :=
  if isReplicated locatedRepBlock component then component else canonR locatedRepBlock component

/-- **A typed object's canonical form, read as a block, is its canonical block.** -/
theorem decompose_canonR {bound : List TypeExpr} {pattern : Pattern}
    (typed : HasType locatedCalc free bound pattern procType) (object : isObjectPattern pattern = true) :
    decompose locatedBlock (canonR locatedRepBlock pattern) = canonP locatedRepBlock pattern := by
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  have facts := canonFacts fresh restrictFresh object (restrictionsBind_of_typed (block := locatedRepBlock) _ typed)
  exact decompose_toPattern facts.atomic facts.used

/-- Shared canonical-block shape for every non-replicated component of a well-located block: its `canonP` is a single
`Prenex.atom`, yielding both `WellLocated.canonPart_shape` and `othersAtoms` inside `decode_canonForm`. -/
private theorem WellLocated.canonP_nonRep_shape {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} (well : WellLocated isLoc place ⟨count, components⟩) (locVariables : LocVariables isLoc)
    {component : Pattern} (member : component ∈ components) (object : isObjectPattern component = true)
    (notRep : isReplicated locatedRepBlock component = false) :
    canonP locatedRepBlock component = Prenex.atom component ∨
      (∃ label at' name continuation, component = .apply label [at', name, continuation] ∧ label ∈ capabilities ∧
        canonP locatedRepBlock component = Prenex.atom (.apply label [at', name, canonR locatedRepBlock continuation])) ∨
      (∃ at' message continuation, component = .apply "LCap" [at', message, continuation] ∧
        canonP locatedRepBlock component = Prenex.atom (.apply "LCap" [at', message, canonR locatedRepBlock continuation])) ∨
      (∃ label at' binder body, component = .apply label [at', .lambda binder body] ∧ label ∈ inputs ∧
        canonP locatedRepBlock component = Prenex.atom (.apply label [at', .lambda binder (canonR locatedRepBlock body)])) := by
  have placeVar : ∀ at', placeAt component = some at' → isVariable at' = true := fun at' isPlaced =>
    insideLoc_locVariables isLoc count components at' (well.placeInside locVariables component member at' isPlaced)
  cases well.kinds component member with
  | @marker markerLabel parent name _ isMarker _ =>
      left
      have notRestrict : markerLabel ≠ "LNu" := by
        simp only [markers, List.mem_cons, List.not_mem_nil, or_false] at isMarker; rcases isMarker with rfl | rfl <;> decide
      have nameVar := (well.names _ member name (by simp [nameOf, isMarker])).1
      rw [canonP_triple notRestrict (placeVar parent (placeAt_ofMarker isMarker _ _ _)) rfl (variable_object nameVar),
        canonP_variable nameVar]; rfl
  | @capability label at' name continuation listed =>
      right; left
      have notRestrict : label ≠ "LNu" := by
        simp only [capabilities, List.mem_cons, List.not_mem_nil, or_false] at listed; rcases listed with rfl | rfl | rfl <;> decide
      have nameVar := (well.names _ member name (by simp [nameOf, not_marker_of_capability listed, listed])).1
      exact ⟨label, at', name, continuation, rfl, listed,
        canonP_triple notRestrict (placeVar at' (placeAt_capability listed _ _ _)) nameVar (isObject_third object)⟩
  | @replication _ => exact absurd notRep (by simp [isReplicated])
  | @cap at' message continuation =>
      right; right; left
      exact ⟨at', message, continuation, rfl,
        canonP_cap (placeVar at' (placeAt_cap _ _ _)) (well.messages _ member message (by simp [messageOf])).1
          (isObject_third object)⟩
  | @input label at' binder body listed =>
      right; right; right
      exact ⟨label, at', binder, body, rfl, listed,
        canonP_input listed (placeVar at' (placeAt_input listed _ _)) (isObject_input_body object)⟩
  | @output label at' message listed =>
      left
      exact canonP_output listed (placeVar at' (placeAt_output listed _ _))
        (well.messages _ member message (by simp [messageOf, listed])).1

/-- **A component of a well-located block keeps its shape read canonically**: a marker, a replication and an output
stay; a capability and a prefix read their continuations canonically, an input its body. -/
theorem WellLocated.canonPart_shape {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} (well : WellLocated isLoc place ⟨count, components⟩) (locVariables : LocVariables isLoc)
    {component : Pattern} (member : component ∈ components) (object : isObjectPattern component = true) :
    canonPart component = component ∨
      (∃ label at' name continuation, component = .apply label [at', name, continuation] ∧ label ∈ capabilities ∧
        canonPart component = .apply label [at', name, canonR locatedRepBlock continuation]) ∨
      (∃ at' message continuation, component = .apply "LCap" [at', message, continuation] ∧
        canonPart component = .apply "LCap" [at', message, canonR locatedRepBlock continuation]) ∨
      (∃ label at' binder body, component = .apply label [at', .lambda binder body] ∧ label ∈ inputs ∧
        canonPart component = .apply label [at', .lambda binder (canonR locatedRepBlock body)]) := by
  cases hRep : isReplicated locatedRepBlock component with
  | true => exact .inl (by simp [canonPart, hRep])
  | false =>
      have atomCanon : ∀ {p}, canonP locatedRepBlock component = Prenex.atom p → canonPart component = p := fun h => by
        unfold canonPart canonR; rw [ite_eq_right (by simp [hRep]), h]; rfl
      rcases well.canonP_nonRep_shape locVariables member object hRep with h |
          ⟨l, a, n, c, rfl, listed, h⟩ | ⟨a, m, c, rfl, h⟩ | ⟨l, a, b, body, rfl, listed, h⟩
      · exact .inl (atomCanon h)
      · exact .inr (.inl ⟨l, a, n, c, rfl, listed, atomCanon h⟩)
      · exact .inr (.inr (.inl ⟨a, m, c, rfl, atomCanon h⟩))
      · exact .inr (.inr (.inr ⟨l, a, b, body, rfl, listed, atomCanon h⟩))

/-- **Finitely many thresholds have a common bound.** -/
theorem exists_upper {α : Type} {holds : α → Nat → Prop} : ∀ (items : List α),
    (∀ item ∈ items, ∃ least, ∀ fuel, least ≤ fuel → holds item fuel) →
    ∃ least, ∀ item ∈ items, ∀ fuel, least ≤ fuel → holds item fuel
  | [], _ => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | item :: rest, each => by
      obtain ⟨first, firstHolds⟩ := each item List.mem_cons_self
      obtain ⟨second, secondHolds⟩ := exists_upper rest fun o ho => each o (List.mem_cons_of_mem _ ho)
      refine ⟨max first second, fun o ho fuel enough => ?_⟩
      rcases List.mem_cons.mp ho with rfl | inRest
      · exact firstHolds fuel (le_of_max_le_left enough)
      · exact secondHolds o inRest fuel (le_of_max_le_right enough)

/-- **Continuations read canonically read back equivalently**, and keep the block well-located, when the lighter
blocks read back as their canonical forms. -/
theorem decode_canonParts {bound : List TypeExpr} {isLoc : Pattern → Prop} {outer count : Nat}
    {components : List Pattern} (well : WellLocated isLoc (.bvar outer) ⟨count, components⟩)
    (locVariables : LocVariables isLoc) (context : BaseContext free bound)
    (members : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) components)
    (objects : ∀ component ∈ components, isObjectPattern component = true)
    (canonBelow : CanonFormBelow free (Prenex.mk count components).mass) :
    WellLocated isLoc (.bvar outer) ⟨count, components.map canonPart⟩ ∧
      Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) (components.map canonPart) ∧
      (∀ component ∈ components.map canonPart, isObjectPattern component = true) ∧
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar outer) ⟨count, components.map canonPart⟩))
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar outer) ⟨count, components⟩)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have innerContext := context.replicate count "Name"
  have insideVariables := insideLoc_locVariables isLoc count components
  have atBvarOf : ∀ {c at'}, c ∈ components → placeAt c = some at' → ∃ index, at' = .bvar index := fun hc hp => by
    rcases well.placed _ hc _ hp with same | ⟨idx, -, same, -⟩
    · exact ⟨outer + count, by rw [same]; simp [liftBVars]⟩
    · exact ⟨idx, same⟩
  have lighterOf : ∀ {c} (inner : Pattern), c ∈ components → size inner < size c →
      (decompose locatedBlock inner).mass < (Prenex.mk count components).mass := fun inner hc hs => by
    have := mass_decompose (block := locatedBlock) inner
    have := size_le_sizeList hc
    have : (Prenex.mk count components).mass = 2 * count + sizeList components := rfl
    omega
  have continuationFacts : ∀ c ∈ components, ∀ label at' name continuation,
      c = .apply label [at', name, continuation] → (label ∈ capabilities ∨ label = "LCap") →
      (∃ index, at' = .bvar index) ∧
        WellLocated (insideLoc isLoc count components) at' (canonP locatedRepBlock continuation) ∧
        HasType locatedCalc free (List.replicate count nameType ++ bound) continuation procType ∧
        isObjectPattern continuation = true ∧
        ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock free
          (List.replicate count nameType ++ bound)
          (Prenex.toPattern ambientBlock (decodeForm fuel at' (canonP locatedRepBlock continuation)))
          (Prenex.toPattern ambientBlock (decodeForm fuel at' (decompose locatedBlock continuation))) := by
    intro c hc label at' name continuation shape listed; subst shape
    have sits : placeAt (.apply label [at', name, continuation]) = some at' :=
      listed.elim (fun h => placeAt_capability h _ _ _) (fun h => h ▸ placeAt_cap _ _ _)
    obtain ⟨idx, rfl⟩ := atBvarOf hc sits
    have innerWell : WellLocated (insideLoc isLoc count components) (.bvar idx) (decompose locatedBlock continuation) :=
      listed.elim (fun h => match well with | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps _ hc label _ name continuation rfl h)
        (fun h => by subst h; exact well.capConts _ hc _ name continuation rfl)
    have contTyped : HasType locatedCalc free (List.replicate count nameType ++ bound) continuation procType := by
      rcases triple_inv (members _ hc) with ⟨isM, -⟩ | ⟨-, -, t⟩ | ⟨-, -, t⟩
      · exact listed.elim (fun h => absurd h (not_capability_of_marker isM)) (fun h => by subst h; simp [markers] at isM)
      · exact t
      · exact t
    have contObj := isObject_third (objects _ hc)
    obtain ⟨innerMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) contTyped
    obtain ⟨canonWell, -, least, reads⟩ :=
      canonBelow _ (lighterOf continuation hc (by simp only [size, sizeList]; omega))
        innerWell insideVariables innerContext innerMembers (objects_of_decompose contObj)
    rw [canonP_toPattern_decompose contTyped contObj] at canonWell reads
    exact ⟨⟨idx, rfl⟩, canonWell, contTyped, contObj, least, reads⟩
  have bodyFacts : ∀ c ∈ components, ∀ label at' binder body,
      c = .apply label [at', .lambda binder body] → label ∈ inputs →
      (∃ index, at' = .bvar index) ∧ ∃ sort, (label, sort) ∈ [("LInName", "Name"), ("LInCap", "Cap")] ∧
        WellLocated (underName (insideLoc isLoc count components)) (liftBVars 0 1 at') (canonP locatedRepBlock body) ∧
        HasType locatedCalc free (.base sort :: (List.replicate count nameType ++ bound)) body procType ∧
        isObjectPattern body = true ∧
        ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock free
          (.base sort :: (List.replicate count nameType ++ bound))
          (Prenex.toPattern ambientBlock (decodeForm fuel (liftBVars 0 1 at') (canonP locatedRepBlock body)))
          (Prenex.toPattern ambientBlock (decodeForm fuel (liftBVars 0 1 at') (decompose locatedBlock body))) := by
    intro c hc label at' binder body shape listed; subst shape
    obtain ⟨idx, rfl⟩ := atBvarOf hc (placeAt_input listed _ _)
    have innerWell := well.bodies _ hc label _ binder body rfl listed
    rw [show liftBVars 0 1 (Pattern.bvar idx) = .bvar (idx + 1) by simp [liftBVars]] at innerWell ⊢
    obtain ⟨-, ⟨sort, binder', body', sorted, same, bodyTyped⟩ | ⟨_, sorted, -⟩⟩ := pair_inv (members _ hc)
    · simp only [Pattern.lambda.injEq] at same; obtain ⟨rfl, rfl⟩ := same
      have bodyObj := isObject_input_body (objects _ hc)
      obtain ⟨innerMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) bodyTyped
      obtain ⟨canonWell, -, least, reads⟩ :=
        canonBelow _ (lighterOf body hc (by simp only [size, sizeList]; omega))
          innerWell (underName_locVariables _) (innerContext.cons sort) innerMembers (objects_of_decompose bodyObj)
      rw [canonP_toPattern_decompose bodyTyped bodyObj] at canonWell reads
      exact ⟨⟨idx, rfl⟩, sort, sorted, canonWell, bodyTyped, bodyObj, least, reads⟩
    · exfalso; apply not_output_of_input listed
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at sorted
      rcases sorted with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have facts : ∀ c ∈ components,
      placeAt (canonPart c) = placeAt c ∧ childOf (canonPart c) = childOf c ∧
        nameOf (canonPart c) = nameOf c ∧ ComponentKind count (canonPart c) ∧
        messageOf (canonPart c) = messageOf c := by
    intro c hc
    rcases well.canonPart_shape locVariables hc (objects _ hc) with same |
        ⟨label, at', name, continuation, rfl, listed, same⟩ | ⟨at', message, continuation, rfl, same⟩ |
        ⟨label, at', binder, body, rfl, listed, same⟩ <;> rw [same]
    · exact ⟨rfl, rfl, rfl, well.kinds c hc, rfl⟩
    · have notMarker := not_marker_of_capability listed
      have notCap : label ≠ "LCap" := by rintro rfl; simp [capabilities] at listed
      exact ⟨by rw [placeAt_capability listed, placeAt_capability listed], by simp [childOf, notMarker],
        by simp [nameOf, notMarker, listed], .capability listed, by simp [messageOf, notCap]⟩
    · exact ⟨by rw [placeAt_cap, placeAt_cap], by simp [childOf, markers], by simp [nameOf, markers, capabilities],
        .cap, by simp [messageOf]⟩
    · exact ⟨by rw [placeAt_input listed, placeAt_input listed], by simp [childOf], by simp [nameOf], .input listed,
        by simp [messageOf, not_output_of_input listed]⟩
  have markedSame : ∀ idx, Marked (components.map canonPart) idx ↔ Marked components idx := fun idx =>
    ⟨fun ⟨_, hc, isC⟩ => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; exact ⟨o, ho, by rwa [← (facts o ho).2.1]⟩,
     fun ⟨m, hm, isC⟩ => ⟨_, List.mem_map_of_mem hm, by rwa [(facts m hm).2.1]⟩⟩
  have insideSame := insideLoc_eq_of_marked (isLoc := isLoc) (count := count) markedSame
  have changedMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
      (components.map canonPart) := fun _ h => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
    unfold canonPart; split_ifs
    · exact members o ho
    · exact (canonR_sound (block := locatedRepBlock) innerContext (members o ho)).1
  have changedObjects : ∀ c ∈ components.map canonPart, isObjectPattern c = true := fun _ h => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
    unfold canonPart; split_ifs
    · exact objects o ho
    · exact isObject_canonR (block := locatedRepBlock) (objects o ho)
  refine ⟨?_, changedMembers, changedObjects, ?_⟩
  · refine .intro well.placeIsLoc (fun c hc => by obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; exact (facts o ho).2.2.2.1)
      (fun c hc at' isP => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [(facts o ho).1] at isP
        rcases well.placed o ho at' isP with same | ⟨idx, below, same, isM⟩
        · exact .inl same
        · exact .inr ⟨idx, below, same, (markedSame idx).mpr isM⟩)
      (fun idx => by
        have whole := well.unique idx; simp only at whole ⊢
        rw [List.filter_map, List.length_map]
        exact le_of_eq_of_le (congrArg List.length (List.filter_congr fun c hc => by simp [Function.comp, (facts c hc).2.1])) whole)
      (fun c hc name isN => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [(facts o ho).2.2.1] at isN; rw [insideSame]
        exact well.names o ho name isN)
      (fun c hc label at' name cont isCap listed => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [insideSame]
        rcases well.canonPart_shape locVariables ho (objects _ ho) with same |
            ⟨l', a', n', inner, rfl, l'Mem, same⟩ | ⟨_, _, _, rfl, same⟩ | ⟨_, _, _, _, rfl, _, same⟩ <;> rw [same] at isCap
        · subst isCap; exact match well with | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps _ ho label at' name cont rfl listed
        · simp only [Pattern.apply.injEq, List.cons.injEq, and_true] at isCap; obtain ⟨rfl, rfl, rfl, rfl⟩ := isCap
          obtain ⟨-, innerWell, innerTyped, innerObject, -⟩ := continuationFacts _ ho l' a' n' inner rfl (.inl l'Mem)
          rwa [decompose_canonR innerTyped innerObject]
        · simp only [Pattern.apply.injEq] at isCap; obtain ⟨rfl, -⟩ := isCap; simp [capabilities] at listed
        · cases isCap)
      (fun c hc arg at' isRep isP => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [insideSame]
        have oPlaced := isP; rw [(facts o ho).1] at oPlaced
        rcases well.canonPart_shape locVariables ho (objects _ ho) with same |
            ⟨_, _, _, _, rfl, _, same⟩ | ⟨_, _, _, rfl, same⟩ | ⟨_, _, _, _, rfl, _, same⟩ <;> rw [same] at isRep
        · subst isRep; exact match well with | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps _ ho arg at' rfl oPlaced
        · cases isRep
        · simp at isRep
        · cases isRep)
      (fun c hc arg isRep => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [(facts o ho).1]
        rcases well.canonPart_shape locVariables ho (objects _ ho) with same |
            ⟨_, _, _, _, rfl, _, same⟩ | ⟨_, _, _, rfl, same⟩ | ⟨_, _, _, _, rfl, _, same⟩ <;> rw [same] at isRep
        · exact well.repsPlaced o ho arg isRep
        · cases isRep
        · simp at isRep
        · cases isRep)
      (by
        obtain ⟨depth, grows⟩ := well.nested
        refine ⟨depth, fun c hc idx child below cBelow isP isC => ?_⟩
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
        rw [(facts o ho).1] at isP; rw [(facts o ho).2.1] at isC
        exact grows o ho idx child below cBelow isP isC)
      (fun c hc msg isM => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [(facts o ho).2.2.2.2] at isM; rw [insideSame]
        exact well.messages o ho msg isM)
      (fun c hc at' msg cont isCapC => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [insideSame]
        rcases well.canonPart_shape locVariables ho (objects _ ho) with same |
            ⟨_, _, _, _, rfl, l'Mem, same⟩ | ⟨_, m', inner, rfl, same⟩ | ⟨_, _, _, _, rfl, _, same⟩ <;> rw [same] at isCapC
        · subst isCapC; exact well.capConts _ ho at' msg cont rfl
        · simp only [Pattern.apply.injEq] at isCapC; obtain ⟨rfl, -⟩ := isCapC; simp [capabilities] at l'Mem
        · simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at isCapC; obtain ⟨rfl, rfl, rfl⟩ := isCapC
          obtain ⟨-, innerWell, innerTyped, innerObject, -⟩ := continuationFacts _ ho "LCap" _ m' inner rfl (.inr rfl)
          rwa [decompose_canonR innerTyped innerObject]
        · cases isCapC)
      (fun c hc label at' binder body isIn listed => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [insideSame]
        rcases well.canonPart_shape locVariables ho (objects _ ho) with same |
            ⟨_, _, _, _, rfl, _, same⟩ | ⟨_, _, _, rfl, same⟩ | ⟨_, _, _, _, rfl, l'Mem, same⟩ <;> rw [same] at isIn
        · subst isIn; exact well.bodies _ ho label at' binder body rfl listed
        · cases isIn
        · cases isIn
        · simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, and_true] at isIn
          obtain ⟨rfl, rfl, rfl, rfl⟩ := isIn
          obtain ⟨-, _, -, bodyWell, bodyTyped, bodyObject, -⟩ := bodyFacts _ ho _ _ _ _ rfl l'Mem
          rwa [decompose_canonR bodyTyped bodyObject])
  · obtain ⟨low, lowReads⟩ := exists_upper (holds := fun c fuel =>
        (∀ label at' name cont, c = .apply label [at', name, cont] → (label ∈ capabilities ∨ label = "LCap") →
          ProcEquiv ambientCoreCalc ambientBlock free (List.replicate count nameType ++ bound)
            (Prenex.toPattern ambientBlock (decodeForm fuel at' (canonP locatedRepBlock cont)))
            (Prenex.toPattern ambientBlock (decodeForm fuel at' (decompose locatedBlock cont)))) ∧
        (∀ label at' binder body sort, c = .apply label [at', .lambda binder body] →
          (label, sort) ∈ [("LInName", "Name"), ("LInCap", "Cap")] →
          ProcEquiv ambientCoreCalc ambientBlock free (.base sort :: (List.replicate count nameType ++ bound))
            (Prenex.toPattern ambientBlock (decodeForm fuel (liftBVars 0 1 at') (canonP locatedRepBlock body)))
            (Prenex.toPattern ambientBlock (decodeForm fuel (liftBVars 0 1 at') (decompose locatedBlock body)))))
      components fun c hc => by
        by_cases isCont : ∃ label at' name cont, c = .apply label [at', name, cont] ∧ (label ∈ capabilities ∨ label = "LCap")
        · obtain ⟨label, at', name, cont, rfl, listed⟩ := isCont
          obtain ⟨-, -, -, -, least, reads⟩ := continuationFacts _ hc label at' name cont rfl listed
          refine ⟨least, fun fuel enough => ⟨fun _ _ _ _ same _ => ?_, fun _ _ _ _ _ same _ => by simp at same⟩⟩
          simp only [Pattern.apply.injEq, List.cons.injEq, and_true] at same; obtain ⟨rfl, rfl, rfl, rfl⟩ := same
          exact reads fuel enough
        · by_cases isBody : ∃ label at' binder body, c = .apply label [at', .lambda binder body] ∧ label ∈ inputs
          · obtain ⟨label, at', binder, body, rfl, listed⟩ := isBody
            obtain ⟨-, sort, sorted, -, -, -, least, reads⟩ := bodyFacts _ hc label at' binder body rfl listed
            refine ⟨least, fun fuel enough => ⟨fun _ _ _ _ same _ => by simp at same, fun _ _ _ _ sort' same sorted' => ?_⟩⟩
            simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, and_true] at same
            obtain ⟨rfl, rfl, rfl, rfl⟩ := same
            have : sort' = sort := by
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at sorted sorted'
              rcases sorted with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases sorted' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all
            subst this; exact reads fuel enough
          · refine ⟨0, fun _ _ => ⟨fun l a n k s h => absurd ⟨l, a, n, k, s, h⟩ isCont, fun l a b k _ s h =>
              absurd ⟨l, a, b, k, s, ?_⟩ isBody⟩⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    refine ⟨low + 2 * components.length + 3, fun fuel enough => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    simp only [decodeForm, Prenex.toPattern]
    refine restricts_congr (language := ambientCoreCalc) (block := ambientBlock) count
      (readPlaced_map_from (low := low) fuel _ (by omega) members changedMembers
        (fun c hc => (facts c hc).1) fun component member fuel' floor place' _ _ isPlaced _ _ children => ?_)
    have placed : placeAt component = some place' := by simpa [placedAt] using isPlaced
    rcases well.canonPart_shape locVariables member (objects _ member) with same |
        ⟨label, at', name, cont, rfl, listed, same⟩ | ⟨at', msg, cont, rfl, same⟩ |
        ⟨label, at', binder, body, rfl, listed, same⟩ <;> rw [same]
    · exact readComponent_equivalent (members component member) children
    · have notMarker := not_marker_of_capability listed
      rw [placeAt_capability listed, Option.some.injEq] at placed; subst placed
      have nameVar := (well.names _ member name (by simp [nameOf, notMarker, listed])).1
      have nameTyped : HasType ambientCoreCalc free (List.replicate count nameType ++ bound) name nameType := by
        rcases triple_inv (members _ member) with ⟨isM, -⟩ | ⟨-, nt, -⟩ | ⟨rfl, -, -⟩
        · exact absurd listed (not_capability_of_marker isM)
        · exact variable_typed nt nameVar
        · simp [capabilities] at listed
      obtain ⟨-, -, contTyped, contObj, -⟩ := continuationFacts _ member label at' name cont rfl (.inl listed)
      simp only [readComponent, ite_eq_right notMarker, ite_eq_left listed, ite_eq_left nameVar]
      rw [decompose_canonR contTyped contObj]
      exact prefix_fill (ambientCapability_mem listed) nameTyped
        ((lowReads _ member fuel' floor).1 label at' name cont rfl (.inl listed))
    · rw [placeAt_cap, Option.some.injEq] at placed; subst placed
      have messageIs := (well.messages _ member msg (by simp [messageOf])).1
      have messageTyped : HasType ambientCoreCalc free (List.replicate count nameType ++ bound) msg capType := by
        rcases triple_inv (members _ member) with ⟨isM, -⟩ | ⟨listed, -, -⟩ | ⟨-, t, -⟩
        · simp [markers] at isM
        · simp [capabilities] at listed
        · exact message_typed t messageIs
      obtain ⟨-, -, contTyped, contObj, -⟩ := continuationFacts _ member "LCap" at' msg cont rfl (.inr rfl)
      rw [readComponent_cap, readComponent_cap, ite_eq_left messageIs, ite_eq_left messageIs]
      simp only [decodeAt]; rw [decompose_canonR contTyped contObj]
      exact acap_fill messageTyped ((lowReads _ member fuel' floor).1 "LCap" at' msg cont rfl (.inr rfl))
    · rw [placeAt_input listed, Option.some.injEq] at placed; subst placed
      obtain ⟨-, sort, sorted, -, bodyTyped, bodyObj, -⟩ := bodyFacts _ member label at' binder body rfl listed
      rw [readComponent_input listed, readComponent_input listed]
      simp only [decodeAt]; rw [decompose_canonR bodyTyped bodyObj]
      exact input_fill (ambientInput_listed sorted)
        ((lowReads _ member fuel' floor).2 label at' binder body sort rfl sorted) binder

/-! ## Replications replaced by their canonical molecules -/

/-- **Replications replaced by the molecules of their canonical forms read equivalently**, wherever the block is
read, when each replication's molecules sit at its place and read together as it does. -/
theorem readPlaced_replace_replications {bound : List TypeExpr} (place : Pattern) :
    ∀ (replications kept : List Pattern),
      Members locatedCalc locatedBlock free bound (kept ++ replications) →
      (∀ replication ∈ replications, ∃ argument at', replication = .apply "LRep" [argument] ∧
        placeAt replication = some at' ∧
        Members locatedCalc locatedBlock free bound (canonP locatedRepBlock replication).components ∧
        (∀ molecule ∈ (canonP locatedRepBlock replication).components, placeAt molecule = some at') ∧
        ∃ least, ∀ fuel, least ≤ fuel → ∀ elsewhere : List Pattern, ProcEquiv ambientCoreCalc ambientBlock free bound
          (Prenex.body ambientBlock ((canonP locatedRepBlock replication).components.map
            fun molecule => readComponent fuel at' molecule elsewhere))
          (readComponent fuel at' replication elsewhere)) →
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.body ambientBlock (readPlaced fuel place
          (kept ++ replications.flatMap fun replication => (canonP locatedRepBlock replication).components)))
        (Prenex.body ambientBlock (readPlaced fuel place (kept ++ replications)))
  | [], _, _, _ => ⟨0, fun _ _ => by simp only [List.flatMap_nil]; exact .refl _⟩
  | replication :: rest, kept, members, facts => by
      obtain ⟨argument, at', rfl, sits, moleculesMembers, moleculesSit, least₀, reads₀⟩ := facts _ List.mem_cons_self
      have restFacts : ∀ o ∈ rest, _ := fun o ho => facts o (List.mem_cons_of_mem _ ho)
      obtain ⟨least₁, reads₁⟩ := readPlaced_replace_replications place rest (kept ++ [.apply "LRep" [argument]])
        (by rwa [List.append_assoc]) restFacts
      set molecules := (canonP locatedRepBlock (.apply "LRep" [argument])).components
      set restMolecules := rest.flatMap fun o => (canonP locatedRepBlock o).components
      have keptMembers : Members locatedCalc locatedBlock free bound kept := fun e he => members e (List.mem_append_left _ he)
      have repTyped : HasType locatedCalc free bound (.apply "LRep" [argument]) procType :=
        members _ (List.mem_append_right _ List.mem_cons_self)
      have restMoleculesMembers : Members locatedCalc locatedBlock free bound restMolecules := fun e he => by
        obtain ⟨o, ho, hm⟩ := List.mem_flatMap.mp he
        obtain ⟨-, -, -, -, oMembers, -⟩ := restFacts o ho; exact oMembers e hm
      have compMembers := keptMembers.append restMoleculesMembers
      refine ⟨max least₁ (least₀ + 2 * (kept ++ restMolecules).length + 2), fun fuel enough => ?_⟩
      simp only [List.flatMap_cons]
      rw [show kept ++ Pattern.apply "LRep" [argument] :: rest = (kept ++ [.apply "LRep" [argument]]) ++ rest by simp]
      exact .trans _ _ _
        (readPlaced_perm fuel place
          (by simpa [List.append_assoc] using (List.perm_append_comm (l₁ := kept) (l₂ := molecules)).append_right restMolecules)
          (keptMembers.append (moleculesMembers.append restMoleculesMembers)))
        (.trans _ _ _
          (readPlaced_replace_replication sits moleculesSit reads₀ moleculesMembers repTyped fuel place (by omega) compMembers)
          (.trans _ _ _
            (readPlaced_perm fuel place (by rw [List.append_assoc, List.singleton_append]; exact List.perm_middle.symm)
              (Members.cons repTyped compMembers))
            (reads₁ fuel (le_of_max_le_left enough))))

/-! ## A block's canonical form, read back -/

/-- A component of a well-located block holds the same location read canonically. -/
theorem WellLocated.childOf_canonPart {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} (well : WellLocated isLoc place ⟨count, components⟩) (locVariables : LocVariables isLoc)
    {component : Pattern} (member : component ∈ components) (object : isObjectPattern component = true) :
    childOf (canonPart component) = childOf component := by
  rcases well.canonPart_shape locVariables member object with same | ⟨_, _, _, _, rfl, listed, same⟩ |
      ⟨_, _, _, rfl, same⟩ | ⟨_, _, _, _, rfl, _, same⟩ <;> rw [same]
  · simp [childOf, not_marker_of_capability listed]
  · simp [childOf, markers]
  · simp [childOf]

/-- Blocks of no restrictions side by side are one block of their components. -/
theorem foldr_par_count_zero : ∀ (forms : List Prenex), (∀ form ∈ forms, form.count = 0) →
    forms.foldr Prenex.par Prenex.nil = ⟨0, forms.flatMap Prenex.components⟩
  | [], _ => rfl
  | ⟨count, components⟩ :: rest, counts => by
      rw [List.foldr_cons, foldr_par_count_zero rest fun o ho => counts o (List.mem_cons_of_mem _ ho)]
      obtain rfl : count = 0 := counts _ List.mem_cons_self
      simp [Prenex.par, liftBVars_zero_eq_id]

/-- **A well-located block reads back as its canonical form in the located calculus does.** -/
theorem decode_canonForm (form : Prenex) : CanonFormFacts free form := by
  suffices all : ∀ weight, ∀ form : Prenex, form.mass < weight → CanonFormFacts free form from
    fun {_ _ _} well locVariables context members objects =>
      all _ form (Nat.lt_succ_self _) well locVariables context members objects
  intro weight
  induction weight with
  | zero => intro _ light; omega
  | succ weight recurse =>
      intro form light
      have canonBelow : CanonFormBelow free form.mass := fun lighter _ => recurse lighter (by omega)
      intro isLoc outer bound well locVariables context members objects
      obtain ⟨count, components⟩ := form
      have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
      have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
      have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
      have innerContext := context.replicate count "Name"
      have insideVariables := insideLoc_locVariables isLoc count components
      simp only at members objects
      obtain ⟨changedWell, changedMembers, -, least₁, reads₁⟩ :=
        decode_canonParts well locVariables context members objects canonBelow
      set replications := components.filter (isReplicated locatedRepBlock)
      set others := components.filter (fun c => !isReplicated locatedRepBlock c) with othersIs
      have split : components.Perm (others ++ replications) :=
        (List.filter_append_perm (isReplicated locatedRepBlock) components).symm.trans List.perm_append_comm
      have othersIn : ∀ p ∈ others, p ∈ components := fun _ h => (List.mem_filter.mp h).1
      have replicationsIn : ∀ r ∈ replications, r ∈ components := fun _ h => (List.mem_filter.mp h).1
      have notReplicated : ∀ p ∈ others, isReplicated locatedRepBlock p = false := fun _ h => by simpa using (List.mem_filter.mp h).2
      have othersCanon : others.map canonPart = others.map (canonR locatedRepBlock) :=
        List.map_congr_left fun p hp => by unfold canonPart; rw [ite_eq_right (by simp [notReplicated p hp])]
      have replicationsKept : replications.map canonPart = replications := by
        conv_rhs => rw [← List.map_id replications]
        exact List.map_congr_left fun r hr => by unfold canonPart; rw [ite_eq_left (List.mem_filter.mp hr).2]; rfl
      have replicationFacts : ∀ r ∈ replications, ∃ argument index,
          r = .apply "LRep" [argument] ∧ placeAt r = some (.bvar index) ∧
          (canonP locatedRepBlock r).count = 0 ∧
          WellLocated (insideLoc isLoc count components) (.bvar index) (canonP locatedRepBlock r) ∧
          Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) (canonP locatedRepBlock r).components ∧
          (∀ m ∈ (canonP locatedRepBlock r).components, isObjectPattern m = true ∧
            placeAt m = some (.bvar index) ∧ ∃ inner, m = .apply "LRep" [inner]) ∧
          ∃ least, ∀ fuel, least ≤ fuel → ∀ elsewhere : List Pattern, ProcEquiv ambientCoreCalc ambientBlock free
            (List.replicate count nameType ++ bound)
            (Prenex.body ambientBlock ((canonP locatedRepBlock r).components.map fun m => readComponent fuel (.bvar index) m elsewhere))
            (readComponent fuel (.bvar index) r elsewhere) := by
        intro r hr
        obtain ⟨argument, rfl⟩ := isReplicated_shape (List.mem_filter.mp hr).2
        have inComps := (List.mem_filter.mp hr).1
        obtain ⟨at', sits⟩ := Option.isSome_iff_exists.mp (well.repsPlaced _ inComps argument rfl)
        have atBvar : ∃ index, at' = .bvar index := by
          rcases well.placed _ inComps at' sits with same | ⟨idx, -, same, -⟩
          · exact ⟨outer + count, by rw [same]; simp [liftBVars]⟩
          · exact ⟨idx, same⟩
        obtain ⟨idx, rfl⟩ := atBvar
        have innerWell := match well with | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps _ inComps argument _ rfl sits
        have argObj : isObjectPattern argument = true := by
          simpa [isObjectPattern, isObjectPatternList] using objects _ inComps
        have lighter : (decompose locatedBlock argument).mass < (Prenex.mk count components).mass := by
          have := mass_decompose (block := locatedBlock) argument
          have := size_le_sizeList inComps
          have : (Prenex.mk count components).mass = 2 * count + sizeList components := rfl
          simp only [size, sizeList] at *; omega
        obtain ⟨countZero, canonWell, canonMembers, moleculeFacts, least, reads⟩ :=
          replication_canonForm innerWell insideVariables innerContext (rep_inv (members _ inComps)) argObj
            (canonBelow _ lighter)
        exact ⟨argument, idx, rfl, sits, countZero, canonWell, canonMembers, moleculeFacts, least, reads⟩
      set molecules := replications.flatMap fun r => (canonP locatedRepBlock r).components with moleculesIs
      have othersAtoms : ∀ p ∈ others, canonP locatedRepBlock p = Prenex.atom (canonR locatedRepBlock p) := fun p hp => by
        have isAtom : ∃ atom, canonP locatedRepBlock p = Prenex.atom atom := by
          rcases well.canonP_nonRep_shape locVariables (othersIn p hp) (objects _ (othersIn p hp))
              (notReplicated p hp) with h | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;>
            exact ⟨_, h⟩
        obtain ⟨atom, hAtom⟩ := isAtom
        have hCanon : canonR locatedRepBlock p = atom := by unfold canonR; rw [hAtom]; rfl
        rw [hAtom, hCanon]
      have restIs : (replications.map (canonP locatedRepBlock)).foldr Prenex.par Prenex.nil = ⟨0, molecules⟩ := by
        rw [foldr_par_count_zero _ fun _ h => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
          exact (replicationFacts r hr).choose_spec.choose_spec.2.2.1]
        simp [moleculesIs, List.flatMap_map]
      have bagMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
          (others ++ replications) := fun e he => members e (split.symm.subset he)
      have patternTyped : HasType locatedCalc free bound (Prenex.toPattern locatedBlock ⟨count, components⟩) procType :=
        restricts_typed (language := locatedCalc) (block := locatedBlock) count (body_typed members)
      have bagTyped := restricts_typed (language := locatedCalc) (block := locatedBlock) count
        (signature.bag_typed (rest := none) (elementsHaveType_iff.mpr bagMembers))
      have bagObject : isObjectPattern
          (Prenex.restricts locatedBlock count (.collection .hashBag (others ++ replications) none)) = true := by
        rw [isObject_restricts, isObject_bag]; exact fun e he => objects e (split.symm.subset he)
      have equivalent : ProcEquiv locatedCalc locatedBlock free bound (Prenex.toPattern locatedBlock ⟨count, components⟩)
          (Prenex.restricts locatedBlock count (.collection .hashBag (others ++ replications) none)) :=
        restricts_congr (language := locatedCalc) (block := locatedBlock) count
          (.trans _ _ _ (.symm _ _ (bag_body_equivalent members))
            (bag_perm_equivalent (language := locatedCalc) (block := locatedRepBlock) members split))
      have canonIs : canonP locatedRepBlock (Prenex.toPattern locatedBlock ⟨count, components⟩) =
          normal locatedRepBlock ⟨count, others.map canonPart ++ molecules⟩ := by
        rw [canonP_eq_of_equiv patternTyped bagTyped (isObject_toPattern (form := ⟨count, components⟩) objects) bagObject
            (SortedEquiv.toEquationEquiv equivalent),
          canonP_restricts_bag fresh restrictFresh count (fun p hp => objects p (othersIn p hp))
            (fun r hr => objects r (replicationsIn r hr))
            (fun p hp => restrictionsBind_of_typed (block := locatedRepBlock) _ (members _ (othersIn p hp)))
            (fun r hr => restrictionsBind_of_typed (block := locatedRepBlock) _ (members _ (replicationsIn r hr)))
            othersAtoms,
          restIs, othersCanon]
        simp [liftBVars_zero_eq_id]
      have othersChanged : ∀ c ∈ others.map canonPart, c ∈ components.map canonPart := fun _ h => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h; exact List.mem_map_of_mem (othersIn o ho)
      have moleculeShape : ∀ m ∈ molecules, ∃ r ∈ replications, ∃ argument index inner,
          r = .apply "LRep" [argument] ∧ placeAt r = some (.bvar index) ∧
          m = .apply "LRep" [inner] ∧ placeAt m = some (.bvar index) ∧
          m ∈ (canonP locatedRepBlock r).components := fun m hm => by
        obtain ⟨r, hr, hmr⟩ := List.mem_flatMap.mp hm
        obtain ⟨arg, idx, isR, sits, -, -, -, mf, -⟩ := replicationFacts r hr
        obtain ⟨-, mSits, inner, isM⟩ := mf m hmr
        exact ⟨r, hr, arg, idx, inner, isR, sits, isM, mSits, hmr⟩
      have markedChanged : ∀ idx, Marked (components.map canonPart) idx ↔ Marked components idx := fun idx =>
        ⟨fun ⟨_, hm, isC⟩ => by
            obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
            exact ⟨o, ho, by rwa [← well.childOf_canonPart locVariables ho (objects _ ho)]⟩,
         fun ⟨m, hm, isC⟩ => ⟨_, List.mem_map_of_mem hm, by rwa [well.childOf_canonPart locVariables hm (objects _ hm)]⟩⟩
      have markedJoined : ∀ idx, Marked (others.map canonPart ++ molecules) idx ↔ Marked components idx := fun idx =>
        ⟨fun ⟨m, hm, isC⟩ => by
            rcases List.mem_append.mp hm with inO | inM
            · exact (markedChanged idx).mp ⟨m, othersChanged m inO, isC⟩
            · obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape m inM; simp [childOf] at isC,
         fun ⟨m, hm, isC⟩ => by
            have notRep : isReplicated locatedRepBlock m = false := by
              cases h : isReplicated locatedRepBlock m with
              | false => rfl
              | true => obtain ⟨_, rfl⟩ := isReplicated_shape h; simp [childOf] at isC
            refine ⟨canonPart m, List.mem_append_left _ (List.mem_map_of_mem
              (List.mem_filter.mpr ⟨hm, by simp [notRep]⟩)), ?_⟩
            rwa [well.childOf_canonPart locVariables hm (objects _ hm)]⟩
      have insideJoined := insideLoc_eq_of_marked (isLoc := isLoc) (count := count)
        fun idx => (markedJoined idx).trans (markedChanged idx).symm
      have insideChanged := insideLoc_eq_of_marked (isLoc := isLoc) (count := count) markedChanged
      have joinedMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
          (others.map canonPart ++ molecules) := fun c hc => by
        rcases List.mem_append.mp hc with inO | inM
        · exact changedMembers c (othersChanged c inO)
        · obtain ⟨r, hr, -, -, -, -, -, -, -, hmr⟩ := moleculeShape c inM
          obtain ⟨-, -, -, -, -, -, mm, -⟩ := replicationFacts r hr; exact mm c hmr
      have joinedWell : WellLocated isLoc (.bvar outer) ⟨count, others.map canonPart ++ molecules⟩ := by
        refine .intro well.placeIsLoc
          (fun c hc => by
            rcases List.mem_append.mp hc with inO | inM
            · exact changedWell.kinds c (othersChanged c inO)
            · obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape c inM; exact .replication)
          (fun c hc at' isP => by
            rcases List.mem_append.mp hc with inO | inM
            · rcases changedWell.placed c (othersChanged c inO) at' isP with same | ⟨idx, below, same, isM⟩
              · exact .inl same
              · exact .inr ⟨idx, below, same, (markedJoined idx).mpr ((markedChanged idx).mp isM)⟩
            · obtain ⟨r, hr, _, _, _, rfl, sits, rfl, mSits, -⟩ := moleculeShape c inM
              rw [mSits, Option.some.injEq] at isP; subst isP
              rcases well.placed _ (replicationsIn _ hr) _ sits with same | ⟨idx', below, same, isM⟩
              · exact .inl same
              · exact .inr ⟨idx', below, same, (markedJoined idx').mpr isM⟩)
          (fun idx => by
            have whole := changedWell.unique idx; simp only at whole ⊢
            rw [List.filter_append]
            have mNone : molecules.filter (fun c => childOf c == some (.bvar idx)) = [] :=
              List.filter_eq_nil_iff.mpr fun c hc => by obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape c hc; simp [childOf]
            rw [mNone, List.append_nil]
            exact le_trans (List.Sublist.length_le (List.Sublist.filter _ (by rw [othersIs]; exact List.filter_sublist.map canonPart))) whole)
          (fun c hc name isN => by
            rw [insideJoined]; rcases List.mem_append.mp hc with inO | inM
            · exact changedWell.names c (othersChanged c inO) name isN
            · obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape c inM; simp [nameOf] at isN)
          (fun c hc label at' name cont isCap listed => by
            rw [insideJoined]; rcases List.mem_append.mp hc with inO | inM
            · exact match changedWell with | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps _ (othersChanged c inO) label at' name cont isCap listed
            · obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape c inM; cases isCap)
          (fun c hc arg at' isRep isP => by
            rw [insideJoined, insideChanged]; rcases List.mem_append.mp hc with inO | inM
            · rw [← insideChanged]
              exact match changedWell with | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps _ (othersChanged c inO) arg at' isRep isP
            · obtain ⟨r, hr, -, _, inner, -, -, isM, -, hmr⟩ := moleculeShape c inM
              subst isM; simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at isRep; subst isRep
              obtain ⟨_, _, _, _, countZero', canonWell, _⟩ := replicationFacts r hr
              have canonWell' : WellLocated (insideLoc isLoc count components) (.bvar _)
                  ⟨(canonP locatedRepBlock r).count, (canonP locatedRepBlock r).components⟩ := canonWell
              have mWell := match canonWell' with | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps _ hmr inner at' rfl isP
              have insideZero : insideLoc (insideLoc isLoc count components) (canonP locatedRepBlock r).count
                  (canonP locatedRepBlock r).components = insideLoc isLoc count components := by
                funext p; cases p with | bvar _ => simp [insideLoc, countZero'] | _ => rfl
              rwa [insideZero] at mWell)
          (fun c hc arg isRep => by
            rcases List.mem_append.mp hc with inO | inM
            · exact changedWell.repsPlaced c (othersChanged c inO) arg isRep
            · obtain ⟨-, -, -, _, -, -, -, -, mSits, -⟩ := moleculeShape c inM; rw [mSits]; rfl)
          (by
            obtain ⟨depth, grows⟩ := (changedWell.nested : Nested count (components.map canonPart))
            refine ⟨depth, fun c hc idx child below cBelow isP isC => ?_⟩
            rcases List.mem_append.mp hc with inO | inM
            · exact grows c (othersChanged c inO) idx child below cBelow isP isC
            · obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape c inM; simp [childOf] at isC)
          (fun c hc msg isM => by
            rw [insideJoined]; rcases List.mem_append.mp hc with inO | inM
            · exact changedWell.messages c (othersChanged c inO) msg isM
            · obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape c inM; simp [messageOf] at isM)
          (fun c hc at' msg cont isCapC => by
            rw [insideJoined]; rcases List.mem_append.mp hc with inO | inM
            · exact changedWell.capConts c (othersChanged c inO) at' msg cont isCapC
            · obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape c inM; simp at isCapC)
          (fun c hc label at' binder body isIn listed => by
            rw [insideJoined]; rcases List.mem_append.mp hc with inO | inM
            · exact changedWell.bodies c (othersChanged c inO) label at' binder body isIn listed
            · obtain ⟨-, -, -, -, _, -, -, rfl, -⟩ := moleculeShape c inM; simp at isIn)
      obtain ⟨normalWell, normalReads⟩ :=
        decode_normal (free := free) ⟨count, others.map canonPart ++ molecules⟩ joinedWell locVariables context joinedMembers
      have mixedMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
          (others.map canonPart ++ replications) := fun e he =>
        (List.mem_append.mp he).elim (fun h => changedMembers e (othersChanged e h)) (fun h => members e (replicationsIn e h))
      obtain ⟨least₂, reads₂⟩ := readPlaced_replace_replications (bound := List.replicate count nameType ++ bound)
        (liftBVars 0 count (.bvar outer)) replications (others.map canonPart) mixedMembers fun r hr => by
          obtain ⟨arg, idx, isR, sits, -, -, mm, mf, least, reads⟩ := replicationFacts r hr
          exact ⟨arg, .bvar idx, isR, sits, mm, fun m hm => (mf m hm).2.1, least, reads⟩
      rw [canonIs]
      refine ⟨normalWell,
        (normal_sound (language := locatedCalc) (block := locatedRepBlock) context
          (form := ⟨count, others.map canonPart ++ molecules⟩) joinedMembers).1,
        max (max (least₁ + 1) (least₂ + 1))
          (max (3 * (Prenex.mk count (others.map canonPart ++ molecules)).mass + 3)
            (3 * (normal locatedRepBlock ⟨count, others.map canonPart ++ molecules⟩).mass + 3)),
        fun fuel enough => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have replaced : ProcEquiv ambientCoreCalc ambientBlock free bound
          (Prenex.toPattern ambientBlock (decodeForm (f + 1) (.bvar outer) ⟨count, others.map canonPart ++ molecules⟩))
          (Prenex.toPattern ambientBlock (decodeForm (f + 1) (.bvar outer) ⟨count, others.map canonPart ++ replications⟩)) := by
        simp only [decodeForm, Prenex.toPattern]
        exact restricts_congr (language := ambientCoreCalc) (block := ambientBlock) count (reads₂ f (by omega))
      have reordered : ProcEquiv ambientCoreCalc ambientBlock free bound
          (Prenex.toPattern ambientBlock (decodeForm (f + 1) (.bvar outer) ⟨count, others.map canonPart ++ replications⟩))
          (Prenex.toPattern ambientBlock (decodeForm (f + 1) (.bvar outer) ⟨count, components.map canonPart⟩)) :=
        decode_perm f _ (by rw [← replicationsKept, ← List.map_append]; exact (split.map canonPart).symm) mixedMembers
      exact .trans _ _ _ (normalReads (f + 1) (by omega) (by omega))
        (.trans _ _ _ replaced (.trans _ _ _ reordered (reads₁ (f + 1) (by omega))))

end Mettapedia.Languages.ProcessCalculi.Ambient.Decoding
