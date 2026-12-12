module

public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingStep

/-!
# Reading back canonical blocks

The canonical block of a well-located block reads back as the block (`decode_normal`), and is well-located. Normalizing
absorbs copies one at a time (`DecodingStep`), drops the restrictions left unused, reorders the rest, reads every
component's parts canonically, sorts the components and keeps one of each replication: each of these reads back
equivalently, the parts read canonically by induction on the weight of the block.

This file holds:

- reading components changed one by one, with fuel past a floor (`readPlaced_map_from`);
- one of each replication kept, at any depth (`decode_dedup`).

## References

- L. Cardelli and A. D. Gordon, *Mobile Ambients*, Theoretical Computer Science 240(1), 177–213, 2000
  (structural congruence laws for replication `!P ≡ P | !P`, `!P | !P ≡ !P`, and scope extrusion).
- M. Merro and F. Zappa Nardelli, *Behavioral Theory for Mobile Ambients*, Journal of the ACM 52(6), 961–1023, 2005.
- L. G. Meredith and M. Radestock, *A Reflective Higher-Order Calculus*, ENTCS 141(5), 49–67, 2005.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc coreSignature capType)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn freeIn_bvar freeIn_apply freeIn_lambda)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex Members ProcEquiv BlockSignature BaseContext body_typed
  body_congr body_pair_equivalent nil_bag_equivalent bag_body_equivalent idempotent_absorb_equivalent isReplicated
  eq_of_isReplicated dedupReplicated mem_dedupReplicated dedupReplicated_subset restricts_congr size sizeList
  mass_decompose decompose decompose_atom canonicalOf canonicalOf_atom normal decompose_canonicalOf mass_le_size_toPattern
  freePast_normal_all decompose_atomic freeIn_decompose recanon recanon_apply_other canonArgument normal_sound_at
  replicate_fill decompose_sound absorbOnce absorbRounds absorb normal_eq_reading least least_reading_mem readingsR
  readingOrders_isOrder sortComponents prune_sound IsOrder inverse inverse_isOrder permute_inverse permute_injective
  permute_lt permute_of_ge orders_reorders orders_complete block_reorder_equivalent rename rename_comp rename_id
  sizeList_perm sizeList_append sizeList_map_rename mentions mentions_iff)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock ambientRepBlock prefix_fill acap_fill input_fill)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedRepBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType)

variable {free : FreeTypeContext}

/-! ## Components changed one by one, past a fuel floor -/

/-- **Components changed one by one read equivalently past a fuel floor**: a change keeping every component's place,
reading every component equivalently among equivalent surroundings at its place with fuel past the floor, reads
equivalently with fuel past the floor and twice the number of components. -/
theorem readPlaced_map_from {change : Pattern → Pattern} {low : Nat} : ∀ (fuel : Nat) {bound : List TypeExpr}
    {components : List Pattern} (place : Pattern), low + 2 * components.length + 2 ≤ fuel →
    Members locatedCalc locatedBlock free bound components →
    Members locatedCalc locatedBlock free bound (components.map change) →
    (∀ component ∈ components, placeAt (change component) = placeAt component) →
    (∀ component ∈ components, ∀ (fuel' : Nat), low ≤ fuel' → ∀ (place' : Pattern) (first second : List Pattern),
      placedAt place' component = true →
      Members locatedCalc locatedBlock free bound first → Members locatedCalc locatedBlock free bound second →
      (∀ child, childOf component = some child →
        ProcEquiv ambientCoreCalc ambientBlock free bound (Prenex.body ambientBlock (readPlaced fuel' child first))
          (Prenex.body ambientBlock (readPlaced fuel' child second))) →
      ProcEquiv ambientCoreCalc ambientBlock free bound (readComponent (fuel' + 1) place' (change component) first)
        (readComponent (fuel' + 1) place' component second)) →
    ProcEquiv ambientCoreCalc ambientBlock free bound
      (Prenex.body ambientBlock (readPlaced fuel place (components.map change)))
      (Prenex.body ambientBlock (readPlaced fuel place components))
  | 0, _, _, _, enough, _, _, _, _ => absurd enough (by omega)
  | fuel + 1, bound, components, place, enough, members, changedMembers, keepsPlace, reads => by
      rw [readPlaced_succ, readPlaced_succ]
      have here := filter_map_placed place id keepsPlace
      have elsewhere := filter_map_placed place (fun placed => !placed) keepsPlace
      simp only [id] at here elsewhere
      rw [here, elsewhere, List.map_map]
      have restMembers : Members locatedCalc locatedBlock free bound
          (components.filter fun other => !placedAt place other) :=
        fun e he => members e (List.mem_filter.mp he).1
      have changedRestMembers : Members locatedCalc locatedBlock free bound
          ((components.filter fun other => !placedAt place other).map change) := fun _ h => by
        obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp h
        exact changedMembers _ (List.mem_map.mpr ⟨orig, (List.mem_filter.mp hOrig).1, rfl⟩)
      have firstMembers := readPlaced_members (fuel + 1) place changedMembers
      rw [readPlaced_succ, here, elsewhere, List.map_map] at firstMembers
      refine body_congr firstMembers (forall₂_map_map fun component inFiltered => ?_)
      obtain ⟨inComponents, isHere⟩ := List.mem_filter.mp inFiltered
      have shorter : (components.filter fun other => !placedAt place other).length + 1 ≤ components.length := by
        have := List.length_eq_length_filter_add (l := components) (placedAt place)
        have := List.length_pos_of_mem (List.mem_filter.mpr ⟨inComponents, isHere⟩)
        omega
      cases fuel with
      | zero => exact absurd enough (by omega)
      | succ fuel =>
          exact reads component inComponents fuel (by omega) place _ _ isHere changedRestMembers restMembers
            fun child _ => readPlaced_map_from fuel child (by omega) restMembers changedRestMembers
              (fun o ho => keepsPlace o (List.mem_filter.mp ho).1)
              (fun o ho => reads o (List.mem_filter.mp ho).1)

/-! ## One of each replication -/

/-- Inaction beside a body is the body. -/
theorem body_unit_cons {bound : List TypeExpr} {items : List Pattern}
    (members : Members ambientCoreCalc ambientBlock free bound items) :
    ProcEquiv ambientCoreCalc ambientBlock free bound (Prenex.body ambientBlock (inaction :: items))
      (Prenex.body ambientBlock items) :=
  .trans _ _ _ (.symm _ _ (body_pair_equivalent (first := [inaction])
    (Members.cons coreSignature.unit_typed Members.nil) members)) (nil_bag_equivalent (body_typed members))

/-- **A second copy of a replication changes no reading**, wherever it sits. -/
theorem readPlaced_cons_replicated {argument : Pattern} :
    ∀ (fuel : Nat) {bound : List TypeExpr} {components : List Pattern} (place : Pattern),
      Pattern.apply "LRep" [argument] ∈ components → Members locatedCalc locatedBlock free bound components →
      HasType locatedCalc free bound (.apply "LRep" [argument]) procType →
      ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.body ambientBlock (readPlaced fuel place (.apply "LRep" [argument] :: components)))
        (Prenex.body ambientBlock (readPlaced fuel place components))
  | 0, _, _, _, _, _, _ => .refl _
  | fuel + 1, bound, components, place, again, members, typed => by
      have restMembers : Members locatedCalc locatedBlock free bound
          (components.filter fun other => !placedAt place other) :=
        fun e he => members e (List.mem_filter.mp he).1
      have itemsMembers := readPlaced_members (fuel + 1) place members
      rw [readPlaced_succ] at itemsMembers
      rw [readPlaced_succ, readPlaced_succ]
      by_cases here : placedAt place (.apply "LRep" [argument]) = true
      · rw [List.filter_cons_of_pos here, List.filter_cons_of_neg (by simp [here]), List.map_cons]
        have twin : readComponent fuel place (.apply "LRep" [argument])
            (components.filter fun other => !placedAt place other) ∈
            (components.filter (placedAt place)).map fun component =>
              readComponent fuel place component (components.filter fun other => !placedAt place other) :=
          List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨again, here⟩, rfl⟩
        cases fuel with
        | zero => exact body_unit_cons itemsMembers
        | succ fuel =>
            have copyTyped := itemsMembers _ twin
            refine .trans _ _ _ (.symm _ _ (bag_body_equivalent (Members.cons copyTyped itemsMembers)))
              (.trans _ _ _ (idempotent_absorb_equivalent (language := ambientCoreCalc) (block := ambientRepBlock)
                (by simp [readComponent, isReplicated]) copyTyped itemsMembers twin) (bag_body_equivalent itemsMembers))
      · rw [List.filter_cons_of_neg here, List.filter_cons_of_pos (by simpa using here)]
        refine body_congr ?_ (forall₂_map_map fun component inFiltered => ?_)
        · intro _ h
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
          exact (decode_typed fuel).2.2 place c _ (members c (List.mem_filter.mp hc).1) (Members.cons typed restMembers)
        · cases fuel with
          | zero => exact .refl _
          | succ fuel =>
              refine readComponent_equivalent (members component (List.mem_filter.mp inFiltered).1) fun child _ => ?_
              exact readPlaced_cons_replicated fuel child (List.mem_filter.mpr ⟨again, by simpa using here⟩)
                restMembers typed

/-- **Keeping one of each replication drops only copies of replications kept.** -/
theorem dedupReplicated_split : ∀ (components : List Pattern), ∃ removed : List Pattern,
    components.Perm (dedupReplicated locatedRepBlock components ++ removed) ∧
      ∀ dropped ∈ removed, (∃ argument, dropped = .apply "LRep" [argument]) ∧
        dropped ∈ dedupReplicated locatedRepBlock components
  | [] => ⟨[], by simp [dedupReplicated], by simp⟩
  | component :: rest => by
      obtain ⟨removed, permuted, removedFacts⟩ := dedupReplicated_split rest
      unfold dedupReplicated
      split_ifs with drop
      · obtain ⟨replicated, contained⟩ := Bool.and_eq_true_iff.mp drop
        obtain ⟨argument, isRep⟩ := eq_of_isReplicated replicated
        refine ⟨component :: removed, (permuted.cons component).trans List.perm_middle.symm, fun dropped h => ?_⟩
        rcases List.mem_cons.mp h with rfl | inRemoved
        · exact ⟨⟨argument, isRep⟩, mem_dedupReplicated.mpr (List.contains_iff_mem.mp contained)⟩
        · exact removedFacts dropped inRemoved
      · exact ⟨removed, permuted.cons component, fun dropped h =>
          ⟨(removedFacts dropped h).1, List.mem_cons_of_mem _ (removedFacts dropped h).2⟩⟩

/-- **A block keeping one of each replication reads back as the block.** -/
theorem decode_dedup {bound : List TypeExpr} (fuel : Nat) (place : Pattern) {count : Nat} {components : List Pattern}
    (members : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) components) :
    ProcEquiv ambientCoreCalc ambientBlock free bound
      (Prenex.toPattern ambientBlock (decodeForm (fuel + 1) place
        ⟨count, dedupReplicated locatedRepBlock components⟩))
      (Prenex.toPattern ambientBlock (decodeForm (fuel + 1) place ⟨count, components⟩)) := by
  obtain ⟨removed, permuted, removedFacts⟩ := dedupReplicated_split components
  set kept := dedupReplicated locatedRepBlock components
  have keptMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) kept :=
    fun e he => members e (dedupReplicated_subset components he)
  have removedTyped : ∀ d ∈ removed, HasType locatedCalc free (List.replicate count nameType ++ bound) d procType :=
    fun d hd => members d (permuted.symm.subset (List.mem_append_right _ hd))
  have dropAll : ∀ (rest : List Pattern), (∀ d ∈ rest, d ∈ removed) →
      ProcEquiv ambientCoreCalc ambientBlock free (List.replicate count nameType ++ bound)
        (Prenex.body ambientBlock (readPlaced fuel (liftBVars 0 count place) kept))
        (Prenex.body ambientBlock (readPlaced fuel (liftBVars 0 count place) (kept ++ rest))) := by
    intro rest
    induction rest with
    | nil => intro _; rw [List.append_nil]; exact .refl _
    | cons dropped rest recurse =>
        intro inRemoved
        obtain ⟨⟨argument, rfl⟩, keptMember⟩ := removedFacts _ (inRemoved _ List.mem_cons_self)
        have restMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) (kept ++ rest) :=
          fun e he => (List.mem_append.mp he).elim (keptMembers e) (fun h => removedTyped e (inRemoved e (List.mem_cons_of_mem _ h)))
        have dTyped := removedTyped _ (inRemoved _ List.mem_cons_self)
        exact .trans _ _ _ (recurse fun o ho => inRemoved o (List.mem_cons_of_mem _ ho))
          (.trans _ _ _ (.symm _ _ (readPlaced_cons_replicated fuel _ (List.mem_append_left _ keptMember) restMembers dTyped))
            (readPlaced_perm fuel _ List.perm_middle.symm (Members.cons dTyped restMembers)))
  have back := readPlaced_perm (free := free) fuel (liftBVars 0 count place) permuted.symm
    (fun e he => members e (permuted.symm.subset he))
  simp only [decodeForm, Prenex.toPattern]
  exact restricts_congr (language := ambientCoreCalc) (block := ambientBlock) count
    (.trans _ _ _ (dropAll removed fun _ h => h) back)

/-! ## Places settle -/

theorem findSome?_congr_mem {α β : Type} {first second : α → Option β} :
    ∀ {list : List α}, (∀ element ∈ list, first element = second element) → list.findSome? first = list.findSome? second
  | [], _ => rfl
  | head :: rest, same => by
      simp only [List.findSome?_cons, same head List.mem_cons_self,
        findSome?_congr_mem fun e he => same e (List.mem_cons_of_mem _ he)]

theorem findSome?_eq_of_mem {α β : Type} {choose : α → Option β} {value : β} :
    ∀ {list : List α}, (∃ element ∈ list, choose element = some value) →
      (∀ element ∈ list, choose element = none ∨ choose element = some value) → list.findSome? choose = some value
  | [], ⟨_, member, _⟩, _ => by simp at member
  | head :: rest, ⟨element, member, found⟩, only => by
      rw [List.findSome?_cons]
      rcases only head List.mem_cons_self with isNone | isSome
      · rw [isNone]
        rcases List.mem_cons.mp member with rfl | inRest
        · rw [found] at isNone; cases isNone
        · exact findSome?_eq_of_mem ⟨element, inRest, found⟩ fun o ho => only o (List.mem_cons_of_mem _ ho)
      · rw [isSome]

/-- **More fuel changes no place past twice the weight.** -/
theorem places_settle : ∀ (fuel : Nat),
    (∀ component, 2 * size component + 1 ≤ fuel → placeOf fuel component = placeOf (fuel + 1) component) ∧
    (∀ form : Prenex, (∀ component ∈ form.components, 2 * size component + 2 ≤ fuel) →
      outerPlace fuel form = outerPlace (fuel + 1) form)
  | 0 => ⟨fun _ enough => absurd enough (by omega), fun ⟨_, _⟩ _ => by
      simp only [outerPlace, placeOf, Option.bind_none]
      exact (List.findSome?_eq_none_iff.mpr fun _ _ => rfl).symm⟩
  | fuel + 1 => by
      obtain ⟨placesBelow, outersBelow⟩ := places_settle fuel
      refine ⟨fun component enough => ?_, fun ⟨_, _⟩ enough => ?_⟩
      · cases component with
        | apply _ arguments =>
            match arguments, enough with
            | [argument], enough =>
                simp only [placeOf]; split_ifs
                · refine outersBelow _ fun inner member => ?_
                  have weight := mass_decompose (block := locatedBlock) argument
                  have inside := size_le_sizeList member
                  simp only [size, sizeList] at enough; simp only [Prenex.mass] at weight; omega
                · rfl
            | [], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _, _ => simp only [placeOf]
        | _ => simp only [placeOf]
      · simp only [outerPlace]
        exact findSome?_congr_mem fun c hc => by rw [placesBelow c (by have := enough c hc; omega)]

/-- **A place read with more fuel than its own is its place.** -/
theorem placeOf_eq_placeAt {component : Pattern} : ∀ {fuel : Nat}, 2 * size component + 1 ≤ fuel →
    placeOf fuel component = placeAt component := by
  intro fuel enough
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  induction extra with
  | zero => rfl
  | succ extra recurse => rw [← Nat.add_assoc, ← (places_settle _).1 component (by omega), recurse (by omega)]

/-- **The outer place of a well-located block** is its place, when a component sits there. -/
theorem outerPlace_well {isLoc : Pattern → Prop} {outer count : Nat} {components : List Pattern}
    (well : WellLocated isLoc (.bvar outer) ⟨count, components⟩)
    (sits : ∃ component ∈ components, placeAt component = some (.bvar (outer + count))) {fuel : Nat}
    (enough : ∀ component ∈ components, 2 * size component + 2 ≤ fuel) :
    outerPlace fuel ⟨count, components⟩ = some (.bvar outer) := by
  obtain ⟨witness, witnessMember, witnessSits⟩ := sits
  obtain ⟨fuel, rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by have := enough _ witnessMember; omega⟩
  simp only [outerPlace]
  have settled : ∀ c ∈ components, placeOf fuel c = placeAt c := fun c hc =>
    placeOf_eq_placeAt (by have := enough c hc; omega)
  refine findSome?_eq_of_mem ⟨witness, witnessMember, by rw [settled _ witnessMember, witnessSits]; simp [lowerBy]⟩
    fun c hc => ?_
  rw [settled c hc]
  cases found : placeAt c with
  | none => exact .inl rfl
  | some at' =>
      rw [Option.bind_some]
      rcases well.placed c hc at' found with same | ⟨index, below, rfl, -⟩
      · change at' = liftBVars 0 count (.bvar outer) at same; subst same; right; simp [liftBVars, lowerBy]
      · change index < count at below; left; simp [lowerBy, show ¬ count ≤ index by omega]

/-- **A component using its block's place from outside sits there**: names are no locations, and blocks inside a
component use from outside only the component's place among the locations. -/
theorem WellLocated.uses_place {isLoc : Pattern → Prop} {outer count : Nat} {components : List Pattern}
    (well : WellLocated isLoc (.bvar outer) ⟨count, components⟩) :
    ∀ component ∈ components, FreeIn (outer + count) component →
      placeAt component = some (.bvar (outer + count)) := by
  have placeInside : insideLoc isLoc count components (.bvar (outer + count)) := by
    simp only [insideLoc, show ¬ outer + count < count by omega, ite_false, show outer + count - count = outer by omega]
    exact well.placeIsLoc
  have notName : ∀ c ∈ components, ∀ name, nameOf c = some name → ¬ FreeIn (outer + count) name := fun c hc n hn f => by
    obtain ⟨isVar, apart⟩ := well.names c hc n hn
    cases n with
    | bvar _ => cases f; exact apart placeInside
    | fvar _ => cases f
    | _ => simp [isVariable] at isVar
  have notMsg : ∀ c ∈ components, ∀ msg, messageOf c = some msg → ¬ FreeIn (outer + count) msg := fun c hc m hm f => by
    obtain ⟨isMsg, apart⟩ := well.messages c hc m hm
    exact apart _ (freeIn_messageVariables isMsg f) placeInside
  have fromPlace : ∀ {c at'}, c ∈ components → placeAt c = some at' → FreeIn (outer + count) at' →
      placeAt c = some (.bvar (outer + count)) := fun hc placed freeAt => by
    rcases well.placed _ hc _ placed with same | ⟨other, otherBelow, same, -⟩
    · change _ = liftBVars 0 count (.bvar outer) at same; rw [placed, same]; simp [liftBVars]
    · rw [same, freeIn_bvar] at freeAt; change other < count at otherBelow; omega
  have fromInner : ∀ {c at'} (inner : Pattern), placeAt c = some at' →
      WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock inner) →
      FreeIn (outer + count) inner → placeAt c = some (.bvar (outer + count)) := fun inner placed innerWell freeIn => by
    obtain ⟨ic, im, ifree⟩ := (freeIn_decompose (block := locatedBlock) inner _).mp freeIn
    rcases innerWell.freeIn_outer (insideLoc_locVariables isLoc count components) ic im _ ifree
        (Nat.le_add_left _ _) with same | apart
    · rw [placed, ← same]; simp
    · exact absurd (by simpa using placeInside) apart
  intro component member free
  cases well.kinds component member with
  | @marker markerLabel parent name index isMarker below =>
      change index < count at below
      obtain ⟨_, inArgs, freeHere⟩ := freeIn_apply.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArgs
      rcases inArgs with h | h | h <;> rw [h] at freeHere
      · exact fromPlace member (placeAt_ofMarker isMarker _ _ _) freeHere
      · cases freeHere; omega
      · exact absurd freeHere (notName _ member _ (by simp [nameOf, isMarker]))
  | @capability label at' name continuation listed =>
      obtain ⟨_, inArgs, freeHere⟩ := freeIn_apply.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArgs
      have placed := placeAt_capability listed at' name continuation
      rcases inArgs with h | h | h <;> rw [h] at freeHere
      · exact fromPlace member placed freeHere
      · exact absurd freeHere (notName _ member _ (by simp [nameOf, not_marker_of_capability listed, listed]))
      · exact fromInner continuation placed
          (match well with | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps _ member label at' name continuation rfl listed)
          freeHere
  | @replication argument =>
      obtain ⟨_, inArgs, freeHere⟩ := freeIn_apply.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArgs; rw [inArgs] at freeHere
      obtain ⟨at', placed⟩ := Option.isSome_iff_exists.mp (well.repsPlaced _ member argument rfl)
      exact fromInner argument placed
        (match well with | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps _ member argument at' rfl placed) freeHere
  | @cap at' message continuation =>
      obtain ⟨_, inArgs, freeHere⟩ := freeIn_apply.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArgs
      have placed := placeAt_cap at' message continuation
      rcases inArgs with h | h | h <;> rw [h] at freeHere
      · exact fromPlace member placed freeHere
      · exact absurd freeHere (notMsg _ member _ (by simp [messageOf]))
      · exact fromInner continuation placed (well.capConts _ member at' message continuation rfl) freeHere
  | @input label at' binder body listed =>
      obtain ⟨_, inArgs, freeHere⟩ := freeIn_apply.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArgs
      have placed := placeAt_input listed at' (.lambda binder body)
      rcases inArgs with h | h <;> rw [h] at freeHere
      · exact fromPlace member placed freeHere
      · obtain ⟨ic, im, ifree⟩ := (freeIn_decompose (block := locatedBlock) body _).mp (freeIn_lambda.mp freeHere)
        rcases (well.bodies _ member label at' binder body rfl listed).freeIn_outer (underName_locVariables _)
            ic im _ ifree (Nat.le_add_left _ _) with same | apart
        · simp only [Nat.add_sub_cancel] at same; rw [placed]
          cases at' with
          | bvar index =>
              simp only [liftBVars, Nat.zero_le, ite_true, Pattern.bvar.injEq] at same
              simp only [Option.some.injEq, Pattern.bvar.injEq]; omega
          | _ => simp [liftBVars] at same
        · exact absurd (by simpa [underName] using placeInside) apart
  | @output label at' message listed =>
      obtain ⟨_, inArgs, freeHere⟩ := freeIn_apply.mp free
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArgs
      rcases inArgs with h | h <;> rw [h] at freeHere
      · exact fromPlace member (placeAt_output listed at' message) freeHere
      · exact absurd freeHere (notMsg _ member _ (by simp [messageOf, listed]))

/-- **A replication's place is its canonical argument's**: the canonical block uses the place from outside as the
argument's block does, so a component of it sits there. -/
theorem placeAt_replicated_canonical {isLoc : Pattern → Prop} {outer : Nat} {argument : Pattern}
    (placed : placeAt (.apply "LRep" [argument]) = some (.bvar outer))
    (normalWell : WellLocated isLoc (.bvar outer) (normal locatedRepBlock (decompose locatedBlock argument))) :
    placeAt (.apply "LRep" [canonicalOf locatedRepBlock argument]) = some (.bvar outer) := by
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  set form := decompose locatedBlock argument with formIs
  set canonical := normal locatedRepBlock form with canonicalIs
  have outerIs : outerPlace (2 * size argument + 2) form = some (.bvar outer) := by
    have unfolded : placeAt (.apply "LRep" [argument]) = outerPlace (2 * size argument + 2) form := by
      simp only [placeAt, size, sizeList]
      rw [show 2 * (size argument + 0 + 1) + 1 = (2 * size argument + 2) + 1 by omega]
      simp [placeOf, formIs]
    rw [← unfolded, placed]
  have usesPlace : form.FreePast outer := by
    obtain ⟨count, components⟩ := form
    simp only [outerPlace] at outerIs
    obtain ⟨component, member, lowered⟩ := List.exists_of_findSome?_eq_some outerIs
    rw [Option.bind_eq_some_iff] at lowered
    obtain ⟨at', found, lowered⟩ := lowered
    cases at' with
    | bvar index =>
        simp only [lowerBy] at lowered
        split_ifs at lowered with above
        simp only [Option.some.injEq, Pattern.bvar.injEq] at lowered
        refine ⟨component, member, ?_⟩
        simp only; rw [show outer + count = index by omega]
        exact (freeIn_placeOf _).1 component index found
    | _ => simp [lowerBy] at lowered
  have canonicalUses : canonical.FreePast outer :=
    (freePast_normal_all fresh restrictFresh (decompose_atomic (base := locatedBlock) argument) outer).mpr usesPlace
  obtain ⟨canonicalCount, canonicalComponents⟩ := canonical
  obtain ⟨witness, witnessMember, witnessFree⟩ := canonicalUses
  have sits := normalWell.uses_place witness witnessMember witnessFree
  have unfolded : placeAt (.apply "LRep" [canonicalOf locatedRepBlock argument]) =
      outerPlace (2 * size (canonicalOf locatedRepBlock argument) + 2) ⟨canonicalCount, canonicalComponents⟩ := by
    simp only [placeAt, size, sizeList]
    rw [show 2 * (size (canonicalOf locatedRepBlock argument) + 0 + 1) + 1 =
      (2 * size (canonicalOf locatedRepBlock argument) + 2) + 1 by omega]
    simp only [placeOf, ite_true]
    rw [decompose_canonicalOf fresh restrictFresh, ← formIs, ← canonicalIs]
  rw [unfolded]
  refine outerPlace_well normalWell ⟨witness, witnessMember, sits⟩ fun component member => ?_
  have heavier := mass_le_size_toPattern (block := locatedBlock) (Prenex.mk canonicalCount canonicalComponents)
  have inside := size_le_sizeList member
  simp only [Prenex.mass] at heavier
  have canonicalIs' : canonicalOf locatedRepBlock argument =
      Prenex.toPattern locatedBlock ⟨canonicalCount, canonicalComponents⟩ := by
    simp only [canonicalOf, ← formIs]; rw [← canonicalIs]
  rw [canonicalIs']; omega

/-! ## Parts read canonically -/

/-- **A block inside a well-located block reads its parts canonically whole**: it is no variable, abstraction or
substitution, whose block would be a component of no kind. -/
theorem canonArgument_of_well {isLoc : Pattern → Prop} {place argument : Pattern}
    (well : WellLocated isLoc place (decompose locatedBlock argument)) (canonical : Pattern → Pattern) :
    canonArgument canonical argument = canonical argument := by
  have kindOf : decompose locatedBlock argument = Prenex.atom argument →
      ComponentKind (decompose locatedBlock argument).count argument := fun isAtom =>
    well.kinds argument (by rw [isAtom]; exact List.mem_singleton_self _)
  cases argument with
  | bvar _ | fvar _ | lambda _ _ | subst _ _ => exact absurd (kindOf (by simp [decompose])) (fun k => by cases k)
  | apply _ _ | multiLambda _ _ _ | collection _ _ _ => rfl

theorem canonArgument_variable {pattern : Pattern} (isVar : isVariable pattern = true) (canonical : Pattern → Pattern) :
    canonArgument canonical pattern = pattern := by
  cases pattern <;> simp_all [isVariable, canonArgument]

/-- A marker's parts are variables, read as they are. -/
theorem recanon_marker {label : String} (isMarker : label ∈ markers) {parent child name : Pattern}
    (parentVar : isVariable parent = true) (childVar : isVariable child = true) (nameVar : isVariable name = true) :
    recanon locatedRepBlock (.apply label [parent, child, name]) = .apply label [parent, child, name] := by
  simp only [markers, List.mem_cons, List.not_mem_nil, or_false] at isMarker
  rcases isMarker with rfl | rfl <;>
    rw [recanon_apply_other (block := locatedRepBlock) (by decide) (by decide)] <;>
    simp [canonArgument_variable parentVar, canonArgument_variable childVar, canonArgument_variable nameVar]

/-- A capability's continuation is read canonically. -/
theorem recanon_capability {label : String} (listed : label ∈ capabilities) {at' name continuation : Pattern}
    (atVar : isVariable at' = true) (nameVar : isVariable name = true)
    (whole : canonArgument (canonicalOf locatedRepBlock) continuation = canonicalOf locatedRepBlock continuation) :
    recanon locatedRepBlock (.apply label [at', name, continuation]) =
      .apply label [at', name, canonicalOf locatedRepBlock continuation] := by
  simp only [capabilities, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;>
    rw [recanon_apply_other (block := locatedRepBlock) (by decide) (by simp)] <;>
    simp [canonArgument_variable atVar, canonArgument_variable nameVar, whole]

/-- **A message is its own canonical argument**: nothing inside it is a block. -/
theorem canonArgument_message : ∀ {message : Pattern}, isMessage message = true →
    canonArgument (canonicalOf locatedRepBlock) message = message
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .apply label [], isMsg => by
      simp only [isMessage, beq_iff_eq] at isMsg; subst isMsg
      have atomic : decompose locatedBlock (.apply "CapEps" []) = Prenex.atom (.apply "CapEps" []) :=
        decompose_atom (by simp) (by simp) (by simp) (by simp)
      show canonicalOf locatedRepBlock (.apply "CapEps" []) = _
      rw [canonicalOf_atom atomic, recanon_apply_other (block := locatedRepBlock) (by decide) (by simp)]; rfl
  | .apply label [name], isMsg => by
      simp only [isMessage, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at isMsg
      obtain ⟨listed, nameVar⟩ := isMsg
      have atomic : decompose locatedBlock (.apply label [name]) = Prenex.atom (.apply label [name]) := by
        rcases listed with rfl | rfl | rfl <;> exact decompose_atom (by simp) (by simp) (by simp) (by simp)
      have notRestrict : label ≠ locatedRepBlock.restrict := by rcases listed with rfl | rfl | rfl <;> decide
      show canonicalOf locatedRepBlock (.apply label [name]) = _
      rw [canonicalOf_atom atomic, recanon_apply_other (block := locatedRepBlock) notRestrict (by simp)]
      simp [canonArgument_variable nameVar]
  | .apply label [first, second], isMsg => by
      simp only [isMessage, Bool.and_eq_true, beq_iff_eq] at isMsg
      obtain ⟨⟨rfl, firstMsg⟩, secondMsg⟩ := isMsg
      have atomic : decompose locatedBlock (.apply "CapPath" [first, second]) =
          Prenex.atom (.apply "CapPath" [first, second]) :=
        decompose_atom (by simp) (by simp) (by simp) (by simp)
      show canonicalOf locatedRepBlock (.apply "CapPath" [first, second]) = _
      rw [canonicalOf_atom atomic, recanon_apply_other (block := locatedRepBlock) (by decide) (by simp)]
      simp [canonArgument_message firstMsg, canonArgument_message secondMsg]
  | .apply _ (_ :: _ :: _ :: _), isMsg | .lambda _ _, isMsg | .multiLambda _ _ _, isMsg
  | .subst _ _, isMsg | .collection _ _ _, isMsg => by simp [isMessage] at isMsg

/-- A prefix's continuation is read canonically; its message is its own. -/
theorem recanon_cap {at' message continuation : Pattern} (atVar : isVariable at' = true)
    (messageIs : isMessage message = true)
    (whole : canonArgument (canonicalOf locatedRepBlock) continuation = canonicalOf locatedRepBlock continuation) :
    recanon locatedRepBlock (.apply "LCap" [at', message, continuation]) =
      .apply "LCap" [at', message, canonicalOf locatedRepBlock continuation] := by
  rw [recanon_apply_other (block := locatedRepBlock) (by decide) (by simp)]
  simp [canonArgument_variable atVar, canonArgument_message messageIs, whole]

/-- An input's body is read canonically, under its binder. -/
theorem recanon_input {label : String} (listed : label ∈ inputs) {at' : Pattern} {binder : Option String}
    {body : Pattern} (atVar : isVariable at' = true) :
    recanon locatedRepBlock (.apply label [at', .lambda binder body]) =
      .apply label [at', .lambda binder (canonicalOf locatedRepBlock body)] := by
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl <;>
    (rw [recanon_apply_other (block := locatedRepBlock) (by decide) (by simp)]
     simp only [List.map_cons, List.map_nil, canonArgument_variable atVar]; rfl)

/-- An output is its own canonical form. -/
theorem recanon_output {label : String} (listed : label ∈ outputs) {at' message : Pattern}
    (atVar : isVariable at' = true) (messageIs : isMessage message = true) :
    recanon locatedRepBlock (.apply label [at', message]) = .apply label [at', message] := by
  simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl <;>
    (rw [recanon_apply_other (block := locatedRepBlock) (by decide) (by simp)]
     simp [canonArgument_variable atVar, canonArgument_message messageIs])

/-- A replication's argument is read canonically. -/
theorem recanon_replicated {argument : Pattern}
    (whole : canonArgument (canonicalOf locatedRepBlock) argument = canonicalOf locatedRepBlock argument) :
    recanon locatedRepBlock (.apply "LRep" [argument]) = .apply "LRep" [canonicalOf locatedRepBlock argument] := by
  rw [recanon_apply_other (block := locatedRepBlock) (by decide) (by decide)]; simp [whole]

/-- **The canonical parts of a component of a well-located block**: a marker and an output as they are; a capability,
a replication or a prefix with its block read canonically; an input with its body read canonically. -/
theorem WellLocated.recanon_shape {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
    (well : WellLocated isLoc place ⟨count, components⟩) (locVariables : LocVariables isLoc) {component : Pattern}
    (member : component ∈ components) :
    recanon locatedRepBlock component = component ∨
      (∃ label at' name continuation, component = .apply label [at', name, continuation] ∧ label ∈ capabilities ∧
        recanon locatedRepBlock component = .apply label [at', name, canonicalOf locatedRepBlock continuation]) ∨
      (∃ argument, component = .apply "LRep" [argument] ∧
        recanon locatedRepBlock component = .apply "LRep" [canonicalOf locatedRepBlock argument]) ∨
      (∃ at' message continuation, component = .apply "LCap" [at', message, continuation] ∧
        recanon locatedRepBlock component = .apply "LCap" [at', message, canonicalOf locatedRepBlock continuation]) ∨
      (∃ label at' binder body, component = .apply label [at', .lambda binder body] ∧ label ∈ inputs ∧
        recanon locatedRepBlock component = .apply label [at', .lambda binder (canonicalOf locatedRepBlock body)]) := by
  have placeVar : ∀ at', placeAt component = some at' → isVariable at' = true := fun at' isPlaced =>
    insideLoc_locVariables isLoc count components at' (well.placeInside locVariables component member at' isPlaced)
  cases well.kinds component member with
  | @marker markerLabel parent name _ isMarker _ =>
      exact .inl (recanon_marker isMarker (placeVar parent (placeAt_ofMarker isMarker _ _ _)) rfl
        (well.names _ member name (by simp [nameOf, isMarker])).1)
  | @capability label at' name continuation listed =>
      have inner := match well with | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps _ member label at' name continuation rfl listed
      exact .inr (.inl ⟨label, at', name, continuation, rfl, listed, recanon_capability listed
        (placeVar at' (placeAt_capability listed _ _ _))
        (well.names _ member name (by simp [nameOf, not_marker_of_capability listed, listed])).1
        (canonArgument_of_well inner _)⟩)
  | @replication argument =>
      obtain ⟨at', placed⟩ := Option.isSome_iff_exists.mp (well.repsPlaced _ member argument rfl)
      have inner := match well with | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps _ member argument at' rfl placed
      exact .inr (.inr (.inl ⟨argument, rfl, recanon_replicated (canonArgument_of_well inner _)⟩))
  | @cap at' message continuation =>
      exact .inr (.inr (.inr (.inl ⟨at', message, continuation, rfl,
        recanon_cap (placeVar at' (placeAt_cap _ _ _)) (well.messages _ member message (by simp [messageOf])).1
          (canonArgument_of_well (well.capConts _ member at' message continuation rfl) _)⟩)))
  | @input label at' binder body listed =>
      exact .inr (.inr (.inr (.inr ⟨label, at', binder, body, rfl, listed,
        recanon_input listed (placeVar at' (placeAt_input listed _ _))⟩)))
  | @output label at' message listed =>
      exact .inl (recanon_output listed (placeVar at' (placeAt_output listed _ _))
        (well.messages _ member message (by simp [messageOf, listed])).1)

/-- The weight of the blocks inside a component and of their canonical blocks. -/
def innerWeight : Pattern → Nat
  | .apply _ [_, _, continuation] => (decompose locatedBlock continuation).mass +
      (normal locatedRepBlock (decompose locatedBlock continuation)).mass
  | .apply _ [_, .lambda _ body] => (decompose locatedBlock body).mass +
      (normal locatedRepBlock (decompose locatedBlock body)).mass
  | .apply _ [argument] => (decompose locatedBlock argument).mass +
      (normal locatedRepBlock (decompose locatedBlock argument)).mass
  | _ => 0

private theorem insideLoc_eq_of_marked {isLoc : Pattern → Prop} {count : Nat} {a b : List Pattern}
    (h : ∀ idx, Marked a idx ↔ Marked b idx) : insideLoc isLoc count a = insideLoc isLoc count b := by
  funext p; apply propext
  cases p with
  | bvar idx => simp only [insideLoc]; split_ifs; exact h idx; exact Iff.rfl
  | _ => exact Iff.rfl

/-- **Parts read canonically read back as the parts** and keep the block well-located, when the lighter blocks read
back as their canonical blocks. -/
theorem decode_recanon {bound : List TypeExpr} {isLoc : Pattern → Prop} {outer count : Nat}
    {components : List Pattern} (well : WellLocated isLoc (.bvar outer) ⟨count, components⟩)
    (locVariables : LocVariables isLoc) (context : BaseContext free bound)
    (members : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) components)
    (normalBelow : NormalBelow free (Prenex.mk count components).mass) :
    WellLocated isLoc (.bvar outer) ⟨count, components.map (recanon locatedRepBlock)⟩ ∧
      Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
        (components.map (recanon locatedRepBlock)) ∧
      ∀ fuel, 3 * (components.map innerWeight).sum + 2 * components.length + 6 ≤ fuel →
        ProcEquiv ambientCoreCalc ambientBlock free bound
          (Prenex.toPattern ambientBlock
            (decodeForm fuel (.bvar outer) ⟨count, components.map (recanon locatedRepBlock)⟩))
          (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar outer) ⟨count, components⟩)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  have innerContext := context.replicate count "Name"
  have insideVariables := insideLoc_locVariables isLoc count components
  set low := 3 * (components.map innerWeight).sum + 3 with lowIs
  have atBvarOf : ∀ {c at'}, c ∈ components → placeAt c = some at' → ∃ index, at' = .bvar index := fun hc hp => by
    rcases well.placed _ hc _ hp with same | ⟨idx, -, same, -⟩
    · exact ⟨outer + count, by rw [same]; simp [liftBVars]⟩
    · exact ⟨idx, same⟩
  have weightOf : ∀ {c}, c ∈ components → 3 * innerWeight c + 3 ≤ low := fun hc => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := innerWeight) hc); omega
  have lighterOf : ∀ {c} (inner : Pattern), c ∈ components → size inner < size c →
      (decompose locatedBlock inner).mass < (Prenex.mk count components).mass := fun inner hc hs => by
    have := mass_decompose (block := locatedBlock) inner
    have := size_le_sizeList hc
    have : (Prenex.mk count components).mass = 2 * count + sizeList components := rfl
    omega
  have partFacts : ∀ c ∈ components, ∀ inner at', placeAt c = some at' →
      ((∃ label name, c = .apply label [at', name, inner] ∧ label ∈ capabilities) ∨
        c = .apply "LRep" [inner] ∨ (∃ message, c = .apply "LCap" [at', message, inner])) →
      (∃ index, at' = .bvar index) ∧ WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock inner) ∧
        NormalFacts free (decompose locatedBlock inner) ∧
        HasType locatedCalc free (List.replicate count nameType ++ bound) inner procType ∧
        3 * innerWeight c + 3 ≤ low := by
    intro c hc inner at' isPlaced shape
    have sized : size inner < size c := by rcases shape with ⟨_, _, rfl, -⟩ | rfl | ⟨_, rfl⟩ <;> (simp only [size, sizeList]; omega)
    have hAt := atBvarOf hc isPlaced; have hW := weightOf hc
    have hL : NormalFacts free _ := normalBelow _ (lighterOf inner hc sized)
    rcases shape with ⟨label, name, rfl, listed⟩ | rfl | ⟨message, rfl⟩
    · have innerWell := match well with | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps _ hc label at' name inner rfl listed
      rcases triple_inv (members _ hc) with ⟨isM, -⟩ | ⟨-, -, innerTyped⟩ | ⟨rfl, -, -⟩
      · exact absurd listed (not_capability_of_marker isM)
      · exact ⟨hAt, innerWell, hL, innerTyped, hW⟩
      · simp [capabilities] at listed
    · exact ⟨hAt, match well with | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps _ hc inner at' rfl isPlaced,
        hL, rep_inv (members _ hc), hW⟩
    · rcases triple_inv (members _ hc) with ⟨isM, -⟩ | ⟨listed, -, -⟩ | ⟨-, -, innerTyped⟩
      · simp [markers] at isM
      · simp [capabilities] at listed
      · exact ⟨hAt, well.capConts _ hc at' message inner rfl, hL, innerTyped, hW⟩
  have bodyFacts : ∀ c ∈ components, ∀ label at' binder body,
      c = .apply label [at', .lambda binder body] → label ∈ inputs →
      (∃ index, at' = .bvar index) ∧
        WellLocated (underName (insideLoc isLoc count components)) (liftBVars 0 1 at') (decompose locatedBlock body) ∧
        NormalFacts free (decompose locatedBlock body) ∧
        (∃ sort, (label, sort) ∈ [("LInName", "Name"), ("LInCap", "Cap")] ∧
          HasType locatedCalc free (.base sort :: (List.replicate count nameType ++ bound)) body procType) ∧
        3 * innerWeight c + 3 ≤ low := by
    intro c hc label at' binder body isInput listed
    have hAt := atBvarOf hc (by rw [isInput]; exact placeAt_input listed _ _)
    have hW := weightOf hc
    have hL : NormalFacts free _ := normalBelow _ (lighterOf body hc (by rw [isInput]; simp only [size, sizeList]; omega))
    have bodyWell := well.bodies c hc label at' binder body isInput listed
    subst isInput
    obtain ⟨-, ⟨sort, binder', body', sorted, same, bodyTyped⟩ | ⟨sort, sorted, -⟩⟩ := pair_inv (members _ hc)
    · simp only [Pattern.lambda.injEq] at same; obtain ⟨rfl, rfl⟩ := same
      exact ⟨hAt, bodyWell, hL, ⟨sort, sorted, bodyTyped⟩, hW⟩
    · exfalso; apply not_output_of_input listed
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at sorted
      rcases sorted with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have facts : ∀ c ∈ components,
      placeAt (recanon locatedRepBlock c) = placeAt c ∧ childOf (recanon locatedRepBlock c) = childOf c ∧
      nameOf (recanon locatedRepBlock c) = nameOf c ∧ ComponentKind count (recanon locatedRepBlock c) ∧
      messageOf (recanon locatedRepBlock c) = messageOf c := by
    intro c hc
    rcases well.recanon_shape locVariables hc with same | ⟨label, at', name, inner, rfl, listed, same⟩ |
        ⟨inner, rfl, same⟩ | ⟨at', message, inner, rfl, same⟩ | ⟨label, at', binder, body, rfl, listed, same⟩
    · rw [same]; exact ⟨rfl, rfl, rfl, well.kinds c hc, rfl⟩
    · have notMarker := not_marker_of_capability listed
      have notCap : label ≠ "LCap" := by rintro rfl; simp [capabilities] at listed
      rw [same]
      exact ⟨by rw [placeAt_capability listed, placeAt_capability listed], by simp [childOf, notMarker],
        by simp [nameOf, notMarker, listed], .capability listed, by simp [messageOf, notCap]⟩
    · rw [same]
      obtain ⟨at', placed⟩ := Option.isSome_iff_exists.mp (well.repsPlaced _ hc inner rfl)
      obtain ⟨⟨_, rfl⟩, innerWell, innerNormal, innerTyped, -⟩ := partFacts _ hc inner at' placed (.inr (.inl rfl))
      obtain ⟨innerMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) innerTyped
      exact ⟨by rw [placed]; exact placeAt_replicated_canonical placed (innerNormal innerWell insideVariables innerContext innerMembers).1,
        by simp [childOf], by simp [nameOf], .replication, by simp [messageOf]⟩
    · rw [same]
      exact ⟨by rw [placeAt_cap, placeAt_cap], by simp [childOf, markers], by simp [nameOf, markers, capabilities],
        .cap, by simp [messageOf]⟩
    · rw [same]
      exact ⟨by rw [placeAt_input listed, placeAt_input listed], by simp [childOf], by simp [nameOf], .input listed,
        by simp [messageOf, not_output_of_input listed]⟩
  have markedSame : ∀ idx, Marked (components.map (recanon locatedRepBlock)) idx ↔ Marked components idx := fun idx =>
    ⟨fun ⟨_, hc, isC⟩ => by
        obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hc
        exact ⟨orig, hOrig, by rwa [← (facts orig hOrig).2.1]⟩,
     fun ⟨m, hm, isC⟩ => ⟨_, List.mem_map_of_mem hm, by rwa [(facts m hm).2.1]⟩⟩
  have insideSame := insideLoc_eq_of_marked (isLoc := isLoc) (count := count) markedSame
  have recanonMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
      (components.map (recanon locatedRepBlock)) := fun _ h => by
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp h
    exact ((normal_sound_at (language := locatedCalc) (block := locatedRepBlock)
      (3 * size orig + 2)).2.1 innerContext (members orig hOrig)).1
  have partWell : ∀ {c inner at'}, c ∈ components → placeAt c = some at' →
      ((∃ label name, c = .apply label [at', name, inner] ∧ label ∈ capabilities) ∨
        c = .apply "LRep" [inner] ∨ (∃ message, c = .apply "LCap" [at', message, inner])) →
      WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock (canonicalOf locatedRepBlock inner)) := by
    intro c inner at' hc hp shape
    obtain ⟨⟨_, rfl⟩, innerWell, innerNormal, innerTyped, -⟩ := partFacts c hc inner at' hp shape
    obtain ⟨innerMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) innerTyped
    rw [decompose_canonicalOf fresh restrictFresh]
    exact (innerNormal innerWell insideVariables innerContext innerMembers).1
  refine ⟨?_, recanonMembers, ?_⟩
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
        rcases well.recanon_shape locVariables ho with same | ⟨l', a', n', inner, rfl, l'Mem, same⟩ |
            ⟨inner, rfl, same⟩ | ⟨a', m', inner, rfl, same⟩ | ⟨l', a', b', body', rfl, l'Mem, same⟩ <;> rw [same] at isCap
        · subst isCap; exact match well with | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps _ ho label at' name cont rfl listed
        · simp only [Pattern.apply.injEq, List.cons.injEq, and_true] at isCap; obtain ⟨rfl, rfl, rfl, rfl⟩ := isCap
          exact partWell ho (placeAt_capability l'Mem _ _ _) (.inl ⟨l', n', rfl, l'Mem⟩)
        · cases isCap
        · simp only [Pattern.apply.injEq] at isCap; obtain ⟨rfl, -⟩ := isCap; simp [capabilities] at listed
        · cases isCap)
      (fun c hc arg at' isRep isP => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [insideSame]
        have oPlaced := isP; rw [(facts o ho).1] at oPlaced
        rcases well.recanon_shape locVariables ho with same | ⟨l', a', n', inner, rfl, l'Mem, same⟩ |
            ⟨inner, rfl, same⟩ | ⟨a', m', inner, rfl, same⟩ | ⟨l', a', b', body', rfl, l'Mem, same⟩ <;> rw [same] at isRep
        · subst isRep; exact match well with | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps _ ho arg at' rfl oPlaced
        · cases isRep
        · simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at isRep; subst isRep
          exact partWell ho oPlaced (.inr (.inl rfl))
        · simp at isRep
        · cases isRep)
      (fun c hc arg isRep => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [(facts o ho).1]
        rcases well.recanon_shape locVariables ho with same | ⟨_, _, _, _, rfl, _, same⟩ |
            ⟨inner, rfl, same⟩ | ⟨_, _, _, rfl, same⟩ | ⟨_, _, _, _, rfl, _, same⟩
        · rw [same] at isRep; exact well.repsPlaced o ho arg isRep
        · rw [same] at isRep; cases isRep
        · exact well.repsPlaced _ ho inner rfl
        · rw [same] at isRep; simp at isRep
        · rw [same] at isRep; cases isRep)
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
        rcases well.recanon_shape locVariables ho with same | ⟨l', a', n', inner, rfl, l'Mem, same⟩ |
            ⟨inner, rfl, same⟩ | ⟨a', m', inner, rfl, same⟩ | ⟨l', a', b', body', rfl, l'Mem, same⟩ <;> rw [same] at isCapC
        · subst isCapC; exact well.capConts _ ho at' msg cont rfl
        · simp only [Pattern.apply.injEq] at isCapC; obtain ⟨rfl, -⟩ := isCapC; simp [capabilities] at l'Mem
        · simp at isCapC
        · simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at isCapC; obtain ⟨rfl, rfl, rfl⟩ := isCapC
          exact partWell ho (placeAt_cap _ _ _) (.inr (.inr ⟨m', rfl⟩))
        · cases isCapC)
      (fun c hc label at' binder body isIn listed => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc; rw [insideSame]
        rcases well.recanon_shape locVariables ho with same | ⟨_, _, _, _, rfl, _, same⟩ |
            ⟨_, rfl, same⟩ | ⟨_, _, _, rfl, same⟩ | ⟨_, _, _, _, rfl, l'Mem, same⟩ <;> rw [same] at isIn
        · subst isIn; exact well.bodies _ ho label at' binder body rfl listed
        · cases isIn
        · cases isIn
        · cases isIn
        · simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, and_true] at isIn
          obtain ⟨rfl, rfl, rfl, rfl⟩ := isIn
          obtain ⟨⟨idx, rfl⟩, bodyWell, bodyNormal, ⟨sort, -, bodyTyped⟩, -⟩ := bodyFacts _ ho _ _ _ _ rfl l'Mem
          obtain ⟨bodyMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) bodyTyped
          have placeIs : liftBVars 0 1 (Pattern.bvar idx) = .bvar (idx + 1) := by simp [liftBVars]
          rw [placeIs] at bodyWell ⊢; rw [decompose_canonicalOf fresh restrictFresh]
          exact (bodyNormal bodyWell (underName_locVariables _) (innerContext.cons sort) bodyMembers).1)
  · intro fuel enough
    obtain ⟨fuel, rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    simp only [decodeForm, Prenex.toPattern]
    refine restricts_congr (language := ambientCoreCalc) (block := ambientBlock) count
      (readPlaced_map_from (low := low) fuel _ (by omega) members recanonMembers
        (fun c hc => (facts c hc).1) fun component member fuel' floor place' _ _ isPlaced _ _ children => ?_)
    have placed : placeAt component = some place' := by simpa [placedAt] using isPlaced
    rcases well.recanon_shape locVariables member with same | ⟨label, at', name, inner, rfl, listed, same⟩ |
        ⟨inner, rfl, same⟩ | ⟨at', message, inner, rfl, same⟩ | ⟨label, at', binder, body, rfl, listed, same⟩ <;> rw [same]
    · exact readComponent_equivalent (members component member) children
    · have notMarker := not_marker_of_capability listed
      rw [placeAt_capability listed, Option.some.injEq] at placed; subst placed
      obtain ⟨⟨_, rfl⟩, innerWell, innerNormal, innerTyped, weight⟩ :=
        partFacts _ member inner _ (placeAt_capability listed _ _ _) (.inl ⟨label, name, rfl, listed⟩)
      obtain ⟨innerMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) innerTyped
      have nameVar := (well.names _ member name (by simp [nameOf, notMarker, listed])).1
      have nameTyped : HasType ambientCoreCalc free (List.replicate count nameType ++ bound) name nameType := by
        rcases triple_inv (members _ member) with ⟨isM, -⟩ | ⟨-, nt, -⟩ | ⟨rfl, -, -⟩
        · exact absurd listed (not_capability_of_marker isM)
        · exact variable_typed nt nameVar
        · simp [capabilities] at listed
      simp only [innerWeight] at weight
      simp only [readComponent, ite_eq_right notMarker, ite_eq_left listed, ite_eq_left nameVar]
      rw [decompose_canonicalOf fresh restrictFresh]
      exact prefix_fill (ambientCapability_mem listed) nameTyped
        ((innerNormal innerWell insideVariables innerContext innerMembers).2 fuel' (by omega) (by omega))
    · obtain ⟨⟨_, rfl⟩, innerWell, innerNormal, innerTyped, weight⟩ :=
        partFacts _ member inner _ placed (.inr (.inl rfl))
      obtain ⟨innerMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) innerTyped
      simp only [innerWeight] at weight; simp only [readComponent, ite_true]
      rw [decompose_canonicalOf fresh restrictFresh]
      exact replicate_fill (language := ambientCoreCalc) (block := ambientRepBlock)
        ((innerNormal innerWell insideVariables innerContext innerMembers).2 fuel' (by omega) (by omega))
    · rw [placeAt_cap, Option.some.injEq] at placed; subst placed
      obtain ⟨⟨_, rfl⟩, innerWell, innerNormal, innerTyped, weight⟩ :=
        partFacts _ member inner _ (placeAt_cap _ _ _) (.inr (.inr ⟨message, rfl⟩))
      obtain ⟨innerMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) innerTyped
      have messageIs := (well.messages _ member message (by simp [messageOf])).1
      have messageTyped : HasType ambientCoreCalc free (List.replicate count nameType ++ bound) message capType := by
        rcases triple_inv (members _ member) with ⟨isM, -⟩ | ⟨listed, -, -⟩ | ⟨-, t, -⟩
        · simp [markers] at isM
        · simp [capabilities] at listed
        · exact message_typed t messageIs
      simp only [innerWeight] at weight
      rw [readComponent_cap, readComponent_cap, ite_eq_left messageIs, ite_eq_left messageIs]
      simp only [decodeAt]; rw [decompose_canonicalOf fresh restrictFresh]
      exact acap_fill messageTyped
        ((innerNormal innerWell insideVariables innerContext innerMembers).2 fuel' (by omega) (by omega))
    · rw [placeAt_input listed, Option.some.injEq] at placed; subst placed
      obtain ⟨⟨idx, rfl⟩, bodyWell, bodyNormal, ⟨sort, sorted, bodyTyped⟩, weight⟩ :=
        bodyFacts _ member _ _ _ _ rfl listed
      obtain ⟨bodyMembers, -⟩ := decompose_sound (language := locatedCalc) (block := locatedBlock) bodyTyped
      simp only [innerWeight] at weight
      rw [readComponent_input listed, readComponent_input listed]
      simp only [decodeAt]; rw [decompose_canonicalOf fresh restrictFresh]
      have placeIs : liftBVars 0 1 (Pattern.bvar idx) = .bvar (idx + 1) := by simp [liftBVars]
      rw [placeIs] at bodyWell ⊢
      exact input_fill (ambientInput_listed sorted)
        ((bodyNormal bodyWell (underName_locVariables _) (innerContext.cons sort) bodyMembers).2 fuel'
          (by omega) (by omega)) _

/-! ## The canonical block -/

theorem NormalBelow.mono {weight smaller : Nat} (below : NormalBelow free weight) (lighter : smaller ≤ weight) :
    NormalBelow free smaller := fun form light => below form (by omega)

/-- **One absorption reads back as nothing**, and keeps the block well-located, typed, no heavier. -/
theorem decode_absorbOnce {bound : List TypeExpr} {isLoc : Pattern → Prop} {outer count : Nat}
    {components : List Pattern} {next : Prenex}
    (well : WellLocated isLoc (.bvar outer) ⟨count, components⟩) (locVariables : LocVariables isLoc)
    (context : BaseContext free bound)
    (members : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) components)
    (absorbed : absorbOnce locatedRepBlock (canonicalOf locatedRepBlock) ⟨count, components⟩ = some next)
    (normalBelow : NormalBelow free (Prenex.mk count components).mass) :
    next.count = count ∧ next.mass ≤ (Prenex.mk count components).mass ∧
      WellLocated isLoc (.bvar outer) next ∧
      Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) next.components ∧
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar outer) ⟨count, components⟩))
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar outer) next)) := by
  obtain ⟨argument, group, kept, repMember, repKept, split, apart, nodup, inside, allowedOnly, covers, covered, copied,
    rfl⟩ := absorbOnce_shape absorbed
  obtain ⟨keptWell, decoded⟩ := decode_absorb_step well locVariables context members repMember repKept split apart
    nodup inside allowedOnly covers covered copied normalBelow
  refine ⟨rfl, ?_, keptWell, fun e he => members e (split.symm.subset (List.mem_append_right _ he)), decoded⟩
  have weights := sizeList_perm split; rw [sizeList_append] at weights; simp only [Prenex.mass]; omega

/-- **Absorption in rounds reads back as nothing**, and keeps the block well-located, typed, no heavier. -/
theorem decode_absorbRounds {bound : List TypeExpr} {isLoc : Pattern → Prop} {outer : Nat}
    (locVariables : LocVariables isLoc) (context : BaseContext free bound) :
    ∀ (rounds : Nat) {form : Prenex}, WellLocated isLoc (.bvar outer) form →
      Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ bound) form.components →
      NormalBelow free form.mass →
      (absorbRounds locatedRepBlock (canonicalOf locatedRepBlock) rounds form).count = form.count ∧
      (absorbRounds locatedRepBlock (canonicalOf locatedRepBlock) rounds form).mass ≤ form.mass ∧
      WellLocated isLoc (.bvar outer) (absorbRounds locatedRepBlock (canonicalOf locatedRepBlock) rounds form) ∧
      Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ bound)
        (absorbRounds locatedRepBlock (canonicalOf locatedRepBlock) rounds form).components ∧
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar outer) form))
        (Prenex.toPattern ambientBlock
          (decodeForm fuel (.bvar outer) (absorbRounds locatedRepBlock (canonicalOf locatedRepBlock) rounds form)))
  | 0, _, well, members, _ => ⟨rfl, le_rfl, well, members, 0, fun _ _ => .refl _⟩
  | rounds + 1, form, well, members, normalBelow => by
      unfold absorbRounds; split
      · exact ⟨rfl, le_rfl, well, members, 0, fun _ _ => .refl _⟩
      · rename_i next absorbed
        obtain ⟨count, components⟩ := form
        obtain ⟨countSame, lighter, nextWell, nextMembers, firstLeast, first⟩ :=
          decode_absorbOnce well locVariables context members absorbed normalBelow
        obtain ⟨restCount, restLighter, restWell, restMembers, restLeast, rest⟩ :=
          decode_absorbRounds locVariables context rounds nextWell (by rw [countSame]; exact nextMembers)
            (normalBelow.mono lighter)
        exact ⟨by rw [restCount, countSame], le_trans restLighter lighter, restWell,
          by rw [countSame] at restMembers; exact restMembers, firstLeast + restLeast,
          fun fuel _ => .trans _ _ _ (first fuel (by omega)) (rest fuel (by omega))⟩

/-- **A block with its unused restrictions dropped stays well-located.** -/
theorem WellLocated.prune {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex}
    (well : WellLocated isLoc place form) (locVariables : LocVariables isLoc) :
    WellLocated isLoc place form.prune := by
  obtain ⟨count, components⟩ := form
  set kept := (List.range count).filter fun index => components.any (mentions index) with keptIs
  have inside : ∀ idx ∈ kept, idx < count := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  have uses : ∀ c ∈ components, ∀ idx, FreeIn idx c → idx < count → idx ∈ kept := fun c hc idx free below =>
    List.mem_filter.mpr ⟨List.mem_range.mpr below, List.any_eq_true.mpr ⟨c, hc, (mentions_iff c idx).mpr free⟩⟩
  simp only [Prenex.prune, ← keptIs]
  refine WellLocated.comap (relabel := ungroup count kept) (ungroup_injective (List.nodup_range.filter _) inside)
    (fun idx below => by simp only [ungroup, below, ite_true]; rw [List.getD_eq_getElem _ _ below]; exact inside _ (List.getElem_mem below))
    (fun _ => by simp only [ungroup]; split_ifs <;> omega) ?_ locVariables
  rwa [ungroup_restores inside uses]

/-- **A well-located block's canonical block is well-located and reads back as the block**: its copies absorbed, its
unused restrictions dropped, its restrictions reordered, its components' parts read canonically, sorted, one of each
replication kept. -/
theorem decode_normal (form : Prenex) : NormalFacts free form := by
  suffices all : ∀ weight, ∀ form : Prenex, form.mass < weight → NormalFacts free form from
    fun {_ _ _} well locVariables context members => all _ form (Nat.lt_succ_self _) well locVariables context members
  intro weight
  induction weight with
  | zero => intro _ light; omega
  | succ weight recurse =>
      intro form light
      have normalBelow : NormalBelow free form.mass := fun lighter _ => recurse lighter (by omega)
      intro isLoc outer bound well locVariables context members
      have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
      obtain ⟨count, components⟩ := form
      obtain ⟨roundsCount, roundsLighter, roundsWell, roundsMembers, roundsLeast, roundsDecode⟩ :=
        decode_absorbRounds locVariables context components.length well members normalBelow
      set absorbed := absorbRounds locatedRepBlock (canonicalOf locatedRepBlock) components.length
        ⟨count, components⟩ with absorbedIs
      have absorbedMembers : Members locatedCalc locatedBlock free
          (List.replicate absorbed.count nameType ++ bound) absorbed.components := by rw [roundsCount]; exact roundsMembers
      have prunedWell := roundsWell.prune locVariables
      have prunedMembers := (prune_sound (language := locatedCalc) (block := locatedRepBlock) absorbedMembers).1
      set pruned := absorbed.prune with prunedIs
      have prunedLighter : pruned.mass ≤ absorbed.mass := by
        obtain ⟨aCount, aComps⟩ := absorbed
        simp only [prunedIs, Prenex.prune, Prenex.mass, sizeList_map_rename]
        have := List.length_filter_le (fun idx => aComps.any (mentions idx)) (List.range aCount)
        simp only [List.length_range] at this; omega
      obtain ⟨order, inOrders, leastIs⟩ := least_reading_mem (block := locatedRepBlock) pruned
      have isOrder : IsOrder pruned.count order := readingOrders_isOrder inOrders
      set reordered := pruned.components.map (rename (Prenex.permute pruned.count order)) with reorderedIs
      have reorderedWell : WellLocated isLoc (.bvar outer) ⟨pruned.count, reordered⟩ := by
        refine WellLocated.comap (relabel := Prenex.permute pruned.count (inverse pruned.count order))
          (permute_injective (inverse_isOrder isOrder)) (fun _ below => permute_lt (inverse_isOrder isOrder) below)
          (fun _ => permute_of_ge _ (by omega)) ?_ locVariables
        rw [reorderedIs, List.map_map]
        have back : (rename (Prenex.permute pruned.count (inverse pruned.count order)) ∘
            rename (Prenex.permute pruned.count order)) = id :=
          funext fun _ => by simp only [Function.comp, id, rename_comp, permute_inverse isOrder, rename_id]
        rwa [back, List.map_id]
      obtain ⟨reorderedMembers, -⟩ := block_reorder_equivalent (language := locatedCalc) (block := locatedBlock)
        (bound := bound) (orders_reorders (List.range pruned.count) order (orders_complete _ _ isOrder)) prunedMembers
      have reorderedLighter : (Prenex.mk pruned.count reordered).mass ≤ (Prenex.mk count components).mass := by
        have : (Prenex.mk pruned.count reordered).mass = pruned.mass := by
          simp only [Prenex.mass, reorderedIs, sizeList_map_rename]
        omega
      obtain ⟨readWell, readMembers, readDecode⟩ := decode_recanon reorderedWell locVariables context reorderedMembers
        (normalBelow.mono reorderedLighter)
      set read := reordered.map (recanon locatedRepBlock) with readIs
      have sortedPerm : (sortComponents read).Perm read := List.perm_insertionSort _ _
      have sortedWell : WellLocated isLoc (.bvar outer) ⟨pruned.count, sortComponents read⟩ :=
        readWell.drop locVariables (dropped := []) sortedPerm.symm (by simp)
      have sortedMembers : Members locatedCalc locatedBlock free (List.replicate pruned.count nameType ++ bound)
          (sortComponents read) := fun e he => readMembers e (sortedPerm.subset he)
      obtain ⟨removed, dedupPerm, removedFacts⟩ := dedupReplicated_split (sortComponents read)
      have dedupWell : WellLocated isLoc (.bvar outer)
          ⟨pruned.count, dedupReplicated locatedRepBlock (sortComponents read)⟩ :=
        sortedWell.drop locVariables (dedupPerm.trans List.perm_append_comm)
          fun _ _ _ _ marker inRemoved isChild => by
            obtain ⟨⟨_, rfl⟩, -⟩ := removedFacts marker inRemoved; simp [childOf] at isChild
      have normalIs : normal locatedRepBlock ⟨count, components⟩ =
          ⟨pruned.count, dedupReplicated locatedRepBlock (sortComponents read)⟩ := by
        rw [normal_eq_reading]
        change (⟨pruned.count, least (readingsR locatedRepBlock pruned)⟩ : Prenex) = _
        rw [leastIs, readIs, reorderedIs, List.map_map]; rfl
      refine ⟨by rw [normalIs]; exact dedupWell, fun fuel enough normalEnough => ?_⟩
      set big := fuel + roundsLeast + 3 * (reordered.map innerWeight).sum + 2 * reordered.length + 6
      obtain ⟨step, stepIs⟩ : ∃ step, big = step + 1 := ⟨big - 1, by omega⟩
      have chain : ProcEquiv ambientCoreCalc ambientBlock free bound
          (Prenex.toPattern ambientBlock (decodeForm big (.bvar outer) (normal locatedRepBlock ⟨count, components⟩)))
          (Prenex.toPattern ambientBlock (decodeForm big (.bvar outer) ⟨count, components⟩)) := by
        rw [normalIs, stepIs]
        exact .trans _ _ _ (decode_dedup step (.bvar outer) sortedMembers)
          (.trans _ _ _ (decode_perm step (.bvar outer) sortedPerm sortedMembers)
            (.trans _ _ _ (readDecode (step + 1) (by omega))
              (.trans _ _ _ (decode_reorder step (.bvar outer) isOrder prunedMembers)
                (.trans _ _ _ (decode_prune step (.bvar outer) absorbedMembers)
                  (.symm _ _ (roundsDecode (step + 1) (by omega)))))))
      rw [decodeForm_settled (.bvar outer) _ normalEnough (show 3 * (normal locatedRepBlock ⟨count, components⟩).mass + 3 ≤
          big by omega), decodeForm_settled (.bvar outer) ⟨count, components⟩ enough
          (show 3 * (Prenex.mk count components).mass + 3 ≤ big by omega)]
      exact chain

end Mettapedia.Languages.ProcessCalculi.Ambient.Decoding
