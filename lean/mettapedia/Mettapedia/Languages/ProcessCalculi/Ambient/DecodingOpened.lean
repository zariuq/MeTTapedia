module

public import Mettapedia.Languages.ProcessCalculi.Ambient.ReadReactions

/-!
# An opened location reads back as its place

An opened marker `LOpened p ℓ n` in a well-located block records that the ambient at the location `ℓ`, placed at `p`,
has been opened: reading back, the content of `ℓ` is read in place at `p`. Relocating that content (renaming `ℓ` to `p`
in every other component) and removing the marker gives a block that reads back the same up to structural equivalence
(`decode_opened`): the relocated block is well-located at the same place, typed in the same context, made of object
terms, and from some fuel on the two blocks read back to structurally equivalent processes.

Both blocks are read place by place. Away from the parent the readings agree component by component, the opened marker
staying among the components placed elsewhere. At the parent, the opened marker reads as the readings of the
components at its location (`readComponent_opened`); flattening them beside the other components at the parent gives
the reading of the relocated block there. A component at the location reads the same at the parent once relocated:
a marker's reading ignores where it sits, and any other component reads neither the location nor its parent
(`decode_unread`), so exchanging the two leaves its reading as it is.

## References
- L. Cardelli & A. D. Gordon (2000), *Mobile Ambients*, Theoretical Computer Science 240(1), 177–213
  (the `open` reduction, which dissolves an ambient's boundary and leaves its content in place).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn liftIndex freeIn_bvar freeIn_apply freeIn_lambda)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex Members ProcEquiv decompose rename rename_bvar rename_fvar
  rename_apply rename_lambda rename_multiLambda rename_subst rename_collection rename_comp rename_id rename_congr
  freeIn_rename liftBVars_eq_rename shiftAbove decompose_renameOuter liftIndex_injective isObjectPattern_rename
  freeIn_decompose body_typed body_congr body_perm_equivalent body_pair_equivalent restricts_congr rename_typed size
  sizeList)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType)
open Mettapedia.Languages.ProcessCalculi.Ambient.Steps (triple_first readPlaced_reach_congr not_reaches_unmarked
  readComponent_opened filter_at_elsewhere placedAt_other)

variable {free : FreeTypeContext}

/-! ## Lifted places -/

/-- **A place lifted past a block uses none of the block's restrictions.** -/
theorem not_freeIn_lifted {count index : Nat} (below : index < count) (place : Pattern) :
    ¬ FreeIn index (liftBVars 0 count place) := by
  rw [liftBVars_eq_rename, freeIn_rename]
  rintro ⟨original, -, equal⟩
  simp only [shiftAbove] at equal
  split_ifs at equal <;> omega

/-- **A place lifted past a block is a variable past the block only when it is a variable.** -/
theorem liftBVars_eq_bvar {count index : Nat} {place : Pattern} (same : liftBVars 0 count place = .bvar index) :
    count ≤ index ∧ place = .bvar (index - count) := by
  cases place with
  | bvar outer =>
      simp only [liftBVars, ge_iff_le, Nat.zero_le, ite_true, Pattern.bvar.injEq] at same
      subst same
      exact ⟨Nat.le_add_left _ _, by rw [Nat.add_sub_cancel]⟩
  | _ => simp [liftBVars] at same

/-- A location under a name binder, past the binder, is a location outside it. -/
theorem underName_liftBVars_iff {isLoc : Pattern → Prop} (locVariables : LocVariables isLoc) (pattern : Pattern) :
    underName isLoc (liftBVars 0 1 pattern) ↔ isLoc pattern := by
  cases pattern with
  | bvar _ | fvar _ => simp [liftBVars, underName]
  | _ =>
      refine iff_of_false (by simp [liftBVars, underName]) fun located => ?_
      simpa [isVariable] using locVariables _ located

/-! ## Where a component uses a location -/

/-- **A component uses a location of its block only as its place or as the location it places its ambient at**:
names and messages are no locations, and the blocks inside a component use, among the locations, only its place. The
place outside the block may use the location only by being it. -/
theorem WellLocated.freeIn_located {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} (well : WellLocated isLoc place ⟨count, components⟩) {index : Nat}
    (inside : insideLoc isLoc count components (.bvar index))
    (outer : FreeIn index (liftBVars 0 count place) → liftBVars 0 count place = .bvar index) :
    ∀ component ∈ components, FreeIn index component →
      placeAt component = some (.bvar index) ∨ childOf component = some (.bvar index) := by
  intro component member used
  have atPlace : ∀ at', placeAt component = some at' → FreeIn index at' →
      placeAt component = some (.bvar index) := by
    intro at' found usedAt
    rcases well.placed component member at' found with same | ⟨other, -, same, -⟩
    · change at' = liftBVars 0 count place at same
      subst same
      rw [found, outer usedAt]
    · subst same
      rw [freeIn_bvar] at usedAt
      rw [found, usedAt]
  have notName : ∀ name, nameOf component = some name → ¬ FreeIn index name := by
    intro name found usedName
    obtain ⟨isVar, apart⟩ := well.names component member name found
    cases name with
    | bvar _ =>
        rw [freeIn_bvar] at usedName
        subst usedName
        exact apart inside
    | fvar _ => exact not_freeIn_fvar usedName
    | _ => simp [isVariable] at isVar
  have notMessage : ∀ message, messageOf component = some message → ¬ FreeIn index message := by
    intro message found usedMessage
    obtain ⟨isMsg, apart⟩ := well.messages component member message found
    exact apart _ (freeIn_messageVariables isMsg usedMessage) inside
  have inBlock : ∀ at' inner, placeAt component = some at' →
      WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock inner) → FreeIn index inner →
      placeAt component = some (.bvar index) := by
    intro at' inner found innerWell usedInner
    obtain ⟨part, partIn, usedPart⟩ := (freeIn_decompose (block := locatedBlock) inner index).mp usedInner
    rcases innerWell.freeIn_outer (insideLoc_locVariables isLoc count components) part partIn _ usedPart
      (Nat.le_add_left _ _) with same | apart
    · rw [Nat.add_sub_cancel] at same
      exact atPlace at' found (same ▸ .bvar index)
    · rw [Nat.add_sub_cancel] at apart
      exact absurd inside apart
  have inBody : ∀ at' inner, placeAt component = some at' →
      WellLocated (underName (insideLoc isLoc count components)) (liftBVars 0 1 at') (decompose locatedBlock inner) →
      FreeIn (index + 1) inner → placeAt component = some (.bvar index) := by
    intro at' inner found innerWell usedInner
    obtain ⟨part, partIn, usedPart⟩ := (freeIn_decompose (block := locatedBlock) inner (index + 1)).mp usedInner
    rcases innerWell.freeIn_outer (underName_locVariables _) part partIn _ usedPart (Nat.le_add_left _ _)
      with same | apart
    · rw [Nat.add_sub_cancel] at same
      have atIs : at' = .bvar index := by
        cases at' with
        | bvar _ =>
            simp only [liftBVars, Nat.zero_le, ite_true, Pattern.bvar.injEq] at same
            exact congrArg _ (by omega)
        | _ => simp [liftBVars] at same
      exact atPlace at' found (atIs ▸ .bvar index)
    · rw [Nat.add_sub_cancel] at apart
      exact absurd (by simpa [underName] using inside) apart
  have caps := match well with
    | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps
  have reps := match well with
    | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps
  cases well.kinds component member with
  | @marker label parent name child isMarker childBelow =>
      obtain ⟨argument, inArguments, usedArgument⟩ := freeIn_apply.mp used
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
      rcases inArguments with rfl | rfl | rfl
      · exact .inl (atPlace _ (placeAt_ofMarker isMarker _ _ _) usedArgument)
      · rw [freeIn_bvar] at usedArgument
        subst usedArgument
        exact .inr (childOf_ofMarker isMarker _ _ _)
      · exact absurd usedArgument (notName _ (by simp [nameOf, isMarker]))
  | @capability label at' name continuation listed =>
      obtain ⟨argument, inArguments, usedArgument⟩ := freeIn_apply.mp used
      have found := placeAt_capability listed at' name continuation
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
      rcases inArguments with rfl | rfl | rfl
      · exact .inl (atPlace _ found usedArgument)
      · exact absurd usedArgument (notName _ (by simp [nameOf, not_marker_of_capability listed, listed]))
      · exact .inl (inBlock at' _ found (caps _ member label at' name _ rfl listed) usedArgument)
  | @replication argument =>
      obtain ⟨inner, inArguments, usedInner⟩ := freeIn_apply.mp used
      simp only [List.mem_singleton] at inArguments
      subst inArguments
      have hasPlace := well.repsPlaced _ member inner rfl
      cases found : placeAt (Pattern.apply "LRep" [inner]) with
      | none => simp [found] at hasPlace
      | some at' => exact .inl (found ▸ inBlock at' _ found (reps _ member inner at' rfl found) usedInner)
  | @cap at' message continuation =>
      obtain ⟨argument, inArguments, usedArgument⟩ := freeIn_apply.mp used
      have found := placeAt_cap at' message continuation
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
      rcases inArguments with rfl | rfl | rfl
      · exact .inl (atPlace _ found usedArgument)
      · exact absurd usedArgument (notMessage _ (by simp [messageOf]))
      · exact .inl (inBlock at' _ found (well.capConts _ member at' message _ rfl) usedArgument)
  | @input label at' binder body isInput =>
      obtain ⟨argument, inArguments, usedArgument⟩ := freeIn_apply.mp used
      have found := placeAt_input isInput at' (.lambda binder body)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
      rcases inArguments with rfl | rfl
      · exact .inl (atPlace _ found usedArgument)
      · rw [freeIn_lambda] at usedArgument
        exact .inl (inBody at' _ found (well.bodies _ member label at' binder body rfl isInput) usedArgument)
  | @output label at' message isOutput =>
      obtain ⟨argument, inArguments, usedArgument⟩ := freeIn_apply.mp used
      have found := placeAt_output isOutput at' message
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inArguments
      rcases inArguments with rfl | rfl
      · exact .inl (atPlace _ found usedArgument)
      · exact absurd usedArgument (notMessage _ (by simp [messageOf, isOutput]))

/-! ## Readings that ignore a component's place or its surroundings -/

/-- **A marker reads the same wherever it sits**: its reading depends on its location, its name and the components
placed elsewhere only. -/
theorem readComponent_marker {label : String} (isMarker : label ∈ markers) (fuel : Nat)
    (place place' first first' child name : Pattern) (elsewhere : List Pattern) :
    readComponent fuel place (.apply label [first, child, name]) elsewhere =
      readComponent fuel place' (.apply label [first', child, name]) elsewhere := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [readComponent, isMarker]

/-- **A component placing no ambient reads the same among any components placed elsewhere.** -/
theorem readComponent_childless {component : Pattern} (noChild : childOf component = none) (fuel : Nat)
    (place : Pattern) (first second : List Pattern) :
    readComponent fuel place component first = readComponent fuel place component second := by
  cases fuel with
  | zero => rfl
  | succ fuel => exact readComponent_congr fun child isChild => by rw [noChild] at isChild; cases isChild

/-- **The process of a bag beside other processes is the process of all of them.** -/
theorem body_cons_body {bound : List TypeExpr} {first second : List Pattern}
    (firstMembers : Members ambientCoreCalc ambientBlock free bound first)
    (secondMembers : Members ambientCoreCalc ambientBlock free bound second) :
    ProcEquiv ambientCoreCalc ambientBlock free bound
      (Prenex.body ambientBlock (Prenex.body ambientBlock first :: second))
      (Prenex.body ambientBlock (first ++ second)) :=
  .trans _ _ _ (.symm _ _ (body_pair_equivalent (first := [Prenex.body ambientBlock first])
      (Members.cons (body_typed firstMembers) Members.nil) secondMembers))
    (body_pair_equivalent firstMembers secondMembers)

/-! ## Renamed components -/

/-- Filtering renamed components renames the filtered components, when the filter does not see the renaming. -/
theorem filter_map_rename {relabel : Nat → Nat} {keep : Pattern → Bool} {list : List Pattern}
    (agree : ∀ component ∈ list, keep (rename relabel component) = keep component) :
    (list.map (rename relabel)).filter keep = (list.filter keep).map (rename relabel) := by
  rw [List.filter_map]
  exact congrArg _ (List.filter_congr agree)

/-- A renamed component of three arguments is a renamed component of three arguments. -/
theorem rename_eq_triple {relabel : Nat → Nat} {pattern : Pattern} {label : String} {first second third : Pattern}
    (same : rename relabel pattern = .apply label [first, second, third]) :
    ∃ first₀ second₀ third₀, pattern = .apply label [first₀, second₀, third₀] ∧ first = rename relabel first₀ ∧
      second = rename relabel second₀ ∧ third = rename relabel third₀ := by
  cases pattern with
  | apply label₀ arguments =>
      rw [rename_apply, Pattern.apply.injEq] at same
      obtain ⟨rfl, mapped⟩ := same
      match arguments, mapped with
      | [first₀, second₀, third₀], mapped =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at mapped
          exact ⟨first₀, second₀, third₀, rfl, mapped.1.symm, mapped.2.1.symm, mapped.2.2.symm⟩
      | [], mapped | [_], mapped | [_, _], mapped | _ :: _ :: _ :: _ :: _, mapped => simp at mapped
  | _ => simp [rename_bvar, rename_fvar, rename_lambda, rename_multiLambda, rename_subst, rename_collection] at same

/-- A renamed component of one argument is a renamed component of one argument. -/
theorem rename_eq_single {relabel : Nat → Nat} {pattern : Pattern} {label : String} {argument : Pattern}
    (same : rename relabel pattern = .apply label [argument]) :
    ∃ argument₀, pattern = .apply label [argument₀] ∧ argument = rename relabel argument₀ := by
  cases pattern with
  | apply label₀ arguments =>
      rw [rename_apply, Pattern.apply.injEq] at same
      obtain ⟨rfl, mapped⟩ := same
      match arguments, mapped with
      | [argument₀], mapped =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at mapped
          exact ⟨argument₀, rfl, mapped.symm⟩
      | [], mapped | _ :: _ :: _, mapped => simp at mapped
  | _ => simp [rename_bvar, rename_fvar, rename_lambda, rename_multiLambda, rename_subst, rename_collection] at same

/-- A renamed input is a renamed input: its place renamed, its body renamed under the binder. -/
theorem rename_eq_input {relabel : Nat → Nat} {pattern : Pattern} {label : String} {at' : Pattern}
    {binder : Option String} {body : Pattern}
    (same : rename relabel pattern = .apply label [at', .lambda binder body]) :
    ∃ at₀ body₀, pattern = .apply label [at₀, .lambda binder body₀] ∧ at' = rename relabel at₀ ∧
      body = rename (liftIndex 1 relabel) body₀ := by
  cases pattern with
  | apply label₀ arguments =>
      rw [rename_apply, Pattern.apply.injEq] at same
      obtain ⟨rfl, mapped⟩ := same
      match arguments, mapped with
      | [at₀, second₀], mapped =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at mapped
          obtain ⟨placeSame, bodySame⟩ := mapped
          cases second₀ with
          | lambda binder₀ body₀ =>
              rw [rename_lambda, Pattern.lambda.injEq] at bodySame
              obtain ⟨rfl, rfl⟩ := bodySame
              exact ⟨at₀, body₀, rfl, placeSame.symm, rfl⟩
          | _ => simp [rename_bvar, rename_fvar, rename_apply, rename_multiLambda, rename_subst,
              rename_collection] at bodySame
      | [], mapped | [_], mapped | _ :: _ :: _ :: _, mapped => simp at mapped
  | _ => simp [rename_bvar, rename_fvar, rename_lambda, rename_multiLambda, rename_subst, rename_collection] at same

/-- **A renaming keeping a component's location keeps its kind.** -/
theorem ComponentKind.rename_fixed {count : Nat} {component : Pattern} (kind : ComponentKind count component)
    {relabel : Nat → Nat} (fixed : ∀ index, childOf component = some (.bvar index) → relabel index = index) :
    ComponentKind count (rename relabel component) := by
  cases kind with
  | marker isMarker below =>
      simp only [rename_apply, List.map_cons, List.map_nil, rename_bvar]
      rw [fixed _ (childOf_ofMarker isMarker _ _ _)]
      exact .marker isMarker below
  | capability listed => simp only [rename_apply, List.map_cons, List.map_nil]; exact .capability listed
  | replication => simp only [rename_apply, List.map_cons, List.map_nil]; exact .replication
  | cap => simp only [rename_apply, List.map_cons, List.map_nil]; exact .cap
  | input listed => simp only [rename_apply, List.map_cons, List.map_nil, rename_lambda]; exact .input listed
  | output listed => simp only [rename_apply, List.map_cons, List.map_nil]; exact .output listed

/-- **A block renamed by an involution stays well-located**, read under any locations whose renamings are locations
of the block, its renamed place among them. -/
theorem WellLocated.transport {isLoc isLoc' : Pattern → Prop} {place : Pattern} {form : Prenex}
    (well : WellLocated isLoc place form) (locVariables : LocVariables isLoc) {relabel : Nat → Nat}
    (involutive : ∀ index, relabel (relabel index) = index)
    (smaller : ∀ pattern, isLoc' pattern → isLoc (rename relabel pattern)) (placeLoc : isLoc' (rename relabel place)) :
    WellLocated isLoc' (rename relabel place) (form.renameOuter relabel) := by
  have back : ∀ pattern, rename relabel (rename relabel pattern) = pattern := fun pattern => by
    rw [rename_comp]
    exact (rename_congr pattern fun index _ => involutive index).trans (rename_id pattern)
  have renamed := well.renameOuter (Function.LeftInverse.injective involutive)
    (isLoc' := fun pattern => isLoc (rename relabel pattern)) (fun pattern _ => by simp only [back]) locVariables
  exact renamed.mono (fun pattern located => by simpa [isVariable_rename] using locVariables _ located) smaller placeLoc

/-- **A block under a name binder, renamed by an involution past the binder, stays well-located**, read under any
locations whose renamings are locations of the block, its renamed place among them. -/
theorem WellLocated.transport_under {isLoc isLoc' : Pattern → Prop} {place : Pattern} {form : Prenex}
    (well : WellLocated (underName isLoc) (liftBVars 0 1 place) form) {relabel : Nat → Nat}
    (involutive : ∀ index, relabel (relabel index) = index)
    (smaller : ∀ pattern, isLoc' pattern → isLoc (rename relabel pattern)) (placeLoc : isLoc' (rename relabel place))
    (placeVar : isVariable place = true) :
    WellLocated (underName isLoc') (liftBVars 0 1 (rename relabel place)) (form.renameOuter (liftIndex 1 relabel)) := by
  have back : ∀ pattern, rename relabel (rename relabel pattern) = pattern := fun pattern => by
    rw [rename_comp]
    exact (rename_congr pattern fun index _ => involutive index).trans (rename_id pattern)
  have renamed := well.renameOuter (liftIndex_injective (Function.LeftInverse.injective involutive) 1)
    (isLoc' := underName fun pattern => isLoc (rename relabel pattern))
    (underName_compat fun pattern _ => by simp only [back]) (underName_locVariables _)
  rw [rename_liftBVars_place] at renamed
  exact renamed.mono (underName_locVariables _) (underName_mono smaller)
    ((underName_liftBVars (by rwa [isVariable_rename])).mpr placeLoc)

/-! ## Relocating a location to its parent -/

/-- **Relocating a location to its parent**: the location becomes the parent, every other variable stays. -/
def relocate (location parent index : Nat) : Nat := if index = location then parent else index

/-- Relocating takes the location to its parent. -/
theorem relocate_location (location parent : Nat) : relocate location parent location = parent := by
  simp [relocate]

/-- Relocating keeps every other variable. -/
theorem relocate_other {location parent index : Nat} (other : index ≠ location) :
    relocate location parent index = index := by
  simp [relocate, other]

/-- **An opened marker**: the ambient at `location`, placed at `parent` and named `name`, opened. -/
abbrev openedMarker (parent location : Nat) (name : Pattern) : Pattern :=
  .apply "LOpened" [.bvar parent, .bvar location, name]

/-- **Components relocated out of an opened location**: the opened marker removed, the location renamed to its parent.
-/
abbrev relocateOpened (parent location : Nat) (name : Pattern) (components : List Pattern) : List Pattern :=
  (components.erase (openedMarker parent location name)).map (rename (relocate location parent))

/-- The opened marker is a marker. -/
theorem opened_mem_markers : "LOpened" ∈ markers := by simp [markers]

/-- A component placed at a place sits there. -/
theorem placeAt_eq_of_placedAt {at' component : Pattern} (isPlaced : placedAt at' component = true) :
    placeAt component = some at' := by
  simpa [placedAt] using isPlaced

/-- Relocating keeps a variable other than the location. -/
theorem rename_relocate_variable {location parent : Nat} {pattern : Pattern} (isVar : isVariable pattern = true)
    (other : pattern ≠ .bvar location) : rename (relocate location parent) pattern = pattern := by
  cases pattern with
  | bvar index => rw [rename_bvar, relocate_other fun same => other (congrArg Pattern.bvar same)]
  | fvar _ => rw [rename_fvar]
  | _ => simp [isVariable] at isVar

/-- Relocating a restriction of a block keeps the place outside it, lifted past the block. -/
theorem rename_relocate_lifted {location parent count : Nat} (below : location < count) (outside : Pattern) :
    rename (relocate location parent) (liftBVars 0 count outside) = liftBVars 0 count outside := by
  refine (rename_congr _ fun index used => relocate_other fun same => ?_).trans (rename_id _)
  rw [same] at used
  exact not_freeIn_lifted below outside used

/-- **Filtering by either of two exclusive tests is filtering by each**, up to order. -/
private theorem filter_or_perm {α : Type*} {first second : α → Bool} : ∀ {list : List α},
    (∀ component ∈ list, first component = true → second component = false) →
    (list.filter fun component => first component || second component).Perm
      (list.filter first ++ list.filter second)
  | [], _ => .nil
  | component :: rest, apart => by
      have recurse := filter_or_perm (list := rest) fun other member => apart other (List.mem_cons_of_mem _ member)
      by_cases isFirst : first component = true
      · have isSecond := apart component List.mem_cons_self isFirst
        rw [List.filter_cons_of_pos (p := fun component => first component || second component) (by simp [isFirst]),
          List.filter_cons_of_pos (p := first) isFirst, List.filter_cons_of_neg (p := second) (by simp [isSecond]),
          List.cons_append]
        exact recurse.cons component
      · by_cases isSecond : second component = true
        · rw [List.filter_cons_of_pos (p := fun component => first component || second component)
              (by simp [isSecond]),
            List.filter_cons_of_neg (p := first) isFirst, List.filter_cons_of_pos (p := second) isSecond]
          exact (recurse.cons component).trans List.perm_middle.symm
        · rw [List.filter_cons_of_neg (p := fun component => first component || second component)
              (by simp [isFirst, isSecond]),
            List.filter_cons_of_neg (p := first) isFirst, List.filter_cons_of_neg (p := second) isSecond]
          exact recurse

/-- The readings of typed components among typed components are typed. -/
theorem readComponents_members {bound : List TypeExpr} (fuel : Nat) (at' : Pattern) {list elsewhere : List Pattern}
    (listMembers : Members locatedCalc locatedBlock free bound list)
    (elsewhereMembers : Members locatedCalc locatedBlock free bound elsewhere) :
    Members ambientCoreCalc ambientBlock free bound
      (list.map fun component => readComponent fuel at' component elsewhere) := by
  intro out member
  obtain ⟨component, inList, rfl⟩ := List.mem_map.mp member
  exact (decode_typed fuel).2.2 at' component elsewhere (listMembers component inList) elsewhereMembers

/-! ## The opened location and its parent -/

section Opened

variable {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
  {parent location : Nat} {name : Pattern}

/-- **An opened marker is the only component placing an ambient at its location.** -/
theorem opened_unmarked (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) :
    ∀ component ∈ components.erase (openedMarker parent location name),
      childOf component ≠ some (.bvar location) := by
  intro component inErase isChild
  have isChildOpened : (childOf (openedMarker parent location name) == some (.bvar location)) = true := by
    simp [childOf]
  have lengths := ((List.perm_cons_erase opened).filter fun other =>
    childOf other == some (.bvar location)).length_eq
  rw [List.filter_cons_of_pos (p := fun other => childOf other == some (.bvar location)) isChildOpened,
    List.length_cons] at lengths
  have positive : 0 < ((components.erase (openedMarker parent location name)).filter fun other =>
      childOf other == some (.bvar location)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨inErase, by simpa using isChild⟩)
  have unique : (components.filter fun other => childOf other == some (.bvar location)).length ≤ 1 :=
    well.unique location
  omega

/-- **The parent of an opened location** is another restriction: the block's own place, or a location of the block.
-/
theorem opened_parent (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) :
    parent ≠ location ∧ (liftBVars 0 count place = .bvar parent ∨ parent < count ∧ Marked components parent) := by
  have placed : Pattern.bvar parent = liftBVars 0 count place ∨
      ∃ index < count, Pattern.bvar parent = .bvar index ∧ Marked components index :=
    well.placed _ opened _ (placeAt_ofMarker opened_mem_markers _ _ _)
  rcases placed with same | ⟨index, parentBelow, same, marked⟩
  · have above := (liftBVars_eq_bvar same.symm).1
    exact ⟨fun equal => by omega, .inl same.symm⟩
  · rw [← Pattern.bvar.inj same] at parentBelow marked
    obtain ⟨depth, deepens⟩ := well.nested
    have deeper := deepens _ opened parent location parentBelow below (placeAt_ofMarker opened_mem_markers _ _ _)
      (childOf_ofMarker opened_mem_markers _ _ _)
    exact ⟨fun equal => by rw [equal] at deeper; omega, .inr ⟨parentBelow, marked⟩⟩

/-- The opened location is a location of the block. -/
theorem opened_inside (opened : openedMarker parent location name ∈ components) (below : location < count) :
    insideLoc isLoc count components (.bvar location) := by
  simp only [insideLoc, below, ↓reduceIte]
  exact ⟨_, opened, childOf_ofMarker opened_mem_markers _ _ _⟩

/-- The parent of an opened location is a location of the block. -/
theorem opened_parent_inside (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) :
    insideLoc isLoc count components (.bvar parent) := by
  rcases (opened_parent well opened below).2 with outside | ⟨parentBelow, marked⟩
  · obtain ⟨above, same⟩ := liftBVars_eq_bvar outside
    have notBelow : ¬ parent < count := by omega
    simp only [insideLoc, notBelow, ↓reduceIte]
    rw [← same]
    exact well.placeIsLoc
  · simpa [insideLoc, parentBelow] using marked

/-- The block's place uses the parent of an opened location only by being it. -/
theorem opened_parent_outer (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count)
    (used : FreeIn parent (liftBVars 0 count place)) : liftBVars 0 count place = .bvar parent := by
  rcases (opened_parent well opened below).2 with outside | ⟨parentBelow, -⟩
  · exact outside
  · exact absurd used (not_freeIn_lifted parentBelow place)

/-- **Relocating keeps a component neither at the opened location nor placing an ambient there.** -/
theorem relocate_fixed (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count)
    {component : Pattern} (member : component ∈ components) (notAt : placeAt component ≠ some (.bvar location))
    (notChild : childOf component ≠ some (.bvar location)) :
    rename (relocate location parent) component = component := by
  refine (rename_congr component fun index used => relocate_other fun same => ?_).trans (rename_id component)
  rw [same] at used
  rcases well.freeIn_located (opened_inside opened below)
      (fun usedPlace => absurd usedPlace (not_freeIn_lifted below place)) component member used with
    atLocation | isChild
  · exact notAt atLocation
  · exact notChild isChild

/-- **On a component at the opened location, relocating exchanges the location with its parent**: such a component
uses the parent nowhere. -/
theorem relocate_moved (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count)
    {component : Pattern} (member : component ∈ components) (atLocation : placeAt component = some (.bvar location)) :
    rename (relocate location parent) component = rename (Equiv.swap location parent) component := by
  obtain ⟨different, parentCases⟩ := opened_parent well opened below
  refine rename_congr component fun index used => ?_
  by_cases isLocation : index = location
  · rw [isLocation, relocate_location, Equiv.swap_apply_left]
  by_cases isParent : index = parent
  · exfalso
    rw [isParent] at used
    rcases well.freeIn_located (opened_parent_inside well opened below) (opened_parent_outer well opened below)
        component member used with
      atParent | isChild
    · rw [atLocation, Option.some.injEq, Pattern.bvar.injEq] at atParent
      exact different atParent.symm
    · have kind : ComponentKind count component := well.kinds component member
      obtain ⟨child, childBelow, same⟩ := childOf_bvar_of_kind kind isChild
      rw [Pattern.bvar.injEq] at same
      rcases parentCases with outside | ⟨parentBelow, -⟩
      · have above := (liftBVars_eq_bvar outside).1
        omega
      · obtain ⟨depth, deepens⟩ := well.nested
        have up := deepens _ opened parent location parentBelow below (placeAt_ofMarker opened_mem_markers _ _ _)
          (childOf_ofMarker opened_mem_markers _ _ _)
        have down := deepens component member location parent below parentBelow atLocation isChild
        omega
  · rw [relocate_other isLocation, Equiv.swap_apply_of_ne_of_ne isLocation isParent]

/-- Relocating keeps where every component but the opened marker places its ambient. -/
theorem childOf_relocate (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) {component : Pattern}
    (inErase : component ∈ components.erase (openedMarker parent location name)) :
    childOf (rename (relocate location parent) component) = childOf component := by
  rw [childOf_rename]
  cases found : childOf component with
  | none => rfl
  | some child =>
      have kind : ComponentKind count component := well.kinds component (List.mem_of_mem_erase inErase)
      obtain ⟨index, -, rfl⟩ := childOf_bvar_of_kind kind found
      have other : index ≠ location := fun same => opened_unmarked well opened component inErase (same ▸ found)
      simp [rename_bvar, relocate_other other]

/-- **Relocating moves a component at the opened location to its parent**, and keeps every other component's place.
-/
theorem placeAt_relocate (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) {component : Pattern}
    (inErase : component ∈ components.erase (openedMarker parent location name)) :
    placeAt (rename (relocate location parent) component) =
      if placeAt component = some (.bvar location) then some (.bvar parent) else placeAt component := by
  split_ifs with atLocation
  · simp [placeAt_rename, atLocation, rename_bvar, relocate_location]
  · rw [relocate_fixed well opened below (List.mem_of_mem_erase inErase) atLocation
      (opened_unmarked well opened component inErase)]

/-- Relocating keeps a component off any place but the opened location and its parent. -/
theorem placedAt_relocate_other (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) {component : Pattern}
    (inErase : component ∈ components.erase (openedMarker parent location name)) {at' : Pattern}
    (notLocation : at' ≠ .bvar location) (notParent : at' ≠ .bvar parent) :
    placedAt at' (rename (relocate location parent) component) = placedAt at' component := by
  unfold placedAt
  rw [placeAt_relocate well opened below inErase]
  split_ifs with atLocation
  · have parentApart : (some (Pattern.bvar parent) == some at') = false :=
      beq_false_of_ne fun same => notParent (Option.some.inj same).symm
    have locationApart : (some (Pattern.bvar location) == some at') = false :=
      beq_false_of_ne fun same => notLocation (Option.some.inj same).symm
    rw [atLocation, parentApart, locationApart]
  · rfl

/-- Relocating places at the parent what sat at the parent or at the opened location. -/
theorem placedAt_relocate_parent (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) {component : Pattern}
    (inErase : component ∈ components.erase (openedMarker parent location name)) :
    placedAt (.bvar parent) (rename (relocate location parent) component) =
      (placedAt (.bvar parent) component || placedAt (.bvar location) component) := by
  unfold placedAt
  rw [placeAt_relocate well opened below inErase]
  split_ifs with atLocation
  · simp [atLocation]
  · rw [beq_false_of_ne atLocation, Bool.or_false]

/-- **The locations marked in the relocated block** are those marked in the block, but the opened location. -/
theorem marked_relocated (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (index : Nat) :
    Marked (relocateOpened parent location name components) index ↔ index ≠ location ∧ Marked components index := by
  constructor
  · rintro ⟨moved, member, isChild⟩
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    rw [childOf_relocate well opened inErase] at isChild
    exact ⟨fun same => opened_unmarked well opened component inErase (same ▸ isChild),
      component, List.mem_of_mem_erase inErase, isChild⟩
  · rintro ⟨other, component, member, isChild⟩
    have notOpened : component ≠ openedMarker parent location name := by
      rintro rfl
      simp [childOf] at isChild
      omega
    have inErase := (List.mem_erase_of_ne notOpened).mpr member
    refine ⟨rename (relocate location parent) component, List.mem_map.mpr ⟨component, inErase, rfl⟩, ?_⟩
    rw [childOf_relocate well opened inErase]
    exact isChild

/-- **The locations inside the relocated block** are those inside the block, but the opened location. -/
theorem insideLoc_relocated (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) (pattern : Pattern) :
    insideLoc isLoc count (relocateOpened parent location name components) pattern ↔
      pattern ≠ .bvar location ∧ insideLoc isLoc count components pattern := by
  cases pattern with
  | bvar index =>
      by_cases small : index < count
      · simp only [insideLoc, small, ↓reduceIte, ne_eq, Pattern.bvar.injEq]
        exact marked_relocated well opened index
      · simp only [insideLoc, small, ↓reduceIte, ne_eq, Pattern.bvar.injEq]
        exact ⟨fun located => ⟨by omega, located⟩, fun both => both.2⟩
  | fvar _ => simp [insideLoc]
  | _ => simp [insideLoc]

/-- **Exchanging the opened location with its parent takes the locations inside the relocated block to locations
inside the block.** -/
theorem insideLoc_relocated_swap (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) (pattern : Pattern)
    (inside : insideLoc isLoc count (relocateOpened parent location name components) pattern) :
    insideLoc isLoc count components (rename (Equiv.swap location parent) pattern) := by
  obtain ⟨other, located⟩ := (insideLoc_relocated well opened below pattern).mp inside
  cases pattern with
  | bvar index =>
      rw [rename_bvar]
      by_cases isParent : index = parent
      · rw [isParent, Equiv.swap_apply_right]
        exact opened_inside opened below
      · rwa [Equiv.swap_apply_of_ne_of_ne (fun same => other (congrArg Pattern.bvar same)) isParent]
  | fvar _ => rwa [rename_fvar]
  | _ => simp [insideLoc] at located

/-! ## The relocated block -/

/-- **The relocated block is well-located at the block's place.** -/
theorem relocated_well (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) :
    WellLocated isLoc place ⟨count, relocateOpened parent location name components⟩ := by
  obtain ⟨different, parentCases⟩ := opened_parent well opened below
  have fewer : ∀ pattern, insideLoc isLoc count (relocateOpened parent location name components) pattern →
      insideLoc isLoc count components pattern :=
    fun pattern inside => ((insideLoc_relocated well opened below pattern).mp inside).2
  have keepLoc : ∀ at', at' ≠ .bvar location → insideLoc isLoc count components at' →
      insideLoc isLoc count (relocateOpened parent location name components) at' :=
    fun at' other inside => (insideLoc_relocated well opened below at').mpr ⟨other, inside⟩
  have swapped := insideLoc_relocated_swap well opened below
  have involutive : ∀ index, Equiv.swap location parent (Equiv.swap location parent index) = index :=
    Equiv.swap_apply_self location parent
  have parentLoc : insideLoc isLoc count (relocateOpened parent location name components)
      (rename (Equiv.swap location parent) (.bvar location)) := by
    rw [rename_bvar, Equiv.swap_apply_left]
    exact keepLoc _ (fun same => different (Pattern.bvar.inj same)) (opened_parent_inside well opened below)
  have nameKept : ∀ pattern, isVariable pattern = true → ¬ insideLoc isLoc count components pattern →
      rename (relocate location parent) pattern = pattern := fun pattern isVar apart =>
    rename_relocate_variable isVar fun same => apart (by rw [same]; exact opened_inside opened below)
  have caps : ∀ component ∈ components, ∀ label at' held continuation,
      component = .apply label [at', held, continuation] → label ∈ capabilities →
      WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock continuation) :=
    match well with
    | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps
  have reps : ∀ component ∈ components, ∀ argument at', component = .apply "LRep" [argument] →
      placeAt component = some at' →
      WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock argument) :=
    match well with
    | .intro _ _ _ _ _ _ reps _ _ _ _ _ => reps
  have names : ∀ component ∈ components, ∀ held, nameOf component = some held →
      isVariable held = true ∧ ¬ insideLoc isLoc count components held := well.names
  have messages : ∀ component ∈ components, ∀ message, messageOf component = some message →
      isMessage message = true ∧ ∀ held ∈ messageVariables message, ¬ insideLoc isLoc count components held :=
    well.messages
  have capConts : ∀ component ∈ components, ∀ at' message continuation,
      component = .apply "LCap" [at', message, continuation] →
      WellLocated (insideLoc isLoc count components) at' (decompose locatedBlock continuation) := well.capConts
  have bodies : ∀ component ∈ components, ∀ label at' binder body,
      component = .apply label [at', .lambda binder body] → label ∈ inputs →
      WellLocated (underName (insideLoc isLoc count components)) (liftBVars 0 1 at') (decompose locatedBlock body) :=
    well.bodies
  refine .intro well.placeIsLoc (fun moved member => ?_) (fun moved member at' isPlaced => ?_) (fun index => ?_)
    (fun moved member held isName => ?_) (fun moved member label at' held continuation isCap listed => ?_)
    (fun moved member argument at' isRep isPlaced => ?_) (fun moved member argument isRep => ?_) ?_
    (fun moved member message isMessageOf => ?_) (fun moved member at' message continuation isCap => ?_)
    (fun moved member label at' binder body isInput listed => ?_)
  · -- kinds
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    exact (well.kinds component (List.mem_of_mem_erase inErase)).rename_fixed fun index isChild =>
      relocate_other fun same => opened_unmarked well opened component inErase (same ▸ isChild)
  · -- places
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    rw [placeAt_rename] at isPlaced
    obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp isPlaced
    rcases well.placed component (List.mem_of_mem_erase inErase) original found with
      same | ⟨index, indexBelow, same, marked⟩
    · rw [same]
      exact .inl (rename_relocate_lifted below place)
    · rw [same, rename_bvar]
      by_cases isLocation : index = location
      · rw [isLocation, relocate_location]
        rcases parentCases with outside | ⟨parentBelow, parentMarked⟩
        · exact .inl outside.symm
        · exact .inr ⟨parent, parentBelow, rfl, (marked_relocated well opened parent).mpr ⟨different, parentMarked⟩⟩
      · rw [relocate_other isLocation]
        exact .inr ⟨index, indexBelow, rfl, (marked_relocated well opened index).mpr ⟨isLocation, marked⟩⟩
  · -- one marker per location
    have agree : ∀ component ∈ components.erase (openedMarker parent location name),
        (childOf (rename (relocate location parent) component) == some (.bvar index)) =
          (childOf component == some (.bvar index)) :=
      fun component inErase => by rw [childOf_relocate well opened inErase]
    have equal : ((relocateOpened parent location name components).filter fun component =>
        childOf component == some (.bvar index)).length =
        ((components.erase (openedMarker parent location name)).filter fun component =>
          childOf component == some (.bvar index)).length := by
      rw [filter_map_rename (keep := fun component => childOf component == some (.bvar index)) agree,
        List.length_map]
    have shorter := ((List.erase_sublist (a := openedMarker parent location name) (l := components)).filter
      fun component => childOf component == some (.bvar index)).length_le
    have unique : (components.filter fun component => childOf component == some (.bvar index)).length ≤ 1 :=
      well.unique index
    omega
  · -- names
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    rw [nameOf_rename] at isName
    obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp isName
    obtain ⟨isVar, apart⟩ := names component (List.mem_of_mem_erase inErase) original found
    rw [nameKept original isVar apart]
    exact ⟨isVar, fun inside => apart (fewer _ inside)⟩
  · -- the continuations of capabilities
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    have inWhole := List.mem_of_mem_erase inErase
    by_cases atLocation : placeAt component = some (.bvar location)
    · rw [relocate_moved well opened below inWhole atLocation] at isCap
      obtain ⟨at₀, held₀, continuation₀, rfl, rfl, rfl, rfl⟩ := rename_eq_triple isCap
      rw [placeAt_capability listed] at atLocation
      cases Option.some.inj atLocation
      rw [decompose_renameOuter]
      exact (caps _ inWhole label _ held₀ continuation₀ rfl listed).transport (insideLoc_locVariables _ _ _)
        involutive swapped parentLoc
    · rw [relocate_fixed well opened below inWhole atLocation (opened_unmarked well opened component inErase)]
        at isCap
      subst isCap
      have original := caps _ inWhole label at' held continuation rfl listed
      exact original.mono (insideLoc_locVariables _ _ _) fewer
        (keepLoc at' (fun same => atLocation (by rw [placeAt_capability listed, same])) original.placeIsLoc)
  · -- the arguments of replications
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    have inWhole := List.mem_of_mem_erase inErase
    by_cases atLocation : placeAt component = some (.bvar location)
    · rw [relocate_moved well opened below inWhole atLocation] at isRep isPlaced
      rw [placeAt_rename, atLocation] at isPlaced
      have atIs : rename (Equiv.swap location parent) (.bvar location) = at' := Option.some.inj isPlaced
      subst atIs
      obtain ⟨argument₀, rfl, rfl⟩ := rename_eq_single isRep
      rw [decompose_renameOuter]
      exact (reps _ inWhole argument₀ _ rfl atLocation).transport (insideLoc_locVariables _ _ _) involutive swapped
        parentLoc
    · rw [relocate_fixed well opened below inWhole atLocation (opened_unmarked well opened component inErase)]
        at isRep isPlaced
      subst isRep
      have original := reps _ inWhole argument at' rfl isPlaced
      exact original.mono (insideLoc_locVariables _ _ _) fewer
        (keepLoc at' (fun same => atLocation (by rw [isPlaced, same])) original.placeIsLoc)
  · -- replications are placed
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    obtain ⟨argument₀, rfl, -⟩ := rename_eq_single isRep
    rw [placeAt_rename, Option.isSome_map]
    exact well.repsPlaced _ (List.mem_of_mem_erase inErase) argument₀ rfl
  · -- the locations nest
    obtain ⟨depth, deepens⟩ := well.nested
    refine ⟨depth, fun moved member index child indexBelow childBelow isPlaced isChild => ?_⟩
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    have inWhole := List.mem_of_mem_erase inErase
    rw [childOf_relocate well opened inErase] at isChild
    rw [placeAt_rename] at isPlaced
    obtain ⟨original, found, renamed⟩ := Option.map_eq_some_iff.mp isPlaced
    obtain ⟨originalIndex, rfl, relocated⟩ := rename_eq_bvar renamed
    by_cases isLocation : originalIndex = location
    · rw [isLocation] at found relocated
      rw [relocate_location] at relocated
      rw [← relocated] at indexBelow ⊢
      have up := deepens _ opened parent location indexBelow below (placeAt_ofMarker opened_mem_markers _ _ _)
        (childOf_ofMarker opened_mem_markers _ _ _)
      have down := deepens component inWhole location child below childBelow found isChild
      omega
    · rw [relocate_other isLocation] at relocated
      rw [← relocated] at indexBelow ⊢
      exact deepens component inWhole originalIndex child indexBelow childBelow found isChild
  · -- messages
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    rw [messageOf_rename] at isMessageOf
    obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp isMessageOf
    obtain ⟨isMsg, apart⟩ := messages component (List.mem_of_mem_erase inErase) original found
    have kept : rename (relocate location parent) original = original := by
      refine (rename_congr original fun index used => relocate_other fun same => ?_).trans (rename_id original)
      rw [same] at used
      exact apart _ (freeIn_messageVariables isMsg used) (opened_inside opened below)
    rw [kept]
    exact ⟨isMsg, fun held inVariables inside => apart held inVariables (fewer _ inside)⟩
  · -- the continuations of prefixes
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    have inWhole := List.mem_of_mem_erase inErase
    by_cases atLocation : placeAt component = some (.bvar location)
    · rw [relocate_moved well opened below inWhole atLocation] at isCap
      obtain ⟨at₀, message₀, continuation₀, rfl, rfl, rfl, rfl⟩ := rename_eq_triple isCap
      rw [placeAt_cap] at atLocation
      cases Option.some.inj atLocation
      rw [decompose_renameOuter]
      exact (capConts _ inWhole _ message₀ continuation₀ rfl).transport (insideLoc_locVariables _ _ _)
        involutive swapped parentLoc
    · rw [relocate_fixed well opened below inWhole atLocation (opened_unmarked well opened component inErase)]
        at isCap
      subst isCap
      have original := capConts _ inWhole at' message continuation rfl
      exact original.mono (insideLoc_locVariables _ _ _) fewer
        (keepLoc at' (fun same => atLocation (by rw [placeAt_cap, same])) original.placeIsLoc)
  · -- the bodies of inputs
    obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
    have inWhole := List.mem_of_mem_erase inErase
    by_cases atLocation : placeAt component = some (.bvar location)
    · rw [relocate_moved well opened below inWhole atLocation] at isInput
      obtain ⟨at₀, body₀, rfl, rfl, rfl⟩ := rename_eq_input isInput
      rw [placeAt_input listed] at atLocation
      cases Option.some.inj atLocation
      rw [decompose_renameOuter]
      exact (bodies _ inWhole label _ binder body₀ rfl listed).transport_under involutive swapped parentLoc rfl
    · rw [relocate_fixed well opened below inWhole atLocation (opened_unmarked well opened component inErase)]
        at isInput
      subst isInput
      have original := bodies _ inWhole label at' binder body rfl listed
      have atInside : insideLoc isLoc count components at' :=
        (underName_liftBVars_iff (insideLoc_locVariables _ _ _) at').mp original.placeIsLoc
      exact original.mono (underName_locVariables _) (underName_mono fewer)
        ((underName_liftBVars_iff (insideLoc_locVariables _ _ _) at').mpr
          (keepLoc at' (fun same => atLocation (by rw [placeAt_input listed, same])) atInside))

/-- **The relocated block is typed in the block's context**: the opened location and its parent are both names. -/
theorem relocated_members {bound : List TypeExpr} (members : Members locatedCalc locatedBlock free bound components)
    (opened : openedMarker parent location name ∈ components) :
    Members locatedCalc locatedBlock free bound (relocateOpened parent location name components) := by
  have openedTyped : HasType locatedCalc free bound (openedMarker parent location name) procType := members _ opened
  have parentSort : bound[parent]? = some nameType := by
    have parentTyped := triple_first openedTyped
    cases parentTyped with
    | bvar lookup => exact lookup
  have locationSort : bound[location]? = some nameType := by
    rcases triple_inv openedTyped with ⟨-, locationTyped, -⟩ | ⟨listed, -⟩ | ⟨isCap, -⟩
    · cases locationTyped with
      | bvar lookup => exact lookup
    · simp [capabilities] at listed
    · simp at isCap
  intro moved member
  obtain ⟨component, inErase, rfl⟩ := List.mem_map.mp member
  refine rename_typed (members component (List.mem_of_mem_erase inErase)) fun index sort lookup => ?_
  by_cases isLocation : index = location
  · rw [isLocation] at lookup ⊢
    rw [relocate_location, parentSort, ← lookup, locationSort]
  · rwa [relocate_other isLocation]

/-! ## Reading the relocated block -/

/-- **A component at the opened location, relocated, reads at the parent as it reads at the location**: a marker's
reading ignores where it sits, and the reading of any other component uses neither the location nor its parent. -/
theorem readComponent_relocated (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) {component : Pattern}
    (inErase : component ∈ components.erase (openedMarker parent location name))
    (atLocation : placeAt component = some (.bvar location)) (fuel : Nat) (elsewhere : List Pattern) :
    readComponent fuel (.bvar parent) (rename (relocate location parent) component) elsewhere =
      readComponent fuel (.bvar location) component elsewhere := by
  have member := List.mem_of_mem_erase inErase
  cases found : childOf component with
  | some child =>
      obtain ⟨label, first, held, isMarker, rfl⟩ := childOf_eq_some found
      have kind : ComponentKind count (.apply label [first, child, held]) := well.kinds _ member
      obtain ⟨index, -, rfl⟩ := childOf_bvar_of_kind kind found
      have other : index ≠ location := fun same => opened_unmarked well opened _ inErase (same ▸ found)
      rw [placeAt_ofMarker isMarker] at atLocation
      cases Option.some.inj atLocation
      have names : ∀ component ∈ components, ∀ held, nameOf component = some held →
          isVariable held = true ∧ ¬ insideLoc isLoc count components held := well.names
      obtain ⟨isVar, apart⟩ := names _ member held (by simp [nameOf, isMarker])
      have kept : rename (relocate location parent) held = held :=
        rename_relocate_variable isVar fun same => apart (by rw [same]; exact opened_inside opened below)
      rw [rename_apply]
      simp only [List.map_cons, List.map_nil, rename_bvar, relocate_location, relocate_other other, kept]
      exact readComponent_marker isMarker fuel _ _ _ _ _ _ elsewhere
  | none =>
      have renamedNone : childOf (rename (relocate location parent) component) = none := by
        rw [childOf_relocate well opened inErase, found]
      rw [readComponent_childless renamedNone fuel _ elsewhere [], readComponent_childless found fuel _ elsewhere [],
        relocate_moved well opened below member atLocation]
      have renamed := (decode_rename fuel (Equiv.swap location parent).injective).2.2 (.bvar location) component []
      rw [rename_bvar, Equiv.swap_apply_left, List.map_nil] at renamed
      rw [renamed]
      have unread := (decode_unread fuel).2.2 well (.bvar location) component [] member atLocation (by simp)
      refine (rename_congr _ fun index used => ?_).trans (rename_id _)
      have apart := unread index used
      exact Equiv.swap_apply_of_ne_of_ne (fun same => apart (by rw [same]; exact opened_inside opened below))
        (fun same => apart (by rw [same]; exact opened_parent_inside well opened below))

/-- **Away from the opened location and its parent, the relocated components sit where the components sit.** -/
theorem filter_placed_relocated (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) {part : List Pattern}
    (sub : part.Sublist components) {at' : Pattern} (notLocation : at' ≠ .bvar location)
    (notParent : at' ≠ .bvar parent) :
    (relocateOpened parent location name part).filter (placedAt at') = part.filter (placedAt at') := by
  have agree : ∀ component ∈ part.erase (openedMarker parent location name),
      placedAt at' (rename (relocate location parent) component) = placedAt at' component :=
    fun component member =>
      placedAt_relocate_other well opened below ((sub.erase _).subset member) notLocation notParent
  have openedAway : placedAt at' (openedMarker parent location name) = false := by
    unfold placedAt
    rw [placeAt_ofMarker opened_mem_markers]
    exact beq_false_of_ne fun same => notParent (Option.some.inj same).symm
  have notIn : openedMarker parent location name ∉ part.filter (placedAt at') := fun inFilter => by
    rw [(List.mem_filter.mp inFilter).2] at openedAway
    cases openedAway
  rw [filter_map_rename (keep := placedAt at') agree, ← List.erase_filter, List.erase_of_not_mem notIn]
  refine (List.map_congr_left fun component inFilter => ?_).trans (List.map_id _)
  obtain ⟨inPart, isPlaced⟩ := List.mem_filter.mp inFilter
  have notOpened : component ≠ openedMarker parent location name := fun same => notIn (same ▸ inFilter)
  have inErase := (List.mem_erase_of_ne notOpened).mpr (sub.subset inPart)
  refine relocate_fixed well opened below (sub.subset inPart) (fun atLocation => notLocation ?_)
    (opened_unmarked well opened component inErase)
  rw [placeAt_eq_of_placedAt isPlaced] at atLocation
  exact Option.some.inj atLocation

/-- **Away from the opened location and its parent, the relocated components elsewhere are the components elsewhere,
relocated.** -/
theorem filter_elsewhere_relocated (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) {part : List Pattern}
    (sub : part.Sublist components) {at' : Pattern} (notLocation : at' ≠ .bvar location)
    (notParent : at' ≠ .bvar parent) :
    (relocateOpened parent location name part).filter (fun component => !placedAt at' component) =
      relocateOpened parent location name (part.filter fun component => !placedAt at' component) := by
  have agree : ∀ component ∈ part.erase (openedMarker parent location name),
      (!placedAt at' (rename (relocate location parent) component)) = !placedAt at' component :=
    fun component member => by
      rw [placedAt_relocate_other well opened below ((sub.erase _).subset member) notLocation notParent]
  rw [filter_map_rename (keep := fun component => !placedAt at' component) agree, ← List.erase_filter]

/-- **At the parent, the relocated components are those at the parent and those at the opened location**, the opened
marker aside. -/
theorem filter_parent_relocated (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) {part : List Pattern}
    (sub : part.Sublist components) :
    (relocateOpened parent location name part).filter (placedAt (.bvar parent)) =
      ((part.erase (openedMarker parent location name)).filter fun component =>
        placedAt (.bvar parent) component || placedAt (.bvar location) component).map
        (rename (relocate location parent)) := by
  rw [List.filter_map]
  exact congrArg _ (List.filter_congr fun component member =>
    placedAt_relocate_parent well opened below ((sub.erase _).subset member))

/-- **Elsewhere than the parent, the relocated components are the components neither at the parent nor at the opened
location.** -/
theorem filter_parent_elsewhere_relocated (well : WellLocated isLoc place ⟨count, components⟩)
    (opened : openedMarker parent location name ∈ components) (below : location < count) {part : List Pattern}
    (sub : part.Sublist components) :
    (relocateOpened parent location name part).filter (fun component => !placedAt (.bvar parent) component) =
      (part.filter fun component => !placedAt (.bvar parent) component).filter
        fun component => !placedAt (.bvar location) component := by
  have openedAt : placedAt (.bvar parent) (openedMarker parent location name) = true := by
    simp [placedAt, placeAt_ofMarker opened_mem_markers]
  have notIn : openedMarker parent location name ∉ part.filter
      (fun component => !placedAt (.bvar location) component && !placedAt (.bvar parent) component) :=
    fun inFilter => by simp [openedAt] at inFilter
  rw [List.filter_map, List.filter_filter,
    List.filter_congr (q := fun component => !placedAt (.bvar location) component && !placedAt (.bvar parent) component)
      fun component member => by
        simp only [Function.comp_apply, placedAt_relocate_parent well opened below ((sub.erase _).subset member),
          Bool.not_or]
        exact Bool.and_comm _ _,
    ← List.erase_filter, List.erase_of_not_mem notIn]
  refine (List.map_congr_left fun component inFilter => ?_).trans (List.map_id _)
  obtain ⟨inPart, apart⟩ := List.mem_filter.mp inFilter
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at apart
  have notOpened : component ≠ openedMarker parent location name := by
    rintro rfl
    rw [openedAt] at apart
    cases apart.2
  have inErase := (List.mem_erase_of_ne notOpened).mpr (sub.subset inPart)
  refine relocate_fixed well opened below (sub.subset inPart) (fun atLocation => ?_)
    (opened_unmarked well opened component inErase)
  have isPlaced : placedAt (.bvar location) component = true := by simp [placedAt, atLocation]
  rw [isPlaced] at apart
  cases apart.1

/-- **At the parent, a part of the block holding the opened marker reads as the part relocated**, up to structural
equivalence, with fuel enough: the opened marker reads as the components at its location, which the relocated part
places at the parent. -/
theorem readPlaced_parent {bound : List TypeExpr} (well : WellLocated isLoc place ⟨count, components⟩)
    (members : Members locatedCalc locatedBlock free bound components)
    (opened : openedMarker parent location name ∈ components) (below : location < count) (fuel : Nat)
    {part : List Pattern} (sub : part.Sublist components) (inPart : openedMarker parent location name ∈ part)
    (enough : 3 * sizeList part + 2 ≤ fuel + 3) :
    ProcEquiv ambientCoreCalc ambientBlock free bound
      (Prenex.body ambientBlock (readPlaced (fuel + 3) (.bvar parent) part))
      (Prenex.body ambientBlock (readPlaced (fuel + 3) (.bvar parent) (relocateOpened parent location name part))) := by
  have different := (opened_parent well opened below).1
  have locationParent : (Pattern.bvar location) ≠ .bvar parent := fun same => different (Pattern.bvar.inj same).symm
  have names : ∀ component ∈ components, ∀ held, nameOf component = some held →
      isVariable held = true ∧ ¬ insideLoc isLoc count components held := well.names
  have nameVar : isVariable name = true := (names _ opened name (by simp [nameOf])).1
  have openedAt : placedAt (.bvar parent) (openedMarker parent location name) = true := by
    simp [placedAt, placeAt_ofMarker opened_mem_markers]
  have partMembers : Members locatedCalc locatedBlock free bound part :=
    fun component member => members component (sub.subset member)
  have filterMembers : ∀ (keep : Pattern → Bool) {list : List Pattern},
      Members locatedCalc locatedBlock free bound list →
      Members locatedCalc locatedBlock free bound (list.filter keep) :=
    fun _ _ listMembers component member => listMembers component (List.mem_filter.mp member).1
  have elsewhereMembers := filterMembers (fun component => !placedAt (.bvar parent) component) partMembers
  have restMembers := filterMembers (fun component => !placedAt (.bvar location) component) elsewhereMembers
  have eraseMembers : Members locatedCalc locatedBlock free bound (part.erase (openedMarker parent location name)) :=
    fun component member => partMembers component (List.mem_of_mem_erase member)
  -- the opened marker brought to the front of the components at the parent
  have perm : (part.filter (placedAt (.bvar parent))).Perm (openedMarker parent location name ::
      (part.erase (openedMarker parent location name)).filter (placedAt (.bvar parent))) := by
    have front := List.perm_cons_erase (List.mem_filter.mpr ⟨inPart, openedAt⟩)
    rwa [List.erase_filter] at front
  -- the opened marker reads as the components at its location
  have openedReads : readComponent (fuel + 2) (.bvar parent) (openedMarker parent location name)
      (part.filter fun component => !placedAt (.bvar parent) component) =
      Prenex.body ambientBlock ((part.filter (placedAt (.bvar location))).map fun component =>
        readComponent fuel (.bvar location) component
          ((part.filter fun component => !placedAt (.bvar parent) component).filter
            fun component => !placedAt (.bvar location) component)) := by
    rw [readComponent_opened (fuel + 1) _ nameVar, readPlaced_succ, filter_at_elsewhere locationParent]
  -- the other components at the parent read alike without the components at the opened location
  have atParent : ∀ component ∈ (part.erase (openedMarker parent location name)).filter (placedAt (.bvar parent)),
      readComponent (fuel + 2) (.bvar parent) component
          (part.filter fun component => !placedAt (.bvar parent) component) =
        readComponent (fuel + 2) (.bvar parent) (rename (relocate location parent) component)
          ((part.filter fun component => !placedAt (.bvar parent) component).filter
            fun component => !placedAt (.bvar location) component) := by
    intro component inFilter
    obtain ⟨inPartErase, isPlaced⟩ := List.mem_filter.mp inFilter
    have inErase := (sub.erase _).subset inPartErase
    have sits := placeAt_eq_of_placedAt isPlaced
    rw [relocate_fixed well opened below (List.mem_of_mem_erase inErase)
      (by rw [sits]; exact fun same => different (Pattern.bvar.inj (Option.some.inj same)))
      (opened_unmarked well opened component inErase)]
    refine readComponent_congr fun child isChild => readPlaced_reach_congr _ fun at' reached => ?_
    have childOther : child ≠ .bvar location := fun same =>
      opened_unmarked well opened component inErase (by rw [isChild, same])
    have unmarked : ∀ other ∈ part.filter (fun component => !placedAt (.bvar parent) component),
        childOf other ≠ some (.bvar location) := by
      intro other inElsewhere
      obtain ⟨otherInPart, notAtParent⟩ := List.mem_filter.mp inElsewhere
      have notOpened : other ≠ openedMarker parent location name := by
        rintro rfl
        simp [openedAt] at notAtParent
      exact opened_unmarked well opened other ((List.mem_erase_of_ne notOpened).mpr (sub.subset otherInPart))
    have atOther : at' ≠ .bvar location := fun same =>
      not_reaches_unmarked unmarked childOther (by rw [← same]; exact reached)
    exact (filter_at_elsewhere atOther _).symm
  -- the components at the opened location read at the parent once relocated, with fuel enough
  have atLocation : ∀ component ∈ part.filter (placedAt (.bvar location)),
      readComponent fuel (.bvar location) component
          ((part.filter fun component => !placedAt (.bvar parent) component).filter
            fun component => !placedAt (.bvar location) component) =
        readComponent (fuel + 2) (.bvar parent) (rename (relocate location parent) component)
          ((part.filter fun component => !placedAt (.bvar parent) component).filter
            fun component => !placedAt (.bvar location) component) := by
    intro component inFilter
    obtain ⟨inPartLocation, isPlaced⟩ := List.mem_filter.mp inFilter
    have sits := placeAt_eq_of_placedAt isPlaced
    have notOpened : component ≠ openedMarker parent location name := by
      rintro rfl
      rw [placeAt_ofMarker opened_mem_markers] at sits
      exact different (Pattern.bvar.inj (Option.some.inj sits))
    have inErase := (List.mem_erase_of_ne notOpened).mpr (sub.subset inPartLocation)
    rw [readComponent_relocated well opened below inErase sits]
    have inElsewhere : component ∈ (part.filter fun component => !placedAt (.bvar parent) component).filter
        (placedAt (.bvar location)) := by
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inPartLocation, ?_⟩, isPlaced⟩
      simp [placedAt_other isPlaced locationParent.symm]
    have restWeight := size_add_elsewhere inElsewhere
    have openedWeight := size_add_elsewhere (List.mem_filter.mpr ⟨inPart, openedAt⟩)
    have openedSize := size_pos (openedMarker parent location name)
    have heavy : 3 * (size component + sizeList
        ((part.filter fun component => !placedAt (.bvar parent) component).filter
          fun component => !placedAt (.bvar location) component)) + 1 ≤ fuel := by omega
    rw [(decode_settle fuel).2.2 _ _ _ heavy, (decode_settle (fuel + 1)).2.2 _ _ _ (by omega)]
  have cMembers := readComponents_members fuel (.bvar location)
    (filterMembers (placedAt (.bvar location)) partMembers) restMembers
  have aMembers := readComponents_members (fuel + 2) (.bvar parent)
    (filterMembers (placedAt (.bvar parent)) eraseMembers) elsewhereMembers
  have atMembers := readComponents_members (fuel + 2) (.bvar parent)
    (filterMembers (placedAt (.bvar parent)) partMembers) elsewhereMembers
  -- the components at the location are the other components there, the opened marker sitting at the parent
  have locationSame : (part.erase (openedMarker parent location name)).filter (placedAt (.bvar location)) =
      part.filter (placedAt (.bvar location)) := by
    rw [← List.erase_filter, List.erase_of_not_mem]
    intro inFilter
    have atLoc := (List.mem_filter.mp inFilter).2
    rw [placedAt_other openedAt locationParent] at atLoc
    cases atLoc
  have split := filter_or_perm (list := part.erase (openedMarker parent location name))
    (first := placedAt (.bvar parent)) (second := placedAt (.bvar location))
    fun component _ isPlaced => placedAt_other isPlaced locationParent
  rw [locationSame] at split
  rw [readPlaced_succ (fuel + 2), readPlaced_succ (fuel + 2), filter_parent_relocated well opened below sub,
    filter_parent_elsewhere_relocated well opened below sub, List.map_map]
  refine .trans _ _ _ (body_perm_equivalent atMembers (perm.map _)) ?_
  rw [List.map_cons, openedReads]
  refine .trans _ _ _ (body_cons_body cMembers aMembers) (body_perm_equivalent (cMembers.append aMembers) ?_)
  rw [List.map_congr_left atLocation, List.map_congr_left atParent, ← List.map_append]
  exact (List.perm_append_comm.trans split.symm).map _

/-- **At any place but the opened location, a part of the block holding the opened marker reads as the part
relocated**, up to structural equivalence, with fuel enough. -/
theorem readPlaced_relocated {bound : List TypeExpr} (well : WellLocated isLoc place ⟨count, components⟩)
    (members : Members locatedCalc locatedBlock free bound components)
    (opened : openedMarker parent location name ∈ components) (below : location < count) :
    ∀ (fuel : Nat) (at' : Pattern) (part : List Pattern), part.Sublist components →
      openedMarker parent location name ∈ part → at' ≠ .bvar location → 3 * sizeList part + 2 ≤ fuel →
      ProcEquiv ambientCoreCalc ambientBlock free bound (Prenex.body ambientBlock (readPlaced fuel at' part))
        (Prenex.body ambientBlock (readPlaced fuel at' (relocateOpened parent location name part)))
  | 0, _, _, _, _, _, enough => by omega
  | 1, _, _, _, _, _, enough => by omega
  | fuel + 2, at', part, sub, inPart, notLocation, enough => by
      have openedSize := size_pos (openedMarker parent location name)
      have openedWeight := size_le_sizeList inPart
      by_cases isParent : at' = .bvar parent
      · subst isParent
        obtain ⟨smaller, rfl⟩ : ∃ smaller, fuel = smaller + 1 := ⟨fuel - 1, by omega⟩
        exact readPlaced_parent well members opened below smaller sub inPart enough
      · have partMembers : Members locatedCalc locatedBlock free bound part :=
          fun component member => members component (sub.subset member)
        have openedAway : placedAt at' (openedMarker parent location name) = false := by
          unfold placedAt
          rw [placeAt_ofMarker opened_mem_markers]
          exact beq_false_of_ne fun same => isParent (Option.some.inj same).symm
        rw [readPlaced_succ (fuel + 1), readPlaced_succ (fuel + 1),
          filter_placed_relocated well opened below sub notLocation isParent,
          filter_elsewhere_relocated well opened below sub notLocation isParent]
        refine body_congr (readComponents_members _ _ (fun component member => partMembers component
            (List.mem_filter.mp member).1) fun component member => partMembers component (List.mem_filter.mp member).1)
          (forall₂_map_map fun component inFilter => ?_)
        obtain ⟨inPartComponent, isPlaced⟩ := List.mem_filter.mp inFilter
        refine readComponent_equivalent (partMembers component inPartComponent) fun child isChild => ?_
        have notOpened : component ≠ openedMarker parent location name := by
          rintro rfl
          rw [openedAway] at isPlaced
          cases isPlaced
        have inErase := (List.mem_erase_of_ne notOpened).mpr (sub.subset inPartComponent)
        have childOther : child ≠ .bvar location := fun same =>
          opened_unmarked well opened component inErase (by rw [isChild, same])
        have weight := size_add_elsewhere inFilter
        have componentSize := size_pos component
        exact readPlaced_relocated well members opened below fuel child
          (part.filter fun component => !placedAt at' component) (List.filter_sublist.trans sub)
          (List.mem_filter.mpr ⟨inPart, by simp [openedAway]⟩) childOther (by omega)

end Opened

/-! ## An opened location reads back as its place -/

/-- **An opened location reads back as its place.** Take a well-located block of typed object components holding an
opened marker `LOpened p ℓ n` whose location `ℓ` is one of the block's restrictions; remove the marker and rename `ℓ`
to `p` in every other component. The result is a well-located block at the same place, typed in the same context,
made of object terms, and from some fuel on it reads back to a process structurally equivalent to the block's
reading. -/
theorem decode_opened {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
    {bound : List TypeExpr} (well : WellLocated isLoc place ⟨count, components⟩)
    (members : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) components)
    (objects : ∀ component ∈ components, isObjectPattern component = true)
    {parent location : Nat} {name : Pattern} (below : location < count)
    (opened : Pattern.apply "LOpened" [.bvar parent, .bvar location, name] ∈ components) :
    let relocated : Prenex := ⟨count, (components.erase (.apply "LOpened" [.bvar parent, .bvar location, name])).map
      (rename fun index => if index = location then parent else index)⟩
    WellLocated isLoc place relocated ∧
      Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) relocated.components ∧
      (∀ component ∈ relocated.components, isObjectPattern component = true) ∧
      ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock free bound
        (Prenex.toPattern ambientBlock (decodeForm fuel place ⟨count, components⟩))
        (Prenex.toPattern ambientBlock (decodeForm fuel place relocated)) := by
  refine ⟨relocated_well well opened below, relocated_members members opened, fun component member => ?_,
    3 * sizeList components + 3, fun fuel enough => ?_⟩
  · obtain ⟨original, inErase, rfl⟩ := List.mem_map.mp member
    rw [isObjectPattern_rename]
    exact objects original (List.mem_of_mem_erase inErase)
  · obtain ⟨smaller, rfl⟩ : ∃ smaller, fuel = smaller + 1 := ⟨fuel - 1, by omega⟩
    exact restricts_congr count (readPlaced_relocated well members opened below smaller (liftBVars 0 count place)
      components (List.Sublist.refl _) opened (fun same => by have := (liftBVars_eq_bvar same).1; omega) (by omega))

#print axioms decode_opened

end Mettapedia.Languages.ProcessCalculi.Ambient.Decoding
