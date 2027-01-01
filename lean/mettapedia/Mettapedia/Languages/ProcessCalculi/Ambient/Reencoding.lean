module

public import Mettapedia.Languages.ProcessCalculi.Ambient.ReadRoot
public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingCanonForm
public import Mettapedia.Languages.ProcessCalculi.Ambient.Plain

/-!
# A plain well-located block is the located form of its presentation

A plain well-located block at the root (no opened marker, no replication) is equivalent, in the located calculus, to
the located form of its presentation (`located_presentBlock`), so the presentation's root canonical block is the
block's canonical block (`rootForm_presentBlock`).

The located form of a block's read-back is the block's restrictions around the located forms of its readings at the
block's place (`encode_restricts`, `encode_body`). Each reading gives back its component (`component_reencodes`): an
input, an output, a capability and a prefix by a capability term are read and located again around their own blocks,
read and located again; an ambient is located as a fresh restriction around its marker and the located form of its
content, and that restriction is the block's restriction of its location, pushed onto the only component using it
(`restricts_push`). The located form of the content is in turn the components placed in the ambient, so the readings
at a place give back every component reached from it (`placed_reencodes`, up to order by `reached_perm`), and at the
block's place every component of the block (`form_reencodes`). With fuel enough both hold (`reencodes`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Steps

open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc capType)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVars_zero)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn liftIndex freeIn_bvar freeIn_apply freeIn_lambda freeIn_collection)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Block Prenex ProcEquiv Members BlockSignature rename dropIndex
  shiftAbove size sizeList rename_comp rename_congr rename_id rename_bvar rename_apply rename_lambda rename_collection
  rename_body rename_typed liftBVars_eq_rename freeIn_rename lift_drop drop_typed restricts_typed body_typed bag_typed
  restrict_typed restrict_fill bag_fill bag_body_equivalent body_pair_equivalent body_perm_equivalent restricts_congr
  restricts_add liftBVars_restricts garbage_equivalent extrusion_equivalent block_reorder_equivalent orders_reorders
  orders_complete liftIndex_zero liftIndex_succ liftBVars_zero_add)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedRepBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (NameContext nameType procType encode located encode_nu
  encode_zero encode_bag encode_rename rename_encode)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (shiftName_eq)

/-! ## Moving one restriction of a block -/

section Blocks

variable {language : LanguageDef.Source} {block : Block} [laws : BlockSignature language block]

omit laws in
/-- A body uses what one of its members uses. -/
theorem freeIn_body_iff {elements : List Pattern} {index : Nat} :
    FreeIn index (Prenex.body block elements) ↔ ∃ element ∈ elements, FreeIn index element := by
  match elements with
  | [] => simp [Prenex.body, freeIn_apply]
  | [_] => simp [Prenex.body]
  | _ :: _ :: _ => simp only [Prenex.body, freeIn_collection]

omit laws in
/-- A block's names around one of them. -/
theorem replicate_around {count position : Nat} (inside : position < count) (sort : TypeExpr)
    (bound : List TypeExpr) :
    List.replicate count sort ++ bound =
      List.replicate position sort ++ sort :: (List.replicate (count - 1 - position) sort ++ bound) := by
  obtain ⟨rest, rfl⟩ : ∃ rest, count = position + 1 + rest := ⟨count - position - 1, by omega⟩
  rw [show position + 1 + rest - 1 - position = rest by omega, List.replicate_add, List.replicate_add]
  simp [List.append_assoc]

omit laws in
/-- A block's names without one of them. -/
theorem replicate_without {count position : Nat} (inside : position < count) (sort : TypeExpr)
    (bound : List TypeExpr) :
    List.replicate position sort ++ (List.replicate (count - 1 - position) sort ++ bound) =
      List.replicate (count - 1) sort ++ bound := by
  rw [← List.append_assoc, ← List.replicate_add, show position + (count - 1 - position) = count - 1 by omega]

omit laws in
/-- Members not using one of the block's names, without it. -/
theorem drop_members {free : FreeTypeContext} {bound : List TypeExpr} {count position : Nat} {elements : List Pattern}
    (inside : position < count)
    (members : Members language block free (List.replicate count (.base block.name) ++ bound) elements)
    (apart : ∀ element ∈ elements, ¬ FreeIn position element) :
    Members language block free (List.replicate (count - 1) (.base block.name) ++ bound)
      (elements.map (rename (dropIndex position))) := by
  intro element member
  obtain ⟨original, inElements, rfl⟩ := List.mem_map.mp member
  have typed := members original inElements
  rw [replicate_around inside] at typed
  have dropped := drop_typed (inner := List.replicate position (.base block.name)) typed
    (by simpa using apart original inElements)
  rw [List.length_replicate, replicate_without inside] at dropped
  exact dropped

/-- **An unused restriction of a block drops**, wherever it sits among the block's restrictions. -/
theorem restricts_drop {free : FreeTypeContext} {bound : List TypeExpr} {count position : Nat} {body : Pattern}
    (inside : position < count)
    (typed : HasType language free (List.replicate count (.base block.name) ++ bound) body (.base block.proc))
    (unused : ¬ FreeIn position body) :
    ProcEquiv language block free bound (Prenex.restricts block count body)
      (Prenex.restricts block (count - 1) (rename (dropIndex position) body)) := by
  obtain ⟨outer, rfl⟩ : ∃ outer, count = outer + (position + 1) := ⟨count - (position + 1), by omega⟩
  rw [replicate_around inside] at typed
  have dropped := drop_typed (inner := List.replicate position (.base block.name)) typed (by simpa using unused)
  rw [List.length_replicate, show outer + (position + 1) - 1 - position = outer by omega] at dropped
  have inner : Prenex.restricts block (position + 1) body = .apply block.restrict
      [.lambda none (liftBVars 0 1 (Prenex.restricts block position (rename (dropIndex position) body)))] := by
    rw [Prenex.restricts_succ, liftBVars_restricts, Nat.zero_add, lift_drop unused]
  rw [← restricts_add outer (position + 1) body, inner, show outer + (position + 1) - 1 = outer + position by omega,
    ← restricts_add outer position]
  exact restricts_congr outer (garbage_equivalent (restricts_typed position dropped))

/-- `innermost position` moves restriction `position` of a block innermost, the ones inside it out by one. -/
def innermost (position index : Nat) : Nat :=
  if index < position then index + 1 else if index = position then 0 else index

omit laws in
theorem innermost_injective (position : Nat) : Function.Injective (innermost position) := by
  intro first second same
  simp only [innermost] at same
  split_ifs at same <;> omega

omit laws in
theorem innermost_perm {count position : Nat} (inside : position < count) :
    ((List.range count).map (innermost position)).Perm (List.range count) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.map (innermost_injective position)) List.nodup_range).mpr ?_
  intro index
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨original, below, rfl⟩
    simp only [innermost]
    split_ifs <;> omega
  · intro below
    by_cases zero : index = 0
    · exact ⟨position, inside, by simp [innermost, zero]⟩
    by_cases low : index ≤ position
    · exact ⟨index - 1, by omega, by simp only [innermost]; split_ifs <;> omega⟩
    · exact ⟨index, below, by simp only [innermost]; split_ifs <;> omega⟩

/-- **A restriction of a block moves innermost.** -/
theorem restricts_innermost {free : FreeTypeContext} {bound : List TypeExpr} {count position : Nat} {body : Pattern}
    (inside : position < count)
    (typed : HasType language free (List.replicate count (.base block.name) ++ bound) body (.base block.proc)) :
    HasType language free (List.replicate count (.base block.name) ++ bound) (rename (innermost position) body)
        (.base block.proc) ∧
      ProcEquiv language block free bound (Prenex.restricts block count body)
        (Prenex.restricts block count (rename (innermost position) body)) := by
  have reorders := orders_reorders (List.range count) _ (orders_complete _ _ (innermost_perm inside))
  obtain ⟨moved, equivalent⟩ := block_reorder_equivalent reorders (components := [body]) (fun element member => by
    rw [List.mem_singleton.mp member]; exact typed)
  have same : Prenex.permute count ((List.range count).map (innermost position)) = innermost position := by
    funext index
    simp only [Prenex.permute]
    split_ifs with below
    · simp [List.getD_eq_getElem?_getD, below]
    · simp only [innermost]
      split_ifs <;> omega
  rw [same] at moved equivalent
  exact ⟨moved _ List.mem_cons_self, by simpa [Prenex.toPattern, Prenex.body] using equivalent⟩

/-- `bindAt position` reads restriction `position` of a block as one binder inside it, the others past it. -/
def bindAt (position index : Nat) : Nat := if index = position then 0 else index + 1

omit laws in
theorem liftIndex_drop_bindAt (position : Nat) :
    liftIndex 1 (dropIndex position) ∘ bindAt position = innermost position := by
  funext index
  simp only [Function.comp, bindAt, innermost, liftIndex, dropIndex]
  split_ifs <;> omega

omit laws in
/-- A member not using a restriction, moved innermost: the member without it, lifted past it. -/
theorem rename_innermost_apart {position : Nat} {pattern : Pattern} (apart : ¬ FreeIn position pattern) :
    rename (innermost position) pattern = liftBVars 0 1 (rename (dropIndex position) pattern) := by
  rw [liftBVars_eq_rename, rename_comp]
  refine rename_congr _ fun index used => ?_
  have different : index ≠ position := fun same => apart (same ▸ used)
  simp only [Function.comp, innermost, shiftAbove, dropIndex]
  split_ifs <;> omega

/-- A body's last member changed by an equivalence. -/
theorem body_fill_last {free : FreeTypeContext} {bound : List TypeExpr} {others : List Pattern} {first second : Pattern}
    (othersMembers : Members language block free bound others)
    (firstTyped : HasType language free bound first (.base block.proc))
    (equivalent : ProcEquiv language block free bound first second) :
    ProcEquiv language block free bound (Prenex.body block (others ++ [first]))
      (Prenex.body block (others ++ [second])) := by
  have secondTyped := (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.SortedEquiv.typed_iff equivalent).mp firstTyped
  have firstMembers : Members language block free bound (others ++ [first]) :=
    othersMembers.append (Members.cons firstTyped Members.nil)
  have secondMembers : Members language block free bound (others ++ [second]) :=
    othersMembers.append (Members.cons secondTyped Members.nil)
  exact .trans _ _ _ (.symm _ _ (bag_body_equivalent firstMembers))
    (.trans _ _ _ (bag_fill (rest := none) othersMembers Members.nil equivalent) (bag_body_equivalent secondMembers))

/-- **A body inside a body's last member spreads into it.** -/
theorem body_flatten {free : FreeTypeContext} {bound : List TypeExpr} {others elements : List Pattern}
    (othersMembers : Members language block free bound others)
    (elementsMembers : Members language block free bound elements) :
    ProcEquiv language block free bound (Prenex.body block (others ++ [Prenex.body block elements]))
      (Prenex.body block (others ++ elements)) := by
  have single : Members language block free bound [Prenex.body block elements] :=
    Members.cons (body_typed elementsMembers) Members.nil
  exact .trans _ _ _ (.symm _ _ (body_pair_equivalent othersMembers single))
    (body_pair_equivalent othersMembers elementsMembers)

/-- A member beside a body is the body with the member first. -/
theorem pair_body_equivalent {free : FreeTypeContext} {bound : List TypeExpr} {head : Pattern} {elements : List Pattern}
    (headTyped : HasType language free bound head (.base block.proc))
    (elementsMembers : Members language block free bound elements) :
    ProcEquiv language block free bound (.collection .hashBag [head, Prenex.body block elements] none)
      (Prenex.body block (head :: elements)) :=
  body_pair_equivalent (first := [head]) (Members.cons headTyped Members.nil) elementsMembers

/-- **A restriction of a block is pushed onto the only member using it**: the block over the others beside the
restriction around that member, read with the restriction as its binder, is the block over the others and the member. -/
theorem restricts_push {free : FreeTypeContext} {bound : List TypeExpr} {count position : Nat}
    {others : List Pattern} {process : Pattern} (inside : position < count)
    (othersMembers : Members language block free (List.replicate count (.base block.name) ++ bound) others)
    (processTyped : HasType language free (List.replicate count (.base block.name) ++ bound) process (.base block.proc))
    (apart : ∀ other ∈ others, ¬ FreeIn position other) :
    ProcEquiv language block free bound
      (Prenex.restricts block count (Prenex.body block
        (others ++ [.apply block.restrict [.lambda none (rename (bindAt position) process)]])))
      (Prenex.restricts block count (Prenex.body block (others ++ [process]))) := by
  set lowered := others.map (rename (dropIndex position)) with loweredIs
  set moved := rename (innermost position) process with movedIs
  have loweredMembers := drop_members inside othersMembers apart
  have names : List.replicate count (TypeExpr.base block.name) ++ bound =
      .base block.name :: (List.replicate (count - 1) (.base block.name) ++ bound) := by
    obtain ⟨rest, rfl⟩ : ∃ rest, count = rest + 1 := ⟨count - 1, by omega⟩
    simp [List.replicate_succ]
  -- the left side: the pushed restriction is unused in the block, and drops
  have boundTyped : HasType language free (.base block.name :: (List.replicate count (.base block.name) ++ bound))
      (rename (bindAt position) process) (.base block.proc) := by
    refine rename_typed processTyped fun index sort found => ?_
    simp only [bindAt]
    split_ifs with same
    · subst same
      rw [List.getElem?_append_left (by simpa using inside), List.getElem?_replicate_of_lt inside] at found
      simpa using found
    · simpa using found
  have leftTyped : HasType language free (List.replicate count (.base block.name) ++ bound)
      (Prenex.body block (others ++ [.apply block.restrict [.lambda none (rename (bindAt position) process)]]))
      (.base block.proc) := body_typed (othersMembers.append (Members.cons (restrict_typed boundTyped) Members.nil))
  have leftUnused : ¬ FreeIn position
      (Prenex.body block (others ++ [.apply block.restrict [.lambda none (rename (bindAt position) process)]])) := by
    rw [freeIn_body_iff]
    rintro ⟨element, member, used⟩
    rcases List.mem_append.mp member with inOthers | isPushed
    · exact apart element inOthers used
    · rw [List.mem_singleton.mp isPushed, freeIn_apply] at used
      obtain ⟨argument, inArguments, usedArgument⟩ := used
      rw [List.mem_singleton.mp inArguments, freeIn_lambda, freeIn_rename] at usedArgument
      obtain ⟨original, -, moves⟩ := usedArgument
      simp only [bindAt] at moves
      split_ifs at moves
      omega
  have left := restricts_drop inside leftTyped leftUnused
  have leftIs : rename (dropIndex position)
      (Prenex.body block (others ++ [.apply block.restrict [.lambda none (rename (bindAt position) process)]])) =
      Prenex.body block (lowered ++ [.apply block.restrict [.lambda none moved]]) := by
    rw [rename_body, List.map_append, List.map_singleton, rename_apply, List.map_singleton, rename_lambda, rename_comp,
      liftIndex_drop_bindAt]
  rw [leftIs] at left
  -- the right side: the restriction moves innermost, and narrows onto the member
  have movedTyped := (restricts_innermost (bound := bound) inside processTyped).1
  rw [names] at movedTyped
  have right := (restricts_innermost inside
    (body_typed (othersMembers.append (Members.cons processTyped Members.nil)))).2
  have rightIs : rename (innermost position) (Prenex.body block (others ++ [process])) =
      Prenex.body block (lowered.map (liftBVars 0 1) ++ [moved]) := by
    rw [rename_body, List.map_append, List.map_singleton, loweredIs, List.map_map]
    congr 2
    exact List.map_congr_left fun other member => rename_innermost_apart (apart other member)
  rw [rightIs] at right
  have liftedMembers : Members language block free (.base block.name :: (List.replicate (count - 1)
      (.base block.name) ++ bound)) (lowered.map (liftBVars 0 1)) := by
    have lifted := loweredMembers.lift [TypeExpr.base block.name]
    simpa only [List.singleton_append, List.length_singleton] using lifted
  have insideMembers : Members language block free (.base block.name :: (List.replicate (count - 1)
      (.base block.name) ++ bound)) (lowered.map (liftBVars 0 1) ++ [moved]) :=
    liftedMembers.append (Members.cons movedTyped Members.nil)
  have outsideMembers : Members language block free (List.replicate (count - 1) (.base block.name) ++ bound)
      (.apply block.restrict [.lambda none moved] :: lowered) :=
    Members.cons (restrict_typed movedTyped) loweredMembers
  have narrowed : ProcEquiv language block free (List.replicate (count - 1) (.base block.name) ++ bound)
      (.apply block.restrict [.lambda none (Prenex.body block (lowered.map (liftBVars 0 1) ++ [moved]))])
      (Prenex.body block (lowered ++ [.apply block.restrict [.lambda none moved]])) := by
    have toBag := restrict_fill (.trans _ _ _ (body_perm_equivalent insideMembers (List.perm_append_singleton _ _))
      (.symm _ _ (bag_body_equivalent (Members.cons movedTyped liftedMembers))))
    have extruded := extrusion_equivalent movedTyped loweredMembers
    exact .trans _ _ _ toBag (.trans _ _ _ (.symm _ _ extruded) (.trans _ _ _ (bag_body_equivalent outsideMembers)
      (body_perm_equivalent outsideMembers (List.perm_append_singleton _ _).symm)))
  have whole : Prenex.restricts block count (Prenex.body block (lowered.map (liftBVars 0 1) ++ [moved])) =
      Prenex.restricts block (count - 1)
        (.apply block.restrict [.lambda none (Prenex.body block (lowered.map (liftBVars 0 1) ++ [moved]))]) := by
    rw [show Pattern.apply block.restrict [.lambda none (Prenex.body block (lowered.map (liftBVars 0 1) ++ [moved]))] =
        Prenex.restricts block 1 (Prenex.body block (lowered.map (liftBVars 0 1) ++ [moved])) from rfl,
      restricts_add, show count - 1 + 1 = count by omega]
  rw [whole] at right
  exact .trans _ _ _ left (.symm _ _ (.trans _ _ _ right (restricts_congr (count - 1) narrowed)))

end Blocks

/-! ## Located forms of read-backs -/

/-- **The located form of restrictions** is the located restrictions around the located form of their body, read
under them. -/
theorem encode_restricts : ∀ (count : Nat) (relabel : Nat → Nat) (here body : Pattern),
    encode relabel here (Prenex.restricts ambientBlock count body) =
      Prenex.restricts locatedBlock count (encode (liftIndex count relabel) (liftBVars 0 count here) body)
  | 0, relabel, here, body => by simp [Prenex.restricts, liftIndex_zero, liftBVars_zero]
  | count + 1, relabel, here, body => by
      rw [Prenex.restricts_succ, Prenex.restricts_succ]
      show encode relabel here (.apply "ANu" [.lambda none (Prenex.restricts ambientBlock count body)]) = _
      rw [encode_nu, encode_restricts count, liftIndex_succ, shiftName_eq, liftBVars_zero_add]

/-- **The located form of a body** is the body of the located forms of its members. -/
theorem encode_body (relabel : Nat → Nat) (here : Pattern) :
    ∀ elements : List Pattern, encode relabel here (Prenex.body ambientBlock elements) =
      Prenex.body locatedBlock (elements.map (encode relabel here))
  | [] => encode_zero relabel here
  | [_] => rfl
  | first :: second :: rest => encode_bag relabel here (first :: second :: rest) none

/-- **Renamings that differ only at a variable the process does not use** give one located form. -/
theorem encode_congr_apart {relabel relabel' : Nat → Nat} {here pattern : Pattern} {index : Nat}
    (unused : ¬ FreeIn index pattern) (agree : ∀ other, other ≠ index → relabel other = relabel' other) :
    encode relabel here pattern = encode relabel' here pattern := by
  have lifted := lift_drop unused
  rw [liftBVars_eq_rename] at lifted
  rw [← lifted, encode_rename _ (Nat.lt_succ_self _) relabel (shiftAbove index 1) here,
    encode_rename _ (Nat.lt_succ_self _) relabel' (shiftAbove index 1) here]
  congr 1
  funext other
  simp only [Function.comp, shiftAbove]
  apply agree
  split_ifs <;> omega

/-- **A located form uses only what the process and its location use.** -/
theorem freeIn_encode_id {here pattern : Pattern} {index : Nat} (used : FreeIn index (encode id here pattern)) :
    FreeIn index pattern ∨ FreeIn index here := by
  by_contra neither
  rw [not_or] at neither
  obtain ⟨notPattern, notHere⟩ := neither
  have liftedPattern := lift_drop notPattern
  have liftedHere := lift_drop notHere
  rw [liftBVars_eq_rename] at liftedPattern liftedHere
  have outside : encode id here pattern = rename (shiftAbove index 1)
      (encode id (rename (dropIndex index) here) (rename (dropIndex index) pattern)) := by
    rw [rename_encode _ (Nat.lt_succ_self _), liftedHere]
    conv_lhs => rw [← liftedPattern]
    rw [encode_rename _ (Nat.lt_succ_self _) id (shiftAbove index 1) here]
    rfl
  rw [outside, freeIn_rename] at used
  obtain ⟨original, -, moved⟩ := used
  simp only [shiftAbove] at moved
  split_ifs at moved <;> omega

/-- **An ambient at a place, located**, is a fresh restriction around its marker beside the located form of its
content at the new location: the marker and the content located at a restriction they alone use, read with that
restriction as the binder. -/
theorem encode_amb_bindAt {place name content : Pattern} {position : Nat}
    (placeApart : ¬ FreeIn position place) (nameApart : ¬ FreeIn position name)
    (contentApart : ¬ FreeIn position content) :
    encode id place (.apply "AAmb" [name, content]) =
      .apply "LNu" [.lambda none (rename (bindAt position) (.collection .hashBag
        [.apply "LAmb" [place, .bvar position, name], encode id (.bvar position) content] none))] := by
  have atZero : bindAt position position = 0 := by simp [bindAt]
  have shifted : ∀ pattern, ¬ FreeIn position pattern → rename Nat.succ pattern = rename (bindAt position) pattern :=
    fun pattern apart => rename_congr _ fun index used => by
      have different : index ≠ position := fun same => apart (same ▸ used)
      simp [bindAt, different]
  have contentSame : encode Nat.succ (.bvar 0) content = encode (bindAt position) (.bvar 0) content :=
    encode_congr_apart contentApart fun other different => by simp [bindAt, different]
  rw [Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_amb, Function.comp_id, rename_collection]
  simp only [List.map_cons, List.map_nil, rename_apply, rename_bvar, atZero]
  rw [rename_encode _ (Nat.lt_succ_self _), Function.comp_id, rename_bvar, atZero,
    Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.shiftName, shifted place placeApart,
    shifted name nameApart, contentSame]

/-! ## Lists of components -/

/-- Filtering by either of two tests no element passes both of is filtering by each in turn. -/
theorem filter_or_perm {α : Type} {first second : α → Bool} :
    ∀ {list : List α}, (∀ x ∈ list, ¬ (first x = true ∧ second x = true)) →
      (list.filter fun x => first x || second x).Perm (list.filter first ++ list.filter second)
  | [], _ => by simp
  | x :: rest, apart => by
      have recurse := filter_or_perm (list := rest) fun y member => apart y (List.mem_cons_of_mem _ member)
      cases firstX : first x <;> cases secondX : second x
      · simpa [List.filter_cons, firstX, secondX] using recurse
      · simp only [List.filter_cons, firstX, secondX, Bool.false_or, ite_true, Bool.false_eq_true, ite_false]
        exact (recurse.cons x).trans List.perm_middle.symm
      · simp only [List.filter_cons, firstX, secondX, Bool.or_false, ite_true, Bool.false_eq_true, ite_false,
          List.cons_append]
        exact recurse.cons x
      · exact absurd ⟨firstX, secondX⟩ (apart x List.mem_cons_self)

/-- Filtering by any of keyed tests no element passes for two keys is filtering by each key in turn. -/
theorem filter_any_perm {α β : Type} {list : List α} {keyed : β → α → Bool} :
    ∀ {keys : List β}, keys.Pairwise (fun key key' => ∀ x ∈ list, ¬ (keyed key x = true ∧ keyed key' x = true)) →
      (list.filter fun x => keys.any fun key => keyed key x).Perm (keys.flatMap fun key => list.filter (keyed key))
  | [], _ => by simp
  | key :: rest, pairwise => by
      obtain ⟨headApart, restPairwise⟩ := List.pairwise_cons.mp pairwise
      have recurse := filter_any_perm restPairwise
      have apart : ∀ x ∈ list, ¬ (keyed key x = true ∧ (rest.any fun key' => keyed key' x) = true) := by
        rintro x member ⟨inHead, inRest⟩
        obtain ⟨key', member', inKey'⟩ := List.any_eq_true.mp inRest
        exact headApart key' member' x member ⟨inHead, inKey'⟩
      simp only [List.any_cons, List.flatMap_cons]
      exact (filter_or_perm apart).trans (recurse.append_left _)

/-- A list beside what its elements bring is, up to order, each element followed by what it brings. -/
theorem append_flatMap_perm {α : Type} (below : α → List α) :
    ∀ list : List α, (list ++ list.flatMap below).Perm (list.flatMap fun x => x :: below x)
  | [] => by simp
  | x :: rest => by
      simp only [List.cons_append, List.flatMap_cons]
      exact List.Perm.cons x ((List.perm_append_comm_assoc _ _ _).trans
        ((append_flatMap_perm below rest).append_left (below x)))

/-! ## The components reached from a place -/

open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (Reaches ReachesIn placeAt placedAt childOf reaches_unique
  WellLocated Marked insideLoc underName LocVariables ComponentKind markers capabilities inputs outputs nameOf
  messageOf isVariable isMessage eq_of_filter_length_le_one insideLoc_locVariables freeIn_messageVariables
  not_freeIn_fvar placeAt_ofMarker childOf_ofMarker placeAt_capability placeAt_cap placeAt_input placeAt_output
  not_marker_of_capability)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (decompose freeIn_decompose)

open Classical in
/-- Whether a component sits at a place reached from a place through the markers of a list. -/
noncomputable def reachedFrom (start : Pattern) (components : List Pattern) (component : Pattern) : Bool :=
  decide (∃ at', placeAt component = some at' ∧ Reaches components start at')

/-- A component is reached from a place when it sits at a place reached from it. -/
theorem reachedFrom_iff {start component : Pattern} {components : List Pattern} :
    reachedFrom start components component = true ↔
      ∃ at', placeAt component = some at' ∧ Reaches components start at' := by
  simp [reachedFrom]

/-- Whether a component sits at a place reached from the location a marker places its ambient at, among the
components placed elsewhere than a place. -/
noncomputable def reachedUnder (place : Pattern) (components : List Pattern) (marker component : Pattern) : Bool :=
  match childOf marker with
  | some child => reachedFrom child (components.filter fun other => !placedAt place other) component
  | none => false

/-- **The components inside the ambient a marker places**, at any depth, among those placed elsewhere than a place. -/
noncomputable def placedBelow (place : Pattern) (components : List Pattern) (marker : Pattern) : List Pattern :=
  (components.filter fun other => !placedAt place other).filter (reachedUnder place components marker)

/-- A component is reached under a marker when it sits at a place reached from the marker's location. -/
theorem reachedUnder_iff {place marker component : Pattern} {components : List Pattern} :
    reachedUnder place components marker component = true ↔ ∃ child, childOf marker = some child ∧
      ∃ at', placeAt component = some at' ∧
        Reaches (components.filter fun other => !placedAt place other) child at' := by
  unfold reachedUnder
  split
  · next child isChild => simp [reachedFrom_iff, isChild]
  · next isNone => simp [isNone]

/-- The components inside a marker's ambient: those reached from its location among the components elsewhere. -/
theorem placedBelow_marker {place marker child : Pattern} {components : List Pattern}
    (isChild : childOf marker = some child) :
    placedBelow place components marker = (components.filter fun other => !placedAt place other).filter
      (reachedFrom child (components.filter fun other => !placedAt place other)) := by
  unfold placedBelow
  refine List.filter_congr fun component _ => ?_
  unfold reachedUnder
  rw [isChild]

/-- A component placing no ambient has no components inside. -/
theorem placedBelow_none {place marker : Pattern} {components : List Pattern} (noChild : childOf marker = none) :
    placedBelow place components marker = [] := by
  unfold placedBelow
  refine List.filter_eq_nil_iff.mpr fun component _ => ?_
  unfold reachedUnder
  rw [noChild]
  simp

/-- Keys with distinct children are pairwise apart in their children. -/
theorem pairwise_children {keys : List Pattern}
    (unique : ∀ child, (keys.filter fun component => childOf component == some child).length ≤ 1) :
    keys.Pairwise fun first second => ∀ child, childOf first = some child → childOf second ≠ some child := by
  induction keys with
  | nil => exact .nil
  | cons key rest recurse =>
      refine List.pairwise_cons.mpr ⟨fun other member child keyChild otherChild => ?_,
        recurse fun child => le_trans ((List.sublist_cons_self key rest).filter _).length_le (unique child)⟩
      have long := unique child
      rw [List.filter_cons_of_pos (by simp [keyChild]), List.length_cons] at long
      have inFilter : other ∈ rest.filter fun component => childOf component == some child :=
        List.mem_filter.mpr ⟨member, by simp [otherChild]⟩
      have positive := List.length_pos_of_mem inFilter
      omega

/-- **The components reached from a place**, up to order: the components placed there, each followed by the
components inside the ambient it places. -/
theorem reached_perm {components : List Pattern}
    (unique : ∀ child, (components.filter fun component => childOf component == some child).length ≤ 1)
    {list : List Pattern} (sub : list.Sublist components) (place : Pattern) :
    (list.filter (reachedFrom place list)).Perm
      ((list.filter (placedAt place)).flatMap fun component => component :: placedBelow place list component) := by
  set here := list.filter (placedAt place) with hereIs
  have sameMarker : ∀ first ∈ components, ∀ second ∈ components, ∀ child, childOf first = some child →
      childOf second = some child → first = second :=
    fun first firstIn second secondIn child firstChild secondChild =>
      eq_of_filter_length_le_one (unique child) firstIn secondIn (by simp [firstChild]) (by simp [secondChild])
  have atPlace : (list.filter (reachedFrom place list)).filter (placedAt place) = here := by
    rw [List.filter_filter, hereIs]
    refine List.filter_congr fun component _ => ?_
    cases sits : placedAt place component with
    | false => simp
    | true =>
        simp only [Bool.true_and]
        exact reachedFrom_iff.mpr ⟨place, by simpa [placedAt] using sits, .here⟩
  have offPlace : (list.filter (reachedFrom place list)).filter (fun component => !placedAt place component) =
      (list.filter fun other => !placedAt place other).filter
        fun component => here.any fun marker => reachedUnder place list marker component := by
    rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr fun component _ => ?_
    cases sits : placedAt place component with
    | true => simp
    | false =>
        simp only [Bool.not_false, Bool.true_and, Bool.and_true]
        apply Bool.eq_iff_iff.mpr
        rw [reachedFrom_iff, List.any_eq_true]
        constructor
        · rintro ⟨at', placed, reached⟩
          cases reached with
          | here => simp [placedAt, placed] at sits
          | down member isPlaced isChild below =>
              exact ⟨_, List.mem_filter.mpr ⟨member, isPlaced⟩, reachedUnder_iff.mpr ⟨_, isChild, at', placed, below⟩⟩
        · rintro ⟨marker, inHere, under⟩
          obtain ⟨child, isChild, at', placed, below⟩ := reachedUnder_iff.mp under
          obtain ⟨member, isPlaced⟩ := List.mem_filter.mp inHere
          exact ⟨at', placed, .down member isPlaced isChild below⟩
  have hereUnique : ∀ child, (here.filter fun component => childOf component == some child).length ≤ 1 :=
    fun child => le_trans ((List.filter_sublist.trans sub).filter _).length_le (unique child)
  have pairwise : here.Pairwise fun marker marker' => ∀ component ∈ list.filter (fun other => !placedAt place other),
      ¬ (reachedUnder place list marker component = true ∧ reachedUnder place list marker' component = true) :=
    (pairwise_children hereUnique).imp_of_mem fun {marker marker'} inHere inHere' different => by
    intro component _ both
    obtain ⟨under, under'⟩ := both
    obtain ⟨child, isChild, at', placed, below⟩ := reachedUnder_iff.mp under
    obtain ⟨child', isChild', at'', placed', below'⟩ := reachedUnder_iff.mp under'
    rw [placed, Option.some.injEq] at placed'
    subst placed'
    obtain ⟨markerIn, markerPlaced⟩ := List.mem_filter.mp inHere
    obtain ⟨markerIn', markerPlaced'⟩ := List.mem_filter.mp inHere'
    obtain ⟨steps, belowIn⟩ := below.steps
    have same := reaches_unique sameMarker (fun other member => sub.subset member) steps belowIn below'
      ⟨marker, sub.subset markerIn, markerPlaced, isChild⟩ ⟨marker', sub.subset markerIn', markerPlaced', isChild'⟩
    exact different child isChild (same ▸ isChild')
  have split := List.filter_append_perm (placedAt place) (list.filter (reachedFrom place list))
  rw [atPlace, offPlace] at split
  exact split.symm.trans (((filter_any_perm pairwise).append_left here).trans (append_flatMap_perm _ here))

/-- **A place reached from a location is a location of the block.** -/
theorem reached_marked {count : Nat} {components list : List Pattern}
    (children : ∀ component ∈ components, ∀ child, childOf component = some child →
      ∃ index < count, child = .bvar index)
    (within : ∀ component ∈ list, component ∈ components) {start target : Pattern}
    (startMarked : ∃ marker ∈ components, childOf marker = some start) (reached : Reaches list start target) :
    ∃ index < count, target = .bvar index ∧ Marked components index := by
  by_cases same : start = target
  · subst same
    obtain ⟨marker, member, isChild⟩ := startMarked
    obtain ⟨index, below, rfl⟩ := children marker member _ isChild
    exact ⟨index, below, rfl, marker, member, isChild⟩
  · obtain ⟨marker, member, isChild⟩ := reached.last same
    obtain ⟨index, below, rfl⟩ := children marker (within marker member) _ isChild
    exact ⟨index, below, rfl, marker, within marker member, isChild⟩

/-- **A component uses a location of its block only as its place or as the location it places its ambient at**: names
and messages are no locations, and the blocks inside a component use from outside only its place among the
locations. -/
theorem freeIn_location {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern}
    (well : WellLocated isLoc place ⟨count, components⟩) (locVariables : LocVariables isLoc) :
    ∀ component ∈ components, ∀ index, FreeIn index component → index < count → Marked components index →
      placeAt component = some (.bvar index) ∨ childOf component = some (.bvar index) := by
  intro component member index used below marked
  have inside : insideLoc isLoc count components (.bvar index) := by simp [insideLoc, below, marked]
  have atPlace : ∀ at', placeAt component = some at' → FreeIn index at' →
      placeAt component = some (.bvar index) := by
    intro at' found usedAt
    rcases well.placed component member at' found with same | ⟨other, -, same, -⟩
    · change at' = liftBVars 0 count place at same
      subst same
      exfalso
      have isVar := locVariables place well.placeIsLoc
      cases place with
      | bvar outer =>
          simp only [liftBVars, Nat.zero_le, ite_true, freeIn_bvar] at usedAt
          omega
      | fvar _ => exact not_freeIn_fvar (by simpa [liftBVars] using usedAt)
      | _ => simp [isVariable] at isVar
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
    rcases innerWell.freeIn_outer (Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.underName_locVariables _)
      part partIn _ usedPart (Nat.le_add_left _ _) with same | apart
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
      · exact absurd usedArgument (notMessage _ (by
          simp [messageOf, isOutput]))

/-! ## Located forms of readings -/

open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (readComponent readPlaced decodeForm decodeAt
  ambientCapability ambientInput ambientOutput Plain not_plain_opened not_plain_rep triple_inv pair_inv
  decode_typed decode_object decode_unread freeIn_variable isObject_of_variable readComponent_cap
  readComponent_input readComponent_output underName_locVariables)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (LocatedFrame encode_typed_frame capability_fill
  lcap_fill linput_fill)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (decompose_sound mass_decompose lift_typed liftIndex_id)

/-- A capability, located. -/
theorem encode_capability {label : String} (listed : label ∈ capabilities) (relabel : Nat → Nat)
    (here name process : Pattern) :
    encode relabel here (.apply (ambientCapability label) [name, process]) =
      .apply label [here, rename relabel name, encode relabel here process] := by
  simp only [capabilities, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_in relabel here name process
  · exact Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_out relabel here name process
  · exact Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_open relabel here name process

/-- An input, located. -/
theorem encode_input {label : String} (isInput : label ∈ inputs) (relabel : Nat → Nat) (here : Pattern)
    (binder : Option String) (body : Pattern) :
    encode relabel here (.apply (ambientInput label) [.lambda binder body]) =
      .apply label [here, .lambda binder (encode (liftIndex 1 relabel) (liftBVars 0 1 here) body)] := by
  rw [← shiftName_eq]
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at isInput
  rcases isInput with rfl | rfl
  · exact Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_inName relabel here binder body
  · exact Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_inCap relabel here binder body

/-- An output of a message, located. -/
theorem encode_output {label : String} (isOutput : label ∈ outputs) (relabel : Nat → Nat) (here : Pattern)
    {message : Pattern} (isMsg : isMessage message = true) :
    encode relabel here (.apply (ambientOutput label) [message]) = .apply label [here, rename relabel message] := by
  have notLambda : ∀ binder body, message ≠ .lambda binder body := by
    rintro binder body rfl
    simp [isMessage] at isMsg
  simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at isOutput
  rcases isOutput with rfl | rfl
  · exact Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_outName relabel here notLambda
  · exact Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_outCap relabel here notLambda

/-! ## Reading a block and locating it again -/

/-- **A block read at its place and located again is the block**, for the plain well-located blocks the fuel
settles. -/
def FormReencodes (free : FreeTypeContext) (fuel : Nat) : Prop :=
  ∀ {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex} {bound : List TypeExpr},
    (∀ type ∈ bound, type = nameType ∨ type = capType) → LocVariables isLoc → WellLocated isLoc place form →
    Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ bound) form.components →
    (∀ component ∈ form.components, Plain component) → HasType locatedCalc free bound place nameType →
    3 * form.mass + 3 ≤ fuel →
    ProcEquiv locatedCalc locatedBlock free bound
      (encode id place (Prenex.toPattern ambientBlock (decodeForm fuel place form)))
      (Prenex.toPattern locatedBlock form)

/-- **The components of a part of a block placed at a place, read and located again, are the components of the part
reached from the place**, beside other components using no location reached past the place, for the parts of plain
well-located blocks the fuel settles. -/
def PlacedReencodes (free : FreeTypeContext) (fuel : Nat) : Prop :=
  ∀ {isLoc : Pattern → Prop} {place : Pattern} {count : Nat} {components : List Pattern} {bound : List TypeExpr}
    {at' : Pattern} {part others : List Pattern},
    (∀ type ∈ bound, type = nameType ∨ type = capType) → LocVariables isLoc →
    WellLocated isLoc place ⟨count, components⟩ →
    Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) components →
    (∀ component ∈ components, Plain component) → part.Sublist components →
    HasType locatedCalc free (List.replicate count nameType ++ bound) at' nameType → isVariable at' = true →
    Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) others →
    (∀ other ∈ others, ∀ index, FreeIn index other → Reaches part at' (.bvar index) → Pattern.bvar index = at') →
    3 * sizeList part + 2 ≤ fuel →
    ProcEquiv locatedCalc locatedBlock free bound
      (Prenex.restricts locatedBlock count
        (Prenex.body locatedBlock (others ++ (readPlaced fuel at' part).map (encode id at'))))
      (Prenex.restricts locatedBlock count (Prenex.body locatedBlock (others ++ part.filter (reachedFrom at' part))))

variable {free : FreeTypeContext}

/-- **A component placed at a place, read and located again, is the component beside the components inside the
ambient it places**, among other components using no location reached from that ambient. -/
theorem component_reencodes (names : NameContext free) {fuel : Nat} (forms : FormReencodes free fuel)
    (placed : PlacedReencodes free fuel) {isLoc : Pattern → Prop} {place : Pattern} {count : Nat}
    {components : List Pattern} {bound : List TypeExpr} (sorted : ∀ type ∈ bound, type = nameType ∨ type = capType)
    (locVariables : LocVariables isLoc) (well : WellLocated isLoc place ⟨count, components⟩)
    (members : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) components)
    (plain : ∀ component ∈ components, Plain component) {at' : Pattern} {part others : List Pattern}
    (sub : part.Sublist components)
    (atTyped : HasType locatedCalc free (List.replicate count nameType ++ bound) at' nameType)
    (atVariable : isVariable at' = true)
    (othersMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) others)
    {component : Pattern} (member : component ∈ part) (isPlaced : placedAt at' component = true)
    (apart : ∀ child, childOf component = some child → ∀ other ∈ others, ∀ index, FreeIn index other →
      ¬ Reaches (part.filter fun other => !placedAt at' other) child (.bvar index))
    (enough : 3 * (size component + sizeList (part.filter fun other => !placedAt at' other)) ≤ fuel) :
    ProcEquiv locatedCalc locatedBlock free bound
      (Prenex.restricts locatedBlock count (Prenex.body locatedBlock (others ++
        [encode id at' (readComponent (fuel + 1) at' component (part.filter fun other => !placedAt at' other))])))
      (Prenex.restricts locatedBlock count (Prenex.body locatedBlock
        (others ++ component :: placedBelow at' part component))) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have componentIn : component ∈ components := sub.subset member
  have componentTyped := members component componentIn
  have componentPlain := plain component componentIn
  have elsewhereIn : ∀ other ∈ part.filter (fun other => !placedAt at' other), other ∈ components :=
    fun other inElsewhere => sub.subset (List.mem_of_mem_filter inElsewhere)
  have elsewhereMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
      (part.filter fun other => !placedAt at' other) :=
    fun other inElsewhere => members other (elsewhereIn other inElsewhere)
  have found : placeAt component = some at' := by simpa [placedAt] using isPlaced
  have deltaSorted : ∀ type ∈ List.replicate count nameType ++ bound, type = nameType ∨ type = capType :=
    fun type inDelta => (List.mem_append.mp inDelta).elim
      (fun inNames => .inl (List.eq_of_mem_replicate inNames)) (sorted type)
  have frame : LocatedFrame (List.replicate count nameType ++ bound) (List.replicate count nameType ++ bound) id :=
    ⟨deltaSorted, fun _ _ found => found⟩
  have encodedTyped : HasType locatedCalc free (List.replicate count nameType ++ bound)
      (encode id at' (readComponent (fuel + 1) at' component (part.filter fun other => !placedAt at' other)))
      procType :=
    encode_typed_frame names frame atTyped (isObject_of_variable atVariable)
      ((decode_typed (fuel + 1)).2.2 at' component _ componentTyped elsewhereMembers)
      ((decode_object (fuel + 1)).2.2 at' component _)
  have simple : childOf component = none →
      ProcEquiv locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
        (encode id at' (readComponent (fuel + 1) at' component (part.filter fun other => !placedAt at' other)))
        component →
      ProcEquiv locatedCalc locatedBlock free bound
        (Prenex.restricts locatedBlock count (Prenex.body locatedBlock (others ++
          [encode id at' (readComponent (fuel + 1) at' component (part.filter fun other => !placedAt at' other))])))
        (Prenex.restricts locatedBlock count (Prenex.body locatedBlock
          (others ++ component :: placedBelow at' part component))) := fun noChild equivalent => by
    rw [placedBelow_none noChild]
    exact restricts_congr count (body_fill_last othersMembers encodedTyped equivalent)
  have caps := match well with
    | .intro _ _ _ _ _ caps _ _ _ _ _ _ => caps
  cases well.kinds component componentIn with
  | @marker label parent name index isMarker below =>
      have isAmb : label = "LAmb" := by
        simp only [markers, List.mem_cons, List.not_mem_nil, or_false] at isMarker
        rcases isMarker with rfl | rfl
        · rfl
        · exact absurd componentPlain (not_plain_opened _)
      subst isAmb
      obtain rfl : at' = parent := by
        rw [placeAt_ofMarker isMarker] at found
        exact (Option.some.inj found).symm
      have isChild : childOf (.apply "LAmb" [at', .bvar index, name]) = some (.bvar index) :=
        childOf_ofMarker isMarker _ _ _
      obtain ⟨nameVar, nameApartLoc⟩ := well.names _ componentIn name (by simp [nameOf, markers])
      have insideIndex : insideLoc isLoc count components (.bvar index) := by
        simp only [insideLoc, below, ite_true]
        exact ⟨_, componentIn, isChild⟩
      obtain ⟨depth, grows⟩ := well.nested
      have children := well.rooted.children
      have placeApart : ¬ FreeIn index at' := fun used =>
        child_ne_place children grows componentIn isPlaced isChild (freeIn_variable atVariable used).symm
      have nameApart : ¬ FreeIn index name := fun used => by
        rw [freeIn_variable nameVar used] at nameApartLoc
        exact nameApartLoc insideIndex
      have contentApart : ¬ FreeIn index (Prenex.body ambientBlock
          (readPlaced fuel (.bvar index) (part.filter fun other => !placedAt at' other))) := by
        rw [freeIn_body_iff]
        rintro ⟨out, outIn, used⟩
        exact (decode_unread fuel).2.1 well (.bvar index) _ elsewhereIn out outIn index used insideIndex
      have indexTyped : HasType locatedCalc free (List.replicate count nameType ++ bound) (.bvar index) nameType := by
        rcases triple_inv componentTyped with ⟨-, typed, -⟩ | ⟨listed, -⟩ | ⟨same, -⟩
        · exact typed
        · simp [capabilities] at listed
        · simp at same
      have contentMembers := (decode_typed (free := free) fuel).2.1 (.bvar index) _ elsewhereMembers
      have contentObjects := (decode_object fuel).2.1 (.bvar index) (part.filter fun other => !placedAt at' other)
      have encodedMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
          ((readPlaced fuel (.bvar index) (part.filter fun other => !placedAt at' other)).map
            (encode id (.bvar index))) := by
        intro element inMap
        obtain ⟨original, inReading, rfl⟩ := List.mem_map.mp inMap
        exact encode_typed_frame names frame indexTyped rfl (contentMembers original inReading)
          (contentObjects original inReading)
      have bagTyped' : HasType locatedCalc free (List.replicate count nameType ++ bound)
          (.collection .hashBag [.apply "LAmb" [at', .bvar index, name], Prenex.body locatedBlock
            ((readPlaced fuel (.bvar index) (part.filter fun other => !placedAt at' other)).map
              (encode id (.bvar index)))] none) procType :=
        bag_typed (Members.cons componentTyped (Members.cons (body_typed encodedMembers) Members.nil))
      have bagTyped : HasType locatedCalc free (List.replicate count nameType ++ bound)
          (.collection .hashBag [.apply "LAmb" [at', .bvar index, name], encode id (.bvar index)
            (Prenex.body ambientBlock (readPlaced fuel (.bvar index) (part.filter fun other => !placedAt at' other)))]
            none) procType := by
        rw [encode_body]
        exact bagTyped'
      have othersApart : ∀ other ∈ others, ¬ FreeIn index other :=
        fun other inOthers used => apart _ isChild other inOthers index used .here
      have pushed := restricts_push below othersMembers bagTyped othersApart
      have flattened : ProcEquiv locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
          (Prenex.body locatedBlock (others ++ [.collection .hashBag [.apply "LAmb" [at', .bvar index, name],
            encode id (.bvar index) (Prenex.body ambientBlock
              (readPlaced fuel (.bvar index) (part.filter fun other => !placedAt at' other)))] none]))
          (Prenex.body locatedBlock ((others ++ [.apply "LAmb" [at', .bvar index, name]]) ++
            (readPlaced fuel (.bvar index) (part.filter fun other => !placedAt at' other)).map
              (encode id (.bvar index)))) := by
        rw [encode_body, List.append_assoc, List.singleton_append]
        exact .trans _ _ _ (body_fill_last othersMembers bagTyped' (pair_body_equivalent componentTyped encodedMembers))
          (body_flatten othersMembers (Members.cons componentTyped encodedMembers))
      have frame' : ∀ other ∈ others ++ [Pattern.apply "LAmb" [at', .bvar index, name]], ∀ j, FreeIn j other →
          Reaches (part.filter fun other => !placedAt at' other) (.bvar index) (.bvar j) →
          Pattern.bvar j = .bvar index := by
        intro other inOthers j used reached
        rcases List.mem_append.mp inOthers with inOthers | isComponent
        · exact absurd reached (apart _ isChild other inOthers j used)
        · rw [List.mem_singleton.mp isComponent] at used
          obtain ⟨k, kBelow, same, kMarked⟩ := reached_marked children elsewhereIn ⟨_, componentIn, isChild⟩ reached
          obtain rfl : j = k := Pattern.bvar.inj same
          rcases freeIn_location well locVariables _ componentIn j used kBelow kMarked with atJ | childJ
          · rw [found, Option.some.injEq] at atJ
            rw [← atJ] at reached
            exact absurd reached
              (not_reaches_back children grows (fun c inPart => sub.subset inPart) member isPlaced isChild)
          · rw [isChild, Option.some.injEq] at childJ
            exact childJ.symm
      have recursive := placed sorted locVariables well members plain (List.filter_sublist.trans sub) indexTyped rfl
        (othersMembers.append (Members.cons componentTyped Members.nil)) frame'
        (by have := Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.size_pos
              (Pattern.apply "LAmb" [at', .bvar index, name])
            omega)
      have reshaped : ∀ tail : List Pattern, others ++ Pattern.apply "LAmb" [at', .bvar index, name] :: tail =
          (others ++ [.apply "LAmb" [at', .bvar index, name]]) ++ tail := fun tail => by simp
      rw [readComponent_amb fuel at' nameVar, encode_amb_bindAt placeApart nameApart contentApart,
        placedBelow_marker isChild, reshaped]
      exact .trans _ _ _ pushed (.trans _ _ _ (restricts_congr count flattened) recursive)
  | @capability label at'' name continuation listed =>
      obtain rfl : at' = at'' := by
        rw [placeAt_capability listed] at found
        exact (Option.some.inj found).symm
      have notMarker := not_marker_of_capability listed
      obtain ⟨nameVar, -⟩ := well.names _ componentIn name (by simp [nameOf, notMarker, listed])
      obtain ⟨nameTyped, continuationTyped⟩ :
          HasType locatedCalc free (List.replicate count nameType ++ bound) name nameType ∧
            HasType locatedCalc free (List.replicate count nameType ++ bound) continuation procType := by
        rcases triple_inv componentTyped with ⟨isMarker, -, -⟩ | ⟨-, nameTyped, continuationTyped⟩ | ⟨same, -⟩
        · exact absurd isMarker notMarker
        · exact ⟨nameTyped, continuationTyped⟩
        · subst same
          simp [capabilities] at listed
      have decomposed := decompose_sound (language := locatedCalc) (block := locatedBlock) continuationTyped
      have continuationPlain : Plain continuation := componentPlain.argument continuation (by simp)
      have inner := forms deltaSorted (insideLoc_locVariables isLoc count components)
        (caps _ componentIn label at' name continuation rfl listed) decomposed.1
        (continuationPlain.decompose locatedBlock) atTyped (by
          have := mass_decompose (block := locatedBlock) continuation
          have := Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.size_pos at'
          have := Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.size_pos name
          simp only [size, sizeList] at enough
          omega)
      refine simple (by simp [childOf, notMarker]) ?_
      rw [readComponent_capability fuel at' listed nameVar, encode_capability listed, rename_id]
      exact capability_fill listed atTyped nameTyped (.trans _ _ _ inner (.symm _ _ decomposed.2))
  | @replication argument => exact absurd componentPlain (not_plain_rep _)
  | @cap at'' message continuation =>
      obtain rfl : at' = at'' := by
        rw [placeAt_cap] at found
        exact (Option.some.inj found).symm
      obtain ⟨isMsg, -⟩ := well.messages _ componentIn message (by simp [messageOf])
      obtain ⟨messageTyped, continuationTyped⟩ :
          HasType locatedCalc free (List.replicate count nameType ++ bound) message capType ∧
            HasType locatedCalc free (List.replicate count nameType ++ bound) continuation procType := by
        rcases triple_inv componentTyped with ⟨isMarker, -, -⟩ | ⟨listed, -, -⟩ | ⟨-, messageTyped, continuationTyped⟩
        · simp [markers] at isMarker
        · simp [capabilities] at listed
        · exact ⟨messageTyped, continuationTyped⟩
      have decomposed := decompose_sound (language := locatedCalc) (block := locatedBlock) continuationTyped
      have continuationPlain : Plain continuation := componentPlain.argument continuation (by simp)
      have inner := forms deltaSorted (insideLoc_locVariables isLoc count components)
        (well.capConts _ componentIn at' message continuation rfl) decomposed.1
        (continuationPlain.decompose locatedBlock) atTyped (by
          have := mass_decompose (block := locatedBlock) continuation
          have := Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.size_pos at'
          have := Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.size_pos message
          simp only [size, sizeList] at enough
          omega)
      refine simple (by simp [childOf, markers]) ?_
      rw [readComponent_cap, ite_eq_left isMsg, decodeAt,
        Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.encode_cap, rename_id]
      exact lcap_fill atTyped messageTyped (.trans _ _ _ inner (.symm _ _ decomposed.2))
  | @input label at'' binder body isInput =>
      obtain rfl : at' = at'' := by
        rw [placeAt_input isInput] at found
        exact (Option.some.inj found).symm
      obtain ⟨-, inputCase | outputCase⟩ := pair_inv componentTyped
      · obtain ⟨sort, binder', body', listed, same, bodyTyped⟩ := inputCase
        obtain ⟨binderIs, bodyIs⟩ := Pattern.lambda.inj same
        subst binder' body'
        have sortIs : TypeExpr.base sort = nameType ∨ TypeExpr.base sort = capType := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
          rcases listed with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact .inl rfl
          · exact .inr rfl
        have innerSorted : ∀ type ∈ TypeExpr.base sort :: (List.replicate count nameType ++ bound),
            type = nameType ∨ type = capType :=
          fun type inInner => (List.mem_cons.mp inInner).elim (fun same => same ▸ sortIs) (deltaSorted type)
        have liftedTyped : HasType locatedCalc free (TypeExpr.base sort :: (List.replicate count nameType ++ bound))
            (liftBVars 0 1 at') nameType := by
          simpa using lift_typed (language := locatedCalc) (inner := []) (inserted := [TypeExpr.base sort])
            (outer := List.replicate count nameType ++ bound) atTyped
        have decomposed := decompose_sound (language := locatedCalc) (block := locatedBlock) bodyTyped
        have bodyPlain : Plain body := (componentPlain.argument (.lambda binder body) (by simp)).body
        have inner := forms innerSorted (underName_locVariables _)
          (well.bodies _ componentIn label at' binder body rfl isInput) decomposed.1
          (bodyPlain.decompose locatedBlock) liftedTyped (by
            have := mass_decompose (block := locatedBlock) body
            have := Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.size_pos at'
            simp only [size, sizeList] at enough
            omega)
        refine simple (by simp [childOf]) ?_
        rw [readComponent_input isInput, decodeAt, encode_input isInput, liftIndex_id]
        exact linput_fill listed atTyped (.trans _ _ _ inner (.symm _ _ decomposed.2)) binder
      · obtain ⟨sort, listed, -⟩ := outputCase
        simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at isInput
        rcases isInput with rfl | rfl <;> simp at listed
  | @output label at'' message isOutput =>
      obtain rfl : at' = at'' := by
        rw [placeAt_output isOutput] at found
        exact (Option.some.inj found).symm
      obtain ⟨isMsg, -⟩ := well.messages _ componentIn message (by simp [messageOf, isOutput])
      refine simple (by simp [childOf]) ?_
      rw [readComponent_output isOutput, ite_eq_left isMsg, encode_output isOutput id at' isMsg, rename_id]
      exact .refl _

open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (readPlaced_succ size_add_elsewhere names_base
  root_locVariables rootForm)

/-- **The components placed at a place, read and located again, are the components reached from it**: each component
placed there gives back itself beside the components inside the ambient it places. -/
theorem placed_reencodes (names : NameContext free) {fuel : Nat} (forms : FormReencodes free fuel)
    (placed : PlacedReencodes free fuel) : PlacedReencodes free (fuel + 2) := by
  intro isLoc place count components bound at' part others sorted locVariables well members plain sub atTyped
    atVariable othersMembers outside enough
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  obtain ⟨depth, grows⟩ := well.nested
  have children := well.rooted.children
  have unique := well.unique_any
  have partIn : ∀ component ∈ part, component ∈ components := fun component inPart => sub.subset inPart
  have hereSub : (part.filter (placedAt at')).Sublist components := List.filter_sublist.trans sub
  have elsewhereIn : ∀ other ∈ part.filter (fun other => !placedAt at' other), other ∈ components :=
    fun other inElsewhere => partIn other (List.mem_of_mem_filter inElsewhere)
  have sameMarker : ∀ first ∈ components, ∀ second ∈ components, ∀ child, childOf first = some child →
      childOf second = some child → first = second :=
    fun first firstIn second secondIn child firstChild secondChild =>
      eq_of_filter_length_le_one (unique child) firstIn secondIn (by simp [firstChild]) (by simp [secondChild])
  have sameChild : ∀ first ∈ part.filter (placedAt at'), ∀ second ∈ part.filter (placedAt at'),
      ∀ child child' target, childOf first = some child → childOf second = some child' →
      Reaches (part.filter fun other => !placedAt at' other) child target →
      Reaches (part.filter fun other => !placedAt at' other) child' target → child = child' := by
    intro first firstHere second secondHere child child' target firstChild secondChild reached reached'
    obtain ⟨steps, reachedIn⟩ := reached.steps
    exact reaches_unique sameMarker partIn steps reachedIn reached'
      ⟨first, hereSub.subset firstHere, (List.mem_filter.mp firstHere).2, firstChild⟩
      ⟨second, hereSub.subset secondHere, (List.mem_filter.mp secondHere).2, secondChild⟩
  have deltaSorted : ∀ type ∈ List.replicate count nameType ++ bound, type = nameType ∨ type = capType :=
    fun type inDelta => (List.mem_append.mp inDelta).elim
      (fun inNames => .inl (List.eq_of_mem_replicate inNames)) (sorted type)
  have frame : LocatedFrame (List.replicate count nameType ++ bound) (List.replicate count nameType ++ bound) id :=
    ⟨deltaSorted, fun _ _ found => found⟩
  have encodedTyped : ∀ component ∈ part.filter (placedAt at'),
      HasType locatedCalc free (List.replicate count nameType ++ bound)
        (encode id at' (readComponent (fuel + 1) at' component (part.filter fun other => !placedAt at' other)))
        procType := fun component componentHere =>
    encode_typed_frame names frame atTyped (isObject_of_variable atVariable)
      ((decode_typed (fuel + 1)).2.2 at' component _ (members component (hereSub.subset componentHere))
        fun other inElsewhere => members other (elsewhereIn other inElsewhere))
      ((decode_object (fuel + 1)).2.2 at' component _)
  have belowMembers : ∀ component ∈ part, Members locatedCalc locatedBlock free
      (List.replicate count nameType ++ bound) (component :: placedBelow at' part component) := by
    intro component componentPart element inList
    rcases List.mem_cons.mp inList with same | inBelow
    · exact same ▸ members component (partIn component componentPart)
    · exact members element (elsewhereIn element (List.mem_of_mem_filter inBelow))
  have walk : ∀ pending : List Pattern, pending.Sublist (part.filter (placedAt at')) → ∀ done : List Pattern,
      Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound) done →
      (∀ used ∈ done, ∀ index, FreeIn index used → ∀ component ∈ pending, ∀ child,
        childOf component = some child →
        ¬ Reaches (part.filter fun other => !placedAt at' other) child (.bvar index)) →
      ProcEquiv locatedCalc locatedBlock free bound
        (Prenex.restricts locatedBlock count (Prenex.body locatedBlock (done ++ pending.map fun component =>
          encode id at' (readComponent (fuel + 1) at' component (part.filter fun other => !placedAt at' other)))))
        (Prenex.restricts locatedBlock count (Prenex.body locatedBlock
          (done ++ pending.flatMap fun component => component :: placedBelow at' part component))) := by
    intro pending
    induction pending with
    | nil =>
        intro _ done _ _
        simp only [List.map_nil, List.flatMap_nil]
        exact .refl _
    | cons component rest recurse =>
        intro pendingSub done doneMembers doneApart
        have componentHere : component ∈ part.filter (placedAt at') := pendingSub.subset List.mem_cons_self
        obtain ⟨componentPart, componentPlaced⟩ := List.mem_filter.mp componentHere
        have restSub : rest.Sublist (part.filter (placedAt at')) :=
          (List.sublist_cons_self component rest).trans pendingSub
        have restHere : ∀ other ∈ rest, other ∈ part.filter (placedAt at') := fun other inRest => restSub.subset inRest
        have restMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
            (rest.map fun other =>
              encode id at' (readComponent (fuel + 1) at' other (part.filter fun other => !placedAt at' other))) := by
          intro element inMap
          obtain ⟨original, inRest, rfl⟩ := List.mem_map.mp inMap
          exact encodedTyped original (restHere original inRest)
        have apartComponent : ∀ child, childOf component = some child → ∀ other ∈ done ++ rest.map fun other =>
            encode id at' (readComponent (fuel + 1) at' other (part.filter fun other => !placedAt at' other)),
            ∀ index, FreeIn index other →
            ¬ Reaches (part.filter fun other => !placedAt at' other) child (.bvar index) := by
          intro child isChild other inOthers index used reached
          rcases List.mem_append.mp inOthers with inDone | inRest
          · exact doneApart other inDone index used component List.mem_cons_self child isChild reached
          · obtain ⟨original, originalRest, rfl⟩ := List.mem_map.mp inRest
            obtain ⟨originalPart, originalPlaced⟩ := List.mem_filter.mp (restHere original originalRest)
            rcases freeIn_encode_id used with inReading | inAt
            · obtain ⟨index', below, same, marked⟩ :=
                reached_marked children elsewhereIn ⟨component, partIn component componentPart, isChild⟩ reached
              obtain rfl : index = index' := Pattern.bvar.inj same
              exact (decode_unread (fuel + 1)).2.2 well at' original _ (partIn original originalPart)
                (by simpa [placedAt] using originalPlaced) elsewhereIn index inReading
                (by simp only [insideLoc, below, ite_true]; exact marked)
            · rw [← freeIn_variable atVariable inAt] at reached
              exact not_reaches_back children grows partIn componentPart componentPlaced isChild reached
        have step := component_reencodes names forms placed sorted locVariables well members plain sub atTyped
          atVariable (doneMembers.append restMembers) componentPart componentPlaced apartComponent (by
            have := size_add_elsewhere componentHere
            omega)
        have moveLast : ProcEquiv locatedCalc locatedBlock free bound
            (Prenex.restricts locatedBlock count (Prenex.body locatedBlock (done ++
              (component :: rest).map fun other =>
                encode id at' (readComponent (fuel + 1) at' other (part.filter fun other => !placedAt at' other)))))
            (Prenex.restricts locatedBlock count (Prenex.body locatedBlock ((done ++ rest.map fun other =>
              encode id at' (readComponent (fuel + 1) at' other (part.filter fun other => !placedAt at' other))) ++
              [encode id at' (readComponent (fuel + 1) at' component
                (part.filter fun other => !placedAt at' other))]))) :=
          restricts_congr count (body_perm_equivalent
            (doneMembers.append (Members.cons (encodedTyped component componentHere) restMembers))
            (List.perm_middle.trans (List.perm_append_singleton _ _).symm))
        have moveBack : ProcEquiv locatedCalc locatedBlock free bound
            (Prenex.restricts locatedBlock count (Prenex.body locatedBlock ((done ++ rest.map fun other =>
              encode id at' (readComponent (fuel + 1) at' other (part.filter fun other => !placedAt at' other))) ++
              component :: placedBelow at' part component)))
            (Prenex.restricts locatedBlock count (Prenex.body locatedBlock
              ((done ++ component :: placedBelow at' part component) ++ rest.map fun other =>
                encode id at' (readComponent (fuel + 1) at' other (part.filter fun other => !placedAt at' other))))) :=
          restricts_congr count (body_perm_equivalent
            ((doneMembers.append restMembers).append (belowMembers component componentPart))
            (by
              simp only [List.append_assoc]
              exact List.perm_append_comm.append_left done))
        have doneApart' : ∀ used ∈ done ++ component :: placedBelow at' part component, ∀ index, FreeIn index used →
            ∀ other ∈ rest, ∀ child, childOf other = some child →
            ¬ Reaches (part.filter fun other => !placedAt at' other) child (.bvar index) := by
          intro used usedIn index usedFree other otherRest child' isChild' reached
          have otherHere := restHere other otherRest
          obtain ⟨otherPart, otherPlaced⟩ := List.mem_filter.mp otherHere
          obtain ⟨index', below, same, marked⟩ :=
            reached_marked children elsewhereIn ⟨other, partIn other otherPart, isChild'⟩ reached
          obtain rfl : index = index' := Pattern.bvar.inj same
          have distinct : ∀ child, childOf component = some child → childOf other ≠ some child :=
            (List.pairwise_cons.mp (pairwise_children fun child =>
              le_trans ((pendingSub.trans hereSub).filter _).length_le (unique child))).1 other otherRest
          rcases List.mem_append.mp usedIn with inDone | inNew
          · exact doneApart used inDone index usedFree other (List.mem_cons_of_mem _ otherRest) child' isChild' reached
          · rcases List.mem_cons.mp inNew with isComponent | inBelow
            · rw [isComponent] at usedFree
              rcases freeIn_location well locVariables component (partIn component componentPart) index usedFree
                below marked with atIndex | childIndex
              · have found : placeAt component = some at' := by simpa [placedAt] using componentPlaced
                rw [found, Option.some.injEq] at atIndex
                rw [← atIndex] at reached
                exact not_reaches_back children grows partIn otherPart otherPlaced isChild' reached
              · exact distinct _ childIndex (by
                  rw [isChild', sameChild other otherHere component componentHere child' (.bvar index) (.bvar index)
                    isChild' childIndex reached .here])
            · obtain ⟨usedElsewhere, usedUnder⟩ := List.mem_filter.mp inBelow
              obtain ⟨child, isChild, at'', usedFound, usedReached⟩ := reachedUnder_iff.mp usedUnder
              rcases freeIn_location well locVariables used (elsewhereIn used usedElsewhere) index usedFree below
                marked with atIndex | childIndex
              · rw [usedFound, Option.some.injEq] at atIndex
                rw [atIndex] at usedReached
                exact distinct child isChild (by
                  rw [isChild', sameChild other otherHere component componentHere child' child (.bvar index)
                    isChild' isChild reached usedReached])
              · have deeper := Reaches.child usedReached usedElsewhere (by simpa [placedAt] using usedFound) childIndex
                exact distinct child isChild (by
                  rw [isChild', sameChild other otherHere component componentHere child' child (.bvar index)
                    isChild' isChild reached deeper])
        have rest' := recurse restSub (done ++ component :: placedBelow at' part component)
          (doneMembers.append (belowMembers component componentPart)) doneApart'
        rw [List.flatMap_cons, ← List.append_assoc]
        exact .trans _ _ _ moveLast (.trans _ _ _ step (.trans _ _ _ moveBack rest'))
  have initial : ∀ used ∈ others, ∀ index, FreeIn index used → ∀ component ∈ part.filter (placedAt at'), ∀ child,
      childOf component = some child →
      ¬ Reaches (part.filter fun other => !placedAt at' other) child (.bvar index) := by
    intro used usedIn index usedFree component componentHere child isChild reached
    obtain ⟨componentPart, componentPlaced⟩ := List.mem_filter.mp componentHere
    have same := outside used usedIn index usedFree (.down componentPart componentPlaced isChild reached)
    rw [same] at reached
    exact not_reaches_back children grows partIn componentPart componentPlaced isChild reached
  have whole := walk (part.filter (placedAt at')) (List.Sublist.refl _) others othersMembers initial
  have reachedMembers : Members locatedCalc locatedBlock free (List.replicate count nameType ++ bound)
      (others ++ (part.filter (placedAt at')).flatMap fun component =>
        component :: placedBelow at' part component) := by
    refine othersMembers.append fun element inFlat => ?_
    obtain ⟨component, componentHere, inList⟩ := List.mem_flatMap.mp inFlat
    exact belowMembers component (List.mem_of_mem_filter componentHere) element inList
  have readIs : (readPlaced (fuel + 2) at' part).map (encode id at') =
      (part.filter (placedAt at')).map fun component =>
        encode id at' (readComponent (fuel + 1) at' component (part.filter fun other => !placedAt at' other)) := by
    rw [readPlaced_succ (fuel + 1), List.map_map]
    rfl
  rw [readIs]
  exact .trans _ _ _ whole (restricts_congr count (body_perm_equivalent reachedMembers
    ((reached_perm unique sub at').symm.append_left others)))

/-- **A block read at its place and located again is the block**: its restrictions around the components reached
from its place, which are all of its components. -/
theorem form_reencodes {fuel : Nat} (placed : PlacedReencodes free fuel) : FormReencodes free (fuel + 1) := by
  intro isLoc place form bound sorted locVariables well members plain placeTyped enough
  obtain ⟨count, components⟩ := form
  have liftedTyped : HasType locatedCalc free (List.replicate count nameType ++ bound) (liftBVars 0 count place)
      nameType := by
    simpa using lift_typed (language := locatedCalc) (inner := []) (inserted := List.replicate count nameType)
      (outer := bound) placeTyped
  have liftedVariable : isVariable (liftBVars 0 count place) = true := by
    have placeVariable := locVariables place well.placeIsLoc
    cases place with
    | bvar index => simp [liftBVars, isVariable]
    | fvar name => simp [liftBVars, isVariable]
    | _ => simp [isVariable] at placeVariable
  have result := placed (others := []) sorted locVariables well members plain (List.Sublist.refl _) liftedTyped
    liftedVariable Members.nil (fun _ inNil => absurd inNil List.not_mem_nil) (by
      simp only [Prenex.mass] at enough
      omega)
  have allReached : components.filter (reachedFrom (liftBVars 0 count place) components) = components := by
    refine List.filter_eq_self.mpr fun component member => reachedFrom_iff.mpr ?_
    obtain ⟨at', found⟩ : ∃ at', placeAt component = some at' := by
      cases well.kinds component member with
      | marker isMarker _ => exact ⟨_, placeAt_ofMarker isMarker _ _ _⟩
      | capability listed => exact ⟨_, placeAt_capability listed _ _ _⟩
      | replication => exact absurd (plain _ member) (not_plain_rep _)
      | cap => exact ⟨_, placeAt_cap _ _ _⟩
      | input isInput => exact ⟨_, placeAt_input isInput _ _⟩
      | output isOutput => exact ⟨_, placeAt_output isOutput _ _⟩
    exact ⟨at', found, WellLocated.reached well component member at' found⟩
  rw [allReached, List.nil_append, List.nil_append] at result
  show ProcEquiv locatedCalc locatedBlock free bound
    (encode id place (Prenex.restricts ambientBlock count (Prenex.body ambientBlock
      (readPlaced fuel (liftBVars 0 count place) components))))
    (Prenex.restricts locatedBlock count (Prenex.body locatedBlock components))
  rw [encode_restricts, liftIndex_id, encode_body]
  exact result

/-- **Reading and locating again settle**: with fuel enough, a plain well-located block read at its place and located
again is the block, and the components of a part placed at a place, read and located again, are the components of the
part reached from it. -/
theorem reencodes (names : NameContext free) : ∀ fuel, FormReencodes free fuel ∧ PlacedReencodes free fuel
  | 0 => ⟨by unfold FormReencodes; intros; omega, by unfold PlacedReencodes; intros; omega⟩
  | 1 => ⟨form_reencodes (reencodes names 0).2, by unfold PlacedReencodes; intros; omega⟩
  | fuel + 2 => ⟨form_reencodes (reencodes names (fuel + 1)).2,
      placed_reencodes names (reencodes names fuel).1 (reencodes names fuel).2⟩

/-! ## The presentation of a block -/

open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (canonP canonR canonR_complete canonFacts decompose_toPattern
  restrictionsBind_of_typed isObject_toPattern)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (located_chain located_object encode_typed)

/-- **A plain well-located block at the root and the located form of its presentation are equivalent**, the root
bound outside them. -/
theorem presentBlock_equiv (names : NameContext free) {form : Prenex}
    (well : WellLocated (· = Pattern.bvar 0) (.bvar 0) form)
    (members : Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ [nameType])
      form.components)
    (plain : ∀ component ∈ form.components, Plain component) :
    ProcEquiv locatedCalc locatedBlock free [nameType] (located (presentBlock form))
      (Prenex.toPattern locatedBlock form) := by
  obtain ⟨loweredTyped, loweredObject, liftedBack⟩ := lowered_facts (fuel := 3 * form.mass + 3) well members
  have padded := padA_equivalent (size (rename (dropIndex 0)
      (Prenex.toPattern ambientBlock (decodeForm (3 * form.mass + 3) (.bvar 0) form))) + 1) (Nat.lt_succ_self _)
    loweredTyped loweredObject
  have chain := Mettapedia.Languages.ProcessCalculi.Ambient.Full.ambient_objectChain (names_base names 0)
    (.symm _ _ padded) (padA_object _ loweredObject) loweredObject
  have hereTyped : HasType locatedCalc free (List.replicate 1 nameType) (.bvar 0) nameType := .bvar rfl
  have locatedChain := located_chain names
    (Mettapedia.Languages.ProcessCalculi.Ambient.Encoding.LocatedFrame.ofNames (count := 0) (count' := 1)
      (relabel := Nat.succ) fun _ below => absurd below (Nat.not_lt_zero _)) hereTyped rfl chain
  have relocated : encode Nat.succ (.bvar 0) (rename (dropIndex 0)
      (Prenex.toPattern ambientBlock (decodeForm (3 * form.mass + 3) (.bvar 0) form))) =
      encode id (.bvar 0) (Prenex.toPattern ambientBlock (decodeForm (3 * form.mass + 3) (.bvar 0) form)) := by
    conv_rhs => rw [← liftedBack, liftBVars_eq_rename]
    rw [encode_rename _ (Nat.lt_succ_self _) id (shiftAbove 0 1) (.bvar 0)]
    congr 1
  rw [relocated] at locatedChain
  have read := (reencodes names (3 * form.mass + 3)).1 (fun type inBound => .inl (List.mem_singleton.mp inBound))
    root_locVariables well members plain (.bvar rfl) le_rfl
  exact .trans _ _ _ locatedChain read

/-- A plain well-located block at the root is equivalent, in the located calculus, to the located form of its
presentation. -/
theorem located_presentBlock (names : NameContext free) {form : Prenex}
    (well : WellLocated (· = Pattern.bvar 0) (.bvar 0) form)
    (members : Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ [nameType])
      form.components)
    (plain : ∀ component ∈ form.components, Plain component) :
    EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc
      (located (presentBlock form)) (Prenex.toPattern locatedBlock form) :=
  (presentBlock_equiv names well members plain).toEquationEquiv

/-- **A plain well-located block of object components at the root has the root canonical block of its
presentation.** -/
theorem rootForm_presentBlock (names : NameContext free) {form : Prenex}
    (well : WellLocated (· = Pattern.bvar 0) (.bvar 0) form)
    (members : Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ [nameType])
      form.components)
    (objects : ∀ component ∈ form.components, isObjectPattern component = true)
    (plain : ∀ component ∈ form.components, Plain component) :
    rootForm (presentBlock form) = canonP locatedRepBlock (Prenex.toPattern locatedBlock form) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  obtain ⟨loweredTyped, loweredObject, -⟩ := lowered_facts (fuel := 3 * form.mass + 3) well members
  have hereTyped : HasType locatedCalc free (List.replicate 1 nameType) (.bvar 0) nameType := .bvar rfl
  have firstTyped : HasType locatedCalc free [nameType] (located (presentBlock form)) procType :=
    encode_typed names (size _ + 1) (Nat.lt_succ_self _) (count := 0) (count' := 1)
      (fun _ below => absurd below (Nat.not_lt_zero _)) hereTyped rfl (padA_typed loweredTyped loweredObject)
      (padA_object _ loweredObject)
  have secondTyped : HasType locatedCalc free [nameType] (Prenex.toPattern locatedBlock form) procType :=
    restricts_typed _ (body_typed members)
  have firstObject : isObjectPattern (located (presentBlock form)) = true :=
    located_object (padA_object _ loweredObject)
  have secondObject : isObjectPattern (Prenex.toPattern locatedBlock form) = true := isObject_toPattern objects
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  have same := canonR_complete (block := locatedRepBlock) (base := engineBasePremises RelationEnv.empty)
    firstObject secondObject (restrictionsBind_of_typed (block := locatedRepBlock) _ firstTyped)
    (located_presentBlock names well members plain)
  have firstFacts := canonFacts fresh restrictFresh firstObject
    (restrictionsBind_of_typed (block := locatedRepBlock) _ firstTyped)
  have secondFacts := canonFacts fresh restrictFresh secondObject
    (restrictionsBind_of_typed (block := locatedRepBlock) _ secondTyped)
  have decomposed := congrArg (decompose locatedRepBlock.toBlock) same
  unfold canonR at decomposed
  rw [decompose_toPattern firstFacts.atomic firstFacts.used, decompose_toPattern secondFacts.atomic
    secondFacts.used] at decomposed
  exact decomposed

end Mettapedia.Languages.ProcessCalculi.Ambient.Steps

#print axioms Mettapedia.Languages.ProcessCalculi.Ambient.Steps.located_presentBlock
#print axioms Mettapedia.Languages.ProcessCalculi.Ambient.Steps.rootForm_presentBlock
