module

public import Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorRankTransport

/-!
# Validated source erasures and their commuting histories

The readback is the ordinary ordered occurrence word, not an unordered
collection of equations. Erasures in different members can commute:
each checks its own raw position and changes its own slice endpoints.
Erasures at different positions in the same member cannot use that law.
The first can change the second's read authority even if neither
originally selected an equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorEditTraces

open EquationCursorVisibility EquationCursorRankTransport EquationMemberVisits

structure View (Member Entry : Type) where
  store : Member → List Entry
  imported : Member → Nat
  root : Member
  links : List Member

structure Erasure (Member : Type) where
  member : Member
  rank : Nat

variable {Member Entry : Type} [DecidableEq Member]

def observe (select : Entry → Bool) (view : View Member Entry) : List (Member × Nat × Entry) :=
  word view.store select (itinerary view.store view.imported view.root view.links)

def Ready (select : Entry → Bool) (view : View Member Entry) (edit : Erasure Member) : Prop :=
  ∃ removed, (view.store edit.member)[edit.rank]? = some removed ∧ select removed = false

def erase (view : View Member Entry) (edit : Erasure Member) : View Member Entry :=
  { view with
    store := Function.update view.store edit.member ((view.store edit.member).eraseIdx edit.rank)
    imported := Function.update view.imported edit.member
      (rebase edit.rank (view.imported edit.member)) }

private theorem split_at_lookup {entries : List Entry} {rank : Nat} {value : Entry}
    (found : entries[rank]? = some value) :
    ∃ pre post, entries = pre ++ value :: post ∧ pre.length = rank := by
  induction entries generalizing rank with
  | nil => simp at found
  | cons first rest ih =>
    cases rank with
    | zero =>
      simp at found
      subst first
      exact ⟨[], rest, rfl, rfl⟩
    | succ rank =>
      have tail : rest[rank]? = some value := by simpa using found
      obtain ⟨pre, post, split, length⟩ := ih tail
      exact ⟨first :: pre, post, by simp [split], by simp [length]⟩

private theorem erase_at_split (pre post : List Entry) (removed : Entry) :
    (pre ++ removed :: post).eraseIdx pre.length = pre ++ post := by
  induction pre with
  | nil => rfl
  | cons item rest ih => simp [ih]

theorem observed_after (select : Entry → Bool) (view : View Member Entry) (edit : Erasure Member)
    (ready : Ready select view edit) :
    observe select (erase view edit) =
      (observe select view).map (rebaseReceipt edit.member edit.rank) := by
  obtain ⟨removed, found, ignored⟩ := ready
  obtain ⟨pre, post, layout, rank⟩ := split_at_lookup found
  have edited : (view.store edit.member).eraseIdx edit.rank = pre ++ post := by
    rw [← rank, layout, erase_at_split]
  simpa [observe, erase, edited, rank] using
    (visible_word_delete_unselected view.store view.imported view.root view.links select
      edit.member pre post removed layout ignored)

/-- This is about the other edit's actual raw read, not absence of equal
payloads between the edits. -/
theorem ready_after_other (select : Entry → Bool) (view : View Member Entry)
    (earlier later : Erasure Member) (apart : later.member ≠ earlier.member) :
    Ready select (erase view earlier) later ↔ Ready select view later := by
  simp [Ready, erase, Function.update_of_ne apart]

theorem erase_commute (view : View Member Entry) (left right : Erasure Member)
    (apart : left.member ≠ right.member) :
    erase (erase view left) right = erase (erase view right) left := by
  simp only [erase, Function.update_of_ne apart, Function.update_of_ne (Ne.symm apart)]
  rw [Function.update_comm (Ne.symm apart), Function.update_comm (Ne.symm apart)]

def run : View Member Entry → List (Erasure Member) → View Member Entry
  | view, [] => view
  | view, edit :: rest => run (erase view edit) rest

def ReadyRun (select : Entry → Bool) : View Member Entry → List (Erasure Member) → Prop
  | _, [] => True
  | view, edit :: rest => Ready select view edit ∧ ReadyRun select (erase view edit) rest

def transport (edits : List (Erasure Member)) (receipts : List (Member × Nat × Entry)) :=
  edits.foldl (fun word edit => word.map (rebaseReceipt edit.member edit.rank)) receipts

/-- Compose the actual raw read witnesses; there is no assumption that a
certificate on the first revision remains current on the last one. -/
theorem observed_after_run (select : Entry → Bool) (view : View Member Entry)
    (edits : List (Erasure Member)) (ready : ReadyRun select view edits) :
    observe select (run view edits) = transport edits (observe select view) := by
  induction edits generalizing view with
  | nil => rfl
  | cons edit rest ih =>
    simp only [ReadyRun] at ready
    simp only [run, transport, List.foldl_cons]
    rw [ih (erase view edit) ready.2, observed_after select view edit ready.1]
    rfl

theorem legal_swap (select : Entry → Bool) (view : View Member Entry)
    (left right : Erasure Member) (rest : List (Erasure Member))
    (apart : left.member ≠ right.member) :
    ReadyRun select view (left :: right :: rest) ↔ ReadyRun select view (right :: left :: rest) := by
  simp only [ReadyRun, ready_after_other select view left right (Ne.symm apart),
    ready_after_other select view right left apart, erase_commute view left right apart]
  exact and_left_comm

theorem swap_after_any_prefix (view : View Member Entry) (before after : List (Erasure Member))
    (left right : Erasure Member) (apart : left.member ≠ right.member) :
    run view (before ++ left :: right :: after) = run view (before ++ right :: left :: after) := by
  induction before generalizing view with
  | nil =>
    simp only [List.nil_append, run]
    rw [erase_commute view left right apart]
  | cons first rest ih =>
    simpa only [List.cons_append, run] using ih (erase view first)

theorem ready_run_append (select : Entry → Bool) (view : View Member Entry)
    (before after : List (Erasure Member)) :
    ReadyRun select view (before ++ after) ↔
      ReadyRun select view before ∧ ReadyRun select (run view before) after := by
  induction before generalizing view with
  | nil => simp [ReadyRun, run]
  | cons edit rest ih =>
    simp only [List.cons_append, ReadyRun, run, ih, and_assoc]

/-- Generate equivalence by local independent swaps, not by arbitrary
permutation of a history. An edit's raw address is always read where it
actually occurs in that history. -/
inductive IndependentSwaps (Member : Type) :
    List (Erasure Member) → List (Erasure Member) → Prop where
  | refl (edits) : IndependentSwaps Member edits edits
  | adjacent (before after : List (Erasure Member)) (left right : Erasure Member)
      (apart : left.member ≠ right.member) :
      IndependentSwaps Member (before ++ left :: right :: after) (before ++ right :: left :: after)
  | trans {a b c} : IndependentSwaps Member a b → IndependentSwaps Member b c →
      IndependentSwaps Member a c

theorem swapped_histories (select : Entry → Bool) (view : View Member Entry)
    {left right : List (Erasure Member)} (same : IndependentSwaps Member left right) :
    run view left = run view right ∧ (ReadyRun select view left ↔ ReadyRun select view right) := by
  induction same with
  | refl _ => exact ⟨rfl, Iff.rfl⟩
  | adjacent before after first second apart =>
    refine ⟨swap_after_any_prefix view before after first second apart, ?_⟩
    rw [ready_run_append select view before, ready_run_append select view before,
      legal_swap select (run view before) first second after apart]
  | trans _ _ leftIH rightIH => exact ⟨leftIH.1.trans rightIH.1, leftIH.2.trans rightIH.2⟩

def appendOccurrence (view : View Member Entry) (member : Member) (entry : Entry) :
    View Member Entry :=
  { view with store := Function.update view.store member (view.store member ++ [entry]) }

/-- In contrast to deleting a bystander before selected occurrences, a
true unselected append keeps even the old raw ranks. The input describes
the actual append with a fixed itinerary; an equal observed prefix on
its own is not a warrant to infer that operation. -/
theorem observed_after_unselected_append (select : Entry → Bool) (view : View Member Entry)
    (member : Member) (entry : Entry)
    (boundary : view.imported member ≤ (view.store member).length)
    (ignored : select entry = false) :
    observe select (appendOccurrence view member entry) = observe select view := by
  let grown := appendOccurrence view member entry
  let edit : Erasure Member := ⟨member, (view.store member).length⟩
  have ready : Ready select grown edit := by
    refine ⟨entry, ?_, ignored⟩
    simp [grown, appendOccurrence, edit]
  have back : erase grown edit = view := by
    have restored : (view.store member ++ [entry]).eraseIdx (view.store member).length =
        view.store member := by
      simpa using erase_at_split (view.store member) [] entry
    simp [erase, grown, appendOccurrence, edit, restored, rebase, Nat.not_lt_of_ge boundary]
  have sameRanks : (observe select grown).map (rebaseReceipt member edit.rank) =
      observe select grown := by
    have mapEq : (observe select grown).map (rebaseReceipt member edit.rank) =
        (observe select grown).map id := by
      apply List.map_congr_left
      intro ⟨owner, rank, atom⟩ found
      by_cases named : owner = member
      · subst owner
        have position : (grown.store member)[rank]? = some atom :=
          ((word_exact ..).mp found).choose_spec.2.2.2.2.2
        have inside := (List.getElem?_eq_some_iff.mp position).choose
        have inside' : rank < (view.store member).length + 1 := by
          simpa [grown, appendOccurrence] using inside
        have atMost : rank ≤ (view.store member).length := Nat.le_of_lt_succ inside'
        simp [rebaseReceipt, rebase, edit, Nat.not_lt_of_ge atMost]
      · simp [rebaseReceipt, named]
    simpa only [List.map_id] using mapEq
  change observe select grown = observe select view
  rw [← sameRanks, ← observed_after select grown edit ready, back]

def appendSuffixes (view : View Member Entry) (suffixes : Member → List Entry) :
    View Member Entry :=
  { view with store := fun member => view.store member ++ suffixes member }

omit [DecidableEq Member] in
private theorem visit_appended (select : Entry → Bool) (store suffixes : Member → List Entry)
    (member : Member) (lower before after : Nat)
    (agree : ∀ i < (store member).length, i < after ↔ i < before)
    (ignored : ∀ atom ∈ suffixes member, select atom = false) :
    visit (fun m => store m ++ suffixes m) select ⟨member, lower, after⟩ =
      visit store select ⟨member, lower, before⟩ := by
  simp only [visit, List.zipIdx_append, Nat.zero_add, List.filterMap_append]
  have suffixEmpty : ((suffixes member).zipIdx (store member).length).filterMap
      (fun (atom, i) => if lower ≤ i ∧ i < after ∧ select atom = true
        then some (i, atom) else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro ⟨atom, i⟩ seen
    simp [ignored atom (List.fst_mem_of_mem_zipIdx seen)]
  rw [suffixEmpty, List.append_nil]
  apply List.filterMap_congr
  intro ⟨atom, i⟩ seen
  have past := agree i (List.mem_zipIdx' seen).1
  simp [past]

omit [DecidableEq Member] in
/-- In a fixed itinerary, classifying only the actual new suffixes
is sufficient to retain the ordered word, including its local ranks.
No claim about the prior source revision or authority is retained. -/
theorem observed_after_suffixes (select : Entry → Bool) (view : View Member Entry)
    (suffixes : Member → List Entry)
    (ignored : ∀ member atom, atom ∈ suffixes member → select atom = false) :
    observe select (appendSuffixes view suffixes) = observe select view := by
  have own (m : Member) :
      visit (fun n => view.store n ++ suffixes n) select
        ⟨m, view.imported m, (view.store m ++ suffixes m).length⟩ =
      visit view.store select ⟨m, view.imported m, (view.store m).length⟩ := by
    apply visit_appended
    · intro i earlier
      simp only [List.length_append]
      omega
    · exact ignored m
  have prefixRead :
      visit (fun n => view.store n ++ suffixes n) select
        ⟨view.root, 0, view.imported view.root⟩ =
      visit view.store select ⟨view.root, 0, view.imported view.root⟩ :=
    visit_appended select view.store suffixes view.root 0 _ _
      (fun _ _ => Iff.rfl) (ignored view.root)
  simp only [observe, appendSuffixes, itinerary_eq, word, List.flatMap_cons, List.flatMap_map,
    own, prefixRead]

namespace Controls

def raw : View Unit Nat := ⟨fun _ => [1,2,7], fun _ => 0, (), []⟩
def keep : Nat → Bool := (· == 7)
def early : Erasure Unit := ⟨(),0⟩
def later : Erasure Unit := ⟨(),1⟩

/-- Even unselected deletions at different original ranks are not
independent when a previous removal can move a selected occurrence. -/
theorem two_unselected_ranks_in_one_member_can_conflict :
    Ready keep raw early ∧ Ready keep raw later ∧
      ¬ Ready keep (erase raw early) later ∧
      ReadyRun keep raw [later, early] ∧
      observe keep (run raw [later, early]) = [((),0,7)] := by
  simp [raw, keep, early, later, ReadyRun, Ready, erase, observe, itinerary_eq, word, visit,
    tag, rebase, run]

def linked : View Bool Nat :=
  ⟨fun m => if m then [7,2,7] else [1,7,7], fun m => if m then 1 else 0, false, [true]⟩
def onRoot : Erasure Bool := ⟨false,0⟩
def onLink : Erasure Bool := ⟨true,1⟩

theorem swapping_members_keeps_duplicate_readback :
    ReadyRun keep linked [onRoot, onLink] ∧ ReadyRun keep linked [onLink, onRoot] ∧
      observe keep (run linked [onRoot, onLink]) = [(false,0,7), (false,1,7), (true,1,7)] ∧
      observe keep (run linked [onRoot, onLink]) = observe keep (run linked [onLink, onRoot]) := by
  have equivalent := swapped_histories keep linked
    (IndependentSwaps.adjacent [] [] onRoot onLink (by decide_cbv))
  have ready : ReadyRun keep linked [onRoot, onLink] := by
    simp [ReadyRun, Ready, erase, linked, keep, onRoot, onLink, Function.update_of_ne]
  refine ⟨ready, equivalent.2.mp ready, ?_, congrArg (observe keep) equivalent.1⟩
  decide_cbv

/-- This equivalence has an endpoint observer. Reading between the two
edits reveals which member was edited first. -/
theorem intermediate_readback_still_observes_order :
    observe keep (erase linked onRoot) ≠ observe keep (erase linked onLink) := by
  decide_cbv

theorem data_suffixes_leave_all_duplicate_ranks_in_place :
    observe keep (appendSuffixes linked (fun m => if m then [8, 8] else [9])) =
      [(false,1,7), (false,2,7), (true,2,7)] := by
  rw [observed_after_suffixes]
  · decide_cbv
  · intro m
    cases m <;> simp [keep]

theorem adding_a_duplicate_equation_is_not_a_data_suffix :
    observe keep (appendSuffixes linked (fun m => if m then [7] else [9])) =
      [(false,1,7), (false,2,7), (true,2,7), (true,3,7)] ∧
      observe keep (appendSuffixes linked (fun m => if m then [7] else [9])) ≠
        observe keep linked := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorEditTraces
