module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredRuleReadback
import Mathlib.Data.List.Nodup
import all Init.Data.List.Pairwise

/-!
# Readback of a RuleC frame's fresh openings

The written premises determine the lexical path of each leaf. RuleC
records its frame's acquired names and the names visible at each visited
leaf. A reader checks those uses against the written path. Logical names
are assigned above the source frontier, independently of native handles.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredOpeningReceipts

open RuleFileReader (PaperPrem)
open TCalcSpec (Term)
open TCalcSpec.Theory (ScopedPrem)
open ScopedCalls (Judgment)

structure Leaf where
  written : Nat
  slots : List Nat
  deriving DecidableEq

structure Opening where
  binder : Nat
  body : List PaperPrem

structure Layout where
  clause : String := ""
  openings : Array Opening := #[]
  leaves : Array Leaf := #[]

def Layout.allocations (layout : Layout) : Nat := layout.openings.size

mutual

def Layout.visit (written : Nat) (active : List Nat) (layout : Layout) : PaperPrem → Layout
  | .fresh binder body =>
      let slot := layout.allocations
      visitGroup written (slot :: active) {layout with openings := layout.openings.push ⟨binder, body⟩} body
  | .withAssump _ _ body | .reset _ body => visitGroup written active layout body
  | .atom .. | .equal .. | .neq .. | .absent _ | .empty _ | .each .. =>
      {layout with leaves := layout.leaves.push ⟨written, active⟩}

def Layout.visitGroup (written : Nat) (active : List Nat) (layout : Layout) : List PaperPrem → Layout
  | [] => layout
  | premise :: later => visitGroup written active (visit written active layout premise) later

end

def Layout.ofClause (paper : AuthoredPaper.Paper) (clause : Nat) : Option Layout := do
  let rule ← paper.clause clause
  let positions ← paper.premisePositions clause
  if positions.size = rule.prems.length then
    some ((rule.prems.zip positions.toList).foldl (fun layout (premise, written) =>
      layout.visit written [] premise) {clause := rule.name})
  else none

def Layout.PathsOrdered (layout : Layout) : Prop :=
  ∀ leaf ∈ layout.leaves.toList, leaf.slots.Pairwise (· > ·)

private theorem pushLeaf_ordered {layout : Layout} (recorded : layout.PathsOrdered) (leaf : Leaf)
    (path : leaf.slots.Pairwise (· > ·)) :
    ({layout with leaves := layout.leaves.push leaf} : Layout).PathsOrdered := by
  intro found present
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at present
  rcases present with earlier | rfl
  · exact recorded found earlier
  · exact path

mutual

private theorem Layout.visit_ordered (written : Nat) (active : List Nat) (layout : Layout)
    (recorded : layout.PathsOrdered) (path : active.Pairwise (· > ·))
    (bounded : ∀ slot ∈ active, slot < layout.allocations) : ∀ premise,
    layout.allocations ≤ (layout.visit written active premise).allocations ∧
      (layout.visit written active premise).PathsOrdered
  | .fresh binder body => by
      let extended : Layout := {layout with openings := layout.openings.push ⟨binder, body⟩}
      have extendsAt : extended.allocations = layout.allocations + 1 := by
        simp [extended, Layout.allocations]
      have extendsPath : (layout.allocations :: active).Pairwise (· > ·) := List.pairwise_cons.mpr ⟨bounded, path⟩
      have extendsBound : ∀ slot ∈ layout.allocations :: active, slot < extended.allocations := by
        rw [extendsAt]
        intro slot present
        rcases List.mem_cons.mp present with rfl | earlier
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (bounded slot earlier)
      obtain ⟨growth, ordered⟩ :=
        Layout.visitGroup_ordered written _ extended recorded extendsPath extendsBound body
      exact ⟨Nat.le_trans (extendsAt ▸ Nat.le_succ _) growth, ordered⟩
  | .withAssump _ _ body | .reset _ body =>
      Layout.visitGroup_ordered written active layout recorded path bounded body
  | .atom .. | .equal .. | .neq .. | .absent _ | .empty _ | .each .. =>
      ⟨Nat.le_refl _, pushLeaf_ordered recorded ⟨written, active⟩ path⟩

private theorem Layout.visitGroup_ordered (written : Nat) (active : List Nat) (layout : Layout)
    (recorded : layout.PathsOrdered) (path : active.Pairwise (· > ·))
    (bounded : ∀ slot ∈ active, slot < layout.allocations) : ∀ premises,
    layout.allocations ≤ (layout.visitGroup written active premises).allocations ∧
      (layout.visitGroup written active premises).PathsOrdered
  | [] => ⟨Nat.le_refl _, recorded⟩
  | p :: ps => by
      have ⟨growth, ordered⟩ := Layout.visit_ordered written active layout recorded path bounded p
      obtain ⟨more, result⟩ := Layout.visitGroup_ordered written active (layout.visit written active p)
        ordered path (fun n mem => Nat.lt_of_lt_of_le (bounded n mem) growth) ps
      exact ⟨Nat.le_trans growth more, result⟩

end

private theorem Layout.topPaths_ordered : ∀ (entries : List (PaperPrem × Nat)) (layout : Layout),
    layout.PathsOrdered → Layout.PathsOrdered
      (entries.foldl (fun layout (premise, written) => layout.visit written [] premise) layout)
  | [], _, h => h
  | (premise, written) :: more, layout, h => by
      have placed := Layout.visit_ordered written [] layout h .nil (by simp) premise
      exact Layout.topPaths_ordered more _ placed.2

/-- Source paths list inner openings before outer ones. Adding the same
frontier to their slots therefore puts each inner name beyond its owners. -/
theorem Layout.ofClause_paths {paper : AuthoredPaper.Paper} {clause : Nat} {layout : Layout}
    (read : Layout.ofClause paper clause = some layout) : layout.PathsOrdered := by
  unfold Layout.ofClause at read
  obtain ⟨rule, _, body⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨positions, _, built⟩ := Option.bind_eq_some_iff.mp body
  split at built
  · cases built
    exact Layout.topPaths_ordered (rule.prems.zip positions.toList) {clause := rule.name} (by simp [Layout.PathsOrdered])
  · cases built

structure Acquisition where
  frame : Nat
  slot : Nat
  word : Nat

structure Use where
  frame : Nat
  written : Nat
  prepared : Nat
  leaf : Nat
  /-- Native slot and native word, innermost first. -/
  bindings : List (Nat × Nat)

inductive Event where
  | enter (clause : String)
  | acquire (opening : Acquisition)
  | use (premise : Use)

structure ReadUse where
  written : Nat
  prepared : Nat
  leaf : Nat
  /-- Logical name and native word, innermost first. -/
  names : List (Nat × Nat)
  deriving DecidableEq

inductive ReadEvent where
  | enter (clause : String)
  | acquire (name word : Nat) (first : Bool)
  | use (premise : ReadUse)
  deriving DecidableEq

structure ReadTrace where
  frame : Option Nat
  slots : Array Nat
  events : List ReadEvent

def ReadTrace.uses (trace : ReadTrace) : List ReadUse := trace.events.filterMap fun
  | .use premise => some premise
  | .enter _ | .acquire .. => none

def readSlots (known : Array Nat) (slots : List Nat) : Option (List (Nat × Nat)) :=
  slots.mapM fun slot => (known[slot]?).map (slot, ·)

def readUse (layout : Layout) (frame frontier : Nat) (known : Array Nat) (use : Use) : Option ReadUse := do
  let site ← layout.leaves[use.leaf]?
  let expected ← readSlots known site.slots
  if use.frame = frame ∧ use.written = site.written ∧ use.bindings = expected then
    some ⟨site.written, use.prepared, use.leaf, expected.map (fun (slot, word) => (frontier + slot, word))⟩
  else none

structure ReadState where
  slots : Array Nat := #[]
  entered : Bool := false
  acquired : Nat := 0
  events : List ReadEvent := []

def readEvent (layout : Layout) (frame frontier : Nat) (occupied : List Nat) (state : ReadState) :
    Event → Option ReadState
  | .enter clause =>
      if clause = layout.clause ∧ (state.entered = false ∨ state.acquired = layout.allocations) then
        some {state with entered := true, acquired := 0, events := .enter clause :: state.events}
      else none
  | .acquire a =>
      if a.frame = frame ∧ state.entered = true ∧ a.slot = state.acquired ∧ a.slot < layout.allocations then
        match state.slots[a.slot]? with
        | some known =>
            if known = a.word then
              some {state with acquired := a.slot + 1, events := .acquire (frontier + a.slot) known false :: state.events}
            else none
        | none =>
            if a.slot = state.slots.size ∧ a.word ∉ occupied ∧ a.word ∉ state.slots.toList then
              let captured := ReadEvent.acquire (frontier + a.slot) a.word true
              some {state with slots := state.slots.push a.word, acquired := a.slot + 1, events := captured :: state.events}
            else none
      else none
  | .use premise => do
      if state.entered = true ∧ state.acquired = layout.allocations ∧ 0 < layout.allocations then
        let used ← readUse layout frame frontier state.slots premise
        return {state with events := .use used :: state.events}
      else none

/-- RuleC acquires its frame names before each premise walk. Waking a
rule again acquires the same names at the same slots. Both the acquisitions
and visited sites remain in the returned event order. -/
def readTrace (layout : Layout) (frontier : Nat) (occupied : List Nat) (trace : List Event) : Option ReadTrace := do
  let frame := trace.findSome? fun
    | .acquire first => some first.frame
    | _ => none
  let state ← trace.foldlM (readEvent layout (frame.getD 0) frontier occupied) {}
  if state.entered = true ∧ state.acquired = layout.allocations then
    some ⟨frame, state.slots, state.events.reverse⟩
  else none

theorem readUse_exact {layout : Layout} {frame frontier : Nat} {known : Array Nat} {use : Use} {out : ReadUse}
    (read : readUse layout frame frontier known use = some out) :
    ∃ site expected, layout.leaves[use.leaf]? = some site ∧ readSlots known site.slots = some expected ∧
      use.frame = frame ∧ use.written = site.written ∧ use.bindings = expected ∧
        out = ⟨site.written, use.prepared, use.leaf, expected.map (fun (slot, word) => (frontier + slot, word))⟩ := by
  unfold readUse at read
  obtain ⟨site, declared, remains⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨expected, names, tested⟩ := Option.bind_eq_some_iff.mp remains
  split at tested
  · next valid => exact ⟨site, expected, declared, names, valid.1, valid.2.1, valid.2.2, (Option.some.inj tested).symm⟩
  · cases tested

private theorem readSlots_member {known : Array Nat} : ∀ {slots raw},
    readSlots known slots = some raw → ∀ {entry : Nat × Nat}, entry ∈ raw → known[entry.1]? = some entry.2
  | [], _, read, _, found => by
      cases read
      exact False.elim (List.not_mem_nil found)
  | slot :: rest, _, read, entry, found => by
      simp only [readSlots, List.mapM_cons] at read
      obtain ⟨first, decoded, remains⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨later, restDecoded, complete⟩ := Option.bind_eq_some_iff.mp remains
      cases complete
      rcases List.mem_cons.mp found with rfl | inTail
      · obtain ⟨word, fromSlot, rfl⟩ := Option.map_eq_some_iff.mp decoded
        exact fromSlot
      · exact readSlots_member restDecoded inTail

private theorem readSlots_path {known : Array Nat} : ∀ {slots raw},
    readSlots known slots = some raw → raw.map Prod.fst = slots
  | [], _, read => by cases read; rfl
  | slot :: rest, _, read => by
      simp only [readSlots, List.mapM_cons] at read
      obtain ⟨entry, decoded, remainder⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨tail, tailRead, complete⟩ := Option.bind_eq_some_iff.mp remainder
      cases complete
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact congrArg (slot :: ·) (readSlots_path tailRead)

/-- A use of the same lexical opening at two sites carries the same
native name, even when the sites have different intervening contexts. -/
theorem shared_opening {layout : Layout} {frame frontier : Nat} {known : Array Nat}
    {a b : Use} {first second : ReadUse} {slot left right : Nat}
    (firstUse : readUse layout frame frontier known a = some first)
    (secondUse : readUse layout frame frontier known b = some second)
    (atFirst : (slot, left) ∈ a.bindings) (atSecond : (slot, right) ∈ b.bindings) : left = right := by
  obtain ⟨_, _, _, namesA, _, _, rawA, _⟩ := readUse_exact firstUse
  obtain ⟨_, _, _, namesB, _, _, rawB, _⟩ := readUse_exact secondUse
  have leftKnown : known[slot]? = some left := readSlots_member namesA (rawA ▸ atFirst)
  have rightKnown : known[slot]? = some right := readSlots_member namesB (rawB ▸ atSecond)
  exact Option.some.inj (leftKnown.symm.trans rightKnown)

private def KeepsSlots (before after : Array Nat) : Prop :=
  ∀ (slot word : Nat), before[slot]? = some word → after[slot]? = some word

def FreshSlots (occupied : List Nat) (slots : Array Nat) : Prop :=
  slots.toList.Nodup ∧ ∀ word ∈ slots.toList, word ∉ occupied

private theorem eventRead {layout : Layout} {frame frontier : Nat} {occupied : List Nat}
    {state next : ReadState} {event : Event}
    (accepted : readEvent layout frame frontier occupied state event = some next) :
    KeepsSlots state.slots next.slots ∧ next.events.length = state.events.length + 1 ∧
      (FreshSlots occupied state.slots → FreshSlots occupied next.slots) := by
  cases event with
  | enter clause =>
      simp only [readEvent] at accepted
      split at accepted
      · cases accepted
        exact ⟨fun _ _ h => h, rfl, id⟩
      · cases accepted
  | acquire a =>
      by_cases good : a.frame = frame ∧ state.entered = true ∧ a.slot = state.acquired ∧ a.slot < layout.allocations
      · rw [readEvent, ite_eq_left good] at accepted
        generalize state.slots[a.slot]? = slotValue at accepted
        cases slotValue with
        | some known =>
            by_cases same : known = a.word
            · simp only [ite_eq_left same] at accepted
              have kept := Option.some.inj accepted
              subst next
              exact ⟨fun _ _ h => h, rfl, id⟩
            · simp only [ite_eq_right same] at accepted
              cases accepted
        | none =>
            by_cases distinct : a.slot = state.slots.size ∧ a.word ∉ occupied ∧ a.word ∉ state.slots.toList
            · rw [ite_eq_left distinct] at accepted
              have pushed := Option.some.inj accepted
              subst next
              refine ⟨?_, rfl, ?_⟩
              · intro i word prior
                obtain ⟨below, equals⟩ := Array.getElem?_eq_some_iff.mp prior
                change (state.slots.push a.word)[i]? = some word
                rw [Array.getElem?_push_lt below, equals]
              · intro already
                simp only [FreshSlots, Array.toList_push, List.mem_append, List.mem_singleton]
                have separate : ∀ x ∈ state.slots.toList, ∀ y ∈ [a.word], x ≠ y := by
                  intro x known y singleton equal
                  exact distinct.2.2 ((equal.trans (List.mem_singleton.mp singleton)) ▸ known)
                refine ⟨List.nodup_append.mpr ⟨already.1, by simp, separate⟩, ?_⟩
                intro word found
                rcases found with old | rfl
                · exact already.2 word old
                · exact distinct.2.1
            · rw [ite_eq_right distinct] at accepted
              cases accepted
      · rw [readEvent, ite_eq_right good] at accepted
        cases accepted
  | use premise =>
      simp only [readEvent] at accepted
      split at accepted
      · obtain ⟨used, _, rest⟩ := Option.bind_eq_some_iff.mp accepted
        cases rest
        exact ⟨fun _ _ h => h, rfl, id⟩
      · cases accepted

private theorem readSlots_kept {before after : Array Nat} (kept : KeepsSlots before after) :
    ∀ {slots raw}, readSlots before slots = some raw → readSlots after slots = some raw
  | [], _, h => h
  | slot :: rest, _, h => by
      simp only [readSlots, List.mapM_cons] at h ⊢
      obtain ⟨first, selected, more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨later, restRead, exactList⟩ := Option.bind_eq_some_iff.mp more
      cases exactList
      obtain ⟨word, fromSlot, rfl⟩ := Option.map_eq_some_iff.mp selected
      have tail := readSlots_kept kept restRead
      simp only [readSlots] at tail
      simp [kept slot word fromSlot, tail]

private theorem readUse_kept {layout : Layout} {frame frontier : Nat} {before after : Array Nat}
    {premise : Use} {out : ReadUse} (kept : KeepsSlots before after)
    (read : readUse layout frame frontier before premise = some out) :
    readUse layout frame frontier after premise = some out := by
  obtain ⟨site, raw, found, allocated, framed, written, bindings, rfl⟩ := readUse_exact read
  have retained := readSlots_kept kept allocated
  simp [readUse, found, retained, framed, written, bindings]

private theorem passedUse {layout : Layout} {frame frontier : Nat} {occupied : List Nat}
    {state next : ReadState} {premise : Use}
    (accepted : readEvent layout frame frontier occupied state (.use premise) = some next) :
    ∃ out, readUse layout frame frontier state.slots premise = some out := by
  simp only [readEvent] at accepted
  split at accepted
  · obtain ⟨out, read, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨out, read⟩
  · cases accepted

private theorem retainedUses (layout : Layout) (frame frontier : Nat) (occupied : List Nat) :
    ∀ {events : List Event} {state next : ReadState},
      events.foldlM (readEvent layout frame frontier occupied) state = some next →
        KeepsSlots state.slots next.slots ∧
          ∀ premise, Event.use premise ∈ events → ∃ out, readUse layout frame frontier next.slots premise = some out
  | [], _, _, accepted => by
      cases accepted
      exact ⟨fun _ _ h => h, by simp⟩
  | event :: later, _, _, accepted => by
      simp only [List.foldlM_cons] at accepted
      obtain ⟨middle, nextEvent, complete⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨stable, laterUses⟩ := retainedUses layout frame frontier occupied complete
      have kept := (eventRead nextEvent).1
      have allKept : KeepsSlots _ _ := fun n word read => stable n word (kept n word read)
      refine ⟨allKept, fun premise member => ?_⟩
      rcases List.mem_cons.mp member with rfl | inLater
      · obtain ⟨_, read⟩ := passedUse nextEvent
        exact ⟨_, readUse_kept allKept read⟩
      · exact laterUses premise inLater

private theorem retainedEvents (layout : Layout) (frame frontier : Nat) (occupied : List Nat) :
    ∀ {events : List Event} {state next : ReadState},
      events.foldlM (readEvent layout frame frontier occupied) state = some next →
        next.events.length = state.events.length + events.length ∧
          (FreshSlots occupied state.slots → FreshSlots occupied next.slots)
  | [], _, _, accepted => by cases accepted; exact ⟨(Nat.add_zero _).symm, id⟩
  | _ :: later, _, _, accepted => by
      simp only [List.foldlM_cons] at accepted
      obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp accepted
      have step := eventRead first
      have following := retainedEvents layout frame frontier occupied rest
      refine ⟨?_, following.2 ∘ step.2.2⟩
      rw [following.1, step.2.1]
      simp only [List.length_cons]
      omega

/-- Readback keeps every event in the receipt, including reacquisitions. -/
theorem eventCount {layout : Layout} {frontier : Nat} {occupied : List Nat} {events : List Event} {out : ReadTrace}
    (read : readTrace layout frontier occupied events = some out) : out.events.length = events.length := by
  simp only [readTrace] at read
  obtain ⟨state, consumed, final⟩ := Option.bind_eq_some_iff.mp read
  split at final
  · cases final
    simpa only [List.length_reverse, List.length_nil, Nat.zero_add] using
      (retainedEvents layout _ frontier occupied consumed).1
  · cases final

/-- A successful receipt introduces distinct words disjoint from the
caller's supplied live words. Reacquisitions can only retrieve those words. -/
theorem freshSlots {layout : Layout} {frontier : Nat} {occupied : List Nat} {events : List Event} {out : ReadTrace}
    (read : readTrace layout frontier occupied events = some out) : FreshSlots occupied out.slots := by
  simp only [readTrace] at read
  obtain ⟨state, consumed, final⟩ := Option.bind_eq_some_iff.mp read
  split at final
  · cases final
    exact (retainedEvents layout _ frontier occupied consumed).2 (by simp [FreshSlots])
  · cases final

theorem readTrace_use {layout : Layout} {frontier : Nat} {occupied : List Nat} {events : List Event}
    {out : ReadTrace} {premise : Use} (read : readTrace layout frontier occupied events = some out)
    (member : Event.use premise ∈ events) : ∃ checked,
      readUse layout (out.frame.getD 0) frontier out.slots premise = some checked := by
  simp only [readTrace] at read
  obtain ⟨state, consumed, final⟩ := Option.bind_eq_some_iff.mp read
  split at final
  · cases final
    exact (retainedUses layout _ frontier occupied consumed).2 premise member
  · cases final

/-- A trace binds the lexical path of the visited source premise, in
innermost-to-outermost order. -/
theorem trace_path_order {paper : AuthoredPaper.Paper} {clause frontier : Nat} {layout : Layout}
    {occupied : List Nat} {events : List Event} {out : ReadTrace} {premise : Use}
    (source : Layout.ofClause paper clause = some layout)
    (read : readTrace layout frontier occupied events = some out) (visited : Event.use premise ∈ events) :
    (premise.bindings.map Prod.fst).Pairwise (· > ·) := by
  obtain ⟨_, useRead⟩ := readTrace_use read visited
  obtain ⟨site, _, declared, raw, _, _, binding, _⟩ := readUse_exact useRead
  have present : site ∈ layout.leaves.toList :=
    List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using declared)
  rw [binding, readSlots_path raw]
  exact Layout.ofClause_paths source site present

/-- The source name bound at an opening is the caller's frontier, or one
above its nearest enclosing name. -/
def localFrontier (frontier : Nat) : List (Nat × Nat) → Nat
  | [] => frontier
  | (owner, _) :: _ => frontier + owner + 1

theorem trace_local_frontier {paper : AuthoredPaper.Paper} {clause frontier : Nat} {layout : Layout}
    {occupied : List Nat} {events : List Event} {out : ReadTrace} {premise : Use}
    {inner outer : List (Nat × Nat)} {slot word : Nat}
    (source : Layout.ofClause paper clause = some layout)
    (read : readTrace layout frontier occupied events = some out) (visited : Event.use premise ∈ events)
    (located : premise.bindings = inner ++ (slot, word) :: outer) :
    localFrontier frontier outer ≤ frontier + slot := by
  cases outer with
  | nil => exact Nat.le_add_right _ _
  | cons enclosing rest =>
      have order := trace_path_order source read visited
      rw [located, List.map_append, List.pairwise_append] at order
      have suffix := order.2.1
      simp only [List.map_cons, List.pairwise_cons] at suffix
      have before := suffix.1 enclosing.1 List.mem_cons_self
      change frontier + enclosing.1 + 1 ≤ frontier + slot
      omega

/-- Later acquisitions cannot change the raw word used earlier at a
lexical slot. The claim is about the observed uses in a whole accepted trace. -/
theorem trace_shared_opening {layout : Layout} {frontier : Nat} {occupied : List Nat} {events : List Event}
    {out : ReadTrace} {a b : Use} {slot left right : Nat}
    (read : readTrace layout frontier occupied events = some out)
    (firstUse : Event.use a ∈ events) (secondUse : Event.use b ∈ events)
    (atFirst : (slot, left) ∈ a.bindings) (atSecond : (slot, right) ∈ b.bindings) : left = right := by
  obtain ⟨_, readA⟩ := readTrace_use read firstUse
  obtain ⟨_, readB⟩ := readTrace_use read secondUse
  exact shared_opening readA readB atFirst atSecond

theorem readUse_frontier {layout : Layout} {frame frontier : Nat} {known : Array Nat}
    {use : Use} {out : ReadUse} {name word : Nat}
    (read : readUse layout frame frontier known use = some out) (observed : (name, word) ∈ out.names) :
    frontier ≤ name := by
  obtain ⟨site, raw, _, _, _, _, _, rfl⟩ := readUse_exact read
  obtain ⟨⟨slot, native⟩, _, exactName⟩ := List.mem_map.mp observed
  have same := congrArg Prod.fst exactName
  change frontier + slot = name at same
  omega

/-- An observed name can use a body projection qualified at the source
frontier. A projection known only at unspecified cofinite names does not
provide the `atFrontier` premise. -/
theorem read_actual_premise {sig : AuthoredGrounding.Signature} {layout : Layout} {frame frontier : Nat}
    {known : Array Nat} {use : Use} {out : ReadUse} {name word : Nat}
    {source : Nat → ScopedPrem String Term} {target : Nat → ScopedPrem Nat Judgment}
    (read : readUse layout frame frontier known use = some out) (observed : (name, word) ∈ out.names)
    (atFrontier : ∀ n, frontier ≤ n → sig.ReadsPremise (source n) (target n)) :
    sig.ReadsPremise (source name) (target name) := atFrontier name (readUse_frontier read observed)

/-- A binding cited in a trace selects the body at its logical slot,
using the source's proof of coverage above the frontier. -/
theorem trace_actual_premise {sig : AuthoredGrounding.Signature} {layout : Layout} {frontier : Nat}
    {occupied : List Nat} {events : List Event} {out : ReadTrace} {premise : Use} {slot word : Nat}
    {source : Nat → ScopedPrem String Term} {target : Nat → ScopedPrem Nat Judgment}
    (read : readTrace layout frontier occupied events = some out) (visited : Event.use premise ∈ events)
    (binding : (slot, word) ∈ premise.bindings)
    (atFrontier : ∀ n, frontier ≤ n → sig.ReadsPremise (source n) (target n)) :
    sig.ReadsPremise (source (frontier + slot)) (target (frontier + slot)) := by
  obtain ⟨checked, useRead⟩ := readTrace_use read visited
  have seen : (frontier + slot, word) ∈ checked.names := by
    obtain ⟨_, _, _, _, _, _, raw, rfl⟩ := readUse_exact useRead
    exact List.mem_map.mpr ⟨(slot, word), raw ▸ binding, rfl⟩
  exact read_actual_premise useRead seen atFrontier

/-- Choose logical names above the names of the caller, independently of
the native words used for the same names. -/
def supportFrontier (support : List (Nat × Nat)) : Nat :=
  support.foldr (fun binding frontier => max (binding.1 + 1) frontier) 0

def readFromSupport (layout : Layout) (support : List (Nat × Nat)) (events : List Event) : Option ReadTrace :=
  readTrace layout (supportFrontier support) (support.map Prod.snd) events

private theorem belowSupportFrontier {binding : Nat × Nat} : ∀ {support},
    binding ∈ support → binding.1 < supportFrontier support
  | [], member => (List.not_mem_nil member).elim
  | _ :: later, member => by
      rcases List.mem_cons.mp member with rfl | inTail
      · exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (belowSupportFrontier (support := later) inTail) (Nat.le_max_right _ _)

/-- At a visited opening, the logical name is above every name in the
captured support and the native word is distinct from every native owner
in that same support. -/
theorem trace_disjoint_support {layout : Layout} {support : List (Nat × Nat)} {events : List Event}
    {out : ReadTrace} {premise : Use} {slot word : Nat} {owner : Nat × Nat}
    (read : readFromSupport layout support events = some out) (visited : Event.use premise ∈ events)
    (binding : (slot, word) ∈ premise.bindings) (ambient : owner ∈ support) :
    owner.1 < supportFrontier support + slot ∧ owner.2 ≠ word := by
  obtain ⟨_, accepted⟩ := readTrace_use read visited
  obtain ⟨_, _, _, names, _, _, raw, _⟩ := readUse_exact accepted
  have entry := readSlots_member names (raw ▸ binding)
  have wordInSlots : word ∈ out.slots.toList :=
    List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using entry)
  exact ⟨Nat.lt_of_lt_of_le (belowSupportFrontier ambient) (Nat.le_add_right _ _),
    fun equal => (freshSlots read).2 word wordInSlots (equal ▸ List.mem_map.mpr ⟨owner, ambient, rfl⟩)⟩

#print axioms shared_opening
#print axioms trace_shared_opening
#print axioms trace_local_frontier
#print axioms trace_disjoint_support
#print axioms trace_actual_premise
#print axioms eventCount
#print axioms freshSlots
#print axioms Layout.ofClause_paths

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredOpeningReceipts
