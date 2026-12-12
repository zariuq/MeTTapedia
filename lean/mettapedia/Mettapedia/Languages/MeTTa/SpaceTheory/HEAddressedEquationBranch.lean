module

public import Mettapedia.Languages.MeTTa.HE.ContextualData
public import Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier
public import Mettapedia.Languages.MeTTa.HE.RecursiveMachine
public import Mettapedia.Languages.MeTTa.OSLFCore.Bridge
public import Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication

/-! # The HE equation branch as an addressed Transform publication

HE looks up a whole frontier and retains it. Consuming its head schedules
a producer and keeps the remaining alternatives in a continuation. Here
the selected declaration is read at its *pinned occurrence*. The write
updates just the addressed control slot, before recursive body evaluation.
This is not eager replacement of arbitrary syntax by a printed RHS. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationBranch
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.OSLFCore.Bridge.GroundData (encode encode_injective)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed Spec.Eval.Steps
open RecursiveTasks.Contextual (Task Continuation Control)
open RecursiveMachine.Contextual (LocalStepWith)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues (tree tree_injective)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication (writeAt literal_output)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)

def atomCode (a : Atom) : Tree := tree (encode a)
def packet (t : Task) (stack : List Continuation) :=
  atomCode (ContextualData.pair ContextualData.taskData ContextualData.stackData (t,stack))

theorem packet_exact {x y : Task} {s t : List Continuation} :
    packet x s = packet y t ↔ x=y ∧ s=t := by
  constructor
  · intro eq
    have same := ContextualData.pair_injective ContextualData.taskData_injective
      ContextualData.stackData_injective (encode_injective (tree_injective eq))
    exact Prod.mk.inj same
  · rintro ⟨rfl,rfl⟩; rfl

structure Call where
  live : List Atom
  scope : List String
  original : Entry.Value
  expected : Atom
  activation : Frame
  stack : List Continuation

def pending (c : Call) (ws : List EquationWork) : Task :=
  .equations c.live c.scope c.original c.expected c.activation ws
def producer (p : Completed.Policy) (c : Call) (w : EquationWork) (out : Frame) : Task :=
  .boundary (c.expected::c.live) c.scope (some c.original.erase) .producer
    (out.read p (Entry.Value.ofAtom w.body)) out
def later (c : Call) (rest : List EquationWork) : List Continuation :=
  .boundaryBatch c.live c.scope none (.returned c.original c.expected) ::
  .append (pending c rest) :: c.stack
def ready (p : Completed.Policy) (c : Call) (w : EquationWork) (out : Frame) : Prop :=
  out.bindings = w.bindings ∧ Entry.Value.UnifyRel p.rebuilding c.activation.environment
    c.original (Entry.Value.ofAtom w.pattern) out.environment

/-- Invert the independent HE constructor. The current space need not be
the space that supplied the already captured alternatives. -/
private theorem schedule_inv (svc : ArgumentService) (now : Space) (d : Spec.Eval.GroundedDispatch)
    (lookup : CastLookup) (p : Completed.Policy) (c : Call) (w : EquationWork)
    (rest : List EquationWork) {target : Control × List Continuation}
    (h : LocalStepWith svc now d lookup p (.work (pending c (w::rest)),c.stack) target) :
    ∃ out, target = (.work (producer p c w out),later c rest) ∧ ready p c w out := by
  cases h with | equationsCons binds unified => exact ⟨_,rfl,binds,unified⟩

theorem schedules_iff (svc : ArgumentService) (now : Space) (d : Spec.Eval.GroundedDispatch)
    (lookup : CastLookup) (p : Completed.Policy) (c : Call) (w : EquationWork)
    (rest : List EquationWork) (out : Frame) :
    LocalStepWith svc now d lookup p (.work (pending c (w::rest)),c.stack)
      (.work (producer p c w out),later c rest) ↔ ready p c w out := by
  constructor
  · intro step
    obtain ⟨other,same,valid⟩ := schedule_inv svc now d lookup p c w rest step
    have tasks := Control.work.inj (congrArg Prod.fst same)
    have frames : out = other := (Task.boundary.inj tasks).2.2.2.2.2
    exact frames.symm ▸ valid
  · rintro ⟨binds,unified⟩; exact .equationsCons binds unified

def raw (w : EquationWork) : Atom := .expression [.symbol "=",w.left,w.right]

/-- Store-local IDs keep different occurrences distinct, including equal
equations. The backing store can keep a captured declaration alive even if
it is absent from the current lookup space. -/
structure Held {O : Type} (snapshot : Space) (st : Store O) (id : Nat → O) : Prop where
  atIndex : ∀ i a, snapshot.atoms[i]? = some a → id i ∈ st.live ∧ st.label (id i) = atomCode a
  distinct : ∀ i j, i < snapshot.atoms.length → j < snapshot.atoms.length → id i = id j → i=j

def citations {O : Type} (id : Nat → O) (dst : Address O) (ws : List EquationWork) :=
  ws.map (fun w => (id w.position,dst,raw w))

def tickets {O : Type} (id : Nat → O) (dst : Address O) (ws : List EquationWork) :=
  ws.map (fun w => (id w.position,dst,ContextualData.equationWorkData w))

/-- Two actual frontier allocations, even with the same numeric seed,
cannot identify a retained private from the first use with a local of the
second. Within the second use, repeated occurrences of one name still
refer to one variable. Only live names need to be retained. -/
theorem open_next {scope : List String} (first : EquationBatchAllocation.Allocation scope)
    (used extra : List String) (s : Space) (c : Call) (seed : Nat) :
    let keep := used.map first.name ++ extra
    let second := EquationBatchAllocation.allocate s
      (EquationBatchAllocation.protectedNames keep (c.expected::c.live) c.original.erase c.activation.bindings) seed
    (∀ x ∈ used, ∀ y, first.name x ≠ second.name y) ∧
      ∀ a b, second.name a = second.name b ↔ a=b := by
  intro keep second
  refine ⟨?_,fun a b => second.injective.eq_iff⟩
  intro x hx y same
  apply second.avoids y
  unfold EquationBatchAllocation.protectedNames
  apply List.mem_append_left
  change second.name y ∈ used.map first.name ++ extra
  rw [← same]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem tickets_injective {O : Type} (id : Nat → O) (dst : Address O) :
    Function.Injective (tickets id dst) := by
  apply List.map_injective_iff.mpr
  intro x y h; exact ContextualData.equationWorkData_injective (congrArg (fun p => p.2.2) h)

/-- A tri-state reference for checked evaluation. No coverage certificate
means no comparison, not zero equations. This is a comparator for one
fresh-name convention; independent fresheners must transport their frames. -/
def compareWord {O : Type} [DecidableEq O] (s : Space) (c : Call) (retained : List String)
    (seed fuel : Nat) (id : Nat → O) (dst : Address O) (claimed : List (O × Address O × Atom)) :
    Option Bool :=
  (CheckedEquationFrontier.query s retained (c.expected::c.live) c.original.erase
    c.activation.bindings seed fuel).map (fun ws => decide (tickets id dst ws = claimed))

theorem compared {O : Type} [DecidableEq O] {s : Space} {c : Call} {retained : List String}
    {seed fuel : Nat} {id : Nat → O} {dst : Address O} {claimed : List (O × Address O × Atom)}
    (hit : compareWord s c retained seed fuel id dst claimed = some true) :
    ∃ ws, CheckedEquationFrontier.query s retained (c.expected::c.live) c.original.erase
            c.activation.bindings seed fuel = some ws ∧
      EquationFrontierRel s (c.expected::c.live) c.original.erase c.activation.bindings ws ∧
      tickets id dst ws = claimed := by
  unfold compareWord at hit
  cases h : CheckedEquationFrontier.query s retained (c.expected::c.live) c.original.erase
      c.activation.bindings seed fuel with
  | none => simp [h] at hit
  | some ws => exact ⟨ws,rfl,CheckedEquationFrontier.query_sound h,by simpa [h] using hit⟩

/-- Supply the frontier premise of `replay_iff` from an executable check
of a proposed word. This compares the whole word, not independent
membership tests that would accept a missing or duplicated alternative. -/
theorem frontier_of_comparison {O : Type} [DecidableEq O] {s : Space} {c : Call} {ns seed fuel}
    {id : Nat → O} {dst : Address O} {ws : List EquationWork}
    (yes : compareWord s c ns seed fuel id dst (tickets id dst ws) = some true) :
    EquationFrontierRel s (c.expected::c.live) c.original.erase c.activation.bindings ws := by
  obtain ⟨actual,_,valid,h⟩ := compared yes
  exact tickets_injective id dst h ▸ valid

theorem different_origins {O : Type} {s : Space} {st : Store O} {id : Nat → O}
    (pins : Held s st id) {i j : Nat} {left right : Atom}
    (a : s.atoms[i]? = some left) (b : s.atoms[j]? = some right) (ne : i ≠ j) :
    id i ≠ id j := fun same =>
      ne (pins.distinct i j (List.getElem?_eq_some_iff.mp a).1 (List.getElem?_eq_some_iff.mp b).1 same)

/-- Any two completed readings report the same ordered declaration IDs,
destination and raw schemas. This does not equate private frame spellings. -/
theorem citations_exact {O : Type} {s : Space} {live q env first second}
    (a : EquationFrontierRel s live q env first) (b : EquationFrontierRel s live q env second)
    (id : Nat → O) (dst : Address O) : citations id dst first = citations id dst second := by
  have equal := a.source_related b
  clear a b
  induction equal with
  | nil => rfl
  | cons h _ ih => simp only [citations,List.map_cons,List.cons.injEq] at ih ⊢
                   exact ⟨by simp [raw,h.1,h.2.1,h.2.2],ih⟩

/-- A completed empty ordinary lookup returns its original value and
activation. It schedules no equation body; this is not an out-of-fuel rule. -/
theorem empty_returns (svc : ArgumentService) (now : Space) (d : Spec.Eval.GroundedDispatch)
    (lookup : CastLookup) (p : Completed.Policy) (c : Call)
    (ordinary : ¬ IsErrorRel c.original.erase) (nongrounded : NonGroundedCallRel d c.original.erase)
    (empty : EquationFrontierRel now (c.expected::c.live) c.original.erase c.activation.bindings []) :
    LocalStepWith svc now d lookup p
      (.work (.call c.live c.scope c.original c.expected c.activation),c.stack)
      (.returning [(c.original,c.activation)],c.stack) := .callAbsent ordinary nongrounded empty

variable {O : Type} [DecidableEq O]

/-- Every checked branch cites the actual source schema and its hygienic
match, proves the contextual unifier, and admits the *named* read/take.
The anonymous firing alone could not distinguish equal declarations. -/
def checked (snap : Space) (st outStore : Store O) (id : Nat → O) (dst : Address O)
    (pol : RulePositions.Policy) (p : Completed.Policy) (c : Call) (w : EquationWork)
    (rest : List EquationWork) (out : Frame) (k : EquationStore Tree) : Prop :=
  let decl := atomCode (raw w)
  let old := packet (pending c (w::rest)) c.stack
  let next := packet (producer p c w out) (later c rest)
  (∃ matchFrame, EquationQueryOccurrenceRel snap (c.expected::c.live) c.original.erase
    c.activation.bindings w.position w.left w.right w.pattern w.body matchFrame w.body w.bindings) ∧
  ready p c w out ∧
  (ScopedTransferFiring.receipt (id w.position,[]) dst decl old next).Admits ground
    (expose pol (Interchange.state () k st)) ∧
  ∃ k', Fires (E := Extensions.identity.{0,0,0,0} ground)
    (.parts pol (ScopedTransferFiring.code decl old next)) ground
    (Interchange.state () k st) (Interchange.state () k' outStore) (writeAt dst)

/-- Knowing the address of a subterm does not authorize evaluating there. -/
theorem hidden_cannot_fire (snap : Space) (st after : Store O) (id : Nat → O) (dst : Address O)
    (pol : RulePositions.Policy) (p : Completed.Policy) (c : Call) (w : EquationWork)
    (rest : List EquationWork) (out : Frame) (k : EquationStore Tree)
    (blocked : RulePositions.probe pol (st.label dst.1) dst.2 = none) :
    ¬checked snap st after id dst pol p c w rest out k := by
  rintro ⟨_,_,admission,_⟩
  let state := Interchange.state () k st
  have absent : Slot.site dst ∉ (expose pol state).present := by
    intro mem
    have allowed := ((site_iff pol state dst.1 dst.2).mp mem).2
    simp [state,Interchange.state,blocked] at allowed
  have valid := (RootCommit.validate_iff ..).mpr admission.2.1
  change RootCommit.validate (expose pol state).present
    (ScopedTransferFiring.receipt (id w.position,[]) dst _ _ _).selection = true at valid
  simp [RootCommit.validate,ScopedTransferFiring.receipt,absent] at valid

/-- On a permitted site in a captured nonempty frontier, a checked firing
equals the HE scheduling step and one path-copy update. Neither the code
of the equation body nor any of its effects is executed by this check. -/
theorem replay_iff (svc : ArgumentService) (now snap : Space) (d : Spec.Eval.GroundedDispatch)
    (lookup : CastLookup) (p : Completed.Policy) (c : Call) (w : EquationWork)
    (rest : List EquationWork) (out : Frame) (st after : Store O) (id : Nat → O)
    (dst : Address O) (pol : RulePositions.Policy) (k : EquationStore Tree) (updated : Tree)
    (held : Held snap st id)
    (captured : EquationFrontierRel snap (c.expected::c.live) c.original.erase c.activation.bindings (w::rest))
    (live : dst.1 ∈ st.live) (apart : id w.position ≠ dst.1)
    (atSite : RulePositions.probe pol (st.label dst.1) dst.2 = some (packet (pending c (w::rest)) c.stack))
    (copy : Edit (st.label dst.1) dst.2 (packet (producer p c w out) (later c rest)) updated)
    (consistent : ground.Models (a := ()) (b := ()) () k) :
    checked snap st after id dst pol p c w rest out k ↔
      LocalStepWith svc now d lookup p (.work (pending c (w::rest)),c.stack)
        (.work (producer p c w out),later c rest) ∧
      after = {st with label := Function.update st.label dst.1 updated} := by
  obtain ⟨matched,occ⟩ := captured.occurrence (List.mem_cons_self (a := w) (l := rest))
  obtain ⟨src,atSrc⟩ := held.atIndex _ _ occ.stored
  have diff : (id w.position,([] : List Nat)) ≠ dst := fun eq => apart (congrArg Prod.fst eq)
  have readAt : RulePositions.probe pol (st.label (id w.position)) [] = some (atomCode (raw w)) := by
    simpa [RulePositions.probe,raw] using atSrc
  rw [schedules_iff]
  constructor
  · rintro ⟨_,ok,_,k',physical⟩
    exact ⟨ok,literal_output _ _ _ updated dst st k k' physical copy⟩
  · rintro ⟨ok,rfl⟩
    let old := packet (pending c (w::rest)) c.stack
    let decl := atomCode (raw w)
    refine ⟨⟨matched,occ⟩,ok,?_,k ++ [(old,old),(decl,decl)],?_⟩
    · exact (ScopedTransferFiring.receipt_admitted st (id w.position,[]) dst _ _ _ pol k
        consistent src live diff readAt atSite).1
    · exact ScopedTransferFiring.publish st (id w.position,[]) dst _ _ _ updated pol k (writeAt dst)
        consistent src live diff readAt atSite copy (by simp [writeAt])

/-- Concrete reference layout; extra control is a separate occurrence, never
a rule installed into the user's space. IDs here are local to the captured
snapshot. A runtime may instead pin persistent occurrence and space IDs. -/
def roots (s : Space) (control : Tree) : Store Nat :=
  ⟨Finset.range (s.atoms.length+1), fun i => (s.atoms[i]?.map atomCode).getD control⟩

theorem roots_hold (s : Space) (control : Tree) : Held s (roots s control) id := by
  constructor
  · intro i a h
    have lt := (List.getElem?_eq_some_iff.mp h).1
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt lt),by simp [roots,h]⟩
  · intro i j _ _ h; exact h

/-- Direct client of the executable complete-frontier checker. For any
user space it constructs the physical read and the destination, and
publishes an actual Transform step exactly when HE schedules this branch.
No independently guessed capture list or helper answer is an input. -/
theorem root_replay (svc : ArgumentService) (now snap : Space) (d : Spec.Eval.GroundedDispatch)
    (lookup : CastLookup) (p : Completed.Policy) (c : Call) (w : EquationWork)
    (rest : List EquationWork) (out : Frame) (after : Store Nat) (retained : List String) (seed fuel : Nat)
    (yes : compareWord snap c retained seed fuel id (snap.atoms.length,[])
      (tickets id (snap.atoms.length,[]) (w::rest)) = some true) :
    let source := roots snap (packet (pending c (w::rest)) c.stack)
    let next := packet (producer p c w out) (later c rest)
    checked snap source after id (snap.atoms.length,[]) RulePositions.top p c w rest out [] ↔
      LocalStepWith svc now d lookup p (.work (pending c (w::rest)),c.stack)
        (.work (producer p c w out),later c rest) ∧
        after = {source with label := Function.update source.label snap.atoms.length next} := by
  intro source next
  have cap := frontier_of_comparison yes
  obtain ⟨_,occ⟩ := cap.occurrence (List.mem_cons_self (a := w) (l := rest))
  have inBounds := (List.getElem?_eq_some_iff.mp occ.stored).1
  apply replay_iff svc now snap d lookup p c w rest out source after id (snap.atoms.length,[])
    RulePositions.top [] next (roots_hold ..) cap
  · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
  · exact Nat.ne_of_lt inBounds
  · simp [source,roots,RulePositions.probe]
  · exact .root _ _
  · exact fun _ h => nomatch h

end Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationBranch
