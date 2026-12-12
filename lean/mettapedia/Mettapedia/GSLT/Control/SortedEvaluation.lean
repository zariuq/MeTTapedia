module

public import Mettapedia.GSLT.Control.SortedTerms

/-!
# Sorted evaluation: frames, contexts and subject reduction

The refocusing signature of an evaluation declaration has one kind; sorts are carried by the terms. This file adds the
sorted refinement over a sorted signature.

* `FrameSorted`: a frame from a sort to a sort. Its constructor is one of the outer sort's, its hole is an argument
  position of the inner sort, and its other arguments conform.
* `ContextSorted`: an evaluation context from a sort to a sort, frame by frame.
* `context_plug`, `context_decompose`: a context of sorted frames plugged with a conforming term conforms, and every
  conforming plugged term decomposes into such a context and term.
* Subject reduction, when every rule preserves sorts: `lowered_preserves` (the elaborated rules), `source_preserves`
  (the reduction semantics) and `machine_preserves` (the frame machine). Every search state the machine reaches from a
  conforming term is a sorted context around a conforming term (`state_sorted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.Machines.Refocusing

variable {V : TermView} {sig : SortedSignature V}

theorem ConformsArgs.append : ∀ {ss ss' : List sig.Sorts} {ts ts' : List V.Term}, ConformsArgs sig ss ts →
    ConformsArgs sig ss' ts' → ConformsArgs sig (ss ++ ss') (ts ++ ts')
  | [], _, [], _, _, second => second
  | _ :: _, _, _ :: _, _, .cons head tail, second => .cons head (ConformsArgs.append tail second)
  | [], _, _ :: _, _, first, _ => by cases first
  | _ :: _, _, [], _, first, _ => by cases first

theorem ConformsArgs.split : ∀ {ts₁ : List V.Term} {t : V.Term} {ts₂ : List V.Term} {ss : List sig.Sorts},
    ConformsArgs sig ss (ts₁ ++ t :: ts₂) →
      ∃ ss₁ s ss₂, ss = ss₁ ++ s :: ss₂ ∧ ConformsArgs sig ss₁ ts₁ ∧ Conforms sig s t ∧ ConformsArgs sig ss₂ ts₂
  | [], _, _, _, .cons head tail => ⟨[], _, _, rfl, .nil, head, tail⟩
  | _ :: _, _, _, _, .cons head tail => by
      obtain ⟨ss₁, s, ss₂, rfl, first, middle, last⟩ := ConformsArgs.split tail
      exact ⟨_ :: ss₁, s, ss₂, rfl, .cons head first, middle, last⟩

variable (sig) in
/-- **A sorted frame** from `outer` to `inner`: its constructor is one of `outer`'s, its hole is an argument position
of sort `inner`, and its other arguments conform. -/
def FrameSorted (f : Declaration.Slot V) (outer inner : sig.Sorts) : Prop :=
  f.con ∈ sig.constructors outer ∧ ∃ before after, sig.arguments f.con = before ++ inner :: after ∧
    ConformsArgs sig before f.before ∧ ConformsArgs sig after f.after

theorem frame_plug {f : Declaration.Slot V} {outer inner : sig.Sorts} (sorted : FrameSorted sig f outer inner)
    {t : V.Term} (conforms : Conforms sig inner t) : Conforms sig outer (f.plug t) := by
  obtain ⟨member, before, after, arguments, first, last⟩ := sorted
  exact .mk (V.view_build _ _) member (arguments ▸ first.append (.cons conforms last))

theorem frame_decompose {f : Declaration.Slot V} {outer : sig.Sorts} {t : V.Term}
    (conforms : Conforms sig outer (f.plug t)) : ∃ inner, FrameSorted sig f outer inner ∧ Conforms sig inner t := by
  cases conforms with
  | unshaped _ leaf =>
      rw [Declaration.Slot.plug, V.view_build] at leaf
      cases leaf
  | mk viewed member arguments =>
      rw [Declaration.Slot.plug, V.view_build] at viewed
      simp only [Option.some.injEq, Prod.mk.injEq] at viewed
      obtain ⟨rfl, rfl⟩ := viewed
      obtain ⟨before, inner, after, split, first, middle, last⟩ := ConformsArgs.split arguments
      exact ⟨inner, ⟨member, before, after, split, first, last⟩, middle⟩

/-- Look up a conforming operand and its sort at the same position. -/
theorem ConformsArgs.lookup {ss : List sig.Sorts} {ts : List V.Term}
    (args : ConformsArgs sig ss ts) (i : Nat) {s : sig.Sorts} {t : V.Term}
    (sortAt : ss[i]? = some s) (termAt : ts[i]? = some t) : Conforms sig s t := by
  induction i generalizing ss ts with
  | zero =>
    cases args with
    | nil => simp at sortAt
    | cons head _ =>
      cases sortAt
      cases termAt
      exact head
  | succ i ih =>
    cases args with
    | nil => simp at sortAt
    | cons _ rest => exact ih rest sortAt termAt

variable [DecidableEq V.Con] {d : Declaration V}

/-- A demanded operand has a sort with no declared value constructor. -/
def UnreturningHead (sig : SortedSignature V) (d : Declaration V) (c : V.Con) : Prop :=
  ∃ i ∈ d.strict c, ∃ s, (sig.arguments c)[i]? = some s ∧ (sig.values d).constructors s = []

/-- Find the first statically unreturning slot in evaluation order. -/
def firstUnreturningSlot? (sig : SortedSignature V) (d : Declaration V) (c : V.Con) : Option Nat :=
  (d.strict c).find? fun i => (sig.arguments c)[i]?.any fun s => ((sig.values d).constructors s).isEmpty

theorem firstUnreturningSlot_iff (c : V.Con) :
    (firstUnreturningSlot? sig d c).isSome ↔ UnreturningHead sig d c := by
  unfold firstUnreturningSlot? UnreturningHead
  rw [List.find?_isSome]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  cases h : (sig.arguments c)[i]? with
  | none => simp
  | some s => simp

theorem unreturning_not_ready {s : sig.Sorts} {t : V.Term} {c : V.Con} {ts : List V.Term}
    (sorted : Conforms sig s t) (head : V.view t = some (c, ts)) (blocked : UnreturningHead sig d c) :
    ¬ d.Ready t := by
  obtain ⟨i, demand, sort, sortAt, empty⟩ := blocked
  intro ready
  obtain ⟨v, termAt, value⟩ := ready c ts head i demand
  cases sorted with
  | unshaped _ leaf => simp [leaf] at head
  | mk view _ args =>
    rw [head] at view
    cases view
    cases args.lookup i sortAt termAt with
    | unshaped _ leaf => simp [Declaration.isValue, leaf] at value
    | mk viewed member _ =>
      have declared := (of_decide_eq_true ((d.isValue_of_view viewed).symm.trans value))
      have present : _ ∈ (sig.values d).constructors sort :=
        List.mem_filter.mpr ⟨member, decide_eq_true declared⟩
      rw [empty] at present
      exact List.not_mem_nil present

/-- Candidate order and proof occurrences are preserved on every head that can return. -/
def pruneUnreturning {Candidate : Type} (sig : SortedSignature V) (d : Declaration V)
    (candidates : V.Term → List Candidate) (t : V.Term) : List Candidate :=
  match V.view t with
  | some (c, _) => if (firstUnreturningSlot? sig d c).isSome then [] else candidates t
  | none => candidates t

variable (sig) in
/-- **A sorted evaluation context** from `outer` to `inner`, frame by frame. -/
inductive ContextSorted (outer : sig.Sorts) :
    {root k : (d.signature).Kind} → Context d.signature root k → sig.Sorts → Prop
  | nil {root : (d.signature).Kind} : ContextSorted outer (.nil : Context d.signature root root) outer
  | cons {root middle k : (d.signature).Kind} {rest : Context d.signature root middle}
      {f : (d.signature).Frame middle k} {between inner : sig.Sorts} :
      ContextSorted outer rest between → FrameSorted sig f.1 between inner → ContextSorted outer (rest.cons f) inner

/-- A sorted context plugged with a conforming term conforms. -/
theorem context_plug {outer : sig.Sorts} {root k : (d.signature).Kind} {context : Context d.signature root k}
    {inner : sig.Sorts} (sorted : ContextSorted sig outer context inner) :
    ∀ {t : V.Term}, Conforms sig inner t → Conforms sig outer (context.plug t) := by
  induction sorted with
  | nil => exact id
  | cons _ frameSorted ih => exact fun conforms => ih (frame_plug frameSorted conforms)

/-- **A conforming plugged term decomposes** into a sorted context around a conforming term. -/
theorem context_decompose {outer : sig.Sorts} {root k : (d.signature).Kind} (context : Context d.signature root k) :
    ∀ {t : V.Term}, Conforms sig outer (context.plug t) →
      ∃ inner, ContextSorted sig outer context inner ∧ Conforms sig inner t := by
  induction context with
  | nil => exact fun conforms => ⟨outer, .nil, conforms⟩
  | cons rest f ih =>
      intro t conforms
      obtain ⟨middle, restSorted, middleConforms⟩ := ih conforms
      obtain ⟨inner, frameSorted, innerConforms⟩ := frame_decompose middleConforms
      exact ⟨inner, .cons restSorted frameSorted, innerConforms⟩

/-- Suppressing root contractions at unreturning heads preserves every contextual
step from a sorted term, including steps inside the unreturning operand. -/
theorem lowered_prune_unreturning (wf : d.WellFormed) {s : sig.Sorts} {t u : V.Term}
    (sorted : Conforms sig s t) (contract : V.Term → V.Term → Prop) :
    d.Lowered (fun r r' => contract r r' ∧
      ∀ c ts, V.view r = some (c, ts) → ¬ UnreturningHead sig d c) t u ↔ d.Lowered contract t u := by
  rw [Declaration.lowered_iff_closure wf (), Declaration.lowered_iff_closure wf ()]
  constructor
  · rintro ⟨k, ctx, r, r', ready, ⟨step, _⟩, src, dst⟩
    exact ⟨k, ctx, r, r', ready, step, src, dst⟩
  · rintro ⟨k, ctx, r, r', ready, step, rfl, rfl⟩
    obtain ⟨_, _, redexSorted⟩ := context_decompose ctx sorted
    exact ⟨k, ctx, r, r', ready, ⟨step, fun _ _ view blocked =>
      unreturning_not_ready redexSorted view blocked ready⟩, rfl, rfl⟩

/-- Pruning statically dead candidates preserves the entire list of outgoing machine transitions,
including individual attempts and their order. The surrounding focus may be inside any sorted context. -/
theorem machine_prune_unreturning (wf : d.WellFormed) {Candidate : Type}
    (candidates : V.Term → List Candidate) (attempt : V.Term → Candidate → List V.Term)
    {root : d.signature.Kind} {s : sig.Sorts} (q : Configuration d.signature Candidate root)
    (sorted : Conforms sig s q.readback) :
    ((d.strategy wf (pruneUnreturning sig d candidates) attempt).machine root).step q =
      ((d.strategy wf candidates attempt).machine root).step q := by
  cases q with
  | search | attempt | blocked => rfl
  | focus ctx red =>
    obtain ⟨_, _, redSorted⟩ := context_decompose ctx sorted
    change (pruneUnreturning sig d candidates red.1).map _ = (candidates red.1).map _
    unfold pruneUnreturning
    cases view : V.view red.1 with
    | none => rfl
    | some p =>
      obtain ⟨c, ts⟩ := p
      have allowed : ¬ (firstUnreturningSlot? sig d c).isSome := fun found =>
        unreturning_not_ready redSorted view ((firstUnreturningSlot_iff c).mp found) red.2.1
      simp [allowed]

variable (sig) in
/-- A relation that preserves sorts. -/
def Preserves (contract : V.Term → V.Term → Prop) : Prop :=
  ∀ s r r', Conforms sig s r → contract r r' → Conforms sig s r'

/-- **Subject reduction for the elaborated rules.** -/
theorem lowered_preserves (wf : d.WellFormed) {contract : V.Term → V.Term → Prop} (preserves : Preserves sig contract)
    {s : sig.Sorts} {t t' : V.Term} (step : Declaration.Lowered d contract t t') (conforms : Conforms sig s t) :
    Conforms sig s t' := by
  obtain ⟨k, context, r, r', _, contracted, rfl, rfl⟩ := (Declaration.lowered_iff_closure wf ()).mp step
  obtain ⟨inner, sorted, redexConforms⟩ := context_decompose context conforms
  exact context_plug sorted (preserves inner r r' redexConforms contracted)

omit [DecidableEq V.Con] in
/-- Rules each of which preserves sorts preserve sorts together. -/
theorem contracta_preserves {Candidate : Type} {candidates : V.Term → List Candidate}
    {attempt : V.Term → Candidate → List V.Term} (preserves : ∀ candidate, Preserves sig fun r r' => r' ∈ attempt r candidate) :
    Preserves sig fun r r' => r' ∈ Declaration.contracta candidates attempt r := by
  intro s r r' conforms member
  obtain ⟨candidate, _, instantiated⟩ := List.mem_flatMap.mp member
  exact preserves candidate s r r' conforms instantiated

/-- **Subject reduction for the reduction semantics.** -/
theorem source_preserves (wf : d.WellFormed) {Candidate : Type} {candidates : V.Term → List Candidate}
    {attempt : V.Term → Candidate → List V.Term}
    (preserves : Preserves sig fun r r' => r' ∈ Declaration.contracta candidates attempt r)
    (root : (d.signature).Kind) {s : sig.Sorts} {t t' : V.Term}
    (member : t' ∈ ((d.strategy wf candidates attempt).source (d.decompose root)).step t)
    (conforms : Conforms sig s t) : Conforms sig s t' := by
  obtain ⟨_, context, redex, contractum, contracted, rfl, rfl⟩ :=
    BranchingStrategy.source_step_sound (BranchingStrategy.refocusingComplete (d.credits wf) (d.unique wf root)) member
  obtain ⟨inner, sorted, redexConforms⟩ := context_decompose context conforms
  exact context_plug sorted (preserves inner redex.1 contractum redexConforms contracted)

/-- **Subject reduction for the frame machine**: when every rule preserves sorts, every step of the ordered branching
frame machine keeps the term it stands for conforming. -/
theorem machine_preserves (wf : d.WellFormed) {Candidate : Type} {candidates : V.Term → List Candidate}
    {attempt : V.Term → Candidate → List V.Term}
    (preserves : ∀ candidate, Preserves sig fun r r' => r' ∈ attempt r candidate)
    {root : (d.signature).Kind} {s : sig.Sorts} {c c' : Configuration d.signature Candidate root}
    (member : c' ∈ ((d.strategy wf candidates attempt).machine root).step c)
    (conforms : Conforms sig s c.readback) : Conforms sig s c'.readback := by
  cases c with
  | search state =>
      simp only [BranchingStrategy.machine, Option.mem_toList] at member
      rw [BranchingStrategy.searchStep_readback member]
      exact conforms
  | focus context redex =>
      simp only [BranchingStrategy.machine, List.mem_map] at member
      obtain ⟨_, _, rfl⟩ := member
      exact conforms
  | attempt context redex candidate =>
      simp only [BranchingStrategy.machine, List.mem_map] at member
      obtain ⟨term, instantiated, rfl⟩ := member
      obtain ⟨inner, sorted, redexConforms⟩ := context_decompose context conforms
      exact context_plug sorted (preserves candidate inner redex.1 term redexConforms instantiated)
  | blocked context term =>
      simp [BranchingStrategy.machine] at member

/-- **Search states are sorted**: a search state that stands for a conforming term is a sorted context around a
conforming term. -/
theorem state_sorted {root k : (d.signature).Kind} {s : sig.Sorts} {term : V.Term}
    {context : Context d.signature root k} (conforms : Conforms sig s (State.eval term context).readback) :
    ∃ inner, ContextSorted sig s context inner ∧ Conforms sig inner term :=
  context_decompose context conforms

/-- At every fuel the two machines produce the same ordered frontier, including
duplicate answers, stuck states and outstanding attempts. -/
theorem frontier_prune_unreturning (wf : d.WellFormed) {Candidate : Type}
    (candidates : V.Term → List Candidate) (attempt : V.Term → Candidate → List V.Term)
    (preserves : ∀ a, Preserves sig fun r r' => r' ∈ attempt r a)
    {root : d.signature.Kind} {s : sig.Sorts} (fuel : Nat)
    (states : List (Configuration d.signature Candidate root))
    (sorted : ∀ q ∈ states, Conforms sig s q.readback) :
    ((d.strategy wf (pruneUnreturning sig d candidates) attempt).machine root).runFrontier fuel states =
      ((d.strategy wf candidates attempt).machine root).runFrontier fuel states := by
  let related (q r : Configuration d.signature Candidate root) := q = r ∧ Conforms sig s q.readback
  have sim : Mettapedia.GSLT.Distinction.OrderedSimulation
      ((d.strategy wf (pruneUnreturning sig d candidates) attempt).machine root)
      ((d.strategy wf candidates attempt).machine root) related := by
    constructor
    · rintro q _ ⟨rfl, _⟩
      rfl
    · rintro q _ ⟨rfl, typed⟩
      rw [machine_prune_unreturning wf candidates attempt q typed]
      exact List.forall₂_same.mpr fun _ member =>
        ⟨rfl, machine_preserves wf preserves member typed⟩
  have words := sim.runFrontier fuel (List.forall₂_same.mpr (fun q h => show related q q from ⟨rfl, sorted q h⟩))
  simpa only [List.forall₂_eq_eq_eq] using words.imp (fun _ _ h => h.1)

end Mettapedia.GSLT.Control
