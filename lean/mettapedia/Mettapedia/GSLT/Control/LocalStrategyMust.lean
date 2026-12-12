module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Control.LocalStrategyRuns
import all Mettapedia.GSLT.Control.LocalStrategyRuns
public import Mettapedia.GSLT.Core.InevitableObservation

/-! # Universal return through private calls

An operand visit owes two things: every execution of the operand must
return, and resuming with any of its possible values must succeed. The
obligations mention the callee and the resumed word without copying an
outer stack. A call graph can therefore be finite even when the machine
has unbounded stacks.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy.Must

open Mettapedia.Machines.Refocusing
open InevitableObservation (Inevitable)

variable {T M F E : Type} {l : Language T M F E}

inductive Settles (l : Language T M F E) : M → T → List (Item M F) → Prop where
  | value {m t word} (selected : Offers l m t word .value) : Settles l m t word
  | root {m t word first more} (selected : Offers l m t word (.root first more))
      (branches : ∀ c ∈ first :: more, Settles l m c.2 (l.word m c.2)) : Settles l m t word
  | field {m t word sub x rest} (selected : Offers l m t word (.child sub x rest))
      (operand : Settles l sub x.child (l.word sub x.child))
      (resume : ∀ w v, Evaluates l sub x.child (l.word sub x.child) w v →
        Settles l m (x.put v) rest) : Settles l m t word

def move (l : Language T M F E) {root : M} (q r : Config T M F E root) : Prop :=
  r ∈ ((machine l).machine root).step q

def returned {root : M} (good : T → Prop) : Config T M F E root → Prop
  | .search (.ret v .nil) => good v
  | _ => False

private theorem forced {root : M} {q r : Config T M F E root} {goal : Config T M F E root → Prop}
    (only : ((machine l).machine root).step q = [r]) (next : Inevitable (move l) goal r) :
    Inevitable (move l) goal q := by
  refine .progress ⟨r,?_⟩ fun z e => ?_
  · simp [move,only]
  · have eq : z = r := List.mem_singleton.mp (only ▸ e)
    exact eq ▸ next

/-- A settled local word reaches a return under any outer stack. Its
caller only has to establish the observation for the possible returns. -/
theorem Settles.under {m t word} (local_ : Settles l m t word) {root : M}
    (k : Stack T M F E root m) {goal : Config T M F E root → Prop}
    (after : ∀ w v, Evaluates l m t word w v → Inevitable (move l) goal (.search (.ret v k))) :
    Inevitable (move l) goal (ready l k t word) := by
  induction local_ generalizing root with
  | value selected =>
    simpa only [ready,(inspect_iff ..).mpr selected,Offer.decision,Configuration.dispatch]
      using after _ _ (.value selected)
  | @root m t word first more selected _ ih =>
    rw [ready,(inspect_iff ..).mpr selected]
    change Inevitable (move l) goal (.focus k (t,first,more))
    refine .progress ⟨.attempt k (t,first,more) first,List.mem_map_of_mem List.mem_cons_self⟩ fun q e => ?_
    obtain ⟨c,chosen,rfl⟩ := List.mem_map.mp e
    refine forced (r := .search (.eval c.2 k)) rfl (forced (r := ready l k c.2 (l.word m c.2)) rfl ?_)
    exact ih c chosen k (fun _ _ ev => after _ _ (.contract selected chosen ev))
  | @field m t word sub x rest selected _ _ child suffix =>
    let f : (signature T M F E).Frame m sub := ⟨x.put,rest⟩
    rw [ready,(inspect_iff ..).mpr selected]
    change Inevitable (move l) goal (.search (.eval x.child (k.cons f)))
    refine forced (r := ready l (k.cons f) x.child (l.word sub x.child)) rfl (child (k.cons f) ?_)
    intro w v ev
    refine forced (r := ready l k (x.put v) rest) rfl (suffix w v ev k ?_)
    exact fun _ _ more => after _ _ (.field selected ev more)

private inductive Continues (l : Language T M F E) (good : T → Prop) {root : M} :
    {m : M} → Stack T M F E root m → T → Prop where
  | nil {v} : good v → Continues l good .nil v
  | cons {outer inner : M} {k : Stack T M F E root outer} {f : (signature T M F E).Frame outer inner}
      {v} (settled : Settles l outer (f.put v) f.rest)
      (post : ∀ w a, Evaluates l outer (f.put v) f.rest w a → Continues l good k a) :
      Continues l good (k.cons f) v

private def Finishes (l : Language T M F E) (good : T → Prop) {root m : M}
    (k : Stack T M F E root m) (t : T) (word : List (Item M F)) : Prop :=
  Settles l m t word ∧ ∀ w v, Evaluates l m t word w v → Continues l good k v

private def Meaning (l : Language T M F E) (good : T → Prop) {root : M} : Config T M F E root → Prop
  | .search (.eval (kind := m) t k) => Finishes l good k t (l.word m t)
  | .search (.ret v k) => Continues l good k v
  | .focus (kind := m) k (_,first,more) => ∀ c ∈ first :: more, Finishes l good k c.2 (l.word m c.2)
  | .attempt (kind := m) k _ c => Finishes l good k c.2 (l.word m c.2)
  | .blocked .. => False

private theorem fromReady {root m : M} {k : Stack T M F E root m} {t word} {good : T → Prop}
    (out : Meaning l good (ready l k t word)) : Finishes l good k t word := by
  unfold ready at out
  cases h : inspect l m t word with
  | value =>
    rw [h] at out
    refine ⟨.value ((inspect_iff ..).mp h),fun w v ev => ?_⟩
    cases ev with
    | value _ => exact out
    | contract selected _ _ => cases h.symm.trans ((inspect_iff ..).mpr selected)
    | field selected _ _ => cases h.symm.trans ((inspect_iff ..).mpr selected)
  | stuck | pending => rw [h] at out; exact False.elim out
  | root first more =>
    rw [h] at out
    refine ⟨.root ((inspect_iff ..).mp h) (fun c e => (out c e).1),fun w v ev => ?_⟩
    cases ev with
    | value selected => cases h.symm.trans ((inspect_iff ..).mpr selected)
    | field selected _ _ => cases h.symm.trans ((inspect_iff ..).mpr selected)
    | contract selected chosen next =>
      obtain ⟨rfl,rfl⟩ := Offer.root.inj (h.symm.trans ((inspect_iff ..).mpr selected))
      exact (out _ chosen).2 _ _ next
  | child sub p rest =>
    rw [h] at out
    let f : (signature T M F E).Frame m sub := ⟨p.put,rest⟩
    change Finishes l good (k.cons f) p.child (l.word sub p.child) at out
    refine ⟨.field ((inspect_iff ..).mp h) out.1 (fun w v ev => ?_),fun w a ev => ?_⟩
    · cases out.2 w v ev with
      | cons settled _ => exact settled
    · cases ev with
      | value selected => cases h.symm.trans ((inspect_iff ..).mpr selected)
      | contract selected _ _ => cases h.symm.trans ((inspect_iff ..).mpr selected)
      | field selected child resume =>
        obtain ⟨rfl,rfl,rfl⟩ := Offer.child.inj (h.symm.trans ((inspect_iff ..).mpr selected))
        cases out.2 _ _ child with
        | cons _ after => exact after _ _ resume

private theorem before {root : M} {q : Config T M F E root} {good : T → Prop}
    (live : ∃ r, move l q r) (next : ∀ r, move l q r → Meaning l good r) : Meaning l good q := by
  cases q with
  | search s =>
    cases s with
    | eval t k => exact fromReady (next _ List.mem_cons_self)
    | ret v k =>
      cases k with
      | nil => obtain ⟨r,edge⟩ := live; cases edge
      | cons k f =>
        have out := fromReady (next _ List.mem_cons_self)
        exact .cons out.1 out.2
  | focus k redex =>
    obtain ⟨t,first,more⟩ := redex
    exact fun c e => next _ (List.mem_map_of_mem e)
  | attempt k _ c => exact next (.search (.eval c.2 k)) List.mem_cons_self
  | blocked => obtain ⟨r,edge⟩ := live; cases edge

private theorem meaning_of_inevitable {root : M} {q : Config T M F E root} {good : T → Prop}
    (h : Inevitable (move l) (returned good) q) : Meaning l good q := by
  induction h with
  | @hit q answer =>
    cases q with
    | search s =>
      cases s with
      | eval => contradiction
      | ret _ k => cases k with | nil => exact .nil answer | cons => contradiction
    | focus | attempt | blocked => contradiction
  | progress live _ ih => exact before live ih

/-- Total correctness at an entry, with a predicate on the returned value. -/
theorem entry_iff (l : Language T M F E) (m : M) (t : T) (good : T → Prop) :
    Inevitable (move l) (returned good) (.search (.eval t (.nil : Stack T M F E m m))) ↔
      Settles l m t (l.word m t) ∧ ∀ w v, Evaluates l m t (l.word m t) w v → good v := by
  constructor
  · intro h
    have out : Finishes l good .nil t (l.word m t) := meaning_of_inevitable h
    refine ⟨out.1,fun w v ev => ?_⟩
    cases out.2 w v ev with | nil yes => exact yes
  · rintro ⟨settled,all⟩
    exact forced (r := ready l .nil t (l.word m t)) rfl
      (settled.under .nil fun w v ev => .hit (all w v ev))

structure Call (T M F : Type) where
  mode : M
  term : T
  word : List (Item M F)
  deriving DecidableEq

def Call.entry (l : Language T M F E) (m : M) (t : T) : Call T M F := ⟨m,t,l.word m t⟩

def Call.IsValue (l : Language T M F E) (q : Call T M F) := Offers l q.mode q.term q.word .value

/-- A visit depends on the operand itself and on each resumption reached
by a finite return of that operand. Dependencies are obligations, so the
edge to a resumption never licenses skipping the operand. -/
inductive Needs (l : Language T M F E) : Call T M F → Call T M F → Prop where
  | root {m t word first more c} (selected : Offers l m t word (.root first more))
      (chosen : c ∈ first :: more) : Needs l ⟨m,t,word⟩ (Call.entry l m c.2)
  | operand {m t word sub x rest} (selected : Offers l m t word (.child sub x rest)) :
      Needs l ⟨m,t,word⟩ (Call.entry l sub x.child)
  | resume {m t word sub x rest history v} (selected : Offers l m t word (.child sub x rest))
      (answer : Evaluates l sub x.child (l.word sub x.child) history v) :
      Needs l ⟨m,t,word⟩ ⟨m,x.put v,rest⟩

private theorem same_offer {m t word a b} (left : Offers l m t word a) (right : Offers l m t word b) : a = b :=
  ((inspect_iff ..).mpr left).symm.trans ((inspect_iff ..).mpr right)

/-- Universal return is a reachability obligation on calls. It keeps
ordinary value metering and all chosen proof occurrences in `Evaluates`.
Only the universal observation of eventual return uses `Needs`. -/
theorem needs_iff (q : Call T M F) :
    Inevitable (Needs l) (Call.IsValue l) q ↔ Settles l q.mode q.term q.word := by
  constructor
  · intro h
    induction h with
    | hit yes => exact .value yes
    | progress live _ ih =>
      obtain ⟨_,edge⟩ := live
      cases edge with
      | root selected _ => exact .root selected (fun _ chosen => ih _ (.root selected chosen))
      | operand selected | resume selected _ =>
        exact .field selected (ih _ (.operand selected)) (fun _ _ ev => ih _ (.resume selected ev))
  · intro h
    obtain ⟨m,t,word⟩ := q
    change Settles l m t word at h
    induction h with
    | value selected => exact .hit selected
    | root selected _ ih =>
      refine .progress ⟨_,.root selected List.mem_cons_self⟩ fun z e => ?_
      cases e with
      | root found chosen =>
        obtain ⟨rfl,rfl⟩ := Offer.root.inj (same_offer selected found)
        exact ih _ chosen
      | operand found | resume found _ => cases same_offer selected found
    | field selected _ _ child suffix =>
      refine .progress ⟨_,.operand selected⟩ fun z e => ?_
      cases e with
      | root found _ => cases same_offer selected found
      | operand found =>
        obtain ⟨rfl,rfl,rfl⟩ := Offer.child.inj (same_offer selected found)
        exact child
      | resume found ret =>
        obtain ⟨rfl,rfl,rfl⟩ := Offer.child.inj (same_offer selected found)
        exact suffix _ _ ret

theorem call_entry_iff (l : Language T M F E) (m : M) (t : T) :
    Inevitable (Needs l) (Call.IsValue l) (Call.entry l m t) ↔
      Inevitable (move l) (returned fun _ => True) (.search (.eval t (.nil : Stack T M F E m m))) := by
  rw [needs_iff,entry_iff]
  exact ⟨fun h => ⟨h,fun _ _ _ => trivial⟩,And.left⟩

end Mettapedia.GSLT.Control.LocalStrategy.Must
