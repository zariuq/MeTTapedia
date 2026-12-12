module

public import Mettapedia.GSLT.Compilation.DispatchSourceResolution
public import Mettapedia.GSLT.Control.DispatchView

/-! # Store projections for nondeterministic authored dispatch

The relation of first guard or trial replies can branch or have no reply.
Comparing one guard and the observable result of one authorized trial is
enough to project the entire set of publications. Reflection holds at each
admitted concrete world separately. A union of replies collected from
different worlds with the same view could invent a continuation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchRelationalView
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open DispatchSourceResolution (Source Result Resolves)
open DeterministicSegments (firstReply)
open GuardedResolution.DispatchMachine.StoreView (reply)
open PrefixVerdicts (Verdict)

def Guard (s : Source) (arm : String) (w : Pattern) (v : Verdict) :=
  firstReply (Step s.env s.language) s.guardReply (s.guardTerm arm w) v

def Trial (s : Source) (arm : String) (w : Pattern) (r : Option Pattern × Pattern) :=
  ∃ raw, firstReply (Step s.env s.language) s.trialReply (s.trialTerm arm w) raw ∧ reply s.mode w raw = r

def continueAfter (s : Source) (arm : String) (rest : List String) (out : Result) :
    Option Pattern × Pattern → Prop
  | (none,v) => Resolves s rest v out
  | (some a,v) => out = (.commit arm a,v)

private theorem cases_iff (s : Source) (arm : String) (rest : List String) (w : Pattern) (out : Result) :
    Resolves s (arm::rest) w out ↔
      (Guard s arm w .pending ∧ out = (.pending arm,w)) ∨
      (Guard s arm w .no ∧ Resolves s rest w out) ∨
      (Guard s arm w .yes ∧ ∃ r, Trial s arm w r ∧ continueAfter s arm rest out r) := by
  constructor
  · rintro ⟨v,g,branch⟩
    cases v with
    | pending => exact .inl ⟨g,branch⟩
    | no => exact .inr (.inl ⟨g,branch⟩)
    | yes =>
      obtain ⟨⟨a,u⟩,returned,after⟩ := branch
      refine .inr (.inr ⟨g,reply s.mode w (a,u),⟨(a,u),returned,rfl⟩,?_⟩)
      cases a <;> exact after
  · rintro (⟨g,stop⟩ | ⟨g,tail⟩ | ⟨g,_,⟨⟨a,u⟩,returned,rfl⟩,after⟩)
    · exact ⟨.pending,g,stop⟩
    · exact ⟨.no,g,tail⟩
    · refine ⟨.yes,g,⟨(a,u),returned,?_⟩⟩
      cases a <;> exact after

/-- Conditions apply only to the named arms and admissible stores. An
answerless trial must keep its continuation inside that domain. A winning
trial's final store only needs to project to the published result. -/
structure Covers (full coarse : Source) (view : Pattern → Pattern) (arms : Set String) (domain : Set Pattern) : Prop where
  guards : ∀ a ∈ arms, ∀ w ∈ domain, ∀ v, Guard coarse a (view w) v ↔ Guard full a w v
  trials : ∀ a ∈ arms, ∀ w ∈ domain, Guard full a w .yes → ∀ r,
    Trial coarse a (view w) r ↔ ∃ z, Trial full a w z ∧ Prod.map id view z = r
  closed : ∀ a ∈ arms, ∀ w ∈ domain, Guard full a w .yes → ∀ v, Trial full a w (none,v) → v ∈ domain

theorem results {full coarse : Source} {view : Pattern → Pattern} {arms : Set String} {domain : Set Pattern}
    (covers : Covers full coarse view arms domain) (names : List String) (permitted : ∀ a ∈ names, a ∈ arms)
    (w : Pattern) (allowed : w ∈ domain) (out : Result) :
    Resolves coarse names (view w) out ↔ ∃ r, Resolves full names w r ∧ Prod.map id view r = out := by
  induction names generalizing w out with
  | nil =>
    change out = (.exhausted,view w) ↔ ∃ r, r = (.exhausted,w) ∧ Prod.map id view r = out
    simp [eq_comm (a := out)]
  | cons a rest ih =>
    have within := permitted a List.mem_cons_self
    have suffix (x) (hx : x ∈ rest) := permitted x (List.mem_cons_of_mem _ hx)
    have guards := covers.guards a within w allowed
    rw [cases_iff]
    constructor
    · rintro (⟨g,rfl⟩ | ⟨g,tail⟩ | ⟨g,r,tr,proceed⟩)
      · exact ⟨_,(cases_iff ..).mpr (.inl ⟨(guards _).mp g,rfl⟩),rfl⟩
      · obtain ⟨s,real,found⟩ := (ih suffix w allowed out).mp tail
        exact ⟨s,(cases_iff ..).mpr (.inr (.inl ⟨(guards _).mp g,real⟩)),found⟩
      · have open_ := (guards _).mp g
        obtain ⟨⟨ans,v⟩,actual,rfl⟩ := (covers.trials a within w allowed open_ r).mp tr
        cases ans with
        | none =>
          obtain ⟨s,real,e⟩ := (ih suffix v (covers.closed a within w allowed open_ v actual) out).mp proceed
          exact ⟨s,(cases_iff ..).mpr (.inr (.inr ⟨open_,_,actual,real⟩)),e⟩
        | some z =>
          exact ⟨(.commit a z,v),(cases_iff ..).mpr (.inr (.inr ⟨open_,_,actual,rfl⟩)),proceed.symm⟩
    · rintro ⟨r,real,rfl⟩
      rcases (cases_iff ..).mp real with ⟨g,rfl⟩ | ⟨g,tail⟩ | ⟨g,⟨ans,v⟩,actual,proceed⟩
      · exact .inl ⟨(guards _).mpr g,rfl⟩
      · exact .inr (.inl ⟨(guards _).mpr g,(ih suffix w allowed _).mpr ⟨_,tail,rfl⟩⟩)
      · refine .inr (.inr ⟨(guards _).mpr g,_,(covers.trials a within w allowed g _).mpr ⟨_,actual,rfl⟩,?_⟩)
        cases ans with
        | none => exact (ih suffix v (covers.closed a within w allowed g v actual) _).mpr ⟨_,proceed,rfl⟩
        | some z => exact congrArg (Prod.map id view) proceed

/-- The selected reply is already in hand. A successful answer publishes at
once. A failed trial continues in its selected store, which the closure
condition keeps in the domain of the same view. -/
theorem at_reply {full coarse : Source} {view : Pattern → Pattern} {arms : Set String} {domain : Set Pattern}
    (covers : Covers full coarse view arms domain) {a : String} (ok : a ∈ arms)
    (rest : List String) (permitted : ∀ x ∈ rest, x ∈ arms) {w : Pattern} (allowed : w ∈ domain)
    (guard : Guard full a w .yes) (selected : Option Pattern × Pattern) (actual : Trial full a w selected)
    (out : Result) :
    Trial coarse a (view w) (Prod.map id view selected) ∧
      (continueAfter coarse a rest out (Prod.map id view selected) ↔
        ∃ r, continueAfter full a rest r selected ∧ Prod.map id view r = out) := by
  refine ⟨(covers.trials a ok w allowed guard _).mpr ⟨selected,actual,rfl⟩,?_⟩
  rcases selected with ⟨_|z,v⟩
  · exact results covers rest permitted v (covers.closed a ok w allowed guard v actual) out
  · change out = (.commit a z,view v) ↔ ∃ r, r = (.commit a z,v) ∧ Prod.map id view r = out
    simp [eq_comm (a := out)]

/-- Fixing the initial store, a preview and a speculative transaction have
exactly the same arm outcomes for arbitrary, potentially branching guest
services. The transaction may publish the winning trial's written store. -/
theorem preview_speculative (s : Source) (names : List String) (initial : Pattern) (out : Result) :
    Resolves {s with mode := .preview} names initial out ↔
      ∃ r, Resolves {s with mode := .speculative} names initial r ∧ (r.1,initial) = out := by
  let view := fun (_ : Pattern) => initial
  let full := {s with mode := GuardedResolution.DispatchMachine.Mode.speculative}
  let coarse := {s with mode := GuardedResolution.DispatchMachine.Mode.preview}
  have covers : Covers full coarse view Set.univ {initial} := by
    constructor
    · rintro a _ w hw v
      obtain rfl : w = initial := hw
      rfl
    · rintro a _ w hw _ r
      obtain rfl : w = initial := hw
      constructor
      · rintro ⟨⟨ans,u⟩,service,rfl⟩
        exact ⟨reply .speculative w (ans,u),⟨_,service,rfl⟩,by cases ans <;> rfl⟩
      · rintro ⟨_,⟨⟨ans,u⟩,service,rfl⟩,rfl⟩
        exact ⟨(ans,u),service,by cases ans <;> rfl⟩
    · rintro a _ w hw _ v ⟨⟨ans,u⟩,_,eq⟩
      obtain rfl : w = initial := hw
      cases ans with
      | none => exact (Prod.mk.inj eq).2 ▸ Set.mem_singleton w
      | some z => cases eq
  exact results covers names (fun _ _ => trivial) initial (Set.mem_singleton _) out

end Mettapedia.GSLT.Compilation.DispatchRelationalView
