module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramReplay
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallQueue

/-!
# One store run for all the selected commands

Each packet names its language, complete event, chosen conversion
layer and internal call log. The store starts with a single task
holding the whole queue. A successful completion must deliver every
requested witness and every log, in order.

A separate check discharges the placement, binder openings and
external conversions. Its relation admits the focused request as an
assumption, discharged by the run. In particular it need not require
the focused computation twice. Other fresh openings required by the
contextual semantics remain universal side conditions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Interface (Frames)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Selected)
open CallConversion (RequestAt)
open ScopedPremiseCorrespondence (answer Response)

universe u

variable {I : Type} (languages : I → FilteredExecution.Stage)
  (authored : I → Stage) [DecidableEq I]
  {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

abbrev Job := LiveCalls.Family.State (Task languages)

def finished : Job languages → Bool
  | .running _ (⟨.returned _,[]⟩,_) => true
  | _ => false

structure Packet where
  index : I
  event : Event
  depth : Nat
  log : CallFirings.Log RequestAt Response (labels languages (index,depth))

namespace Packet

variable {languages} (p : Packet languages)

def request : Job languages :=
  .running (p.index,p.depth) (⟨.call (.inl p.event.focus.first),[]⟩,[])

def response : Job languages :=
  .running (p.index,p.depth)
    (⟨.returned (answer (p.event.focus.proof,p.event.focus.last)),[]⟩,p.log)

def erase := (p.index,p.event)

def delivers :=
  Run languages X a prior (p.index,p.depth) (⟨.call (.inl p.event.focus.first),[]⟩,[])
    (⟨.returned (answer (p.event.focus.proof,p.event.focus.last)),[]⟩,p.log)

theorem finished_iff :
    LiveCalls.Queue.Finished (LiveCalls.Family.view (views languages)) (finished languages)
      (some (book languages)) p.request p.response ↔ p.delivers X a prior := by
  rw [delivers,Run,LiveCalls.reaches_iff]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl,rfl⟩⟩

end Packet

def execute (ps : List (Packet languages)) :=
  LiveCalls.Reaches X
    (LiveCalls.Queue.view (LiveCalls.Family.view (views languages)) (finished languages))
    a prior (book languages) (ps.map Packet.request,[]) ([],(ps.map Packet.response).reverse)

theorem execute_iff (ps : List (Packet languages)) :
    execute languages X a prior ps ↔ ∀ p ∈ ps, p.delivers X a prior := by
  rw [execute,LiveCalls.Queue.run]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,List.forall₂_cons, Packet.finished_iff X a prior p,ih]
    simp

/-- Only the inner command and its stratum, independent of placement. -/
def appropriate (p : Packet languages) :=
  (languages p.index).reading = .presentation → p.depth = 0

def inner (i : I) (e : Event) :=
  Fires languages X a prior i e.focus.first e.focus.proof e.focus.last

def completes (es : List (I × Event)) :=
  ∃ ps, ps.map Packet.erase = es ∧ (∀ p ∈ ps, appropriate languages p) ∧
    execute languages X a prior ps

theorem command (p : Packet languages) (h : appropriate languages p) (ok : p.delivers X a prior) :
    inner languages X a prior p.index p.event := by
  have hit : Returns languages X a prior (p.index,p.depth) p.event.focus.first
      p.event.focus.proof p.event.focus.last := ⟨p.log,ok⟩
  unfold inner Fires
  split
  · rename_i eq
    rw [h eq] at hit
    exact hit
  · exact ⟨_,hit⟩

theorem command_exists (i : I) (e : Event) (h : inner languages X a prior i e) :
    ∃ p : Packet languages, p.erase = (i,e) ∧ appropriate languages p ∧ p.delivers X a prior := by
  unfold inner Fires at h
  split at h
  · obtain ⟨log,run⟩ := h
    exact ⟨⟨i,e,0,log⟩,rfl,fun _ => rfl,run⟩
  · rename_i mode
    obtain ⟨n,log,run⟩ := h
    refine ⟨⟨i,e,n,log⟩,rfl,?_,run⟩
    change (languages i).reading = .presentation → n = 0
    rw [mode]
    exact fun h => nomatch h

theorem completes_iff (es : List (I × Event)) :
    completes languages X a prior es ↔ ∀ p ∈ es, inner languages X a prior p.1 p.2 := by
  constructor
  · rintro ⟨ps,rfl,yes,ran⟩ e h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact command languages X a prior p (yes p hp) ((execute_iff ..).mp ran p hp)
  · induction es with
    | nil => exact fun _ => ⟨[],rfl,by simp [execute_iff]⟩
    | cons e es ih =>
      intro all
      obtain ⟨p,eq,yes,run⟩ := command_exists languages X a prior e.1 e.2 (all e List.mem_cons_self)
      obtain ⟨ps,tail,ok,more⟩ := ih (fun q h => all q (List.mem_cons_of_mem _ h))
      refine ⟨p::ps,by rw [List.map_cons,eq,tail],?_⟩
      simp [execute_iff,yes,run]
      exact ⟨ok,(execute_iff ..).mp more⟩

/-- The selected command is an open leaf. The rest of the placement is
checked without adding any other primitive to the stage. -/
def allow (i : I) (e : Event) (x : Pattern) (w : Witness) (y : Pattern) :=
  (x = e.focus.first ∧ w = e.focus.proof ∧ y = e.focus.last) ∨
    ScopedContexts.fires (authored i).reading (authored i).select (authored i).result.program x w y

def placement (i : I) (e : Event) :=
  (theory (resolved authored) (i,e.enter)).r e.start e.before ∧
  Selected (authored i).places (allow authored i e) e.before e.place e.after e.focus ∧
  (theory (resolved authored) (i,e.leave)).r e.after e.finish

theorem discharge {i : I} {e : Event}
    (hit : Fires (resolved authored) X a prior i e.focus.first e.focus.proof e.focus.last) :
    placement authored i e ↔ Event.program (authored i) e := by
  have yes := (fires_iff (resolved authored) X a prior (authored i).select i _ _ _).mp hit
  have eq : allow authored i e =
      ScopedContexts.fires (authored i).reading (authored i).select (authored i).result.program := by
    funext x w y
    apply propext
    constructor
    · rintro (⟨rfl,rfl,rfl⟩|h)
      · exact yes
      · exact h
    · exact Or.inr
  rw [placement,eq]
  rfl

def permits (p : Packet (resolved authored)) :=
  placement authored p.index p.event ∧ appropriate (resolved authored) p

def accepted (ps : List (Packet (resolved authored))) :=
  (∀ p ∈ ps, permits authored p) ∧ execute (resolved authored) X a prior ps

theorem submit (es : List (I × Event)) :
    (∃ ps, ps.map Packet.erase = es ∧ accepted authored X a prior ps) ↔
      ∀ p ∈ es, Event.program (authored p.1) p.2 := by
  constructor
  · rintro ⟨ps,rfl,yes,ran⟩ e h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have result := command (resolved authored) X a prior p (yes p hp).2 ((execute_iff ..).mp ran p hp)
    exact (discharge authored X a prior result).mp (yes p hp).1
  · intro events
    have innerHits : ∀ p ∈ es, inner (resolved authored) X a prior p.1 p.2 :=
      fun p hp => ((program authored X a prior _ _).mpr (events p hp)).2.1.actual
    obtain ⟨ps,eq,ok,ran⟩ := (completes_iff _ _ _ _ _).mpr innerHits
    refine ⟨ps,eq,fun p hp => ⟨?_,ok p hp⟩,ran⟩
    have seen : p.erase ∈ es := eq ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
    exact (discharge authored X a prior (innerHits p.erase seen)).mpr (events p.erase seen)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live
