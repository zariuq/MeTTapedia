module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameTyped
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSelectedRecords

/-!
# Read a proposed typed receipt at an actual firing

The plan determines the expected ordered records and their conversion
proofs. The submitted packet is supplied separately and can be altered.
This check precedes the projection to the untyped event word.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Route

open Ordered (Call)
open Ordered.Native.Receipts (index)
open Ordered.Native.Copying.Converting (Packet Submission Request Path Record confirm confirm_iff
  submit submit_sound issued_calls)
open TypedOccurrences (Sites)
open ContextualReduction (Judgment)
open Engine (RelationEnv)
open Prefixes Independent
open Online (Output)

structure Proposal (I J : Type) where
  input : Request I
  question : Judgment
  entries : List (Ordered.Native.Copying.Converting.Entry I J)
  selected : Submission
  received : Packet J
  bound : ℕ

namespace Proposal

variable {L K : LanguageDef.Source} {S : Sites L} {T : Sites K} {E F : RelationEnv}
  (term : Pattern → Pattern) (law : SyntaxAction term)


def path {I J : Type} (offer : Proposal I J) : Path I J := ⟨term,law,offer.entries⟩

abbrev source (S : Sites L) {J : Type} (r : Proposal S.Site J) :=
  (r.input.call (index S)).event

def intended (S : Sites L) (T : Sites K) (r : Proposal S.Site T.Site) :=
  Ordered.Native.Copying.Converting.issue (index S) r.input (r.path term law) r.selected

def printed (S : Sites L) (T : Sites K) (r : Proposal S.Site T.Site) :=
  install 0 r.received.conversions.joins (term r.input.start) (term r.input.finish)
    ((r.received.records.map (Record.call (index T))).map Call.event)

local instance : DecidableEq Event := eventEq

variable (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K) [DecidableEq T.Site]

def accept (r : Proposal S.Site T.Site) (e : Event) :=
  decide (e = source S r) &&
    confirm E S F T r.input r.question (r.path term law) r.selected r.received r.bound

theorem accepts (r : Proposal S.Site T.Site) (e : Event) :
    r.accept term law E S F T e ↔
      e = source S r ∧ r.received = r.intended term law S T ∧
        submit E S F T r.input r.question (r.path term law) r.selected r.bound := by
  rw [accept,Bool.and_eq_true,decide_eq_true_eq,confirm_iff]
  rfl

variable (direct : S.direct) (target : T.direct)
  (right : Installed B F K)

def attempt (left : Installed A E L) (r : Proposal S.Site T.Site) (e : Firing A) :
    Option (Output (A := A) (B := B) term e) :=
  if yes : r.accept term law E S F T e.val then
    let h := (r.accepts term law E S F T e.val).mp yes
    some (by
      change Block B (term e.val.start) (term e.val.finish)
      let origin : Firing A := ⟨_,incoming h.2.2 direct target left⟩
      have same : e = origin := Subtype.ext h.1
      rw [same]
      exact block h.2.2 direct target right)
  else none

variable (left : Installed A E L)

theorem issued (r : Proposal S.Site T.Site) (e : Firing A)
    (yes : r.accept term law E S F T e.val) :
    ∃ b, r.attempt term law E S F T direct target right left e = some b ∧
      word b.val = r.printed term S T := by
  obtain ⟨received,eq,done⟩ := (r.accepts term law E S F T e.val).mp yes
  let origin : Firing A := ⟨_,incoming done direct target left⟩
  have original : e = origin := Subtype.ext received
  subst e
  refine ⟨block done direct target right,?_,?_⟩
  · rw [attempt,dite_eq_left yes]
    rfl
  · refine (emitted done direct target right).trans ?_
    rw [printed,eq,intended,issued_calls (submit_sound done)]
    rfl

theorem attempted (r : Proposal S.Site T.Site) (e : Firing A)
    (b : Output (A := A) (B := B) term e) :
    r.attempt term law E S F T direct target right left e = some b ↔
      r.accept term law E S F T e.val ∧ word b.val = r.printed term S T := by
  by_cases h : r.accept term law E S F T e.val
  · obtain ⟨z,hit,written⟩ := r.issued term law E S F T direct target right left e h
    rw [hit,Option.some.injEq,and_iff_right h,← written]
    exact ⟨fun eq => eq ▸ rfl,fun eq => Subtype.ext (Live.injective _ _ eq.symm)⟩
  simp [attempt,h]

def menu (plans : Event → List (Proposal S.Site T.Site)) :
    Menu (A := A) (B := B) term := fun e => (plans e.val).map fun r =>
  r.attempt term law E S F T direct target right left e

variable (plans : Event → List (Proposal S.Site T.Site))

theorem at_position (e : Firing A) (i : ℕ) (b : Output (A := A) (B := B) term e) :
    Menu.atIndex (menu term law E S F T direct target right left plans) e i = some b ↔
      ∃ r, (plans e.val)[i]? = some r ∧ r.accept term law E S F T e.val ∧
        word b.val = r.printed term S T := by
  erw [Menu.atIndex_iff,menu,List.getElem?_map,Option.map_eq_some_iff]
  exact exists_congr fun r => and_congr_right fun _ => r.attempted ..

theorem approved (e : Firing A) (i : ℕ) :
    i ∈ Menu.indices (menu term law E S F T direct target right left plans) e ↔
      ∃ r, (plans e.val)[i]? = some r ∧ r.accept term law E S F T e.val := by
  erw [Menu.index_iff]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨r,atPos,yes,_⟩ := (at_position ..).mp h
    exact ⟨r,atPos,yes⟩
  · rintro ⟨r,atPos,yes⟩
    obtain ⟨b,_,written⟩ := r.issued term law E S F T direct target right left e yes
    exact ⟨b,(at_position ..).mpr ⟨_,atPos,yes,written⟩⟩

theorem single (e : Firing A) (i : ℕ) (q : History B) :
    ([i],q) ∈ Menu.issue (menu term law E S F T direct target right left plans) (Exchange.unit e) ↔
      ∃ r, (plans e.val)[i]? = some r ∧ r.accept term law E S F T e.val ∧
        word q.block.val = r.printed term S T := by
  let m := menu term law E S F T direct target right left plans
  constructor
  · intro h
    have played := (Menu.issued_iff ..).mp h
    have perm : [i] ∈ Menu.choices m [e] := (Menu.answers ..).mpr ⟨q,played⟩
    have addr : i ∈ Menu.indices m e := by
      simp only [Menu.choices,List.map_cons,List.map_nil,List.mem_sections,List.forall₂_cons] at perm
      exact perm.1
    obtain ⟨b,read⟩ := (Menu.index_iff ..).mp addr
    have eq : q = ⟨_,_,b⟩ := Option.some.inj (played.symm.trans (Menu.single_play m e i b read))
    obtain ⟨r,hit,yes,printed⟩ := (at_position ..).mp read
    subst q
    exact ⟨_,hit,yes,printed⟩
  · rintro ⟨r,hit,yes,how⟩
    obtain ⟨b,_,written⟩ := r.issued term law E S F T direct target right left e yes
    have read : Menu.atIndex m e i = some b := (at_position ..).mpr ⟨_,hit,yes,written⟩
    have eq := same_history q ⟨_,_,b⟩ (how.trans written.symm)
    exact (Menu.issued_iff ..).mpr (eq ▸ Menu.single_play m e i b read)

end Proposal

end Route

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
