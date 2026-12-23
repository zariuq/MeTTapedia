module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramHistory

/-!
# From event words to live executions, without forgetting occurrences

A script records the two boundary terms and the events in between.
Its validity is defined by a queue execution plus a placement check
and adjacency. Internal stack activity is hidden at this observation.
Every compiled history yields such a script. Reconstruction gives
back the very same history.

Reindexing the book, or changing the ambient frame and prior, does
not change which scripts pass. The one-element index used for the
type of a script is sufficient for checking an isolated submission.
All the scripts in a finite family can also run together.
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

open Derived (History)
open Mettapedia.CategoryTheory (IndDiagram)

universe u v
variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

structure Script (L : Derived.Language) where
  start : Pattern
  finish : Pattern
  commands : List Event
  certified : issued (fun _ : Unit => L.stage) X a prior () start finish commands

variable {L : Derived.Language}

theorem reindexed {I : Type} [DecidableEq I] (languages : I → Stage)
    (i : I) (x y : Pattern) (events : List Event) :
    issued languages X a prior i x y events ↔
      issued (fun _ : Unit => languages i) X a prior () x y events :=
  by rw [issued_iff,issued_iff]

def encode (L : Derived.Language) (p : History L.stage) : Script X a prior L where
  start := p.start
  finish := p.finish
  commands := word p.block.val
  certified := by
    apply (issued_iff ..).mpr
    exact ⟨p.block,rfl,fun _ same => Subtype.ext (injective _ _ same)⟩

theorem commands_injective (L : Derived.Language) : Function.Injective (encode X a prior L) := by
  rintro ⟨x,y,p⟩ ⟨u,v,q⟩ eq
  have xs : x = u := congrArg Script.start eq
  have ys : y = v := congrArg Script.finish eq
  subst u v
  have words : word p.val = word q.val := congrArg Script.commands eq
  cases Subtype.ext (injective _ _ words)
  rfl

theorem commands_surjective (L : Derived.Language) : Function.Surjective (encode X a prior L) := by
  rintro ⟨x,y,events,checked⟩
  obtain ⟨p,rfl,_⟩ := (issued_iff ..).mp checked
  exact ⟨⟨x,y,p⟩,rfl⟩

noncomputable def scripts (L : Derived.Language) : History L.stage ≃ Script X a prior L :=
  Equiv.ofBijective (encode X a prior L)
    ⟨commands_injective X a prior L,commands_surjective X a prior L⟩

theorem same_check {Other : Type v} {Terms : Other → Type}
    {Arrow : Other → Other → Type} {Grade : Type}
    (Y : Frames Terms Arrow) (b : Other) (weight : Grade) (L : Derived.Language)
    (x y : Pattern) (events : List Event) :
    issued (fun _ : Unit => L.stage) X a prior () x y events ↔
      issued (fun _ : Unit => L.stage) Y b weight () x y events :=
  by rw [issued_iff,issued_iff]

theorem compile_together {I : Type} [DecidableEq I] (D : I → Derived.Language)
    (inputs : List (Σ i, Script X a prior (D i))) :
    ∃ ps, ps.map Packet.erase = inputs.flatMap (fun x => x.2.commands.map (Prod.mk x.1)) ∧
      accepted (fun i => (D i).stage) X a prior ps := by
  rw [submit]
  intro q h
  obtain ⟨⟨i,s⟩,_,used⟩ := List.mem_flatMap.mp h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  obtain ⟨p,rfl⟩ := commands_surjective X a prior (D i) s
  exact (reads p.block.val).2 e he

theorem checked_again (p : Script X a prior L) (e : Event) (h : e ∈ p.commands) :
    Event.source L.stage e := by
  obtain ⟨u,rfl⟩ := commands_surjective X a prior L p
  exact (Event.check_iff _ _).mp ((reads u.block.val).2 e h)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live
