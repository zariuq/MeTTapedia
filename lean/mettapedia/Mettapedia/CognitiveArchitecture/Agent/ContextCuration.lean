module

public import Mettapedia.CognitiveArchitecture.Agent.ContextEpoch
public import Mettapedia.GSLT.Core.TraceProjection

/-! # A private context curator and a foreground publisher

The curator reads a complete live epoch, prepares a candidate and checks
its content. A competing writer can publish at any phase. Publication
compares the captured epoch again. An observer retaining the writer and
the published candidate sees exactly the finite traces of the atomic
publication interface when the curator can prepare another candidate.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.Agent.ContextCuration
open ContextEpoch
open Mettapedia.GSLT.TraceProjection
open Mettapedia.GSLT.ComputationQuotient.Split (Trace)

variable {W O I K V : Type*}

inductive Published (C : Type*) where
  | foreground (candidate : C)
  | helper (candidate : C)

inductive LocalEvent (C : Type*) where
  | draft (candidate : C)
  | check
  | discard
  | publish (writer : Published C)

inductive Stage {C : Type*} (permits : C → C → Prop) where
  | idle
  | drafted (r : Request C C)
  | checked (r : Request C C) (ok : permits r.epoch r.payload)

inductive Outer {C : Type*} (enact : C → Request C C → C) (permits peer : C → C → Prop) : Published C → C → C → Prop where
  | foreground (live candidate : C) (ok : peer live candidate) :
      Outer enact permits peer (.foreground candidate) live (enact live (prepare live candidate))
  | helper (live candidate : C) (ok : permits live candidate) :
      Outer enact permits peer (.helper candidate) live (enact live (prepare live candidate))

inductive Inner {C : Type*} (enact : C → Request C C → C) (permits peer : C → C → Prop) : LocalEvent C → (C × Stage permits) → (C × Stage permits) → Prop where
  | draft (s : C × Stage permits) (c : C) :
      Inner enact permits peer (.draft c) s (s.1,.drafted (prepare s.1 c))
  | check (live : C) (r : Request C C) (ok : permits r.epoch r.payload) :
      Inner enact permits peer .check (live,.drafted r) (live,.checked r ok)
  | reject (live : C) (r : Request C C) (h : ¬ permits r.epoch r.payload) :
      Inner enact permits peer .discard (live,.drafted r) (live,.idle)
  | stale (live : C) (r : Request C C) (ok : permits r.epoch r.payload) (old : live ≠ r.epoch) :
      Inner enact permits peer .discard (live,.checked r ok) (enact live r,.idle)
  | foreground (s : C × Stage permits) (c : C) (ok : peer s.1 c) :
      Inner enact permits peer (.publish (.foreground c)) s (enact s.1 (prepare s.1 c),s.2)
  | helper (x c : C) (ok : permits x c) :
      Inner enact permits peer (.publish (.helper c)) (x,.checked (prepare x c) ok) (enact x (prepare x c),.idle)

def reading {C : Type*} (permits : C → C → Prop) :
    Reading (C × Stage permits) (LocalEvent C) C (Published C) :=
  ⟨Prod.fst, fun | .publish label => some label | _ => none⟩

section
variable {C : Type*} (permits peer : C → C → Prop) (enact : C → Request C C → C)

theorem exact_of_stale (staleVeto : ∀ (x : C) r, x ≠ r.epoch → enact x r = x) :
    Exact (reading permits) (Inner enact permits peer) (Outer enact permits peer) := by
  apply (exact_iff_steps _ _ _).mpr
  constructor
  · intro s t label step
    cases step with
    | draft | check | reject => exact .nil _
    | stale live r ok old =>
      rw [staleVeto live r old]
      exact .nil _
    | foreground _ c ok => exact .cons (.foreground _ c ok) (.nil _)
    | helper x c ok => exact .cons (.helper x c ok) (.nil _)
  · rintro ⟨x,work⟩ y label step
    change Outer enact permits peer label x y at step
    cases step with
    | foreground x c ok => exact ⟨_,_,.cons (.foreground (_,work) c ok) (.nil _),rfl,rfl⟩
    | helper x c ok =>
      exact ⟨_,_,.cons (.draft (_,work) c) (.cons (.check _ _ ok) (.cons (.helper x c ok) (.nil _))),rfl,rfl⟩

end
variable [DecidableEq W] [DecidableEq O] [DecidableEq I] [DecidableEq K] [DecidableEq V]

theorem exact_publications (permits peer : Epoch W O I K V → Epoch W O I K V → Prop) :
    Exact (reading permits) (Inner (C := Epoch W O I K V) publish permits peer) (Outer (C := Epoch W O I K V) publish permits peer) :=
  exact_of_stale permits peer _ publish_stale

/-- A foreground update can intervene after a successful check. The helper
still holds that check, but its captured epoch cannot publish over the winner. -/
theorem interleaving_invalidates_checked (permits peer : Epoch W O I K V → Epoch W O I K V → Prop)
    (x candidate incoming : Epoch W O I K V)
    (permitted : permits x candidate) (other : peer x incoming) :
    let r := prepare x candidate
    let next := publish x (prepare x incoming)
    Trace (Inner (C := Epoch W O I K V) publish permits peer) (x,.idle)
      [.draft candidate,.check,.publish (.foreground incoming),.discard] (next,.idle) ∧
    ¬ ∃ last, Inner (C := Epoch W O I K V) publish permits peer (.publish (.helper candidate)) (next,.checked r permitted) last := by
  dsimp only
  have diff : publish x (prepare x incoming) ≠ x := by
    intro same
    have seq := congrArg Epoch.sequence same
    rw [publish_current] at seq
    change x.sequence + 1 = x.sequence at seq
    omega
  constructor
  · have veto := Inner.stale (enact := publish) (peer := peer) (publish x (prepare x incoming)) (prepare x candidate) permitted diff
    rw [publish_stale (publish x (prepare x incoming)) (prepare x candidate) diff] at veto
    exact .cons (.draft (x,.idle) candidate) (.cons (.check _ _ permitted)
      (.cons (.foreground _ incoming other) (.cons veto (.nil _))))
  · rintro ⟨_,commit⟩
    generalize h : publish x (prepare x incoming) = live at commit
    cases commit
    exact diff h

end Mettapedia.CognitiveArchitecture.Agent.ContextCuration
