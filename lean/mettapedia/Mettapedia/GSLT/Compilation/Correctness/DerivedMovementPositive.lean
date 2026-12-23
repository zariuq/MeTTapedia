module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementAbsorb

/-!
# Recovery of the positive fragment

Normalization has a nonempty result exactly for paths with at least
one proper firing. The reader returns the original positive history
unchanged when no extra comparisons were inserted.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

open Frames (conversion core)
open Prefixes (blockAt block_iff)
open Relation (TransGen)

theorem fires (A : Stage) (x y : Pattern) (es : List Event) :
    Checked A x y (es.map Command.fire) ↔
      Live.joined x y es ∧ ∀ e ∈ es, Event.program A e := by
  induction es generalizing x with
  | nil => simp [nil,Live.joined]
  | cons e es ih =>
    rw [List.map_cons,cons,ih,Live.joined,List.forall_mem_cons]
    simp only [Command.first,Command.valid,Command.last]
    tauto

theorem unchanged (es : List Event) (x y : Pattern) (joined : Live.joined x y es) :
    (summarize y (es.map Command.fire)).words = es := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    change (prepend y (.fire e) (summarize y (es.map Command.fire))).words = _
    have tail := ih e.finish joined.2
    cases h : summarize y (es.map Command.fire) with
    | quiet n =>
      rw [h] at tail
      change [] = es at tail
      subst es
      change Summary.quiet 0 = .quiet n at h
      cases h
      have eq : e.finish = y := joined.2
      simp [prepend,Summary.words,leave,← eq]
    | firing first rest =>
      rw [h] at tail
      exact congrArg (e :: ·) tail

namespace Path

def positive (p : History A) : Path A :=
  ⟨p.start,p.finish,(Live.word p.block.val).map Command.fire,
    (fires ..).mpr (Live.reads p.block.val)⟩

theorem faithful_positive : Function.Injective (positive (A := A)) := by
  intro p q eq
  have same := congrArg (fun x => (summarize x.finish x.steps).words) eq
  exact Prefixes.same_history p q (((unchanged _ _ _ (Live.reads p.block.val).1).symm.trans same).trans
    (unchanged _ _ _ (Live.reads q.block.val).1))

variable (p : Path A)

def events : List Event := (summarize p.finish p.steps).words

theorem well_formed : ∀ e ∈ p.events, Event.program A e := by
  have ok := valid p.checked
  unfold events
  cases h : summarize p.finish p.steps with
  | quiet => exact fun _ h => nomatch h
  | firing =>
    rw [h] at ok
    exact ok.2

def recover : Option (Block A p.start p.finish) :=
  blockAt _ _ (p.events.attach.map fun e => ⟨e.val,p.well_formed _ e.property⟩)

theorem recover_iff (b : Block A p.start p.finish) :
    p.recover = some b ↔ Live.word b.val = p.events := by
  unfold recover
  erw [block_iff]
  simp [Function.comp_def]

theorem returns : p.recover.isSome ↔ ¬ Silent p.steps := by
  have size : p.events.length = (proper p.steps).length := length _ _
  have none : p.events = [] ↔ Silent p.steps := by
    unfold Silent
    rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,size]
  rw [← none,Option.isSome_iff_exists]
  constructor
  · rintro ⟨b,h⟩
    rw [← (p.recover_iff b).mp h]
    exact List.ne_nil_of_length_pos (Prefixes.nonempty_word b)
  · intro nonempty
    have chain : Live.joined p.start p.finish p.events := by
      have ok := valid p.checked
      unfold events at nonempty ⊢
      cases h : summarize p.finish p.steps with
      | quiet =>
        rw [h] at nonempty;exact (nonempty rfl).elim
      | firing => rw [h] at ok;exact ok.1
    obtain ⟨b,hit,_⟩ := (Live.written_iff (A := A) (x := p.start) (y := p.finish) p.events).mp
      ⟨nonempty,chain,p.well_formed⟩
    exact ⟨_,(p.recover_iff b).mpr hit⟩

theorem original (q : History A) : (positive q).recover = some q.block :=
  ((positive q).recover_iff q.block).mpr (unchanged _ _ _ (Live.reads q.block.val).1).symm

theorem actual {b : Block A p.start p.finish} (seen : p.recover = some b) :
    (Live.word b.val).map core = (proper p.steps).map core := by
  rw [(p.recover_iff b).mp seen]
  exact faithful _ _

end Path

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
