module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementPermit
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePrograms

/-!
# Erasure from the absence of descendants

The copy reader gains a separate instruction to drop the firing.
It is authorized only by a successful reading of the source position,
a proof that the occurrence has no remaining copies, and agreement
of the interpreted outer terms. No failed search discharges these tests.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Context

open Frames
open Prefixes Independent

variable (input : Stage.Guide A) (target : Stage.Guide B) (proofs : Frames.Origin.Evidence B)
    {term : State A → State B} (m : Menu term)

def missing (f : Pattern → Pattern) : Command → Unit → Option Quiet
  | .convert ..,_ => none
  | .fire e,_ => do
    let ctx ← Origin.source input e
    if (Origin.copies f ctx).isEmpty then some .erase else none

def extend : Movement.Reader ⟨A⟩ ⟨B⟩ (Origin.Request ⊕ Unit) :=
  (Lift.reader (Origin.execute input target proofs m)).extend (missing input term)

theorem permission (f : Pattern → Pattern) (e : Event) (h : Quiet) :
    missing input f (.fire e) () = some h ↔
      ∃ ss, Origin.source input e = some ss ∧ Origin.copies f ss = [] ∧ h = .erase := by
  rw [missing]
  simp only [bind,Option.bind_eq_some_iff,List.isEmpty_iff]
  apply exists_congr
  intro ctx
  apply and_congr_right
  intro _
  by_cases ok : Origin.copies f ctx = []
  · rw [ite_eq_left ok,and_iff_right ok,Option.some.injEq,eq_comm]
  rw [ite_eq_right ok]
  simp [ok]

theorem erase_iff (e : Firing A) :
    ((extend input target proofs m).read ⟨.fire e.val,e.property⟩ (.inr ())).isSome ↔
      (∃ ss, Origin.source input e.val = some ss ∧ Origin.copies term ss = []) ∧
        term e.val.start = term e.val.finish := by
  have yes := Quiet.read_iff (X := ⟨A⟩) ⟨B⟩ term (missing input term)
    ⟨.fire e.val,e.property⟩ ()
  refine yes.trans ?_
  constructor
  · rintro ⟨choice,granted,possible⟩
    obtain ⟨ss,src,empty,rfl⟩ := (permission ..).mp granted
    exact ⟨⟨ss,src,empty⟩,(Quiet.deletion ..).mp possible⟩
  rintro ⟨⟨ss,src,empty⟩,same⟩
  exact ⟨.erase,(permission ..).mpr ⟨_,src,empty,rfl⟩,(Quiet.deletion ..).mpr same⟩

theorem deleted (e : Firing A) {ss : Frames.Context A} (source : Origin.source input e.val = some ss)
    (noneLeft : Origin.copies term ss = []) (same : term e.val.start = term e.val.finish) :
    (extend input target proofs m).view.sends (.fire e.val) [] := by
  have ok := (permission input term e.val .erase).mpr ⟨ss,source,noneLeft,rfl⟩
  have agrees : term (Command.first (.fire e.val)) = term (Command.last (.fire e.val)) := same
  refine (Movement.Reader.explicit ..).mpr (.inr ⟨e.property,(),.erase,
    ⟨[],(nil ..).mpr same,fun _ => rfl⟩,ok,?_,rfl⟩)
  erw [Quiet.image,dite_eq_left agrees]

theorem no_positive (e : Firing A) {ss : Frames.Context A}
    (source : Origin.source input e.val = some ss) (noneLeft : Origin.copies term ss = []) (k : Origin.Request) :
    Origin.execute input target proofs m e k = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro b hit
  obtain ⟨t,c,src,_,length⟩ := Origin.count input target proofs m e ((Origin.issues ..).mpr hit)
  obtain rfl := Option.some.inj (src.symm.trans source)
  rw [noneLeft,List.length_nil,zero_mul] at length
  exact (Nat.ne_of_gt b.property) length

theorem erased_or_active (e : Firing A)
    (ok : ((extend input target proofs m).read ⟨.fire e.val,e.property⟩ (.inr ())).isSome)
    (k : Origin.Request) : Origin.execute input target proofs m e k = none := by
  obtain ⟨⟨_,found,empty⟩,_⟩ := (erase_iff ..).mp ok
  exact no_positive _ _ _ _ _ found empty k

end Context

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
