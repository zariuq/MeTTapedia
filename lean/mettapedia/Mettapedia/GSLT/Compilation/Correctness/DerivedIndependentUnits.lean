module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentAssociator

/-!
# Identities remember the number of events

A reader preceding a single event takes one key. A reader following
an expansion needs one unit key for every actual receiving event.
Too few or too many keys invalidate the composite.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Reader

variable {κ : Type} (r : Reader f κ)

def unit (A : Stage) : Reader (A := A) (B := A) id Unit :=
  fun e _ => some (single e rfl)

theorem unit_policy (A : Stage) : permits (unit A) = fixed (Action.identity A) := by
  funext row
  apply propext
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩

theorem unit_play (p : History A) (ks : List Unit) (q : History A) :
    play (unit A) p ks = some q ↔ q = p ∧ ks = List.replicate (word p.block.val).length () := by
  have all : (∃ us, play (unit A) p us = some q) ↔ q = p := by
    rw [exact,unit_policy,fixed_iff,image_id,Option.some.injEq,eq_comm]
  have at_length (us : List Unit) (h : play (unit A) p us = some q) :
      us = List.replicate (word p.block.val).length () := by
    exact List.eq_replicate_iff.mpr ⟨size _ ((play_iff ..).mp h),fun _ _ => rfl⟩
  constructor
  · intro step
    exact ⟨all.mp ⟨_,step⟩,at_length _ step⟩
  rintro ⟨same,rfl⟩
  obtain ⟨us,h⟩ := all.mpr same
  rwa [at_length us h] at h

theorem once (e : Firing A) (ks : List κ) (b : Output f e) :
    carry r (single e rfl) ks = some b ↔ ∃ k, ks = [k] ∧ r e k = some b := by
  erw [carry_iff]
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp
      (show ks.length = 1 from size _ h)
    obtain ⟨a,d,_,tail,hit,src,out,done⟩ := (first ..).mp h
    obtain ⟨_,rfl⟩ := (empty ..).mp done
    have same : a = e := Subtype.ext (List.cons.inj src).1.symm
    subst a
    rw [List.append_nil] at out
    exact ⟨k,rfl,hit.trans (congrArg some (Subtype.ext (Live.injective _ _ out.symm)))⟩
  · rintro ⟨k,rfl,hit⟩
    exact (first ..).mpr ⟨e,b,[],[],hit,rfl,(List.append_nil _).symm,(empty ..).mpr ⟨rfl,rfl⟩⟩

theorem left_unit (e : Firing A) (ks : List κ) (b : Output f e) :
    chain (unit A) r e ((),ks) = some b ↔ ∃ k, ks = [k] ∧ r e k = some b :=
  once r e ks b

theorem right_unit (e : Firing A) (k : κ) (ls : List Unit) (b : Output f e) :
    chain r (unit B) e (k,ls) = some b ↔
      r e k = some b ∧ ls = List.replicate (word b.val).length () := by
  rw [next_iff]
  constructor
  · rintro ⟨x,hit,step⟩
    obtain ⟨same,ok⟩ := (unit_play ⟨_,_,x⟩ ls ⟨_,_,b⟩).mp ((play_iff ..).mpr step)
    cases same
    exact ⟨hit,ok⟩
  · rintro ⟨hit,len⟩
    exact ⟨_,hit,(play_iff ..).mp ((unit_play ⟨_,_,b⟩ ls ⟨_,_,b⟩).mpr ⟨rfl,len⟩)⟩

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
