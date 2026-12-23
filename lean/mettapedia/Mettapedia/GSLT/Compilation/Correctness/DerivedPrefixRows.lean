module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramTransport
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality

/-!
# Recording a controller one firing at a time

A row records the whole selected source event and the nonempty image
between its interpreted boundaries. Rows retain the cuts between images.
Two adjacent images of a loop can have an ambiguous boundary even when
their concatenated proofs are identical.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- The selected address, openings, proof and conversion depths are
all part of the key. -/
def key (e : Event) :=
  ((e.start,e.before,e.place), (e.focus.openings,e.focus.first,e.focus.proof,
    e.focus.last), (e.after,e.finish), (e.enter,e.leave))

theorem key_injective : Function.Injective key := by
  rintro ⟨_,_,_,⟨_,_,_,_⟩,_,_,_,_⟩ ⟨_,_,_,⟨_,_,_,_⟩,_,_,_,_⟩ same
  simp only [key,Prod.mk.injEq] at same
  obtain ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩ := same
  rfl

set_option synthInstance.maxSize 4096 in
def eventEq : DecidableEq Event := fun x y =>
  letI : DecidableEq Witness := witnessEq
  letI : DecidableEq (List (List String) × Pattern × Witness × Pattern) := inferInstance
  letI : DecidableEq ((Pattern × Pattern) × Nat × Nat) := inferInstance
  decidable_of_iff (key x = key y) key_injective.eq_iff

structure Row (f : State A → State B) where
  input : Firing A
  output : Block B (f input.val.start) (f input.val.finish)

def source (rs : List (Row f)) : List Event := rs.map fun r => r.input.val
def target (rs : List (Row f)) : List Event := rs.flatMap fun r => word r.output.val

/-- The list of rows justifies one pair of checked histories. -/
def Segments (p : History A) (q : History B) (rs : List (Row f)) :=
  q.start = f p.start ∧ q.finish = f p.finish ∧
  source rs = word p.block.val ∧ target rs = word q.block.val

def Follows (u : Controller A B f) :
    u.Memory → List (Row f) → u.Memory → Prop
  | s, [], t => s = t
  | s, r :: rs, t =>
    ∃ m, u.read s r.input ⟨rfl⟩ = some (m,r.output) ∧ Follows u m rs t

theorem truncate {u : Controller A B f} {s t : u.Memory} {rs us : List (Row f)}
    (follow : Follows u s rs t) (short : us <+: rs) : ∃ m, Follows u s us m := by
  obtain ⟨vs,rfl⟩ := short
  induction us generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons r us ih =>
    obtain ⟨b,step,tail⟩ := follow
    obtain ⟨m,more⟩ := ih tail
    exact ⟨m,b,step,more⟩

theorem record (u : Controller A B f) (s t : u.Memory) (xs ys : List Event) :
    substitutes u s xs t ys ↔
      ∃ rs, Follows u s rs t ∧ source rs = xs ∧ target rs = ys := by
  constructor
  · intro step
    induction xs generalizing s ys with
    | nil =>
      obtain ⟨rfl,rfl⟩ := step
      exact ⟨[],rfl,rfl,rfl⟩
    | cons e xs ih =>
      obtain ⟨valid,m,b,rest,first,tail,rfl⟩ := step
      obtain ⟨rs,good,rfl,rfl⟩ := ih m rest tail
      exact ⟨⟨⟨e,valid⟩,b⟩ :: rs,⟨m,first,good⟩,rfl,rfl⟩
  · rintro ⟨rs,ok,rfl,rfl⟩
    induction rs generalizing s with
    | nil => exact ⟨ok,rfl⟩
    | cons r rs ih =>
      obtain ⟨m,step,tail⟩ := ok
      exact ⟨r.input.property,m,r.output,target rs,step,ih m tail,rfl⟩

theorem realizes (u : Controller A B f) (p : History A) (q : History B) :
    u.image p = some q ↔
      ∃ rs t, Follows u u.initial rs t ∧ Segments p q rs := by
  rw [← Live.substitution]
  constructor
  · rintro ⟨l,r,t,h⟩
    obtain ⟨rs,ok,x,y⟩ := (record ..).mp h
    exact ⟨rs,t,ok,l,r,x,y⟩
  · rintro ⟨rs,t,ok,l,r,x,y⟩
    exact ⟨l,r,t,(record ..).mpr ⟨rs,ok,x,y⟩⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
