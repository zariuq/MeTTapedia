module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixCuts

/-!
# Executable prefix validation for a supplied relation on proofs

The decision procedure traverses all cuts of the two supplied histories.
A cut must match endpoints, primary proofs and all earlier choices.
A relation need only decide membership of one proposed pair.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

def history (xs : List (Firing A)) : Option (History A) :=
  ((xs.map Subtype.val).head?.map Event.start).bind fun a =>
    ((xs.map Subtype.val).getLast?.map Event.finish).bind fun b =>
      (blockAt a b xs).bind fun p => some ⟨a,b,p⟩

theorem history_iff (xs : List (Firing A)) (p : History A) :
    history xs = some p ↔ word p.block.val = xs.map Subtype.val := by
  constructor
  · intro step
    unfold history at step
    obtain ⟨a,_,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨b,_,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨w,ok,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    exact (block_iff ..).mp ok
  · intro w
    have ne := nonempty_word p.block
    have h := (Live.reads p.block.val).1
    rw [w] at ne h
    obtain ⟨start,finish⟩ := boundaries ne h
    have block := (block_iff xs p.block).mpr w
    unfold history
    erw [start,Option.bind_some,finish,Option.bind_some,block]
    rfl

def recover (rs : List (Row f)) : Option (History A × History B) :=
  (history (rs.map Row.input)).bind fun p =>
    (history (rs.flatMap fun r => authentic r.output.val)).bind fun q =>
      if endpoints f p q then some (p,q) else none

theorem recover_iff (rs : List (Row f)) (p : History A) (q : History B) :
    recover rs = some (p,q) ↔ Segments p q rs := by
  have sourceEq : (rs.map Row.input).map Subtype.val = source rs := by rw [List.map_map];rfl
  have targetEq : (rs.flatMap (fun r => authentic r.output.val)).map Subtype.val = target rs := by
    rw [List.map_flatMap]; rfl
  unfold recover
  constructor
  · intro ok
    obtain ⟨a,left,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,right,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i h
      cases ok
      obtain ⟨l,r⟩ := (endpoints_iff ..).mp h
      exact ⟨l,r,(sourceEq.symm.trans ((history_iff ..).mp left).symm),
        (targetEq.symm.trans ((history_iff ..).mp right).symm)⟩
    · contradiction
  · rintro ⟨l,r,src,tgt⟩
    have left := (history_iff _ p).mpr (src.symm.trans sourceEq.symm)
    have right := (history_iff _ q).mpr (tgt.symm.trans targetEq.symm)
    rw [left,Option.bind_some,right,Option.bind_some,ite_eq_left ((endpoints_iff ..).mpr ⟨l,r⟩)]

variable (R : History A → History B → Bool)

def admits (rs : List (Row f)) : Bool :=
  match recover rs with
  | none => true
  | some (p,q) => R p q

theorem admits_iff (rs : List (Row f)) :
    admits R rs = true ↔ ∀ p q, Segments p q rs → R p q = true := by
  unfold admits
  simp only [← recover_iff]
  cases eq : recover rs with
  | none => simp
  | some pair =>
    obtain ⟨p,q⟩ := pair
    simp

def permitted (rs : List (Row f)) : Bool :=
  (List.range (rs.length+1)).all fun n => admits R (rs.take n)

theorem permitted_iff (rs : List (Row f)) :
    permitted R rs = true ↔ Licensed (fun p q => R p q = true) rs := by
  simp only [permitted,List.all_eq_true,List.mem_range,admits_iff]
  constructor
  · intro check us h p q ok
    obtain ⟨tail,rfl⟩ := h
    have attempt := check us.length (by simp) p q
    rw [List.take_left] at attempt
    exact attempt ok
  · intro ok i _ p q
    exact ok _ (List.take_prefix _ _) p q

def accepted (f : State A → State B) (p : History A) (q : History B) :=
  (plans f p q).filter (permitted R)

theorem accepted_iff (p : History A) (q : History B) (rs : List (Row f)) :
    rs ∈ accepted R f p q ↔ Segments p q rs ∧ Licensed (fun a b => R a b = true) rs := by
  rw [accepted,List.mem_filter,plan_iff,permitted_iff]

theorem synthesis (f : State A → State B) :
    (∃ U : Set (Controller A B f), ∀ p q, R p q = true ↔ ∃ u ∈ U, u.image p = some q) ↔
      ∀ p q, R p q = true → (accepted R f p q).isEmpty = false := by
  rw [realizable_iff (fun p q => R p q = true)]
  have mem {α : Type} (xs : List α) : xs.isEmpty = false ↔ ∃ x, x ∈ xs := by
    cases xs <;> simp
  simp only [Segmented,mem,accepted_iff]
  simp only [and_comm]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
