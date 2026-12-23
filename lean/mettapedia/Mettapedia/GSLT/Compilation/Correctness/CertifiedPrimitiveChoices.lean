module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRequests
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality

/-!
# Selecting primitive evidence by proof and position

The checker validates a particular offered proof against a typed
request. The position alone is insufficient if another proof
has taken its place. Structural equality keeps the executable
comparison independent of the numerical coding.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EngineCoded.Schematic.Uniform
open Paths (Mode Lines Chain replay equation apart)
open Numeric (Test)

local instance : DecidableEq Witness := witnessEq
deriving instance DecidableEq for BindingPlace
deriving instance DecidableEq for Address
deriving instance DecidableEq for Frame
deriving instance DecidableEq for LawEvidence
deriving instance DecidableEq for Conversion.Claim
deriving instance DecidableEq for Conversion.Generator
deriving instance DecidableEq for Conversion.Label

@[expose] public section

def linesEq : DecidableEq Lines := inferInstance

scoped instance proofEq (m : Mode) : DecidableEq m.Proof :=
  match m with
  | .presentation => witnessEq
  | .declared =>
    letI : DecidableEq Witness := witnessEq
    letI : DecidableEq Lines := linesEq
    inferInstanceAs (DecidableEq (Witness × Lines))
  | .modulo => linesEq

inductive Choice (m : Mode) where
  | step (index : Nat) (evidence : m.Proof)
  | equation (index : Nat) (lines : Lines)
  | path (index : Nat) (chain : Chain m.Proof)
  | apart
  deriving DecidableEq

structure Catalog where
  source : Steps
  offers : source.mode.Offers

namespace Catalog

variable (a : Catalog)

abbrev mode := a.source.mode
abbrev family := a.source.supplied a.offers

def check (t : Test) (c : Choice a.mode) : Bool :=
  let x := t.2.2.1
  let y := t.2.2.2
  let step := a.mode.step a.source.env a.source.language
  match t.1,c with
  | .holds .step,.step i w => decide (a.offers.1[i]? = some w) && step x w y
  | .holds .equation,.equation i h => decide (a.offers.2.1[i]? = some h) &&
      equation a.source.env a.source.language x h y
  | .path,.path i p => decide (a.offers.2.2[i]? = some p) && replay step x p y
  | .apart,.apart => apart t.2.1 x y
  | _,_ => false

def choices (t : Test) : List (Choice a.mode) :=
  let x := t.2.2.1
  let y := t.2.2.2
  let step := a.mode.step a.source.env a.source.language
  match t.1 with
  | .holds .step => (a.offers.1.zipIdx.filter fun p => step x p.1 y).map
      (fun p => .step p.2 p.1)
  | .holds .equation =>
      (a.offers.2.1.zipIdx.filter fun p => equation a.source.env a.source.language x p.1 y).map
        (fun p => .equation p.2 p.1)
  | .path => (a.offers.2.2.zipIdx.filter fun p => replay step x p.1 y).map
      (fun p => .path p.2 p.1)
  | .apart => if apart t.2.1 x y then [.apart] else []

theorem choices_iff (t : Test) (c : Choice a.mode) :
    c ∈ a.choices t ↔ a.check t c := by
  obtain ⟨k,d,x,y⟩ := t
  cases k with
  | holds r => cases r <;> cases c <;>
      simp [choices,check,List.mem_zipIdx_iff_getElem?,List.mem_filter,List.mem_map]
  | path => cases c <;>
      simp [choices,check,List.mem_zipIdx_iff_getElem?,List.mem_filter,List.mem_map]
  | apart =>
    cases c <;> by_cases ok : apart d x y <;> simp [choices,check,ok]

private theorem listed {α β : Type} (xs : List α) (test : α → Bool) (out : α × Nat → β) :
    (∃ c, c ∈ (xs.zipIdx.filter fun x => test x.1).map out) ↔ xs.any test := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨⟨x,i⟩,inside,_⟩ := List.mem_map.mp h
    obtain ⟨read,ok⟩ := List.mem_filter.mp inside
    exact List.any_eq_true.mpr ⟨x,List.fst_mem_of_mem_zipIdx read,ok⟩
  · intro h
    obtain ⟨x,seen,ok⟩ := List.any_eq_true.mp h
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp seen
    exact ⟨out (x,i),List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mk_mem_zipIdx_iff_getElem?.mpr atIndex,ok⟩)⟩

theorem available (t : Test) :
    (∃ c, c ∈ a.choices t) ↔ accepted a.family.gate t := by
  obtain ⟨k,d,x,y⟩ := t
  cases k with
  | holds r =>
    cases r with
    | step =>
      exact listed (β := Choice a.mode) a.offers.1
        (fun w => a.mode.step a.source.env a.source.language x w y) (fun p => .step p.2 p.1)
    | equation =>
      exact listed (β := Choice a.mode) a.offers.2.1
        (fun h => equation a.source.env a.source.language x h y) (fun p => .equation p.2 p.1)
  | path =>
    exact listed (β := Choice a.mode) a.offers.2.2
      (fun p => replay (a.mode.step a.source.env a.source.language) x p y) (fun p => .path p.2 p.1)
  | apart =>
    change (∃ c, c ∈ if apart d x y then [Choice.apart (m := a.mode)] else []) ↔ apart d x y
    cases apart d x y <;> simp

theorem sound (t : Test) (c : Choice a.mode) (h : a.check t c) :
    a.family.object.claim t.1 t.2.2.1.1 t.2.2.2.1 t.2.2.1.2 t.2.2.2.2 t.2.1 :=
  a.family.gate.sound _ _ _ _ _ _ ((a.available t).mp ⟨c,(a.choices_iff t c).mpr h⟩)

end Catalog
end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
