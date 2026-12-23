module

public import Mettapedia.Coalgebra.MaterialStream
public import Mettapedia.SetTheory.Profiles.OrderedRows
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.UniverseLift

/-!
# Finite pages of an infinite natural signal

A page records positions, not delivery order. Read the finite relation
in the larger universe where the machine can store a small state type.
Every observed position can answer either way. No absence is inferred
for a position the page has not covered.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Coalgebra.MaterialPages

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open NaturalOrdinalModel (ordinal)
open Mettapedia.SetTheory.Profiles
open ProfileGraphReadout.Presentations
open StreamFinality StreamGSLT

universe u

theorem lift_number (n : ℕ) : HSet.lift (ordinal.{u} n) = ordinal.{u+1} n := by
  induction n with
  | zero => rw [NaturalOrdinalModel.ordinal_zero,NaturalOrdinalModel.ordinal_zero,HSet.lift_empty]
  | succ n ih =>
    rw [NaturalOrdinalModel.ordinal_successor,NaturalOrdinalModel.ordinal_successor,
        NaturalOrdinalModel.successor,NaturalOrdinalModel.successor,HSet.lift_insert,ih]

abbrev Machine := Coalgebra.{1,1} (ULift.{1} ℕ)

variable {m : ℕ} (C : Machine) (x : C.Carrier) (r : OrderedRows.Rows m)

def Answers (i : ℕ) (v : ℕ) := C.observe (advance C i x) = ULift.up v

def Exact : Prop := ∀ i v, (i,v) ∈ OrderedRows.values r → Answers C x i v

def Covered (i : ℕ) : Prop := ∃ v, (i,v) ∈ OrderedRows.values r

noncomputable def page := HSet.lift (material (OrderedRows.picture r))

theorem page_iff (i v : ℕ) :
    HSet.kpair (ordinal i) (ordinal v) ∈ page r ↔ (i,v) ∈ OrderedRows.values r := by
  rw [page,← lift_number,← lift_number,← HSet.lift_kpair,HSet.lift_mem_lift_iff,
    OrderedRows.lookup]

theorem whole_iff (i v : ℕ) :
    HSet.kpair (ordinal i) (ordinal v) ∈ MaterialStream.graph C PresentedType.ordinals x ↔
      Answers C x i v := by
  rw [MaterialStream.at_step]
  rw [← PresentedType.ordinals_value v]
  exact PresentedType.ordinals.value_injective.eq_iff

theorem exact_iff :
    Exact C x r ↔ ∀ z, z ∈ page r → z ∈ MaterialStream.graph C PresentedType.ordinals x := by
  constructor
  · intro h z hz
    obtain ⟨p,hp,rfl⟩ := HSet.mem_lift_iff.mp hz
    obtain ⟨⟨a,b⟩,row,rfl⟩ := (OrderedRows.member_iff ..).mp hp
    rw [HSet.lift_kpair,lift_number,lift_number,whole_iff]
    exact h a.val b.val (List.mem_map_of_mem row)
  · intro all i v row
    exact (whole_iff ..).mp (all _ ((page_iff ..).mpr row))

theorem observed (exact : Exact C x r) {i : ℕ} (covered : Covered r i) (v : ℕ) :
    HSet.kpair (ordinal i) (ordinal v) ∈ page r ↔ Answers C x i v := by
  rw [page_iff]
  refine ⟨exact i v,fun ans => ?_⟩
  obtain ⟨y,row⟩ := covered
  have eq := congrArg ULift.down ((exact i y row).symm.trans ans)
  change y = v at eq
  exact eq ▸ row

/-- Membership on a page is an exact decision for all proposed
answers at a position if and only if the page covers that position. -/
theorem covered_iff (exact : Exact C x r) (i : ℕ) :
    Covered r i ↔ ∀ y, (HSet.kpair (ordinal i) (ordinal y) ∈ page r ↔
      HSet.kpair (ordinal i) (ordinal y) ∈ MaterialStream.graph C PresentedType.ordinals x) := by
  simp only [whole_iff]
  refine ⟨observed C x r exact,fun all => ?_⟩
  let y := C.observe (advance C i x)
  exact ⟨y.down,(page_iff ..).mp ((all y.down).mpr rfl)⟩

theorem finite_gap :
    ∃ i v, HSet.kpair (ordinal i) (ordinal v) ∉ page r ∧
      HSet.kpair (ordinal i) (ordinal v) ∈ MaterialStream.graph C PresentedType.ordinals x := by
  refine ⟨m,(C.observe (advance C m x)).down,?_,(whole_iff ..).mpr rfl⟩
  rw [page_iff]
  intro row
  obtain ⟨a,_,eq⟩ := List.mem_map.mp row
  exact Nat.ne_of_lt a.1.isLt (congrArg Prod.fst eq)

theorem pooled {ι : Type} {sizes : ι → ℕ} (batch : ∀ i, OrderedRows.Rows (sizes i))
    (ok : ∀ i, Exact C x (batch i)) :
    (∀ n, ∃ i, Covered (batch i) n) ↔
    ∀ z, (∃ i, z ∈ page (batch i)) ↔ z ∈ MaterialStream.graph C PresentedType.ordinals x := by
  constructor
  · intro covers z
    constructor
    · rintro ⟨i,h⟩
      exact (exact_iff C x _).mp (ok i) z h
    · intro h
      obtain ⟨n,rfl⟩ := (PresentedType.mem_functionGraph_iff _ _ _ _).mp h
      obtain ⟨i,found⟩ := covers n.down
      refine ⟨i,?_⟩
      rw [PresentedType.ordinals_value n.down,PresentedType.ordinals_value]
      apply (observed C x _ (ok i) found _).mpr
      exact (MaterialStream.observes C x n.down).symm
  · intro all n
    let value := (C.observe (advance C n x)).down
    obtain ⟨i,h⟩ := (all _).mpr ((whole_iff C x n value).mpr rfl)
    exact ⟨i,value,(page_iff ..).mp h⟩

end Mettapedia.Coalgebra.MaterialPages
