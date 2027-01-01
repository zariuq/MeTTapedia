module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Intervals

/-!
# A packed heap with the correct header addresses

The host cache, length and fields have different roles. Rewriting a
length as a pointer would corrupt records with three or eleven fields.
Copy the length unchanged, clear the old host cache and apply the
forwarding map only to expression words in field positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Compact

open Mettapedia.Machines.CellHeapPacking
  (originalAddress original_address_exists rank_original_address rank_mono below_mark_iff)
open Trace (target)

variable {h : Heap} {p q n : Nat} {s : Finset Nat}

def Plan.forward (plan : Plan h) (w : Word) : Word :=
  if tag w = 3 then ptr (plan.move (target w)) else w

def Plan.rewrite (plan : Plan h) (i : Nat) : Word :=
  if i ∈ h.starts then h.cells i
  else if i+1 ∈ h.starts then 0
  else plan.forward (h.cells i)

def Plan.image (plan : Plan h) : Heap where
  cells i := if live : i < plan.words.card then
    plan.rewrite (originalAddress plan.words ⟨i,live⟩) else 0
  starts := plan.live.image plan.move
  used := plan.words.card
  fits := plan.small.trans_lt h.fits

variable {plan : Plan h}

theorem Plan.copy {i : Nat} (kept : i ∈ plan.words) :
    plan.image.cells (plan.move i) = plan.rewrite i := by
  obtain ⟨j,atSource⟩ := original_address_exists kept
  have eq : plan.move i = j.val := by rw [← atSource,move,rank_original_address]
  rw [eq]
  simp only [image,dite_eq_left j.isLt,atSource]

theorem Plan.row (mem : p ∈ plan.live) (original : Row h p n) :
    Row plan.image (plan.move p) n := by
  refine ⟨Finset.mem_image_of_mem _ mem,plan.last mem original,?_⟩
  rw [plan.copy (plan.header mem),rewrite,ite_eq_left original.start,original.length]

theorem Plan.metadata_zero (mem : p ∈ plan.live) :
    plan.image.cells (plan.move p - 1) = 0 := by
  obtain ⟨n,row⟩ := plan.layout.written _ (plan.inside mem)
  have above := plan.layout.host _ row.start
  have separate : p-1 ∉ h.starts := by
    intro start
    obtain ⟨_,prev⟩ := plan.layout.written _ start
    have := plan.layout.apart prev row (by omega)
    omega
  rw [← plan.host mem,Nat.add_sub_cancel,plan.copy (plan.metadata mem),rewrite,
    ite_eq_right separate,Nat.sub_add_cancel above,ite_eq_left row.start]

theorem layout_fields (well : Layout h) (row : Row h p n) (i : Fin n) :
    p + 1 + i.val ∉ h.starts ∧ p + 1 + i.val + 1 ∉ h.starts := by
  have away (j : Nat) (after : p < j) (inside : j ≤ p + 1 + n) : j ∉ h.starts := by
    intro mem
    obtain ⟨_,other⟩ := well.written _ mem
    exact (Nat.not_lt_of_ge inside) (well.apart row other after)
  exact ⟨away _ (by omega) (by omega),away _ (by omega) (by omega)⟩

theorem Plan.field (mem : p ∈ plan.live) (row : Row h p n) (i : Fin n) :
    Records.field plan.image (plan.move p) i.val =
      plan.forward (Records.field h p i.val) := by
  obtain ⟨head,cache⟩ := layout_fields plan.layout row i
  have old : p + 1 + i.val ∈ plan.words := by
    rw [Nat.add_assoc]
    exact plan.kept mem row _ (by omega)
  have placed : plan.move (p + 1 + i.val) = plan.move p + 1 + i.val := by
    rw [Nat.add_assoc,plan.linear mem row (1+i.val) (by omega),Nat.add_assoc]
  rw [Records.field,← placed,plan.copy old,rewrite,ite_eq_right head,ite_eq_right cache]
  rfl

theorem Plan.layout_image (plan : Plan h) : Layout plan.image where
  written := by
    intro dest live
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp live
    obtain ⟨n,row⟩ := plan.layout.written _ (plan.inside hp)
    exact ⟨n,plan.row hp row⟩
  host := by
    intro dest live
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp live
    rw [← plan.host hp]
    exact Nat.succ_pos _
  apart := by
    intro x y a b left right before
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp left.start
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp right.start
    have lt := (below_mark_iff (plan.header hp)).mp before
    obtain ⟨m,first⟩ := plan.layout.written _ (plan.inside hp)
    obtain ⟨n,last⟩ := plan.layout.written _ (plan.inside hq)
    have gap := plan.layout.apart first last lt
    have same := left.unique (plan.row hp first)
    have bound : plan.move (p+(1+m)) ≤ plan.move (q-1) := rank_mono _ (by omega)
    rw [plan.linear hp first (1+m) (by omega)] at bound
    have here := plan.host hq
    omega

end Compact

end Mettapedia.Machines.TIsa.EquationCompiler.Records
