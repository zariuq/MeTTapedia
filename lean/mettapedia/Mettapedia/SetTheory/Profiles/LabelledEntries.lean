module

public import Mettapedia.SetTheory.Profiles.FiniteIncidencePresentation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.NaturalOrdinalModel
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.KuratowskiPair

/-!
# Shared finite presentations of labelled entries

One table stores finite ordinals and one entry per occurrence. Each
second coordinate may address any vertex, including one in a cycle.
A final group of vertices arranges the entries as a relation, a
process, or some other structure. No ordering is imposed on the sets
represented by the table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Profiles.LabelledEntries

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open NaturalOrdinalModel (ordinal)
open ProfileGraphReadout.Presentations

abbrev Vertex (m n k : ℕ) := Fin m ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin k

variable {m n k : ℕ}

def point (x : Fin m) : Vertex m n k := .inl x

def single (i : Fin n) : Vertex m n k := .inr (.inl i)

def both (i : Fin n) : Vertex m n k := .inr (.inr (.inl i))

def entry (i : Fin n) : Vertex m n k := .inr (.inr (.inr (.inl i)))

def node (j : Fin k) : Vertex m n k := .inr (.inr (.inr (.inr j)))

structure Table (m n k : ℕ) where
  label : Fin n → Fin m
  target : Fin n → Vertex m n k
  links : Fin k → List (Vertex m n k)

variable (r : Table m n k)

def ports : Vertex m n k → List (Vertex m n k)
  | .inl x => List.ofFn fun i : Fin x.val => point ⟨i.val,Nat.lt_trans i.isLt x.isLt⟩
  | .inr (.inl i) => [point (r.label i)]
  | .inr (.inr (.inl i)) => [point (r.label i),r.target i]
  | .inr (.inr (.inr (.inl i))) => [single i,both i]
  | .inr (.inr (.inr (.inr j))) => r.links j

def order : Vertex m n k ≃ Fin (m + (n + (n + (n + k)))) :=
  (Equiv.sumCongr (Equiv.refl _) <| (Equiv.sumCongr (Equiv.refl _) <|
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      finSumFinEquiv).trans finSumFinEquiv

def picture (root : Vertex m n k) : Checked := Numbering.picture order root (ports r)
def relation (a b : Vertex m n k) : Prop := b ∈ ports r a
def read := HSet.decorate (relation r)

theorem read_iff (a : Vertex m n k) (y : HSet.{0}) :
    y ∈ read r a ↔ ∃ z ∈ ports r a, read r z = y :=
  HSet.mem_decorate

theorem read_point (x : Fin m) : read r (point x) = ordinal x.val := by
  induction x using WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) with
  | h x ih =>
    apply HSet.ext
    intro y
    rw [read_iff,NaturalOrdinalModel.member_ordinal]
    simp only [point,ports,List.mem_ofFn]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨z.val,z.isLt,(ih ⟨z.val,Nat.lt_trans z.isLt x.isLt⟩ z.isLt).symm⟩
    · rintro ⟨n,h,rfl⟩
      exact ⟨_,⟨⟨n,h⟩,rfl⟩,ih ⟨n,Nat.lt_trans h x.isLt⟩ h⟩

theorem read_single (i : Fin n) :
    read r (single i) = {ordinal (r.label i).val} := by
  apply HSet.ext
  intro y
  simp [read_iff,single,ports,read_point,HSet.mem_singleton,eq_comm]

theorem read_both (i : Fin n) :
    read r (both i) = {ordinal (r.label i).val,read r (r.target i)} := by
  apply HSet.ext
  intro y
  rw [read_iff,HSet.mem_pair,both,ports]
  simp only [List.mem_cons,List.not_mem_nil,or_false,← read_point r]
  grind

theorem read_entry (i : Fin n) :
    read r (entry i) = HSet.kpair (ordinal (r.label i).val) (read r (r.target i)) := by
  apply HSet.ext
  intro y
  rw [read_iff,HSet.mem_kpair,entry,ports,← read_single r i,← read_both r i]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem result (root : Vertex m n k) : material (picture r root) = read r root :=
  Numbering.decoration order root (ports r) (relation r) fun _ _ => Iff.rfl

theorem node_iff (i : Fin k) (y : HSet.{0}) :
    y ∈ read r (node i) ↔ ∃ z ∈ r.links i, read r z = y :=
  read_iff r _ _

def cells (p : Checked) :=
  p.val.rows.length + (p.val.rows.map List.length).sum

theorem port_count (root : Vertex m n k) :
    ((picture r root).val.rows.map List.length).sum = ∑ a : Vertex m n k, (ports r a).length := by
  simp only [picture,Numbering.picture,Numbering.table,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,List.length_map]
  exact Fintype.sum_equiv order.symm _ _ fun _ => rfl

theorem charge (root : Vertex m n k) :
    cells (picture r root) = m*(m+1)/2 + 8*n + k + ∑ j, (r.links j).length := by
  rw [cells,port_count]
  have count : (picture r root).val.rows.length = m+(n+(n+(n+k))) := List.length_ofFn
  have total : (∑ i : Fin m, i.val) + m = (m+1)*m/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) m, ← Finset.sum_range_succ, Finset.sum_range_id]
    simp
  rw [count]
  simp [Vertex,Fintype.sum_sum_type,ports]
  rw [Nat.mul_comm m (m+1)]
  omega

end Mettapedia.SetTheory.Profiles.LabelledEntries
