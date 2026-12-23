module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Collect

/-! # Fusing a collection and its sum

One pass through a presentation of the live addresses builds the list of
accepted addresses and its total. Charge one inspection per address and
one addition per retained sample. The theorem is independent of traversal
order. It excludes address lookup, representation costs and arithmetic
bit complexity.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Scan

open Collect
open Mettapedia.GSLT.Core.RegionQueries
variable {Obj O V Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  (s : Snapshot (Data Tm O V) O Q) [AddCommMonoid V]

structure Report (O V : Type) where
  keys : List O
  amount : V
  work : ℕ

def scan : List O → Report O V
  | [] => ⟨[],0,0⟩
  | i :: rest =>
    let r := scan rest
    match s.label i with
    | .inr (.sample v) => ⟨i :: r.keys,v + r.amount,r.work + 2⟩
    | _ => {r with work := r.work + 1}

def test (i : O) := isSample (s.label i)

theorem loop (l : List O) :
    (scan s l).keys = l.filter (test s) ∧
    (scan s l).amount = sumQuery (value s) (scan s l).keys ∧
    (scan s l).work = l.length + (scan s l).keys.length := by
  induction l with
  | nil => simp [scan,sumQuery]
  | cons i l ih =>
    obtain ⟨keys,val,cost⟩ := ih
    rw [scan]
    simp only [sumQuery] at *
    have cons (l : List O) : ((i :: l : List O) : Multiset O) = i ::ₘ (l : Multiset O) := rfl
    cases h : s.label i with
    | inl => simp [List.filter,test,isSample,h,keys,cost,val]; omega
    | inr r =>
      cases r <;> simp [List.filter,test,isSample,h,keys,cost,val] <;> try omega
      rw [cons,query_cons]
      exact ⟨by simp [value,h], by omega⟩

theorem spec (l : List O) (exactly : (l : Multiset O) = s.present.val) :
    ((scan s l).keys : Multiset O) = (rows s).val ∧
    (scan s l).amount = total s ∧
    (scan s l).work = s.present.card + (rows s).card := by
  obtain ⟨keys,val,cost⟩ := loop s l
  have kept : ((scan s l).keys : Multiset O) = (rows s).val := by
    rw [keys]
    change _ = s.present.val.filter (fun i => test s i = true)
    rw [← exactly]
    simp
  rw [val,kept,cost]
  exact ⟨rfl,rfl,congrArg₂ Nat.add (congrArg Multiset.card exactly) (congrArg Multiset.card kept)⟩

theorem bound (l : List O) (exactly : (l : Multiset O) = s.present.val) :
    (scan s l).work ≤ 2 * s.present.card := by
  rw [(spec s l exactly).2.2, two_mul]
  exact Nat.add_le_add_left (Finset.card_filter_le ..) _

/-- Agreement for an actual output change, including the exact list of
participating addresses up to permutation, and either threshold outcome. -/
theorem fused [LinearOrder V] (X : Interface.Frames Tm Hom) (external : V → V → Prop)
    (minimum : V) (q w : Q) (i j : O) (out : Proposal (Hom := Hom) s)
    (l : List O) (exactly : (l : Multiset O) = s.present.val) :
    let r := scan s l
    let ids := (⟨r.keys, by
      change ((scan s l).keys : Multiset O).Nodup
      rw [(spec s l exactly).1]
      exact (rows s).nodup⟩ : Finset O)
    (rule minimum q w).code.Yields (meaning s X external) ((minimum,q),(i,j)) out ↔
      s.label i = .inr .request ∧ minimum ≤ r.amount ∧ record s X i j q ids r.amount = out := by
  intro r ids
  have eq : ids = rows s := Finset.val_injective (spec s l exactly).1
  have totalEq : r.amount = total s := (spec s l exactly).2.1
  rw [eq,totalEq,binds]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Scan
