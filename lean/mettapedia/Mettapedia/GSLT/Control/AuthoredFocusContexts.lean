module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategySyntax
public import Mettapedia.GSLT.Control.EvaluationStrategyExpressivity

/-! # Recovering sequential demand from an unordered family of one-hole clauses -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
open Declaration (FieldContext fieldContexts)

abbrev Shape := Nat × Multiset Nat

/-- Distinct clauses remain distinct occurrences. A clause tests its
prerequisites together, so their textual order has no effect. -/
def shape (r : FieldContext) : Shape := (r.hole,r.prerequisites)

def Represents (rows : List FieldContext) (order : List Nat) : Prop :=
  order.Nodup ∧ (rows.map shape).Perm ((fieldContexts [] order).map shape)

def atRank (rows : List Shape) (rank : Nat) : List Nat :=
  rows.filterMap fun row => if row.2.card = rank then some row.1 else none

def candidate (rows : List FieldContext) := (List.finRange rows.length).flatMap fun (i : Fin rows.length) => atRank (rows.map shape) i.val

/-- Rank determines the only possible sequence. Checking the actual
prerequisites also catches gaps and cycles with the right rank counts. -/
def recover (rows : List FieldContext) : Option (List Nat) :=
  let order := candidate rows
  if order.Nodup ∧ (rows.map shape).Perm ((fieldContexts [] order).map shape) then some order else none

private theorem rank_before (prev order : List Nat) (k : Nat) (small : k < prev.length) :
    atRank ((fieldContexts prev order).map shape) k = [] := by
  induction order generalizing prev with
  | nil => rfl
  | cons h t ih =>
    simp [atRank,fieldContexts,shape,Nat.ne_of_gt small] at *
    apply ih
    simp only [List.length_append,List.length_cons,List.length_nil] at *
    omega

private theorem rank_at (prev order : List Nat) (i : Nat) :
    atRank ((fieldContexts prev order).map shape) (prev.length + i) = order[i]?.toList := by
  induction order generalizing prev i with
  | nil => simp [fieldContexts,atRank]
  | cons h t ih =>
    cases i with
    | zero =>
      have tail := rank_before (prev ++ [h]) t prev.length (by simp)
      simpa [fieldContexts,atRank,shape] using congrArg (List.cons h) tail
    | succ i =>
      have tail := ih (prev ++ [h]) i
      have ne : prev.length ≠ prev.length + (i+1) := by omega
      simpa [fieldContexts,atRank,shape,ne,Nat.add_assoc,Nat.add_comm 1 i] using tail

private theorem context_count (prev order : List Nat) : (fieldContexts prev order).length = order.length := by
  induction order generalizing prev with
  | nil => rfl
  | cons _ _ ih => simp [fieldContexts,ih]

private theorem determined {rows : List FieldContext} {order : List Nat}
    (same : (rows.map shape).Perm ((fieldContexts [] order).map shape)) : candidate rows = order := by
  have length : rows.length = order.length := by simpa [context_count] using same.length_eq
  unfold candidate
  rw [length]
  have atSlot (i : Fin order.length) : atRank (rows.map shape) i = [order.get i] := by
    have right := rank_at [] order i
    have word : atRank ((fieldContexts [] order).map shape) i = [order.get i] := by simpa using right
    have both := same.filterMap (fun row => if row.2.card = i.val then some row.1 else none)
    change (atRank (rows.map shape) i).Perm (atRank ((fieldContexts [] order).map shape) i) at both
    rw [word] at both
    exact both.eq_singleton
  rw [List.flatMap_congr (fun i _ => atSlot i)]
  rw [←List.map_eq_flatMap]
  exact List.ext_getElem (by simp) (by intros; simp)

theorem recover_iff (rows : List FieldContext) (order : List Nat) :
    recover rows = some order ↔ Represents rows order := by
  constructor
  · dsimp only [recover]
    split
    · rename_i good
      intro h
      cases h
      exact good
    · simp
  · rintro ⟨distinct,same⟩
    simp [recover,determined same,distinct,same]

private theorem shape_active {a b : FieldContext} (equal : shape a = shape b) (pending : Nat → Bool) :
    a.hole = b.hole ∧ (a.active pending ↔ b.active pending) := by
  obtain ⟨hole,required⟩ := Prod.mk.inj equal
  have perm := Multiset.coe_eq_coe.mp required
  exact ⟨hole,by simp only [FieldContext.active,hole]; exact and_congr_right (fun _ =>
    ⟨fun h i m => h i (perm.mem_iff.mpr m),fun h i m => h i (perm.mem_iff.mp m)⟩)⟩

/-- The semantics of the original written rows agrees with the recovered
next operand at every valuation, including valuations never seen in a test. -/
theorem next_iff {rows : List FieldContext} {order : List Nat} (ok : recover rows = some order)
    (pending : Nat → Bool) (slot : Nat) :
    (∃ row ∈ rows, row.hole = slot ∧ row.active pending) ↔ order.find? pending = some slot := by
  have same := ((recover_iff ..).mp ok).2
  rw [←Declaration.contexts_exact]
  constructor
  · rintro ⟨r,mem,hole,act⟩
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp (same.mem_iff.mp (List.mem_map_of_mem mem))
    obtain ⟨id,iff⟩ := shape_active eq pending
    exact ⟨s,hs,id.trans hole,iff.mpr act⟩
  · rintro ⟨r,mem,hole,act⟩
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp (same.mem_iff.mpr (List.mem_map_of_mem mem))
    obtain ⟨id,iff⟩ := shape_active eq pending
    exact ⟨s,hs,id.trans hole,iff.mpr act⟩

/-- Each matching context contributes one occurrence of its hole. -/
def offers (rows : List FieldContext) (pending : Nat → Bool) := rows.filterMap fun row =>
  if pending row.hole && row.prerequisites.all (fun i => !pending i) then some row.hole else none

private theorem generated_offers (prev order : List Nat) (pending : Nat → Bool) :
    offers (fieldContexts prev order) pending =
      if prev.all (fun i => !pending i) then (order.find? pending).toList else [] := by
  induction order generalizing prev with
  | nil => simp [fieldContexts,offers]
  | cons h t ih =>
    rw [fieldContexts,offers,List.filterMap_cons]
    simp only [offers] at ih
    rw [ih]
    cases a : prev.all (fun i => !pending i) <;> cases b : pending h <;> simp [a,b]


private def offerShape (pending : Nat → Bool) (row : Shape) : Option Nat :=
  if pending row.1 ∧ ∀ i ∈ row.2, pending i = false then some row.1 else none

private theorem from_shapes (rows : List FieldContext) (pending : Nat → Bool) :
    (rows.map shape).filterMap (offerShape pending) = offers rows pending := by
  simp only [offers,List.filterMap_map]
  apply List.filterMap_congr
  intro r _
  simp [offerShape,shape]

/-- Every context occurrence counts. In a sequential reading a settled
root contributes zero and a pending root contributes exactly one. -/
theorem offers_exact {rows : List FieldContext} {order : List Nat} (ok : recover rows = some order)
    (pending : Nat → Bool) : offers rows pending = (order.find? pending).toList := by
  have same := (((recover_iff ..).mp ok).2).filterMap (offerShape pending)
  rw [from_shapes,from_shapes,generated_offers] at same
  simp only [List.all_nil,ite_true] at same
  cases h : order.find? pending with
  | none => exact (h ▸ same).eq_nil
  | some i => exact (h ▸ same).eq_singleton

end Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
