module

public import Mettapedia.GSLT.Control.AuthoredFocusContexts

/-! # Reconstructing the chain in clause order, with an independent rank certificate -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
open Declaration (FieldContext fieldContexts)

def nextAt (prior : List Nat) (r : FieldContext) : Bool :=
  decide (r.prerequisites.Perm prior ∧ r.hole ∉ prior)

/-- Take the first clause whose value guards describe the completed prefix.
Only this occurrence is removed. An independent comparison with the rank
construction proves that source order cannot break a tie in this fragment. -/
def scanResult (before : List Nat) (rows : List FieldContext) : Nat → Except (List Nat) (List Nat)
  | 0 => .ok []
  | n+1 => match rows.find? (nextAt before) with
    | none => .error before
    | some row => (scanResult (before ++ [row.hole]) (rows.erase row) n).map (row.hole :: ·)

def scan (before : List Nat) (rows : List FieldContext) (n : Nat) :=
  (scanResult before rows n).toOption

private theorem scan_succ (before : List Nat) (rows : List FieldContext) (n : Nat) :
    scan before rows (n+1) = (do
      let row ← rows.find? (nextAt before)
      let rest ← scan (before ++ [row.hole]) (rows.erase row) n
      return row.hole :: rest) := by
  cases h : rows.find? (nextAt before) with
  | none => simp [scan,scanResult,h,Except.toOption]
  | some r =>
    cases sub : scanResult (before ++ [r.hole]) (rows.erase r) n <;>
      simp [scan,scanResult,h,sub,Except.toOption,Except.map]

def extract (rows : List FieldContext) := scan [] rows rows.length

private theorem minimum (before order : List Nat) (r : Shape) (mem : r ∈ (fieldContexts before order).map shape) :
    before.length ≤ r.2.card := by
  induction order generalizing before with
  | nil => cases mem
  | cons h t ih =>
    rw [fieldContexts,List.map_cons,List.mem_cons] at mem
    rcases mem with rfl | tail
    · simp [shape]
    · have bigger := ih (before ++ [h]) tail
      simp only [List.length_append,List.length_cons,List.length_nil] at bigger
      omega

private theorem selected {before : List Nat} {rows : List FieldContext} {q : Nat} {qs : List Nat}
    (canonical : (rows.map shape).Perm ((fieldContexts before (q :: qs)).map shape)) (fresh : q ∉ before) :
    ∃ r, rows.find? (nextAt before) = some r ∧ shape r = shape ⟨q,before⟩ := by
  have member : shape ⟨q,before⟩ ∈ rows.map shape := canonical.mem_iff.mpr (by simp [fieldContexts])
  obtain ⟨first,has,sh⟩ := List.mem_map.mp member
  obtain ⟨hole,guards⟩ := Prod.mk.inj sh
  have yes : nextAt before first = true := by
    simp [nextAt,Multiset.coe_eq_coe.mp guards,hole,fresh]
  cases found : rows.find? (nextAt before) with
  | none => exact ((List.find?_eq_none.mp found first has) yes).elim
  | some r =>
    have active : r.prerequisites.Perm before ∧ r.hole ∉ before := of_decide_eq_true (show nextAt before r = true from List.find?_some found)
    have occurs := canonical.mem_iff.mp (List.mem_map_of_mem (List.mem_of_find?_eq_some found))
    simp only [fieldContexts,List.map_cons,List.mem_cons] at occurs
    rcases occurs with equal | later
    · exact ⟨r,rfl,equal⟩
    · have bigger := minimum (before ++ [q]) qs (shape r) later
      simp [shape,active.1.length_eq] at bigger

private theorem scan_iff (n : Nat) (rows : List FieldContext) (before order : List Nat)
    (len : rows.length = n) (prior : before.Nodup) :
    scan before rows n = some order ↔ (before ++ order).Nodup ∧
      (rows.map shape).Perm ((fieldContexts before order).map shape) := by
  induction n generalizing rows before order with
  | zero =>
    obtain rfl : rows = [] := List.length_eq_zero_iff.mp len
    cases order <;> simp [scan,scanResult,Except.toOption,fieldContexts,prior]
  | succ n ih =>
    constructor
    · intro ok
      cases found : rows.find? (nextAt before) with
      | none => simp [scan_succ,found] at ok
      | some r =>
        have mem := List.mem_of_find?_eq_some found
        have active : r.prerequisites.Perm before ∧ r.hole ∉ before := of_decide_eq_true (show nextAt before r = true from List.find?_some found)
        have nextPrior : (before ++ [r.hole]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨active.2,prior⟩)
        have nextLen : (rows.erase r).length = n := by simp [List.length_erase_of_mem mem,len]
        cases sub : scan (before ++ [r.hole]) (rows.erase r) n with
        | none => simp [scan_succ,found,sub] at ok
        | some rest =>
          obtain rfl : r.hole :: rest = order := by simpa [scan_succ,found,sub] using ok
          obtain ⟨distinct,tail⟩ := (ih _ _ _ nextLen nextPrior).mp sub
          have sh : shape r = shape ⟨r.hole,before⟩ := Prod.ext rfl (Multiset.coe_eq_coe.mpr active.1)
          refine ⟨by simpa using distinct,?_⟩
          apply ((List.perm_cons_erase mem).map shape).trans
          simpa only [List.map_cons,fieldContexts,sh] using tail.cons (shape r)
    · rintro ⟨distinct,canonical⟩
      cases order with
      | nil =>
        have empty : rows.map shape = [] := by simpa [fieldContexts] using canonical
        have zero := List.map_eq_nil_iff.mp empty
        simp [zero] at len
      | cons q qs =>
        have front : (before ++ [q]).Nodup := by
          apply List.Nodup.of_append_left (l₂ := qs)
          simpa using distinct
        have fresh : q ∉ before := (List.nodup_cons.mp (List.nodup_append_comm.mp front)).1
        obtain ⟨r,found,sh⟩ := selected canonical fresh
        have hole := (Prod.mk.inj sh).1
        have mem := List.mem_of_find?_eq_some found
        have nextLen : (rows.erase r).length = n := by simp [List.length_erase_of_mem mem,len]
        have shuffled := (((List.perm_cons_erase mem).map shape).symm.trans canonical)
        simp only [List.map_cons,fieldContexts,sh] at shuffled
        have tail := (ih _ _ _ nextLen front).mpr ⟨by simpa using distinct, shuffled.cons_inv⟩
        simp [scan_succ,found,hole,tail]

theorem extract_iff (rows : List FieldContext) (order : List Nat) :
    extract rows = some order ↔ Represents rows order := by
  simpa [extract,Represents] using scan_iff rows.length rows [] order rfl (by simp)

theorem extract_eq_recover (rows : List FieldContext) : extract rows = recover rows := by
  cases h : extract rows with
  | some order => exact ((recover_iff ..).mpr ((extract_iff ..).mp h)).symm
  | none =>
    cases k : recover rows with
    | none => rfl
    | some order =>
      have bad := (extract_iff ..).mpr ((recover_iff ..).mp k)
      rw [h] at bad; contradiction

end Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
