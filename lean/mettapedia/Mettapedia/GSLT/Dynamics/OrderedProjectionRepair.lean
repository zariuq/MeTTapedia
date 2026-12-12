module

public import Mettapedia.GSLT.Dynamics.PositionalRemovalTransport

/-! # Repair a complete ordered projection from the actual edit

The reference classifies the reached store from scratch. Repair transports
the old selected occurrences, dropping those actually taken, and classifies
only a newly appended suffix. It keeps equal payloads at distinct positions.
It does not repair old bindings, results, demand or write authority. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.OrderedProjectionRepair

open PositionalRemovalTransport StableOccurrenceContraction

variable {α : Type*}

def readFrom (select : α → Bool) (start : Nat) (xs : List α) : List (Nat × α) :=
  (xs.zipIdx start).filterMap fun (x,i) => if select x then some (i,x) else none

abbrev readWord (select : α → Bool) (xs : List α) : List (Nat × α) := readFrom select 0 xs

def shift (n : Nat) (p : Nat × α) := (p.1+n,p.2)

theorem readFrom_shift (select : α → Bool) (n : Nat) (xs : List α) :
    readFrom select n xs = (readWord select xs).map (shift n) := by
  unfold readWord readFrom
  rw [List.zipIdx_eq_map_add]
  simp only [List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  rintro ⟨x,i⟩ _
  simp [shift, Nat.add_comm]

private theorem read_cons (select : α → Bool) (x : α) (xs : List α) :
    readWord select (x::xs) = (if select x then [(0,x)] else []) ++
      (readWord select xs).map (shift 1) := by
  have tail := readFrom_shift select 1 xs
  simp only [readWord, readFrom, List.zipIdx_cons, List.filterMap_cons, Nat.zero_add] at tail ⊢
  rw [tail]
  cases select x <;> rfl

def moveBy (coordinate : Nat → Option Nat) (p : Nat × α) : Option (Nat × α) :=
  (coordinate p.1).map (·,p.2)

private theorem contract_word (select : α → Bool) (mask : List Bool) (xs : List α) :
    readWord select (contract mask xs) = (readWord select xs).filterMap
      (moveBy fun i => ((compile mask xs).sourceToTarget[i]?).join) := by
  induction mask generalizing xs with
  | nil => simp [readFrom, contract, compile, moveBy]
  | cons keep rest ih =>
      cases xs with
      | nil => cases keep <;> rfl
      | cons x xs =>
          cases keep with
          | false =>
              rw [contract, read_cons, ih, List.filterMap_append, List.filterMap_map]
              have noFirst : (if select x then [(0,x)] else []).filterMap
                  (moveBy fun i => ((compile (false::rest) (x::xs)).sourceToTarget[i]?).join) = [] := by
                cases select x <;> rfl
              rw [noFirst, List.nil_append]
              apply List.filterMap_congr
              rintro ⟨i,a⟩ _
              rfl
          | true =>
              rw [contract, read_cons, read_cons, ih, List.filterMap_append, List.filterMap_map,
                List.map_filterMap]
              congr 1
              · cases select x <;> rfl
              · apply List.filterMap_congr
                rintro ⟨i,a⟩ _
                change (((compile rest xs).sourceToTarget[i]?).join.map (·,a)).map (shift 1) =
                  ((((compile rest xs).sourceToTarget.map (Option.map Nat.succ))[i]?).join).map (·,a)
                rw [List.getElem?_map]
                cases found : (compile rest xs).sourceToTarget[i]? with
                | none => rfl
                | some slot => cases slot <;> rfl

def repair (select : α → Bool) (positions : List Nat) (newStart : Nat) (suffix : List α)
    (old : List (Nat × α)) : List (Nat × α) :=
  old.filterMap (moveBy (rebase positions)) ++ readFrom select newStart suffix

theorem read_append (select : α → Bool) (xs suffix : List α) :
    readWord select (xs ++ suffix) = readWord select xs ++ readFrom select xs.length suffix := by
  simp only [readWord, readFrom, List.zipIdx_append, Nat.zero_add, List.filterMap_append]

/-- Recreating an equal atom contributes a freshly read suffix occurrence,
not an old occurrence recycled into the repaired word. -/
theorem repair_exact (select : α → Bool) (positions : List Nat) (distinct : positions.Nodup)
    (xs suffix : List α) :
    repair select positions (erase positions xs).length suffix (readWord select xs) =
      readWord select (erase positions xs ++ suffix) := by
  rw [repair, read_append]
  congr 1
  rw [erase, contract_word]
  apply List.filterMap_congr
  intro ⟨i,x⟩ mem
  have present : (x,i) ∈ xs.zipIdx := by
    simp only [readFrom, List.mem_filterMap] at mem
    obtain ⟨⟨a,j⟩,at',eq⟩ := mem
    split at eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact at'
    · contradiction
  have valid := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp present)).1
  simp only [moveBy, rebase_exact positions distinct xs i valid]

def phase (imported : Bool) (boundary : Nat) (word : List (Nat × α)) : List (Nat × α) :=
  word.filter fun p => decide (p.1 < boundary) == imported

/-- Rank repair respects an imported-prefix boundary. No survivor changes
side, including when a cut removes the occurrence at the boundary. -/
theorem transport_phase (positions : List Nat) (distinct : positions.Nodup)
    (imported : Bool) (boundary : Nat) (word : List (Nat × α)) :
    phase imported (boundary - positions.countP (· < boundary))
        (word.filterMap (moveBy (rebase positions))) =
      (phase imported boundary word).filterMap (moveBy (rebase positions)) := by
  induction word with
  | nil => rfl
  | cons p tail ih =>
      rcases p with ⟨i,x⟩
      cases moved : rebase positions i with
      | none =>
          cases side : decide (i < boundary) <;> cases imported <;>
            simpa [phase, moveBy, moved, side] using ih
      | some j =>
          have s : decide (j < boundary - positions.countP (· < boundary)) = decide (i < boundary) :=
            Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using rebase_lt_cut distinct moved boundary)
          simp only [phase] at ih
          simp only [phase, List.filterMap_cons, moveBy, moved, Option.map_some, List.filter_cons,
            s]
          split <;> simp [moveBy, *]

/-- The two visits of an ordinary root may be repaired together, in their
declared order: own declarations first, imported declarations second. -/
theorem repair_root (positions : List Nat) (distinct : positions.Nodup) (select : α → Bool)
    (old : List α) (cut : Nat) :
    let next := cut - positions.countP (· < cut)
    let now := readWord select (erase positions old)
    let prior := readWord select old
    phase false next now ++ phase true next now =
      (phase false cut prior ++ phase true cut prior).filterMap (moveBy (rebase positions)) := by
  have empty : readFrom select (erase positions old).length [] = [] := rfl
  have whole := repair_exact select positions distinct old []
  simp only [repair, empty, List.append_nil] at whole
  dsimp only
  rw [← whole, transport_phase positions distinct false, transport_phase positions distinct true,
    List.filterMap_append]

def selected (v : Nat) : Bool := v == 7

/-- Selected deletions are not a reuse failure for a projection. An
appended equal copy is one new occurrence, at a new rank. -/
theorem replaces_one_duplicate :
    repair selected [0,2] 2 [7] (readWord selected [0,1,7,7]) = [(1,7),(2,7)] ∧
      rebase [0,2] 2 = none ∧ rebase [0,2] 3 = some 1 := by
  decide +kernel

theorem root_phase_control :
    let old := [7,0,9,7,5]
    let seen := readWord (fun (n : Nat) => n != 0) (erase [1,2] old)
    phase false 1 seen ++ phase true 1 seen = [(1,7),(2,5),(0,7)] ∧
      phase false 2 seen ++ phase true 2 seen ≠ [(1,7),(2,5),(0,7)] := by
  decide +kernel

/-! ## The other native deletion: fill the hole with the last occurrence -/

private theorem readFrom_append (select : α → Bool) (start : Nat) (xs suffix : List α) :
    readFrom select start (xs ++ suffix) =
      readFrom select start xs ++ readFrom select (start + xs.length) suffix := by
  simp only [readFrom, List.zipIdx_append, List.filterMap_append]

private theorem readFrom_singleton (select : α → Bool) (start : Nat) (x : α) :
    readFrom select start [x] = if select x then [(start,x)] else [] := by
  by_cases chosen : select x = true <;> simp [readFrom, chosen]

private theorem rank_in_read {select : α → Bool} {start : Nat} {xs : List α} {p : Nat × α}
    (seen : p ∈ readFrom select start xs) : start ≤ p.1 ∧ p.1 < start + xs.length := by
  unfold readFrom at seen
  obtain ⟨⟨x,i⟩,inside,res⟩ := List.mem_filterMap.mp seen
  by_cases matched : select x = true
  · have eq : (i,x) = p := Option.some.inj (by simpa [matched] using res)
    subst p
    exact ⟨List.le_snd_of_mem_zipIdx inside,
      by simpa [Nat.add_comm] using List.snd_lt_of_mem_zipIdx inside⟩
  · simp [matched] at res

def repairSwap (hole last : Nat) (old : List (Nat × α)) : List (Nat × α) :=
  old.filter (·.1 < hole) ++
  old.filterMap (fun p => if p.1 = last ∧ hole < last then some (hole,p.2) else none) ++
  old.filter (fun p => hole < p.1 ∧ p.1 < last)

/-- If the writer fills a hole from the tail, the surviving tail is
read at the hole, not after the middle. It can change the selected word
even when the deleted occurrence was not selected. -/
theorem repairSwap_exact (select : α → Bool) (pre middle : List α) (taken tail : α) :
    repairSwap pre.length (pre.length+1+middle.length)
      (readWord select (pre ++ [taken] ++ middle ++ [tail])) =
    readWord select (pre ++ [tail] ++ middle) := by
  let a := readWord select pre
  let b := readFrom select pre.length [taken]
  let c := readFrom select (pre.length+1) middle
  let d := readFrom select (pre.length+1+middle.length) [tail]
  let h := pre.length
  let t := pre.length + 1 + middle.length
  have source : readWord select (pre ++ [taken] ++ middle ++ [tail]) = a ++ b ++ c ++ d := by
    simp only [a,b,c,d,readFrom_append,List.length_append,List.length_singleton,Nat.zero_add]
  have target : readWord select (pre ++ [tail] ++ middle) =
      a ++ (if select tail then [(h,tail)] else []) ++ c := by
    simp only [a,c,h,readFrom_append,List.length_append,List.length_singleton,Nat.zero_add]
    rw [readFrom_singleton]
  have ha (p : Nat × α) (mem : p ∈ a) : p.1 < h := by
    simpa [h] using (rank_in_read mem).2
  have hb (p : Nat × α) (mem : p ∈ b) : p.1 = h := by
    have bounds := rank_in_read mem
    simp only [List.length_singleton,h] at bounds ⊢
    omega
  have hc (p : Nat × α) (mem : p ∈ c) : h < p.1 ∧ p.1 < t := by
    have bounds := rank_in_read mem
    simp only [h,t]
    omega
  have hd (p : Nat × α) (mem : p ∈ d) : p.1 = t := by
    have bounds := rank_in_read mem
    simp only [List.length_singleton,t] at bounds ⊢
    omega
  have ht : h < t := by dsimp [h,t]; omega
  rw [source, target]
  change repairSwap h t (a ++ b ++ c ++ d) = _
  simp only [repairSwap,List.filter_append,List.filterMap_append]
  have fa : a.filter (·.1 < h) = a := List.filter_eq_self.mpr fun p mem => by simpa using ha p mem
  have fc : c.filter (fun p => h < p.1 ∧ p.1 < t) = c :=
    List.filter_eq_self.mpr fun p mem => by simpa using hc p mem
  have za : a.filter (fun p => h < p.1 ∧ p.1 < t) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simp [show ¬h < p.1 by have := ha p mem; omega]
  have zb₁ : b.filter (·.1 < h) = [] := List.filter_eq_nil_iff.mpr fun p mem => by simp [hb p mem]
  have zb₂ : b.filter (fun p => h < p.1 ∧ p.1 < t) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simp [hb p mem]
  have zc : c.filter (·.1 < h) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simp [show ¬p.1 < h by have := (hc p mem).1; omega]
  have zd₁ : d.filter (·.1 < h) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simp [hd p mem,Nat.not_lt_of_ge (Nat.le_of_lt ht)]
  have zd₂ : d.filter (fun p => h < p.1 ∧ p.1 < t) = [] :=
    List.filter_eq_nil_iff.mpr fun p mem => by simp [hd p mem]
  let move := fun (p : Nat × α) => if p.1 = t ∧ h < t then some (h,p.2) else none
  have ma : a.filterMap move = [] := List.filterMap_eq_nil_iff.mpr fun p mem => by
    simp [move,show p.1 ≠ t by have := ha p mem; omega]
  have mb : b.filterMap move = [] := List.filterMap_eq_nil_iff.mpr fun p mem => by
    simp [move,hb p mem,Nat.ne_of_lt ht]
  have mc : c.filterMap move = [] := List.filterMap_eq_nil_iff.mpr fun p mem => by
    simp [move,Nat.ne_of_lt (hc p mem).2]
  have md : d.filterMap move = if select tail then [(h,tail)] else [] := by
    change (readFrom select t [tail]).filterMap move = _
    rw [readFrom_singleton]
    split <;> simp [move, ht]
  change a.filter _ ++ b.filter _ ++ c.filter _ ++ d.filter _ ++
    (a.filterMap move ++ b.filterMap move ++ c.filterMap move ++ d.filterMap move) ++
    (a.filter _ ++ b.filter _ ++ c.filter _ ++ d.filter _) = _
  simp only [fa,fc,za,zb₁,zb₂,zc,zd₁,zd₂,ma,mb,mc,md,List.append_nil,List.nil_append]

theorem repairSwap_last (select : α → Bool) (pre : List α) (taken : α) :
    repairSwap pre.length pre.length (readWord select (pre ++ [taken])) = readWord select pre := by
  rw [read_append]
  have preKept : (readWord select pre).filter (·.1 < pre.length) = readWord select pre :=
    List.filter_eq_self.mpr fun p mem => by simpa using (rank_in_read mem).2
  have last : (readFrom select pre.length [taken]).filter (·.1 < pre.length) = [] := by
    rw [readFrom_singleton]
    split <;> simp
  have empty : ((readWord select pre ++ readFrom select pre.length [taken]).filter
      (fun p => pre.length < p.1 ∧ p.1 < pre.length)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun p _ kept => ?_
    have bounds : pre.length < p.1 ∧ p.1 < pre.length := of_decide_eq_true kept
    omega
  rw [repairSwap, empty, List.filter_append, preKept, last]
  simp

theorem repairSwap_order_control :
    let select := fun n : Nat => n != 0
    let old := readWord select [0,1,2]
    repairSwap 0 2 old = [(0,2),(1,1)] ∧
      repair select [0] 2 [] old = [(0,1),(1,2)] := by
  decide +kernel

end Mettapedia.GSLT.Dynamics.OrderedProjectionRepair
