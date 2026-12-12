module

public import Mettapedia.GSLT.Core.ComputationQuotient
public import Mathlib.Data.List.OfFn

/-! # Infinite firing runs with a prescribed stream of visible labels

A finite segment may include silent firings on either side of its one
visible firing. The shared endpoints concatenate these segments into a
single infinite run. The cut times grow strictly and cover every raw tick.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.Relation.ProductiveTrace

open Mettapedia.GSLT.ComputationQuotient.Split (Trace)
universe u v
variable {S : Type u} {A : Type v}

def Chunks (edge : Option A → S → S → Prop) (initial : S) (word : Nat → A) : Prop :=
  ∃ states : Nat → S, states 0 = initial ∧ ∀ n, ∃ tags : List (Option A),
    Trace edge (states n) tags (states (n+1)) ∧ tags.filterMap id = [word n]

def slice (tag : Nat → Option A) (start length : Nat) : List (Option A) :=
  List.ofFn (fun i : Fin length => tag (start+i.val))

def Raw (edge : Option A → S → S → Prop) (initial : S) (word : Nat → A) : Prop :=
  ∃ (path : Nat → S) (tag : Nat → Option A) (cut : Nat → Nat),
    path 0 = initial ∧ (∀ t, edge (tag t) (path t) (path (t+1))) ∧
    cut 0 = 0 ∧ StrictMono cut ∧ ∀ n,
      (slice tag (cut n) (cut (n+1) - cut n)).filterMap id = [word n]

private theorem enumerate {B : Type v} {edge : B → S → S → Prop} {x y : S} {labels : List B}
    (trace : Trace edge x labels y) :
    ∃ path : Nat → S, path 0 = x ∧ path labels.length = y ∧
      ∀ (t : Nat) (h : t < labels.length), edge labels[t] (path t) (path (t+1)) := by
  induction trace with
  | nil x => exact ⟨fun _ => x,rfl,rfl,by simp⟩
  | @cons x y z a rest first _ ih =>
    obtain ⟨tail,headEq,lastEq,steps⟩ := ih
    let path : Nat → S | 0 => x | k+1 => tail k
    refine ⟨path,rfl,lastEq,?_⟩
    rintro (_ | k) hk
    · change edge a x (tail 0)
      rw [headEq]
      exact first
    · exact steps k (by simpa using hk)

private theorem segment {edge : Option A → S → S → Prop} (path : Nat → S) (tag : Nat → Option A)
    (legal : ∀ t, edge (tag t) (path t) (path (t+1))) (start length : Nat) :
    Trace edge (path start) (slice tag start length) (path (start+length)) := by
  induction length generalizing start with
  | zero => simpa [slice] using Trace.nil (edge := edge) (path start)
  | succ n ih =>
    have tail := ih (start+1)
    have joined := Trace.cons (legal start) tail
    have shift (k : Nat) : start+1+k = start+(k+1) := by omega
    simpa only [slice,List.ofFn_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ,shift] using joined

private def cuts (length : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cuts length n + length n

private theorem covers {cut : Nat → Nat} (zero : cut 0 = 0) (inc : StrictMono cut) (t : Nat) :
    ∃ i, cut i ≤ t ∧ t < cut (i+1) := by
  induction t with
  | zero =>
    have first : cut 0 < cut 1 := inc (Nat.lt_succ_self 0)
    rw [zero] at first
    exact ⟨0,zero.le,first⟩
  | succ t ih =>
    obtain ⟨i,lo,hi⟩ := ih
    by_cases inside : t+1 < cut (i+1)
    · exact ⟨i,by omega,inside⟩
    · have eq : t+1 = cut (i+1) := by omega
      exact ⟨i+1,eq.ge,eq ▸ inc (Nat.lt_succ_self _)⟩

private theorem unique_index {cut : Nat → Nat} (inc : StrictMono cut) {i j t : Nat}
    (lower : cut i ≤ t) (upper : t < cut (i+1)) (lower' : cut j ≤ t) (upper' : t < cut (j+1)) : i = j := by
  apply Nat.le_antisymm
  · by_contra! h
    exact (Nat.not_lt_of_ge (inc.monotone (Nat.succ_le_of_lt h))) (upper'.trans_le' lower)
  · by_contra! h
    exact (Nat.not_lt_of_ge (inc.monotone (Nat.succ_le_of_lt h))) (upper.trans_le' lower')

private def paste {B : Type*} (cut index : Nat → Nat) (piece : Nat → Nat → B) (t : Nat) :=
  piece (index t) (t-cut (index t))

private theorem paste_inside {B : Type*} {cut index : Nat → Nat} (inc : StrictMono cut)
    (located : ∀ t, cut (index t) ≤ t ∧ t < cut (index t+1)) (piece : Nat → Nat → B)
    (i k : Nat) (within : cut i + k < cut (i+1)) : paste cut index piece (cut i+k) = piece i k := by
  have eq : index (cut i+k) = i := unique_index inc (located _).1 (located _).2 (Nat.le_add_right _ _) within
  simp [paste,eq]

theorem raw_of_chunks {edge : Option A → S → S → Prop} {initial : S} {word : Nat → A}
    (chunks : Chunks edge initial word) : Raw edge initial word := by
  classical
  obtain ⟨states,initialEq,pieces⟩ := chunks
  choose labels traces visible using pieces
  choose part begins ends legal using fun i => enumerate (traces i)
  let cut := cuts (fun i => (labels i).length)
  have zero : cut 0 = 0 := rfl
  have boundary (i : Nat) : cut (i+1) = cut i + (labels i).length := rfl
  have positive (i : Nat) : 0 < (labels i).length := by
    have h := visible i
    cases eq : labels i with
    | nil => simp [eq] at h
    | cons _ _ => simp
  have inc : StrictMono cut := strictMono_nat_of_lt_succ fun i => by
    rw [boundary]
    exact Nat.lt_add_of_pos_right (positive i)
  let index (t : Nat) := (covers zero inc t).choose
  have located (t : Nat) : cut (index t) ≤ t ∧ t < cut (index t+1) := (covers zero inc t).choose_spec
  have before (i k : Nat) (h : k < (labels i).length) : cut i+k < cut (i+1) := by rw [boundary]; omega
  let tagPiece (i k : Nat) := (labels i)[k]?.getD none
  let path := paste cut index part
  let tag := paste cut index tagPiece
  have atStart (i : Nat) : path (cut i) = states i := by
    simpa [path] using (paste_inside inc located part i 0 (before i 0 (positive i))).trans (begins i)
  have stateAt (i k : Nat) (hk : k ≤ (labels i).length) : path (cut i+k) = part i k := by
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact paste_inside inc located part i k (before i k h)
    · rw [← boundary,atStart,ends]
  have tagAt (i k : Nat) (h : k < (labels i).length) : tag (cut i+k) = (labels i)[k] := by
    exact (paste_inside inc located tagPiece i k (before i k h)).trans (by simp [tagPiece,List.getElem?_eq_getElem h])
  refine ⟨path,tag,cut,zero ▸ (atStart 0).trans initialEq,?_,zero,inc,?_⟩
  · intro t
    let i := index t
    let k := t - cut i
    have lo : cut i ≤ t := (located t).1
    have hi : t < cut i + (labels i).length := (located t).2
    have h : k < (labels i).length := by dsimp [k]; omega
    have back : t = cut i+k := (Nat.add_sub_of_le lo).symm
    rw [back,tagAt i k h,stateAt i k h.le,Nat.add_assoc,stateAt i (k+1) h]
    exact legal i k h
  · intro i
    have lengthEq : cut (i+1)-cut i = (labels i).length := by rw [boundary]; omega
    rw [lengthEq]
    have agrees : slice tag (cut i) (labels i).length = labels i := by
      apply List.ext_getElem
      · simp [slice]
      · intro k _ hk
        simpa [slice] using tagAt i k hk
    rw [agrees,visible]

theorem chunks_of_raw {edge : Option A → S → S → Prop} {initial : S} {word : Nat → A}
    (raw : Raw edge initial word) : Chunks edge initial word := by
  obtain ⟨path,tag,cut,initialEq,legal,zero,inc,visible⟩ := raw
  refine ⟨fun i => path (cut i),(congrArg path zero).trans initialEq,?_⟩
  intro i
  have ordered := (inc (Nat.lt_succ_self i)).le
  refine ⟨_,?_,visible i⟩
  simpa [Nat.add_sub_of_le ordered] using segment path tag legal (cut i) (cut (i+1)-cut i)

theorem chunks_iff_raw (edge : Option A → S → S → Prop) (initial : S) (word : Nat → A) :
    Chunks edge initial word ↔ Raw edge initial word := ⟨raw_of_chunks,chunks_of_raw⟩

/-- A cut stream is cofinal in raw time. -/
theorem cofinal {time : Nat → Nat} (increasing : StrictMono time) (t : Nat) : ∃ n, t ≤ time n := by
  refine ⟨t,?_⟩
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => exact Nat.succ_le_of_lt (ih.trans_lt (increasing (Nat.lt_succ_self t)))

/-- Read off an increasing clock of actual commit firings on a single run. -/
theorem commit_clock {edge : Option A → S → S → Prop} {initial : S} {word : Nat → A}
    (raw : Raw edge initial word) :
    ∃ (path : Nat → S) (tag : Nat → Option A) (time : Nat → Nat), path 0 = initial ∧
      (∀ t, edge (tag t) (path t) (path (t+1))) ∧ StrictMono time ∧ ∀ i, tag (time i) = some (word i) := by
  obtain ⟨path,tag,cut,start,legal,_,inc,visible⟩ := raw
  have visit (i : Nat) : ∃ t, cut i ≤ t ∧ t < cut (i+1) ∧ tag t = some (word i) := by
    have member : word i ∈ (slice tag (cut i) (cut (i+1)-cut i)).filterMap id := by rw [visible]; simp
    obtain ⟨b,inside,emitted⟩ := List.mem_filterMap.mp member
    obtain ⟨j,letter⟩ := List.mem_ofFn.mp inside
    have bound := j.isLt
    have order := (inc (Nat.lt_succ_self i)).le
    exact ⟨cut i+j.val,Nat.le_add_right _ _,by omega,letter.trans emitted⟩
  choose time lo hi visits using visit
  exact ⟨path,tag,time,start,legal,strictMono_nat_of_lt_succ (fun i => (hi i).trans_le (lo (i+1))),visits⟩

namespace Controls
/-- The raw clock advances on silent firings as well as commits. A system
can support a productive execution and an infinite silent execution. -/
inductive Move : Option Unit → Bool → Bool → Prop
  | wait : Move none false false
  | ready : Move none false true
  | commit : Move (some ()) true false

theorem productive_and_silent :
    Raw Move false (fun _ => ()) ∧
    ∃ (path : Nat → Bool) (tag : Nat → Option Unit), path 0 = false ∧
      (∀ n, Move (tag n) (path n) (path (n+1))) ∧ ∀ n, tag n = none := by
  constructor
  · apply raw_of_chunks
    exact ⟨fun _ => false,rfl,fun _ =>
      ⟨[none,some ()],.cons .ready (.cons .commit (.nil _)),rfl⟩⟩
  · exact ⟨fun _ => false,fun _ => none,rfl,fun _ => .wait,fun _ => rfl⟩

end Controls
end Mettapedia.Logic.Relation.ProductiveTrace
