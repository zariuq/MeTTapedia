module

public import Mettapedia.Machines.Places.SupportShape

/-!
# How many unused binders can a residue mask identify?

A bit covers all positions with that residue. It may also be set
conservatively. The range is an upper bound on the actual dependencies.
The maximum guaranteed depth is determined by the first possible
position. With exact masks the bound remains sharp even for clients
also told the exact high end of the range.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ResidueSupport

/-- Count leading unused positions in order of increasing index. -/
def first : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | cap+1, mask => if mask 0 then 0 else first cap (fun j => mask (j+1)) + 1

theorem first_iff (cap n : Nat) (mask : Nat → Bool) :
    n ≤ first cap mask ↔ n ≤ cap ∧ ∀ i < n, mask i = false := by
  induction cap generalizing n mask with
  | zero => cases n <;> simp [first]
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases h : mask 0 with
      | true =>
        rw [first,ite_eq_left h]
        refine iff_of_false (by omega) ?_
        intro bad
        exact absurd (bad.2 0 (Nat.zero_lt_succ n)) (by simp [h])
      | false =>
        simp only [first,h,Bool.false_eq_true,↓reduceIte,Nat.succ_le_succ_iff,ih]
        refine and_congr_right fun _ => ⟨?_,?_⟩
        · intro all i lt
          cases i with
          | zero => exact h
          | succ i => exact all i (Nat.lt_of_succ_lt_succ lt)
        · exact fun all i lt => all (i+1) (Nat.succ_lt_succ lt)

/-- One-sided information is enough, including an all-set mask. -/
def Describes (width high : Nat) (mask : Nat → Bool) (xs : List Nat) :=
  ∀ i ∈ xs, i < high ∧ mask (i % width) = true

def Skips (n : Nat) (xs : List Nat) := ∀ i ∈ xs, n ≤ i

def depth (cap high : Nat) (mask : Nat → Bool) := first cap fun i => decide (i < high) && mask i

theorem depth_iff (cap high n : Nat) (mask : Nat → Bool) :
    n ≤ depth cap high mask ↔ n ≤ cap ∧ ∀ i < n, i < high → mask i = false := by
  rw [depth,first_iff]
  simp [Bool.and_eq_false_imp]

theorem guarantee {width cap high n : Nat} {mask : Nat → Bool} {xs : List Nat}
    (clear : n ≤ depth cap high mask) (info : Describes width high mask xs) :
    Skips n xs := by
  intro i use
  obtain ⟨lt,set⟩ := info i use
  have bound := Nat.mod_le i width
  by_contra shortage
  have quiet := ((depth_iff _ _ _ _).mp clear).2 (i % width) (by omega) (by omega)
  simp [set] at quiet

/-- The mask has no defined bits past the word width. -/
def FiniteMask (width : Nat) (mask : Nat → Bool) :=
  ∀ i, width ≤ i → mask i = false

theorem uniform {width : Nat} {mask : Nat → Bool} (fits : FiniteMask width mask)
    (cap high n : Nat) :
    n ≤ depth cap high mask ↔
      n ≤ cap ∧ ∀ xs, Describes width high mask xs → Skips n xs := by
  refine ⟨fun clear => ⟨((depth_iff ..).mp clear).1,fun _ => guarantee clear⟩,?_⟩
  rintro ⟨room,all⟩
  apply (depth_iff ..).mpr
  refine ⟨room,?_⟩
  intro i lt live
  by_cases small : i < width
  · cases h : mask i with
    | false => rfl
    | true =>
      have good : Describes width high mask [i] := by
        intro j mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨live,by rwa [Nat.mod_eq_of_lt small]⟩
      exact absurd (all _ good _ List.mem_cons_self) (by omega)
  exact fits i (by omega)

/-- Combining as many subjects as needed costs a union of observations. -/
theorem combine {width highA highB : Nat} {a b : Nat → Bool} {xs ys : List Nat}
    (x : Describes width highA a xs) (y : Describes width highB b ys) :
    Describes width (max highA highB)
      (fun i => (decide (0 < highA) && a i) || (decide (0 < highB) && b i)) (xs ++ ys) := by
  intro i live
  rcases List.mem_append.mp live with l|r
  · obtain ⟨lt,h⟩ := x _ l
    exact ⟨lt_of_lt_of_le lt (le_max_left _ _),by simp [h,show 0 < highA by omega]⟩
  · obtain ⟨lt,h⟩ := y _ r
    exact ⟨lt_of_lt_of_le lt (le_max_right _ _),by simp [h,show 0 < highB by omega]⟩

def exactMask (width : Nat) (xs : List Nat) (i : Nat) :=
  decide (i ∈ xs.map (· % width))

theorem exact_describes {high : Nat} {xs : List Nat} (width : Nat)
    (hi : ∀ i ∈ xs, i < high) : Describes width high (exactMask width xs) xs := by
  intro i used
  exact ⟨hi _ used,decide_eq_true (List.mem_map_of_mem used)⟩

theorem no_alias {high width : Nat} {xs : List Nat} (hi : ∀ i ∈ xs, i < high)
    (fits : high ≤ width) (cap n : Nat) :
    n ≤ depth cap high (exactMask width xs) ↔ n ≤ cap ∧ Skips n xs := by
  refine ⟨fun h => ⟨((depth_iff ..).mp h).1,guarantee h (exact_describes _ hi)⟩,?_⟩
  rintro ⟨room,ok⟩
  apply (depth_iff ..).mpr
  refine ⟨room,?_⟩
  intro i lt _
  rw [exactMask, decide_eq_false_iff_not]
  intro bad
  obtain ⟨j,live,rfl⟩ := List.mem_map.mp bad
  rw [Nat.mod_eq_of_lt ((hi _ live).trans_le fits)] at lt
  exact Nat.not_lt_of_ge (ok j live) lt

def SameRange (xs ys : List Nat) :=
  ∀ h, (∀ i ∈ xs, i < h) ↔ (∀ j ∈ ys, j < h)

/-- Even when the high end is known exactly, seeing a residue also
permits a term which mentions its least representative. -/
theorem sharp {high : Nat} {xs : List Nat} (hi : ∀ i ∈ xs, i < high)
    (width cap n : Nat) :
    n ≤ depth cap high (exactMask width xs) ↔
      n ≤ cap ∧ ∀ ys, SameRange xs ys → exactMask width xs = exactMask width ys → Skips n ys := by
  refine ⟨fun h => ⟨((depth_iff ..).mp h).1,?_⟩,?_⟩
  · intro ys same bits
    rw [bits] at h
    exact guarantee h (exact_describes _ ((same _).mp hi))
  rintro ⟨room,all⟩
  apply (depth_iff ..).mpr
  refine ⟨room,?_⟩
  intro i lt _
  rw [exactMask,decide_eq_false_iff_not]
  intro bad
  obtain ⟨j,used,rfl⟩ := List.mem_map.mp bad
  have same : SameRange xs (j % width :: xs) := by
    intro k
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨lt_of_le_of_lt (Nat.mod_le _ _) (h _ used),h⟩,And.right⟩
  have bits : exactMask width xs = exactMask width (j % width :: xs) := by
    funext k
    simp only [exactMask,List.map_cons,Nat.mod_mod,List.mem_cons]
    have hit : j % width ∈ xs.map (· % width) := List.mem_map_of_mem used
    by_cases h : k = j % width <;> simp [h, hit]
  exact Nat.not_lt_of_ge (all _ same bits _ List.mem_cons_self) lt

theorem collide :
    exactMask 32 [32] = exactMask 32 [0,32] ∧ SameRange [32] [0,32] ∧
    Skips 32 [32] ∧ ¬ Skips 1 [0,32] ∧ depth 32 33 (exactMask 32 [32]) = 0 := by
  refine ⟨?_,?_,?_,?_,rfl⟩
  · funext i; simp [exactMask]
  · intro h; simp; omega
  · simp [Skips]
  · simp [Skips]

end Mettapedia.Machines.Places.ResidueSupport
