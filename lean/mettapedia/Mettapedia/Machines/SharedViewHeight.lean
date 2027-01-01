module

public import Mettapedia.Machines.SharedViewCost

/-!
# Recovering depth from a saturated field on a shared term

The stored field is computed locally from the fields of the immediate
children. Its largest representable value is `cap + 1`. Revisit only
nodes carrying this value. The height of the resulting subgraph gives
the entire lost part of the depth, including the first saturated node.

A path of nested obligations can spend zero on some edges (for example
steps inside a telescope). Its depth is bounded by the structural height.
Exceeding the structural bound does not imply exceeding the caller's
allowance on the selected path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SharedViewCost

def peak : List Nat → Nat
  | [] => 0
  | x :: xs => max x (peak xs)

private theorem clipped_peak (xs : List Nat) (k : Nat) :
    peak (xs.map (min k)) = min k (peak xs) := by
  induction xs with
  | nil => simp [peak]
  | cons a xs ih => simp only [List.map_cons, peak, ih]; omega

private theorem leftover_peak (xs : List Nat) (k : Nat) :
    peak (xs.map (· - k)) = peak xs - k := by
  induction xs with
  | nil => simp [peak]
  | cons a xs ih => simp only [List.map_cons, peak, ih]; omega

private theorem below_peak {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ peak xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl | tail
    · exact le_max_left ..
    exact (ih tail).trans (le_max_right ..)

variable (s : Store)

def height (i : Nat) : Nat :=
  match h : s.node i with
  | .leaf _ => 0
  | .expr cs => peak (cs.attach.map fun c => height c.1) + 1
termination_by i
decreasing_by exact s.children_lt i cs h c.1 c.2

def field (cap i : Nat) : Nat :=
  match h : s.node i with
  | .leaf _ => 0
  | .expr cs => min (cap + 1) (peak (cs.attach.map fun c => field cap c.1) + 1)
termination_by i
decreasing_by exact s.children_lt i cs h c.1 c.2

def saturatedHeight (cap i : Nat) : Nat :=
  if field s cap i ≤ cap then 0 else
  match h : s.node i with
  | .leaf _ => 0
  | .expr cs => peak (cs.attach.map fun c => saturatedHeight cap c.1) + 1
termination_by i
decreasing_by exact s.children_lt i cs h c.1 c.2

theorem field_eq (cap i : Nat) : field s cap i = min (cap + 1) (height s i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [field, height]
    split
    · simp
    · rename_i cs h
      have children :
          (cs.attach.map fun c => field s cap c.1) =
          (cs.attach.map fun c => height s c.1).map (min (cap + 1)) := by
        rw [List.map_map]
        exact List.map_congr_left fun c _ => ih _ (s.children_lt _ _ h _ c.2)
      rw [children, clipped_peak]
      omega

theorem saturated_eq (cap i : Nat) : saturatedHeight s cap i = height s i - cap := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [saturatedHeight, field_eq]
    split
    · omega
    · rename_i sat
      rw [height] at sat ⊢
      split
      · simp
      · rename_i cs h
        have children :
            (cs.attach.map fun c => saturatedHeight s cap c.1) =
            (cs.attach.map fun c => height s c.1).map (· - cap) := by
          rw [List.map_map]
          exact List.map_congr_left fun c _ => ih _ (s.children_lt _ _ h _ c.2)
        rw [children, leftover_peak]
        split at sat
        · rename_i _ other
          rw [h] at other
          contradiction
        · rename_i _ other
          rw [h] at other
          cases other
          omega

def below (cap limit i : Nat) : Bool :=
  if field s cap i ≤ cap then decide (field s cap i < limit)
  else decide (saturatedHeight s cap i + cap < limit)

theorem below_iff (cap limit i : Nat) : below s cap limit i = true ↔ height s i < limit := by
  simp only [below, field_eq, saturated_eq]
  split <;> simp only [decide_eq_true_eq] <;> omega

/-- An edge may charge up to one unit. The question and context
which selected the child do not affect the bound. -/
inductive Descent : Nat → Nat → Nat → Prop
  | stop (i) : Descent i i 0
  | down {i j t cs cost spent} : s.node i = .expr cs → j ∈ cs →
      cost ≤ 1 → Descent j t spent → Descent i t (cost + spent)

theorem Descent.bound {i t spent : Nat} (path : Descent s i t spent) :
    spent + height s t ≤ height s i := by
  induction path with
  | stop => simp
  | @down i j t cs cost spent h mem costBound _ ih =>
    have step : height s i = peak (cs.attach.map fun c => height s c.1) + 1 := by
      rw [height]
      split
      · rename_i _ other
        rw [h] at other
        contradiction
      · rename_i _ other
        rw [h] at other
        cases other
        rfl
    have sub : height s j ≤ peak (cs.attach.map fun c => height s c.1) :=
      below_peak (List.mem_map.mpr ⟨⟨j,mem⟩, List.mem_attach _ _, rfl⟩)
    omega

theorem enough {i t cap limit spent : Nat} (yes : below s cap limit i)
    (path : Descent s i t spent) : spent < limit := by
  have a := (below_iff s cap limit i).mp yes
  have b := Descent.bound s path
  omega

theorem doubling_height (n : Nat) : height doubling n = n := by
  induction n with
  | zero => rw [height]; rfl
  | succ n ih =>
    rw [height]
    simp [doubling_succ, peak, ih]

theorem saturated_doubling (cap n : Nat) :
    field doubling cap (cap + 1 + n) = cap + 1 ∧
    saturatedHeight doubling cap (cap + 1 + n) = n + 1 ∧
    below doubling cap (cap + n + 1) (cap + 1 + n) = false ∧
    below doubling cap (cap + n + 2) (cap + 1 + n) = true := by
  simp only [field_eq, saturated_eq, Bool.eq_false_iff, ne_eq, below_iff, doubling_height]
  omega

theorem short_path : Descent doubling 1 0 0 ∧ below doubling 0 1 1 = false := by
  refine ⟨.down (cost := 0) (spent := 0) (doubling_succ 0) (by simp) (by decide) (.stop _), ?_⟩
  rw [Bool.eq_false_iff, ne_eq, below_iff, doubling_height]
  omega

end Mettapedia.Machines.SharedViewCost
