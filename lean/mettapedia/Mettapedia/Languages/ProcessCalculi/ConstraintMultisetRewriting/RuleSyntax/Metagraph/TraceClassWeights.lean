module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers
public import Mathlib.Algebra.BigOperators.Ring.List
public import Std.Data.HashMap.Lemmas

/-! # Keep a real witness and sum the weights of its class
Deduplicating witnesses is not summing them. A table accumulates every
input once; one actual payload per key is retained even when the class
weight is zero. The observation attached to a key must agree on its
members. Multiplication need not commute. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceClassWeights
open TraceFrontiers
variable {A C K : Type*} [DecidableEq C] [Hashable C] [Semiring K]

def mass (key : A → C) (xs : List (A × K)) (c : C) : K :=
  (xs.map (fun x => if key x.1 = c then x.2 else 0)).sum

def weights (key : A → C) (xs : List (A × K)) : Std.HashMap C K :=
  xs.foldr (fun x m => let c := key x.1; m.insert c (x.2 + m.getD c 0)) {}

theorem weights_exact (key : A → C) (xs : List (A × K)) (c : C) :
    (weights key xs).getD c 0 = mass key xs c := by
  induction xs with
  | nil => simp [weights,mass]
  | cons x xs ih =>
    change ((weights key xs).insert _ _).getD c 0 = _
    rw [Std.HashMap.getD_insert]
    by_cases h : key x.1 = c
    · simpa [h,mass,weights] using congrArg (x.2 + ·) ih
    · simp [h,ih,mass]

def compact (key : A → C) (xs : List (A × K)) : List (A × K) :=
  let table := weights key xs
  (firstBy key {} (xs.map Prod.fst)).map fun a => (a,table.getD (key a) 0)

theorem payloads (key : A → C) (xs : List (A × K)) :
    (compact key xs).map Prod.fst = firstBy key {} (xs.map Prod.fst) := by
  simp [compact,List.map_map,Function.comp_def]

def total (reward : A → K) (xs : List (A × K)) :=
  (xs.map (fun p => p.2 * reward p.1)).sum

omit [Hashable C] in
private theorem none {key : A → C} (reps : List A) {a : A} (absent : key a ∉ reps.map key) (v : K) (reward : A → K) :
    (reps.map (fun r => (if key a = key r then v else 0) * reward r)).sum = 0 := by
  induction reps with
  | nil => rfl
  | cons r rs ih =>
    have h : key a ≠ key r := fun eq => absent (List.mem_cons.mpr (.inl eq))
    have no : key a ∉ rs.map key := fun z => absent (.tail _ z)
    simp only [List.map_cons,List.sum_cons,ite_eq_right h,zero_mul,zero_add,ih no]

omit [Hashable C] in
private theorem once {key : A → C} (reps : List A) (nd : (reps.map key).Nodup) {a : A}
    (member : key a ∈ reps.map key) (v : K) (reward : A → K)
    (same : ∀ r ∈ reps, key a = key r → reward a = reward r) :
    (reps.map (fun r => (if key a = key r then v else 0) * reward r)).sum = v * reward a := by
  induction reps with
  | nil => cases member
  | cons r rs ih =>
    have n := List.nodup_cons.mp nd
    by_cases hit : key a = key r
    · have off : key a ∉ rs.map key := hit ▸ n.1
      simp only [List.map_cons,List.sum_cons,ite_eq_left hit,none rs off v reward,add_zero,same r (.head _) hit]
    · have mem := (List.mem_cons.mp member).resolve_left hit
      simpa only [List.map_cons,List.sum_cons,ite_eq_right hit,zero_mul,zero_add] using
        ih n.2 mem (fun t h => same t (.tail _ h))

omit [Hashable C] in
private theorem partition (key : A → C) (reps : List A) (nd : (reps.map key).Nodup) (xs : List (A × K))
    (cover : ∀ x ∈ xs, key x.1 ∈ reps.map key) (reward : A → K)
    (same : ∀ x ∈ xs, ∀ r ∈ reps, key x.1 = key r → reward x.1 = reward r) :
    (reps.map (fun r => mass key xs (key r) * reward r)).sum = total reward xs := by
  induction xs with
  | nil => simp [mass,total]
  | cons x xs ih =>
    have tail := ih (fun y h => cover y (.tail _ h)) (fun y h => same y (.tail _ h))
    have credit := once reps nd (cover x (.head _)) x.2 reward (same x (.head _))
    change _ = x.2 * reward x.1 + total reward xs
    simp only [mass,List.map_cons,List.sum_cons,add_mul,List.sum_map_add] at tail ⊢
    rw [credit,tail]

theorem total_exact (key : A → C) (xs : List (A × K)) (reward : A → K)
    (coherent : ∀ x ∈ xs, ∀ y ∈ xs, key x.1 = key y.1 → reward x.1 = reward y.1) :
    total reward (compact key xs) = total reward xs := by
  let reps := firstBy key {} (xs.map Prod.fst)
  have covers (x : A × K) (h : x ∈ xs) : key x.1 ∈ reps.map key :=
    (keys key {} _ _).mpr ⟨List.mem_map_of_mem (List.mem_map_of_mem h),by simp⟩
  have stable (x : A × K) (hx : x ∈ xs) (r : A) (hr : r ∈ reps) (eq : key x.1 = key r) : reward x.1 = reward r := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ((included key {} _).subset hr)
    exact coherent x hx y hy eq
  have result := partition key reps (unique_keys key {} _) xs covers reward stable
  simpa only [total,compact,List.map_map,Function.comp_def,weights_exact,reps] using result

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceClassWeights
