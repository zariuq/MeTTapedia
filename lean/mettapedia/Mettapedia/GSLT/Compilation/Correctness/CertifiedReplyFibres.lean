module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRanks

/-!
# Recovering the contributions of a list of candidates

A provider may return the same tuple many times, or different source
tuples may be identified. The replies retain a visible tuple. In one
fibre of that tuple, if each source candidate contributes equally,
the visible count determines the width of every block in the fibre.
This criterion is also necessary when the receiver reads a tuple
independently of its source position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Fibres

variable {α β κ τ : Type}

/-- Keep the ordinal among all candidates, including failed ones,
together with the evidence attached to that candidate. -/
def trace (tag : α → τ) (emit : α → List β) : Nat → List α → List (Nat × τ × β)
  | _,[] => []
  | i,x :: xs =>
    ((emit x).map fun y => (i,tag x,y)) ++ trace tag emit (i+1) xs

theorem plain (tag : α → τ) (emit : α → List β) (i : Nat) (xs : List α) :
    (trace tag emit i xs).map (·.2.2) = xs.flatMap emit := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [trace,List.map_append,ih,List.flatMap_cons,List.map_map]
    simp [Function.comp_def]

theorem lower (tag : α → τ) (emit : α → List β) {i : Nat} {xs : List α}
    {r : Nat × τ × β} (h : r ∈ trace tag emit i xs) : i ≤ r.1 := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [trace] at h
    rcases List.mem_append.mp h with old | later
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp old
      exact le_rfl
    · exact le_trans (Nat.le_succ _) (ih later)

private theorem first (tag : α → τ) (emit : α → List β) (i : Nat) (x : α) (xs : List α) :
    ((trace tag emit i (x :: xs)).filter (·.1 == i)).map (·.2.2) = emit x := by
  have rest : (trace tag emit (i+1) xs).filter (·.1 == i) = [] :=
    List.filter_eq_nil_iff.mpr fun r hr same =>
      Nat.ne_of_gt (lower tag emit hr) (beq_iff_eq.mp same)
  rw [trace,List.filter_append,rest,List.append_nil,List.filter_map,List.map_map]
  simp [Function.comp_def]

theorem trace_iff (tag : α → τ) (f g : α → List β) (i : Nat) (xs : List α) :
    trace tag f i xs = trace tag g i xs ↔ ∀ x ∈ xs, f x = g x := by
  induction xs generalizing i with
  | nil => simp [trace]
  | cons x xs ih =>
    rw [List.forall_mem_cons]
    constructor
    · intro same
      have head : f x = g x := by rw [← first tag f i x xs,same,first]
      rw [trace,trace,head,List.append_cancel_left_eq] at same
      exact ⟨head,(ih _).mp same⟩
    · rintro ⟨head,tail⟩
      rw [trace,trace,head,(ih _).mpr tail]

theorem blocks {f g : α → List β} {xs : List α}
    (same : xs.flatMap f = xs.flatMap g)
    (width : ∀ x ∈ xs, (f x).length = (g x).length) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at same
    have size := width x List.mem_cons_self
    have head : f x = g x := by
      have cut := congrArg (List.take (f x).length) same
      rw [List.take_left,size,List.take_left] at cut
      exact cut
    rw [head,List.append_cancel_left_eq] at same
    exact List.forall_mem_cons.mpr
      ⟨head,ih same (fun y hy => width y (List.mem_cons_of_mem _ hy))⟩

/-- All replies of a candidate carry its target tuple. -/
def Visible (key : α → κ) (value : β → κ) (xs : List α) (emit : α → List β) : Prop :=
  ∀ x ∈ xs, ∀ b ∈ emit x, value b = key x

/-- Constancy is needed only among candidates in this particular
fibre. Empty contributions count too. -/
def UniformAt (key : α → κ) (xs : List α) (emit : α → List β) (x : α) : Prop :=
  ∀ y ∈ xs, key y = key x → (emit y).length = (emit x).length

variable {key : α → κ} {value : β → κ} {xs : List α} {f g : α → List β}

private theorem count [DecidableEq κ] (x : α) (seen : Visible key value xs f)
    (same : UniformAt key xs f x) :
    ((xs.flatMap f).filter (fun b => decide (value b = key x))).length =
      (xs.filter (fun y => decide (key y = key x))).length * (f x).length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have tail := ih (fun z hz => seen z (List.mem_cons_of_mem _ hz))
      (fun z hz => same z (List.mem_cons_of_mem _ hz))
    rw [List.flatMap_cons,List.filter_append,List.length_append,tail,List.filter_cons]
    by_cases eq : key y = key x
    · have kept : (f y).filter (fun b => decide (value b = key x)) = f y :=
        List.filter_eq_self.mpr fun b hb =>
          decide_eq_true ((seen y List.mem_cons_self b hb).trans eq)
      rw [kept,same y List.mem_cons_self eq,decide_eq_true eq,ite_eq_left rfl,List.length_cons]
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    · have dropped : (f y).filter (fun b => decide (value b = key x)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb =>
          fun h => eq ((seen y List.mem_cons_self b hb).symm.trans (of_decide_eq_true h))
      simp [dropped,eq]

theorem width_at {x : α} (member : x ∈ xs)
    (left : Visible key value xs f) (right : Visible key value xs g)
    (plain : xs.flatMap f = xs.flatMap g)
    (source : UniformAt key xs f x) (target : UniformAt key xs g x) :
    (f x).length = (g x).length := by
  classical
  have positive : 0 < (xs.filter (fun y => decide (key y = key x))).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨member,decide_eq_true rfl⟩))
  apply Nat.eq_of_mul_eq_mul_left positive
  rw [← count (value := value) x left source,← count (value := value) x right target,plain]

theorem lift_iff (tag : α → τ) (i : Nat)
    (left : Visible key value xs f) (right : Visible key value xs g)
    (target : ∀ x ∈ xs, UniformAt key xs g x) :
    trace tag f i xs = trace tag g i xs ↔
      xs.flatMap f = xs.flatMap g ∧ ∀ x ∈ xs, UniformAt key xs f x := by
  rw [trace_iff]
  constructor
  · intro each
    refine ⟨by rw [List.flatMap_def,List.flatMap_def,List.map_congr_left each],?_⟩
    intro x hx y hy eq
    rw [each x hx,each y hy]
    exact target x hx y hy eq
  · rintro ⟨same,source⟩
    exact blocks same (fun x hx => width_at hx left right same (source x hx) (target x hx))

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Fibres
