module

public import Mettapedia.Machines.Cursor.PollingResidual
public import Mathlib.Data.List.ProdSigma

/-!
# Ordered pairs from two independent frozen cursors

Each outer hit opens the *same* captured right root. One poll touches
at most one source. A right end completes one row of the product. It
does not end the product. Neither factor is drained before the first
pair can be returned. The state keeps the current left item, the two
residuals and access to a single reusable root.

This construction preserves decompositions. Mapping a pair to its
concatenation later can identify its payload with another pair's, but
does not identify the occurrences. A left-dependent inner query would
need a family of roots. A destructive or effectful rewind is excluded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling.Product

variable {S T A B : Type}

inductive State (S T A : Type) where
  | outer (left : S)
  | inner (left : S) (x : A) (right : T)

variable (p : Pull S A) (q : Pull T B) (root : T)

def pull : Pull (State S T A) (A × B)
  | .outer s => match p s with
    | (.progress,t) => (.progress,.outer t)
    | (.item x,t) => (.progress,.inner t x root)
    | (.failed e,t) => (.failed e,.outer t)
    | (.exhausted,t) => (.exhausted,.outer t)
  | .inner s x u => match q u with
    | (.progress,t) => (.progress,.inner s x t)
    | (.item y,t) => (.item (x,y),.inner s x t)
    | (.failed e,t) => (.failed e,.inner s x t)
    | (.exhausted,_) => (.progress,.outer s)

variable {p q root} {s t : S} {u v : T} {x : A} {y : B}
    {xs : List A} {ys : List B} {n m : Nat} {r : Stop}

private theorem row (x : A) {later : List (A × B)} {last : State S T A}
    (right : Reads q .all u m ys .exhausted v)
    (tail : Reads (pull p q root) .all (.outer s) n later r last) :
    Reads (pull p q root) .all (.inner s x u) (n+m)
      (ys.map (x,·) ++ later) r last := by
  induction m generalizing u ys with
  | zero => cases right
  | succ m ih =>
    cases right with
    | empty e => exact .progress (by simp [pull,e]) tail
    | progress e h => exact .progress (by simp [pull,e]) (ih h)
    | item e h => exact .item (by simp [pull,e]) (ih h)

/-- Every later failure of the outer traversal is retained, even
when every right traversal is empty. -/
theorem drain (left : Reads p .all s n xs r t)
    (right : Reads q .all root m ys .exhausted v) :
    Reads (pull p q root) .all (.outer s) (n + xs.length * m)
      (xs ×ˢ ys) r (.outer t) := by
  induction n generalizing s xs with
  | zero => cases left
  | succ n ih =>
    cases left with
    | empty e =>
      simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,List.nil_product]
      exact .empty (by simp [pull,e])
    | fault e =>
      simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,List.nil_product]
      exact .fault (by simp [pull,e])
    | progress e more =>
      rw [Nat.succ_add]
      exact .progress (by simp [pull,e]) (ih more)
    | @item _ _ _ _ as a _ e more =>
      rw [List.length_cons,Nat.succ_mul,Nat.succ_add,← Nat.add_assoc]
      exact .progress (by simp [pull,e]) (row a right (ih more))

/-- The first item of each cursor suffices. No termination hypothesis
on either residual occurs here. -/
theorem first (left : Reads p .first s n [x] .cut t)
    (right : Reads q .first root m [y] .cut v) :
    Reads (pull p q root) .first (.outer s) (n+m) [(x,y)] .cut (.inner t x v) := by
  have within {u : T} {l : Nat} (h : Reads q .first u l [y] .cut v) :
      Reads (pull p q root) .first (.inner t x u) l [(x,y)] .cut (.inner t x v) := by
    induction l generalizing u with
    | zero => cases h
    | succ l ih =>
      cases h with
      | first e => exact .first (by simp [pull,e])
      | progress e g => exact .progress (by simp [pull,e]) (ih g)
  induction n generalizing s with
  | zero => cases left
  | succ n ih =>
    rw [Nat.succ_add]
    cases left with
    | first e =>
      rw [Nat.zero_add]
      exact .progress (by simp [pull,e]) (within right)
    | progress e h => exact .progress (by simp [pull,e]) (ih h)

/-- Once the right cursor fails there can be no attempt at a
second outer hit, even if the failure follows some complete pairs. -/
theorem right_fault {why : Failure} (left : Reads p .first s n [x] .cut t)
    (right : Reads q .all root m ys (.failed why) v) :
    Reads (pull p q root) .all (.outer s) (n+m) (ys.map (x,·))
      (.failed why) (.inner t x v) := by
  have within {u : T} {l : Nat} {bs : List B} (h : Reads q .all u l bs (.failed why) v) :
      Reads (pull p q root) .all (.inner t x u) l (bs.map (x,·))
        (.failed why) (.inner t x v) := by
    induction l generalizing u bs with
    | zero => cases h
    | succ l ih =>
      cases h with
      | fault e => exact .fault (by simp [pull,e])
      | progress e g => exact .progress (by simp [pull,e]) (ih g)
      | item e g => exact .item (by simp [pull,e]) (ih g)
  induction n generalizing s with
  | zero => cases left
  | succ n ih =>
    rw [Nat.succ_add]
    cases left with
    | first e =>
      rw [Nat.zero_add]
      exact .progress (by simp [pull,e]) (within right)
    | progress e h => exact .progress (by simp [pull,e]) (ih h)

def outerState : State S T A → S
  | .outer s | .inner s _ _ => s

private theorem outer_finish {z final : State S T A} {pairs : List (A × B)}
    (run : Reads (pull p q root) .all z n pairs .exhausted final) :
    ∃ k as w, Reads p .all (outerState z) k as .exhausted w := by
  induction n generalizing z pairs with
  | zero => cases run
  | succ n ih =>
    cases run with
    | empty e =>
      cases z <;> simp only [pull] at e <;> split at e <;> cases e
      exact ⟨_,_,_,.empty (by assumption)⟩
    | progress e more =>
      obtain ⟨k,as,w,tail⟩ := ih more
      cases z <;> simp only [pull] at e <;> split at e <;> cases e
      · exact ⟨_,_,_,.progress (by assumption) tail⟩
      · exact ⟨_,_,_,.item (by assumption) tail⟩
      · exact ⟨_,_,_,tail⟩
      · exact ⟨_,_,_,tail⟩
    | item e more =>
      obtain ⟨k,as,w,tail⟩ := ih more
      cases z <;> simp only [pull] at e <;> split at e <;> cases e
      exact ⟨_,_,_,tail⟩

/-- Absorbing zero for the product of relations becomes a conditional
optimization for searches. A silent loop or a fault on the left cannot
be turned into evidence of exhaustion by an empty right table. -/
theorem empty_right_iff (p : Pull S A) (s : S)
    (right : Reads q .all root m [] .exhausted v) :
    (∃ k final, Reads (pull p q root) .all (.outer s) k [] .exhausted final) ↔
      ∃ n as t, Reads p .all s n as .exhausted t := by
  constructor
  · rintro ⟨_,_,h⟩
    exact outer_finish h
  · rintro ⟨n,as,t,h⟩
    have result := drain h right
    rw [List.product_nil] at result
    exact ⟨_,_,result⟩

end Mettapedia.Machines.Cursor.Polling.Product
