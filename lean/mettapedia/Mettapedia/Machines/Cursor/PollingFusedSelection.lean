module

public import Mettapedia.Machines.Cursor.PollingFused

/-!
# Selection must precede the first-success cut

Once the first unfiltered candidate has been observed, either it is the
first answer or the consumer must continue on the exact residual. This
also holds if the rest never completes, or produces only a later fault.
A join on a pair of rows is one instance of the law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling

variable {S A : Type} {p : Pull S A} {d : Demand} {s t u : S}
  {a : A} {ys : List A} {n m : Nat} {stop : Stop}

theorem progress_iff (step : p s = (.progress,t)) :
    Reads p d s m ys stop u ↔ ∃ k, m = k+1 ∧ Reads p d t k ys stop u := by
  constructor
  · intro h
    cases h with
    | empty contrary | fault contrary | first contrary | item contrary _ =>
      rw [step] at contrary
      cases contrary
    | progress good more =>
      rw [step] at good
      cases good
      exact ⟨_,rfl,more⟩
  · rintro ⟨k,rfl,h⟩
    exact .progress step h

theorem Reads.accepted {keep : A → Bool} (one : Reads p .first s n [a] .cut t)
    (accepted : keep a = true) : Reads (select keep p) .first s n [a] .cut t := by
  induction n generalizing s with
  | zero => cases one
  | succ n ih =>
    cases one with
    | first x => exact .first (by simp [select,x,accepted])
    | progress x tail => exact .progress (by simp [select,x]) (ih tail)

theorem Reads.rejected {keep : A → Bool} (one : Reads p .first s n [a] .cut t)
    (rejected : keep a = false) :
    Reads (select keep p) d s m ys stop u ↔
      ∃ k, m = n+k ∧ Reads (select keep p) d t k ys stop u := by
  induction n generalizing s m with
  | zero => cases one
  | succ n ih =>
    cases one with
    | first x =>
      have advance : select keep p s = (.progress,t) := by simp [select,x,rejected]
      rw [progress_iff advance]
      simp only [Nat.add_comm 1]
    | @progress _ _ middle _ _ _ _ x tail =>
      have advance : select keep p s = (.progress,middle) := by simp [select,x]
      rw [progress_iff advance]
      constructor
      · rintro ⟨k,rfl,h⟩
        obtain ⟨j,rfl,h'⟩ := (ih tail).mp h
        exact ⟨j,by omega,h'⟩
      · rintro ⟨j,rfl,h⟩
        exact ⟨n+j,by omega,(ih tail).mpr ⟨j,rfl,h⟩⟩

theorem Reads.first_selected_iff {keep : A → Bool}
    (one : Reads p .first s n [a] .cut t) :
    Reads (select keep p) .first s m ys stop u ↔
      if keep a then m = n ∧ ys = [a] ∧ stop = .cut ∧ u = t
      else ∃ k, m = n+k ∧ Reads (select keep p) .first t k ys stop u := by
  cases h : keep a with
  | false => exact one.rejected h
  | true =>
    have actual := one.accepted h
    constructor
    · exact fun got => got.unique actual
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      exact actual

namespace SelectionControls

inductive Position where
  | miss | hit | gone | error

def pairs : Pull Position (Nat × Nat)
  | .miss => (.item (1,2),.hit)
  | .hit => (.item (1,1),.gone)
  | .gone => (.exhausted,.gone)
  | .error => (.failed .incomplete,.error)

def middle : Nat × Nat → Bool := fun (left,right) => left == right

theorem miss_then_hit :
    Reads pairs .first .miss 1 [(1,2)] .cut .hit ∧
    [(1,2)].filter middle = [] ∧
    Reads (select middle pairs) .first .miss 2 [(1,1)] .cut .gone := by
  have one : Reads pairs .first .miss 1 [(1,2)] .cut .hit := .first rfl
  exact ⟨one,rfl,(one.rejected (keep := middle) rfl).mpr ⟨1,rfl,.first rfl⟩⟩

def lateFault : Pull Position (Nat × Nat)
  | .miss => (.item (1,2),.error)
  | q => pairs q

theorem miss_then_fault :
    Reads (select middle lateFault) .first .miss 2 [] (.failed .incomplete) .error ∧
    ∀ n t, ¬ Reads (select middle lateFault) .first .miss n [] .exhausted t := by
  have first : Reads (select middle lateFault) .first .miss 2 [] (.failed .incomplete) .error :=
    .progress (t := .error) rfl (.fault rfl)
  exact ⟨first,fun _ _ h => by cases (first.unique h).2.2.1⟩

end SelectionControls
end Mettapedia.Machines.Cursor.Polling
