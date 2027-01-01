module

public import Mettapedia.Machines.Cursor.Polling

/-!
# Poll accounting and the boundary of first success

The same provider realizes two observers. The exhaustive one needs a
positive end witness. The first can stop on an item before a later fault,
without invoking its residual. Delaying or partitioning the work cannot
turn an interruption into either answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling

variable {S A : Type} {p : Pull S A} {d : Demand} {s t : S}
    {n : Nat} {xs : List A} {r : Stop}

private theorem tick_inv {a : Run p d}
    (h : tick p d a = result p d n xs r t) :
    ∃ k, n = k + 1 ∧ a = result p d k xs r t := by
  rcases a with ⟨k,c⟩
  have count := congrArg Prod.fst h
  have same := congrArg Prod.snd h
  refine ⟨k,?_,?_⟩
  · change 1 + k = n at count
    exact count.symm.trans (Nat.add_comm ..)
  · change c = _ at same
    exact congrArg (Prod.mk k) same

private theorem finish_inv {fuel : Nat} {rev : List A} {reason : Stop}
    (h : drive p d fuel s (.finished rev reason) = result p d n xs r t) :
    0 < fuel ∧ n = 0 ∧ xs = rev ∧ r = reason ∧ t = s := by
  cases fuel with
  | zero => cases h
  | succ m =>
    change result p d 0 rev reason s = _ at h
    simp [result] at h
    obtain ⟨rfl,⟨rfl,rfl⟩,rfl⟩ := h
    exact ⟨Nat.succ_pos _,rfl,rfl,rfl,rfl⟩

theorem read_back {fuel : Nat} {rev : List A}
    (h : drive p d fuel s (.pulling rev) = result p d n xs r t) :
    n < fuel ∧ ∃ items, Reads p d s n items r t ∧ xs = rev.reverse ++ items := by
  induction fuel generalizing n s rev with
  | zero => cases h
  | succ fuel ih =>
    obtain ⟨step,u,eq⟩ : ∃ x y, p s = (x,y) := ⟨_,_,rfl⟩
    rw [poll p d eq] at h
    obtain ⟨k,rfl,left⟩ := tick_inv h
    cases step with
    | progress =>
      obtain ⟨bound,items,more,done⟩ := ih left
      exact ⟨Nat.succ_lt_succ bound,items,.progress eq more,done⟩
    | exhausted =>
      obtain ⟨pos,rfl,rfl,rfl,rfl⟩ := finish_inv left
      exact ⟨Nat.succ_lt_succ pos,[],.empty eq,(List.append_nil _).symm⟩
    | failed err =>
      obtain ⟨pos,rfl,rfl,rfl,rfl⟩ := finish_inv left
      exact ⟨Nat.succ_lt_succ pos,[],.fault eq,(List.append_nil _).symm⟩
    | item x =>
      cases d with
      | first =>
        obtain ⟨pos,rfl,rfl,rfl,rfl⟩ := finish_inv left
        exact ⟨Nat.succ_lt_succ pos,[x],.first eq,List.reverse_cons⟩
      | all =>
        obtain ⟨bound,items,more,done⟩ := ih left
        refine ⟨Nat.succ_lt_succ bound,x::items,.item eq more,?_⟩
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using done

/-- The extra unit of scheduler fuel is the terminal inspection.
Only actual polls are charged. -/
theorem finishes_iff (fuel : Nat) :
    start p d fuel s = result p d n xs r t ↔ n < fuel ∧ Reads p d s n xs r t := by
  constructor
  · intro h
    obtain ⟨bound,seen,read,out⟩ := read_back (rev := []) h
    simp only [List.reverse_nil,List.nil_append] at out
    exact ⟨bound,out.symm ▸ read⟩
  · rintro ⟨bound,read⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt bound)
    simpa only [start,List.reverse_nil,List.nil_append] using read.complete [] k

theorem resumed_iff (a b : Nat) :
    resume (provider p) (client A d) (fun _ _ => 1) b (start p d a s) =
      result p d n xs r t ↔ n < a+b ∧ Reads p d s n xs r t := by
  rw [← split,finishes_iff]

theorem Reads.unique (h : Reads p d s n xs r t) {k ys b u} (g : Reads p d s k ys b u) :
    n = k ∧ xs = ys ∧ r = b ∧ t = u := by
  have a : start p d (n+k+1) s = result p d n xs r t := (finishes_iff _).mpr ⟨by omega,h⟩
  have c : start p d (n+k+1) s = result p d k ys b u := (finishes_iff _).mpr ⟨by omega,g⟩
  have same := a.symm.trans c
  simp [result] at same
  obtain ⟨rfl,⟨rfl,rfl⟩,rfl⟩ := same
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- No amount of administrative progress is an end witness. -/
theorem forever_progress (silent : ∀ s, ∃ t, p s = (.progress,t)) (fuel : Nat) :
    start p d fuel s ≠ result p d n xs r t := by
  intro hit
  have read := ((finishes_iff _).mp hit).2
  clear hit
  induction read with
  | progress _ _ ih => exact ih
  | @empty _ i _ step | @fault _ i _ _ step | @first i _ _ step | @item i _ _ _ _ _ _ step _ _ =>
    obtain ⟨_,move⟩ := silent i
    rw [move] at step
    cases step

end Mettapedia.Machines.Cursor.Polling
