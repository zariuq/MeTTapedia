module

public import Mettapedia.Machines.RegisterCode.PartialReturn

/-!
# Nested calls and execution of the two returns

Every finite execution decomposes into the producer's execution and
what follows on the selected exit. Conversely the proof of a nested
return determines where control is after exactly its number of steps,
for every surrounding stack. This includes a tail call that ends in
absence arbitrarily far below a handler.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.Partial

variable {V K : Type} {act : Flow V K} {k : K} {s : Stack V K}
  {p q : State V K} {a r : Reply V} {n m : ℕ}

inductive Steps (act : Flow V K) : State V K → State V K → ℕ → Prop where
  | here (p : State V K) : Steps act p p 0
  | run {x stack t} {n : ℕ} : Steps act (advance act x stack) t n →
      Steps act (.run x stack) t (n+1)

theorem Steps.then_do (left : Steps act p q n) {t : State V K} (right : Steps act q t m) :
    Steps act p t (n+m) := by
  induction left with
  | here => simpa
  | run _ ih => rw [Nat.succ_add]; exact .run (ih right)

def slice (act : Flow V K) (n : ℕ) (p : State V K) : State V K × ℕ := (machine act).runSlice n p

theorem resume (act : Flow V K) (n m : ℕ) (p : State V K) :
    slice act (n+m) p =
      let part := slice act n p
      let rest := slice act m part.1
      (rest.1,part.2+rest.2) :=
  MachineCore.runSlice_add (machine act) n m p

theorem tick (act : Flow V K) (n : ℕ) (k : K) (s : Stack V K) :
    slice act (n+1) (.run k s) =
      let rest := slice act n (advance act k s)
      (rest.1,rest.2+1) := by
  rfl

theorem stopped (act : Flow V K) (n : ℕ) (r : Reply V) :
    slice act n (.done r) = (.done r,0) :=
  MachineCore.runSlice_of_final (machine act) _ rfl _

theorem Steps.slice_eq (h : Steps act p q n) : slice act n p = (q,n) := by
  induction h with
  | here => rfl
  | run _ ih => rw [tick,ih]

theorem slice_result (act : Flow V K) (n : ℕ) (p : State V K) :
    Steps act p (slice act n p).1 (slice act n p).2 ∧ (slice act n p).2 ≤ n := by
  induction n generalizing p with
  | zero => exact ⟨.here _, le_rfl⟩
  | succ n ih =>
    cases p with
    | done r => rw [stopped]; exact ⟨.here _,Nat.zero_le _⟩
    | run k s =>
      rw [tick]
      obtain ⟨steps,cost⟩ := ih (advance act k s)
      exact ⟨.run steps, Nat.succ_le_succ cost⟩

/-- After publishing a value the machine has already removed this
call's handler. A failed arm therefore cannot catch itself. -/
theorem Returns.executes (h : Returns act k a n) (s : Stack V K) :
    Steps act (.run k s) (route s a) n := by
  induction h generalizing s with
  | finish eq => exact .run (by rw [advance,eq]; exact .here _)
  | tail eq _ ih => exact .run (by rw [advance,eq]; exact ih s)
  | @escape _ _ f _ _ eq _ exit ih =>
    apply Steps.run
    rw [advance,eq]
    have first := ih (s.push f)
    rwa [route_push,exit] at first
  | @resume _ _ f _ _ _ _ _ eq _ go _ first later =>
    apply Steps.run
    rw [advance,eq]
    have initial := first (s.push f)
    rw [route_push,go] at initial
    exact initial.then_do (later s)

/-- Split a completed machine run at the first return to its starting
context. A decline can skip every frame, including a handler. -/
theorem Steps.split (h : Steps act (.run k s) (.done r) n) :
    ∃ a i j, Returns act k a i ∧ Steps act (route s a) (.done r) j ∧ n = i+j := by
  induction n using Nat.strong_induction_on generalizing k s with
  | ind n ih =>
    cases h with
    | @run _ _ _ m more =>
      cases eq : act k with
      | finish a =>
        rw [advance,eq] at more
        exact ⟨a,1,m,.finish eq,more,Nat.add_comm m 1⟩
      | tail next =>
        rw [advance,eq] at more
        obtain ⟨out,i,j,sub,after,price⟩ := ih m (Nat.lt_succ_self m) more
        exact ⟨out,i+1,j,.tail eq sub,after,by omega⟩
      | ask start frame =>
        rw [advance,eq] at more
        obtain ⟨out,i,j,sub,after,price⟩ := ih m (Nat.lt_succ_self m) more
        rw [route_push] at after
        cases branch : frame.next out with
        | none =>
          rw [branch] at after
          exact ⟨out,i+1,j,.escape eq sub branch,after,by omega⟩
        | some y =>
          rw [branch] at after
          obtain ⟨a,l,t,body,rest,splitCost⟩ := ih j (by omega) after
          exact ⟨a,i+l+1,t,.resume eq sub branch body,rest,by omega⟩

theorem root_iff :
    Steps act (.run k (.root [])) (.done r) n ↔ Returns act k r n := by
  have root (v : Reply V) : route (.root []) (K := K) v = .done v := by
    cases v <;> rfl
  constructor
  · intro h
    obtain ⟨a,i,j,sub,after,price⟩ := h.split
    rw [root] at after
    cases after
    simpa [price] using sub
  · intro h
    simpa only [root] using h.executes (.root [])

/-- Exact transfer count, including zero unused time at the terminal
state. No derivation is inferred from stopping at a live residual. -/
theorem completes_iff {budget : ℕ} :
    slice act budget (.run k (.root [])) = (.done r,n) ↔
      Returns act k r n ∧ n ≤ budget := by
  constructor
  · intro done
    have result := slice_result act budget (.run k (.root []))
    rw [done] at result
    exact ⟨root_iff.mp result.1,result.2⟩
  · rintro ⟨returned,le⟩
    obtain ⟨more,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [resume,(root_iff.mpr returned).slice_eq]
    simp [stopped]

theorem Returns.unique (left : Returns act k a n) (right : Returns act k r m) :
    a = r ∧ n = m := by
  have l := (completes_iff (budget := n+m)).mpr ⟨left,Nat.le_add_right ..⟩
  have t := (completes_iff (budget := n+m)).mpr ⟨right,Nat.le_add_left ..⟩
  simpa using l.symm.trans t

end Mettapedia.Machines.RegisterCode.Partial
