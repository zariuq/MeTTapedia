module

public import Mettapedia.Machines.GuardedDispatch

/-!
# Lending a computation is not lending its answers

A child has its own transition system (possibly restricted already).
A caller supplies an additional permit on the world. The child may
finish an indivisible transition which removes that permit. The transition
counts, but ownership of a reply still depends on the state at delivery.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BorrowedVisits

open MachineCore SharedPrefix GuardedDispatch

variable {T A E : Type} (M : MachineCore T) (allow : M.State → Bool)

/-- A ready page is transferred whole, or stays with its original owner.
A ready empty page also conveys a status. -/
def settle (permit : Bool) (page : Option (List A)) :
    Option (List A) × Option (List A) :=
  if permit then (page, none) else (none, page)

theorem conservation (permit : Bool) (page : Option (List A)) :
    let result := settle permit page
    result.1.or result.2 = page ∧ (result.1 = none ∨ result.2 = none) := by
  cases permit <;> cases page <;> simp [settle, Option.or]

variable (ready : M.State → Option (List A))

def visit (n : ℕ) (s : M.State) :=
  let run := (guarded M allow).runSlice n s
  (run, settle (allow run.1) (ready run.1))

def unchecked (n : ℕ) (s : M.State) :=
  let run := M.runSlice n s
  (run, ready run.1, (none : Option (List A)))

/-- Checking the call once suffices precisely if permission survives
every step into a state that can either step again or offer a page.
This is stricter than the residual-and-count criterion at terminal states. -/
theorem entry_iff :
    (∀ s : M.State, allow s = true → ∀ n,
      visit M allow ready n s = unchecked M ready n s) ↔
    ∀ s t : M.State, allow s = true → M.step s = some t →
      (M.step t ≠ none ∨ ready t ≠ none) → allow t = true := by
  constructor
  · intro agrees s t live step relevant
    have once : ∀ x : M.State, allow x = true → ∀ n,
        (guarded M allow).runSlice n x = M.runSlice n x :=
      fun x ok n => congrArg Prod.fst (agrees x ok n)
    rcases relevant with moving | page
    · obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp moving
      exact (once_iff M allow).mp once s t u live step hu
    have issued := congrArg (fun p => p.2.1) (agrees s live 1)
    cases current : allow t with
    | true => rfl
    | false =>
      simp [visit, unchecked, runSlice, step, settle, current, live] at issued
      exact (page issued.symm).elim
  intro stable
  have runs := (once_iff M allow).mpr (fun s t _ live step next =>
    stable s t live step (.inl (by simp [next])))
  intro s live n
  unfold visit unchecked
  rw [runs s live n]
  suffices safe : allow (M.runSlice n s).1 = true ∨ ready (M.runSlice n s).1 = none by
    rcases safe with h | h
    · simp [settle,h]
    · cases e : allow (M.runSlice n s).1 <;> simp [settle,h,e]
  induction n generalizing s with
  | zero => exact .inl live
  | succ n ih =>
    cases step : M.step s with
    | none => exact .inl (by simp [runSlice,step,live])
    | some t =>
      simp only [runSlice,step]
      by_cases good : allow t = true
      · exact ih t good
      have dead := mt (stable s t live step) good
      push Not at dead
      rw [runSlice_of_final M t dead.1]
      exact .inr dead.2

/-- After a lost loan the owner's next visit starts at the same
residual as direct execution up to the actual total debit. -/
theorem handback (s : M.State) (n k : ℕ) :
    let first := (guarded M allow).runSlice n s
    let later := M.runSlice k first.1
    M.runSlice (first.2 + k) s = (later.1, first.2 + later.2) := by
  simp only [runSlice_add,debit]

/-- Permissions are listed from the current borrower outwards. A page
can travel to a caller exactly when that caller and all its callers are
still entitled to it. One sweep from the outside locates the first
blocked boundary. No assumption of monotone permission is needed. -/
def cut : List Bool → ℕ
  | [] => 0
  | b :: bs => let k := cut bs; if b = true ∧ k = 0 then 0 else k + 1

theorem cut_bound (bs : List Bool) : cut bs ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [cut, List.length_cons]
    split <;> omega

theorem cut_zero (bs : List Bool) : cut bs = 0 ↔ bs.all id = true := by
  induction bs with
  | nil => decide
  | cons b bs ih => simp [cut, ih]

/-- At each return, inspecting all remaining guards is equivalent to
comparing the number already discharged with the one cut. -/
theorem cut_le (bs : List Bool) (i : ℕ) :
    cut bs ≤ i ↔ (bs.drop i).all id = true := by
  induction bs generalizing i with
  | nil => simp [cut]
  | cons b bs ih =>
    cases i with
    | zero => simp [cut_zero]
    | succ i =>
      rw [List.drop_succ_cons, ← ih, cut]
      split <;> omega

theorem indistinguishable (xs ys : List Bool) :
    (∀ i, (xs.drop i).all id = (ys.drop i).all id) ↔ cut xs = cut ys := by
  constructor
  · intro same
    apply Nat.le_antisymm
    · rw [cut_le, same, ← cut_le]
    · rw [cut_le, ← same, ← cut_le]
  intro eq i
  exact Bool.eq_iff_iff.mpr (by rw [← cut_le, ← cut_le,eq])

private theorem separate (k m : ℕ) :
    cut (List.replicate k false ++ List.replicate m true) = k := by
  induction k with
  | zero =>
    rw [cut_zero]
    simp
  | succ k ih => simp [List.replicate_succ, cut, ih]

/-- Every sufficient representation at depth d distinguishes at least
d+1 states. This counts permission decisions, not reasons for denial. -/
theorem necessary {Code : Type} (d : ℕ) (save : List Bool → Code)
    (read : Code → ℕ → Bool)
    (exactAt : ∀ bs : List Bool, bs.length = d → ∀ i, read (save bs) i = (bs.drop i).all id) :
    ∃ f : Fin (d+1) → Code, Function.Injective f := by
  let row := fun i : Fin (d+1) => List.replicate i.val false ++ List.replicate (d-i.val) true
  have len (i : Fin (d+1)) : (row i).length = d := by simp [row]; omega
  refine ⟨fun i => save (row i), ?_⟩
  intro i j h
  have eq := (indistinguishable (row i) (row j)).mp fun k =>
    (exactAt _ (len i) k).symm.trans ((congrArg (fun c => read c k) h).trans (exactAt _ (len j) k))
  exact Fin.ext ((separate i.val (d-i.val)).symm.trans (eq.trans (separate j.val (d-j.val))))

/-- An adjacent duplicate in the same scope contributes no new
admission decision. Keep the outer copy for subsequent returns. -/
theorem duplicate (xs ys : List Bool) (b : Bool) :
    (cut (xs ++ b :: b :: ys) = 0 ↔ cut (xs ++ b :: ys) = 0) ∧
    ∀ i ≥ xs.length, (cut (xs ++ b :: b :: ys) ≤ i+1 ↔ cut (xs ++ b :: ys) ≤ i) := by
  constructor
  · simp [cut_zero]
  intro i hi
  rw [cut_le, cut_le]
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih i (Nat.le_of_succ_le_succ hi)

/-- At every suffix the compressed decision also recovers the actual
page transfer. Equal occurrences stay separate. -/
theorem at_return (permits : List (M.State → Bool)) (s : M.State) (i : ℕ) :
    settle (decide (cut (permits.map (· s)) ≤ i)) (ready s) =
      settle ((permits.drop i).all (· s)) (ready s) := by
  have eq : decide (cut (permits.map (· s)) ≤ i) = (permits.drop i).all (· s) := by
    apply Bool.eq_iff_iff.mpr
    simp [cut_le, ← List.map_drop]
  rw [eq]

namespace Controls

/-- A terminal transition consumes the permit. No further work is
possible, but even an empty page can reveal successful termination. -/
abbrev last : MachineCore Bool where
  State := Bool
  load := id
  step b := if b then some false else none

def finalPage (b : Bool) : Option (List Nat) := if b then none else some []

theorem separated :
    (∀ n, (guarded last id).runSlice n true = last.runSlice n true) ∧
    visit last id finalPage 1 true = ((false,1), none, some []) ∧
    unchecked last finalPage 1 true = ((false,1), some [], none) := by
  refine ⟨?_, by decide⟩
  apply (once_iff last id).mpr _ true rfl
  intro s t u live first second
  cases s <;> cases t <;> simp_all [last]

theorem hidden_caller :
    ([false,true].all id = [true,false].all id) ∧
    cut [false,true] = 1 ∧ cut [true,false] = 2 := by decide

end Controls

/-- Changing who holds the residual cannot duplicate an earlier
observation. Ordered histories compose at the
actual debit, including when a transition ends permission. -/
theorem continued (note : M.State → M.State → E) (s : M.State) (n k : ℕ) :
    let first := (guarded M allow).runSlice n s
    history M note (first.2+k) s = history (guarded M allow) note n s ++
      history M note k first.1 := by
  induction n generalizing s with
  | zero => simp [runSlice,history]
  | succ n ih =>
    cases permitted : allow s with
    | false => simp [runSlice,history,permitted]
    | true =>
      cases step : M.step s with
      | none => simp [runSlice,history,permitted,step]
      | some t =>
        simp only [runSlice, history, permitted, ite_true, step,Nat.succ_add]
        simpa [history,step] using congrArg (List.cons (note s t)) (ih t)

end Mettapedia.Machines.BorrowedVisits
