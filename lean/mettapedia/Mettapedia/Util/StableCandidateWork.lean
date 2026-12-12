module

public import Mettapedia.Util.StableCandidatePostings

/-! # Work saved before the first declined occurrence
An index can prune many entries and save no matching at all if the
reference stops before them. Count the visited prefix, including the
decline itself; charge preparation, probing, and merging separately. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Util.StableCandidateWork
open StableCandidatePostings
variable {α β : Type}

def walk (one : α → Option (List β)) : List α → List α × Option (List β)
  | [] => ([],some [])
  | x :: xs =>
    match one x with
    | none => ([x],none)
    | some first =>
      let rest := walk one xs
      (x :: rest.1, rest.2.map (first ++ ·))

theorem answer_exact (one : α → Option (List β)) (xs : List α) :
    (walk one xs).2 = (xs.mapM one).map List.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : one x <;> cases t : xs.mapM one <;> simp [walk,h,List.mapM_cons,t,ih]

theorem visited_exact (one : α → Option (List β)) (keep_ : α → Bool) (xs : List α)
    (miss : ∀ a ∈ xs, keep_ a = false → one a = some []) :
    (walk one (xs.filter keep_)).1 = (walk one xs).1.filter keep_ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun a h => miss a (List.mem_cons_of_mem _ h))
    cases h : keep_ x with
    | false =>
      simpa [h,walk,miss x List.mem_cons_self h] using ih
    | true =>
      cases f : one x <;> simp [h,walk,f,ih]

def charge (price : α → Nat) (xs : List α) := (xs.map price).sum

private theorem partition (price : α → Nat) (p : α → Bool) (xs : List α) :
    charge price xs = charge price (xs.filter p) + charge price (xs.filter (fun x => !p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [charge,h] at ih ⊢ <;> omega

/-- At these tariffs the indexed call breaks even exactly when the costs
it adds fit inside the price of refutations actually visited by the scan
plus the overhead of the old route. Preparation can be charged here or
once for the calls sharing the table; it is not implicitly free. -/
theorem break_even {n : Nat} (bucket : α → Option (Fin n)) (rank : α → Nat) (xs : List α)
    (order : xs.Pairwise (fun a b => rank a < rank b)) (q : Option (Fin n)) (one : α → Option (List β))
    (miss : ∀ a ∈ xs, keep (bucket a) q = false → one a = some [])
    (price : α → Nat) (overheadScan overheadIndex : Nat) :
    charge price (walk one (probe rank (prepare bucket xs) q)).1 + overheadIndex ≤
        charge price (walk one xs).1 + overheadScan ↔
      overheadIndex ≤ charge price ((walk one xs).1.filter (fun a => !keep (bucket a) q)) + overheadScan := by
  rw [probe_exact _ _ _ order,visited_exact _ _ _ miss,partition price (fun a => keep (bucket a) q) (walk one xs).1]
  omega

/-- Keeping exactly one candidate from three need not save two tests. The
same retained decline is first in one order and last in the other. -/
theorem decline_control :
    let one (i : Nat) : Option (List Nat) := if i=0 then none else some []
    let keep_ := fun (i : Nat) => i == 0
    (walk one [0,1,2]).1 = [0] ∧ (walk one ([0,1,2].filter keep_)).1 = [0] ∧
    (walk one [1,2,0]).1 = [1,2,0] ∧ (walk one ([1,2,0].filter keep_)).1 = [0] := by decide +kernel

end Mettapedia.Util.StableCandidateWork

