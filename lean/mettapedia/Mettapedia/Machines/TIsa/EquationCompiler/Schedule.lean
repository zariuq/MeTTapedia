module

public import Mettapedia.Machines.TIsa.EquationCompiler.Moves

/-!
# Choosing a schedule for the next turn

Search in list order for a destination no remaining source reads. If
there is none, delay the first write. Each turn evaluates every retained
operand exactly once on success. A deferred write can enclose further
deferred writes, even for disjoint swaps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X V : Type} [DecidableEq X]

def findReady (left : Moves X V) : Moves X V → Option (Move X V × Moves X V)
  | [] => none
  | m :: rest =>
    let others := left ++ rest
    if others.all (fun a => decide (m.dst ∉ a.rhs.reads))
    then some (m,others)
    else findReady (left ++ [m]) rest

theorem picked {left right : Moves X V} {m : Move X V} {rest : Moves X V}
    (found : findReady left right = some (m,rest)) :
    (left ++ right).Perm (m :: rest) ∧ Ready m.dst rest := by
  induction right generalizing left with
  | nil => cases found
  | cons a as ih =>
    rw [findReady] at found
    split at found
    · rename_i h
      cases found
      exact ⟨List.perm_middle, fun i mem => of_decide_eq_true (List.all_eq_true.mp h i mem)⟩
    · simpa only [List.append_assoc,List.singleton_append] using ih found

theorem shorter {ms : Moves X V} {m : Move X V} {rest : Moves X V}
    (found : findReady [] ms = some (m,rest)) : rest.length < ms.length := by
  have eq := (picked found).1.length_eq
  simp only [List.nil_append,List.length_cons] at eq
  rw [eq]; exact Nat.lt_succ_self _

def schedule (ms : Moves X V) : Plan X V :=
  match ms with
  | [] => .done
  | a :: as =>
    match _h : findReady [] (a :: as) with
    | some (m,rest) => .early m (schedule rest)
    | none => .wait a (schedule as)
termination_by ms.length
decreasing_by
  · exact shorter _h
  · simp

theorem scheduled (ms : Moves X V) : Moved ms (schedule ms) := by
  induction hs : ms.length using Nat.strongRecOn generalizing ms with
  | ind n ih =>
    cases ms with
    | nil => rw [schedule]; exact .done
    | cons a as =>
      rw [schedule]
      split
      · rename_i m rest eq
        obtain ⟨perm, ready⟩ := picked eq
        exact .early perm ready (ih _ (hs ▸ shorter eq) _ rfl)
      · exact .wait (ih _ (by rw [← hs]; simp) _ rfl)

theorem scheduled_correct (ms : Moves X V) (unique : (ms.map Move.dst).Nodup)
    (s : X → V) : (schedule ms).run s = together s ms :=
  (scheduled ms).correct unique s

def Plan.evaluations : Plan X V → Nat
  | .done => 0
  | .early _ p | .wait _ p => p.evaluations + 1

def Plan.pending : Plan X V → Nat
  | .done => 0
  | .early _ p => p.pending
  | .wait _ p => p.pending + 1

omit [DecidableEq X] in
theorem Moved.cost {ms : Moves X V} {p : Plan X V} (ok : Moved ms p) :
    p.evaluations = ms.length ∧ p.pending ≤ ms.length := by
  induction ok with
  | done => exact ⟨rfl,Nat.le_refl _⟩
  | early perm _ _ ih =>
    rw [perm.length_eq, List.length_cons, Plan.evaluations, Plan.pending, ih.1]
    exact ⟨rfl,Nat.le_succ_of_le ih.2⟩
  | wait _ ih =>
    rw [List.length_cons, Plan.evaluations, Plan.pending, ih.1]
    exact ⟨rfl,Nat.succ_le_succ ih.2⟩

namespace Examples

def swap (i j : Nat) : Moves Nat Nat := [⟨i,.var j⟩,⟨j,.var i⟩]

theorem overlapping_lifetimes :
    (schedule (swap 0 1)).pending = 1 ∧
    (schedule (swap 0 1 ++ swap 2 3)).pending = 2 := by decide +kernel

/-- Starting with the first move of an exchange loses the old left operand. -/
theorem overwritten :
    let a : Move Nat Nat := ⟨0,.var 1⟩
    let b : Move Nat Nat := ⟨1,.var 0⟩
    ((Plan.early a (.early b .done)).run id).map (fun σ => σ 1) ≠
      (together id [a,b]).map (fun σ => σ 1) := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.EquationCompiler
