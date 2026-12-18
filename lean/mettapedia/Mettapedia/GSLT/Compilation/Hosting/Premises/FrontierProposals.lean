module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.BranchReplay

/-!
# Replay of an ordered search frontier

Each answer address is submitted in delivery order. The observer may
reject an address after seeing its entire history. Pending work and an
exhausted empty search are different outcomes. A fixed address can
always be observed at some breadth-first budget.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.BranchReplay

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search (Space Policy)
open CallReturn ReturnReplay

variable {Q V : Type} (S : Space Q V)

inductive Stop where
  | pending
  | exhausted
  deriving DecidableEq, Repr

variable [DecidableEq Q] [DecidableEq V]
  (order : Policy (List Nat × (V ⊕ Q))) (fuel : Nat) (q : Q)
  (permit : List Nat → Bool)

def scan (found : List (List Nat × V)) :=
  ordered (Reason := Stop) (reader S) #[] (fun _ _ => 1) q
    (fun ms => permit (ms.filterMap Move.entry?))
    (found.map fun (w,v) => .ok (record S v q w))

def inspect : Report Q V Nat Stop :=
  let frontier := S.search order fuel (.inr q)
  match scan S q permit frontier.found with
  | some report => report
  | none =>
    if frontier.pending.isEmpty then
      if frontier.found.isEmpty then .refused .exhausted else .withheld
    else .refused .pending

theorem scanned {xs : List (List Nat × V)} (seen : ∀ p ∈ xs, p ∈ S.Answers (.inr q)) :
    scan S q permit xs =
      (xs.find? (fun p => permit p.1)).map fun (w,v) =>
        let ms := record S v q w
        .checked v ms ms.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨w,v⟩ := p
    have answer : S.item (.inr q) w = some (.inl v) := seen _ List.mem_cons_self
    obtain ⟨address,ran⟩ := submitted S answer
    specialize ih fun _ h => seen _ (List.mem_cons_of_mem _ h)
    unfold scan ordered at ih ⊢
    simp only [List.map_cons,List.findSome?_cons,Function.comp_apply,publish,ran,address]
    cases hit : permit w <;> simp [hit,visible,ih]

theorem inspect_eq :
    let frontier := S.search order fuel (.inr q)
    inspect S order fuel q permit =
      match frontier.found.find? (fun p => permit p.1) with
      | some (w,v) =>
        let ms := record S v q w
        .checked v ms ms.length
      | none =>
        if frontier.pending.isEmpty then
          if frontier.found.isEmpty then .refused .exhausted else .withheld
        else .refused .pending := by
  unfold inspect
  have observed := scanned S q permit
    (xs := (S.search order fuel (.inr q)).found) (fun _ h => S.found_sound order h)
  dsimp only
  rw [observed]
  cases (S.search order fuel (.inr q)).found.find? (fun p => permit p.1) <;> rfl

theorem selected {v : V} {ms : List (Move Q V Nat)} {paid : Nat}
    (yes : inspect S order fuel q permit = .checked v ms paid) :
    let address := ms.filterMap Move.entry?
    (S.search order fuel (.inr q)).found.find? (fun p => permit p.1) = some (address,v) ∧
      (address,v) ∈ S.Answers (.inr q) ∧
      replay (reader S) #[] (fun _ _ => 1) ms ⟨.call q,[]⟩ =
        some (⟨.returned v,[]⟩,paid) := by
  rw [inspect_eq] at yes
  split at yes
  · rename_i w a hit
    cases yes
    have legal := S.found_sound order (List.mem_of_find?_eq_some hit)
    obtain ⟨address,checked⟩ := submitted S (S.mem_Answers.mp legal)
    dsimp only
    rw [address]
    exact ⟨hit,legal,checked []⟩
  · split at yes
    · split at yes <;> contradiction
    · contradiction

theorem exhaustion_iff :
    inspect S order fuel q permit = .refused .exhausted ↔
      (S.search order fuel (.inr q)).pending = [] ∧
      (S.search order fuel (.inr q)).found = [] := by
  rw [inspect_eq]
  generalize S.search order fuel (.inr q) = frontier
  cases h : frontier.found with
  | nil => simp
  | cons a xs =>
    cases (a :: xs).find? (fun p => permit p.1) <;> simp [ite_eq_iff]

theorem no_answer (ended : inspect S order fuel q permit = .refused .exhausted) :
    ¬ ∃ v, (program S).leastModel q v := by
  obtain ⟨finished,none⟩ := (exhaustion_iff ..).mp ended
  rintro ⟨v,h⟩
  obtain ⟨w,answer⟩ := (answers_iff ..).mp h
  have member := S.found_complete order finished (p := (w,v)) answer
  simp [none] at member

/-- Fairness is per address. There is no common bound on all witnesses. -/
theorem fair {w : List Nat} {v : V} (answer : (w,v) ∈ S.Answers (.inr q)) :
    ∃ n, inspect S .bfs n q (fun a => decide (a = w)) =
      .checked v (record S v q w) (record S v q w).length := by
  obtain ⟨n,found⟩ := S.bfs_complete answer
  refine ⟨n,?_⟩
  rw [inspect_eq]
  cases h : (S.search .bfs n (.inr q)).found.find? (fun p => decide (p.1 = w)) with
  | none => exact False.elim (List.find?_eq_none.mp h _ found (by simp))
  | some p =>
    obtain ⟨u,x⟩ := p
    have matched := List.find?_some h
    obtain rfl : u = w := of_decide_eq_true matched
    have same := S.found_sound .bfs (List.mem_of_find?_eq_some h)
    obtain rfl : x = v := Sum.inl.inj (Option.some.inj
      ((S.mem_Answers.mp same).symm.trans (S.mem_Answers.mp answer)))
    rfl

#print axioms selected
#print axioms no_answer
#print axioms fair

end Mettapedia.GSLT.Compilation.Hosting.Premises.BranchReplay
