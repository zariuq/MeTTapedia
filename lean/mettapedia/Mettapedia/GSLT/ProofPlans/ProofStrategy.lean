module

public import Mettapedia.GSLT.ProofPlans.ScopedProposals
public import Mettapedia.Machines.ReadOnlyQuery.RecursiveQuestions

/-!
# Strategies for finding checkable answers

An arbitrary tactic can propose candidates. A finite round tries them
first. If none works it can fall back to the scoped terms of that round.
The fallback is a reference search, with no bound on its eventual cost.
Its coverage condition concerns individual operations in the signature.

The observation preserved by a change of search order is existence of
an approved witness. The first witness, its cost in candidate checks and
the answer within a given budget need not be preserved.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.ProofPlans.ProofStrategy

open Mettapedia.OSLF.Binding
open ScopedProposals

variable {α : Type} (check : α → Bool)

/-- Checks spent and the first approved witness, if any. -/
def scan : List α → Nat × Option α
  | [] => (0,none)
  | p :: ps =>
    if check p then (1,some p)
    else let rest := scan ps
         (rest.1 + 1,rest.2)

theorem scan_sound {ps : List α} {p : α} (found : (scan check ps).2 = some p) :
    p ∈ ps ∧ check p = true := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    rw [scan] at found
    split at found
    · rename_i ok
      cases found
      exact ⟨List.mem_cons_self,ok⟩
    · exact ⟨List.mem_cons_of_mem _ (ih found).1,(ih found).2⟩

theorem hits (ps : List α) :
    (scan check ps).2.isSome = true ↔ ∃ p ∈ ps, check p = true := by
  induction ps with
  | nil => simp [scan]
  | cons p ps ih =>
    by_cases ok : check p = true <;> simp [scan,ok,ih]

theorem reorder {ps qs : List α} (same : ∀ p, p ∈ ps ↔ p ∈ qs) :
    (scan check ps).2.isSome = (scan check qs).2.isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [hits,hits]
  exact exists_congr fun p => and_congr_left' (same p)

def prefer (first : α → Bool) (ps : List α) : List α :=
  ps.filter first ++ ps.filter (fun x => !first x)

theorem preference (first : α → Bool) (ps : List α) :
    (scan check (prefer first ps)).2.isSome = (scan check ps).2.isSome := by
  apply reorder
  intro p
  cases h : first p <;> simp [prefer,h]

/-- Selection stops at the first successful phase. -/
theorem append (xs ys : List α) :
    scan check (xs ++ ys) =
      let a := scan check xs
      if a.2.isSome then a
      else ((scan check ys).1 + a.1,(scan check ys).2) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    by_cases ok : check x = true
    · simp [scan,ok]
    · simp [scan,ok,ih]
      split <;> simp [Nat.add_assoc]

section
variable {S : Signature} [DecidableEq S.Srt] {Γ : Ctx S} {s : S.Srt}
  (verify : Term S Γ s → Bool) (hints : Nat → List (Term S Γ s)) (ops : Nat → Heads S)

/-- A scoped tactic and a fallback share one final test. A successful
proposal avoids constructing the fallback. -/
def attempt (n : Nat) : Nat × Option (Term S Γ s) :=
  let a := scan verify (hints n)
  if a.2.isSome then a
  else
    let b := scan verify (terms (ops n) n Γ s)
    (b.1 + a.1,b.2)

theorem attempt_eq (n : Nat) :
    attempt verify hints ops n = scan verify (hints n ++ terms (ops n) n Γ s) :=
  (append ..).symm

theorem sound {n : Nat} {p : Term S Γ s}
    (found : (attempt verify hints ops n).2 = some p) : verify p = true := by
  rw [attempt_eq] at found
  exact (scan_sound verify found).2

theorem eventually_found (fair : Covers ops) {p : Term S Γ s} (ok : verify p = true) :
    ∃ n, ∀ m ≥ n, (attempt verify hints ops m).2.isSome = true := by
  obtain ⟨n,appears⟩ := eventually fair p
  refine ⟨n,fun m later => ?_⟩
  rw [attempt_eq,hits]
  exact ⟨p,List.mem_append_right _ (appears m later m later),ok⟩

theorem finds_iff (fair : Covers ops) :
    (∃ n, (attempt verify hints ops n).2.isSome = true) ↔ ∃ p, verify p = true := by
  constructor
  · rintro ⟨n,found⟩
    rw [attempt_eq,hits] at found
    obtain ⟨p,_,ok⟩ := found
    exact ⟨p,ok⟩
  · rintro ⟨p,ok⟩
    obtain ⟨n,enough⟩ := eventually_found verify hints ops fair ok
    exact ⟨n,enough n le_rfl⟩

theorem same_judgments (fair : Covers ops) (other : Nat → List (Term S Γ s))
    {more : Nat → Heads S} (also : Covers more) :
    (∃ n, (attempt verify hints ops n).2.isSome = true) ↔
      ∃ n, (attempt verify other more n).2.isSome = true :=
  (finds_iff verify hints ops fair).trans (finds_iff verify other more also).symm

end

section
open Mettapedia.Machines.ReadOnlyQuery
open Recursive

variable {K V Q : Type} [DecidableEq Q] (body : Q → Program (K ⊕ Q) V V)
    (keep : Reads K V → Bool) (decode : V → List α) (world : K → V)
    (cache : Store K V Q) (p : Program (K ⊕ Q) V V)

/-- A subquery can finish with an empty list. An exhausted evaluation
gives none, which is distinct from that completed reply. -/
def proposals (n : Nat) : Option (List α) :=
  (evaluate body keep world n p cache).1.map fun ans => decode ans.1

theorem stable {a : V} {rs : Reads K V} {qs : List Q}
    (answer : Gives body world p a rs qs) (right : Right body world cache) :
    ∃ n, ∀ m ≥ n, proposals body keep decode world cache p m = some (decode a) := by
  obtain ⟨_,_,run⟩ := answer.runs (keep := keep) right
  obtain ⟨n,enough⟩ := run.evaluate
  exact ⟨n,fun m h => by rw [proposals,enough m h]; rfl⟩

theorem reuse {a : V} {rs : Reads K V} {qs : List Q} {later : K → V}
    (answer : Gives body world p a rs qs) (same : Agrees later rs)
    (right : Right body later cache) :
    ∃ n, ∀ m ≥ n, proposals body keep decode later cache p m = some (decode a) :=
  stable body keep decode later cache p (answer.transport same) right

end

/-- Two tactics can return different proofs after different numbers
of checks. A single check does not suffice in the first ordering. -/
theorem budget_separates :
    let accepts := fun n : Nat => n != 0
    scan accepts [0,1,2] = (2,some 1) ∧
    scan accepts (prefer (· == 2) [0,1,2]) = (1,some 2) ∧
    scan accepts ([0,1,2].take 1) = (1,none) := by decide

end Mettapedia.GSLT.ProofPlans.ProofStrategy
