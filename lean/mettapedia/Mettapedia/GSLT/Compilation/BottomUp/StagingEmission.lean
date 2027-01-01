module

public import Mettapedia.GSLT.Compilation.BottomUp.StagingCut

/-!
# Removing all and only the inlined bodies

The public entry points are a subset of a finite table. Only retained
roots are emitted. The indexed lookup defaults to no clauses elsewhere.
The proof of closure shows that no surviving public computation ever
consults this default, including under a continuation. A missing entry
or an unclassified dynamic target is outside the theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Staging

open AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}

theorem frontier_zero (edges : Q → List Q) (xs : List Q) (n : Nat)
    (h : frontier edges n xs = []) : frontier edges (n+1) xs = [] := by
  induction n generalizing xs with
  | zero => change xs = [] at h; subst xs; rfl
  | succ n ih => exact ih (xs.flatMap edges) h

variable [DecidableEq Q] (P : Equations Q V) (probe : Probe V)
    (bank : List Q) (publicKey : Q → Bool)

def emittedBodies : List (Q × Code Q V) :=
  (roots P probe bank publicKey).map fun i =>
    (i, expand P (policy P probe bank publicKey) bank.length i)

def installed : Equations Q V :=
  fun q => if q ∈ roots P probe bank publicKey then
    expand P (policy P probe bank publicKey) bank.length q else .empty

theorem emitted_keys :
    (emittedBodies P probe bank publicKey).map Prod.fst = roots P probe bank publicKey := by
  simp [emittedBodies,Function.comp_def]

theorem lookup (i : Q) :
    (((emittedBodies P probe bank publicKey).find? fun pair => pair.1 == i).map Prod.snd).getD
      .empty = installed P probe bank publicKey i := by
  unfold installed emittedBodies
  generalize roots P probe bank publicKey = rs
  induction rs with
  | nil => simp
  | cons h t ih =>
    by_cases same : h = i
    · subst h; simp
    · simpa [same, Ne.symm same] using ih

theorem output_size (distinct : bank.Nodup) :
    ((emittedBodies P probe bank publicKey).map (fun p => size probe p.2)).sum ≤
      weight (bodyCost P probe) bank := by
  rw [emittedBodies,List.map_map]
  exact size_bound P probe bank publicKey distinct _

theorem keep_closed (distinct : bank.Nodup)
    (covered : Covered P probe bank (policy P probe bank publicKey)) :
    ∀ q ∈ roots P probe bank publicKey,
      (expand P (policy P probe bank publicKey) bank.length q).Within
        fun j => j ∈ roots P probe bank publicKey := by
  refine lives P probe bank _ covered _ ?_ _ (fun _ hit => (List.mem_filter.mp hit).1) _
    (frontier_zero _ _ _ (Budget.exhaust _ (fits P probe bank publicKey distinct)))
  intro _ _ j hj retain
  exact List.mem_filter.mpr ⟨hj, by simpa [policy] using retain⟩

/-- An executable policy with both directions at every report, including
the interrupted beginnings of searches that can never finish. -/
theorem install_correct (distinct : bank.Nodup)
    (covered : Covered P probe bank (policy P probe bank publicKey))
    {q : Q} (lookup : q ∈ bank) (external : publicKey q = true) (o : Order) :
    (installed P probe bank publicKey).runs o q = P.runs o q := by
  have present : q ∈ roots P probe bank publicKey :=
    List.mem_filter.mpr ⟨lookup,by simp [single,external]⟩
  have same := Equations.replace_within (expand P (policy P probe bank publicKey) bank.length)
    (installed P probe bank publicKey) o _ (keep_closed P probe bank publicKey distinct covered)
    (fun i hi _ => by simp only [installed, hi, ↓reduceIte]) q present
  exact same.symm.trans (congrFun (correct P _ bank.length o) q)

/-- A compiler can record roots in the artifact. The test only inspects the
public bit and the incoming edge count in the original definition. -/
theorem retained (q : Q) :
    q ∈ roots P probe bank publicKey ↔
      q ∈ bank ∧ (publicKey q = true ∨
        (bank.flatMap (fun i => sites probe (P i))).count q ≠ 1) := by
  by_cases mem : q ∈ bank
  · cases h : publicKey q <;> simp [roots,single,mem,h]
  · simp [roots,mem]

end Mettapedia.GSLT.Compilation.BottomUp.Staging
