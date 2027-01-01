module

public import Mettapedia.Machines.Places.ResolutionStamps

/-!
# Stopping at a resolved subtree

The walker charges a visit even for a table hit. A miss may descend
through any number of binders. A hit is relative to that placement.
The cost statements count visits, assuming identity and stamp checks
can be made without descending into the value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ResolvedValues

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {H : Type}

abbrev Table (H : Type) := Store H → Term H → Bool

mutual
  def walk (hit : Table H) (σ : Store H) : Term H → Term H × Nat
    | .idx i => (σ i, 1)
    | .node h fs =>
      if hit σ (.node h fs) then (.node h fs, 1)
      else
        let r := fields hit σ fs
        (.node h r.1, r.2 + 1)

  def fields (hit : Table H) (σ : Store H) : Fields H → Fields H × Nat
    | .nil => (.nil, 0)
    | .cons n body rest =>
      let child := walk hit (underBinders n σ) body
      let more := fields hit σ rest
      (.cons n child.1 more.1, child.2 + more.2)
end

variable {hit : Table H}

def Sound (hit : Table H) := ∀ σ t, hit σ t → Fixed σ t

mutual
  theorem walk_exact (ok : Sound hit) (σ : Store H) (v : Term H) :
      (walk hit σ v).1 = Term.substituteMany σ v := by
    cases v with
    | idx => simp [walk]
    | node h fs =>
      rw [walk]
      split
      · rename_i h
        exact (ok _ _ h).symm
      · simp only [fields_exact ok,substitute_node]

  theorem fields_exact (ok : Sound hit) (σ : Store H) (fs : Fields H) :
      (fields hit σ fs).1 = substituteFields σ fs := by
    cases fs with
    | nil => rfl
    | cons n t ts =>
      simp only [fields,walk_exact ok,fields_exact ok,substitute_fields_cons]
end

/-- A table can contain entries produced at many saved versions. -/
def From (h : History H) (hit : Table H) :=
  ∀ σ v, hit σ v → ∃ s ∈ h.seen, ∃ t ∈ h.seen,
    s.stamp = t.stamp ∧ Visible s.view v ∧ Visible t.view v ∧
    Fixed s.view.store v ∧ σ = t.view.store

theorem Runs.walk {σ : Store H} {size : Nat} {es : List (Edit H)} {h : History H}
    (run : Runs (start σ size) es h) (uses : From h hit) (τ : Store H) (t : Term H) :
    (walk hit τ t).1 = Term.substituteMany τ t := by
  refine walk_exact (fun s v seen => ?_) τ t
  obtain ⟨a,ha,b,hb,same,left,right,fixed,rfl⟩ := uses s v seen
  exact run.hit ha hb same left right fixed 1

namespace Growing

/-- One unknown shared by a growing list. -/
def cells (i : Nat) : Nat → Term Nat
  | 0 => .node 0 .nil
  | k+1 => .node 1 (.cons 0 (.idx i) (.cons 0 (cells i k) .nil))

def miss : Table Nat := fun _ _ => false

theorem full (σ : Store Nat) (i n : Nat) : (walk miss σ (cells i n)).2 = 2*n+1 := by
  induction n generalizing σ with
  | zero => rfl
  | succ k ih =>
    simp only [cells,walk,miss,Bool.false_eq_true,↓reduceIte,fields,ih]
    omega

theorem fixed {σ : Store Nat} {i : Nat} (free : σ i = .idx i) (n : Nat) :
    Fixed σ (cells i n) := by
  unfold Fixed
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [cells,substitute_node,substitute_fields_cons,underBinders_zero,
      Term.substituteMany_idx,free,ih,substitute_fields_nil]

theorem shared (hit : Table Nat) (σ : Store Nat) (i n : Nat)
    (new : hit σ (cells i (n+1)) = false) (old : hit σ (cells i n)) :
    (walk hit σ (cells i (n+1))).2 = 3 := by
  have one : (walk hit σ (cells i n)).2 = 1 := by
    cases n <;> simp only [cells] at old ⊢ <;> rw [walk,ite_eq_left old]
  rw [cells] at new
  rw [cells,walk,ite_eq_right (Bool.eq_false_iff.mp new)]
  simp only [fields,walk,underBinders_zero,one]

def build (log : Nat → Table Nat) (σ : Store Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => build log σ i n + (walk (log n) σ (cells i (n+1))).2

theorem prices (log : Nat → Table Nat) (σ : Store Nat) (i : Nat)
    (new : ∀ n, log n σ (cells i (n+1)) = false)
    (old : ∀ n, log n σ (cells i n)) (n : Nat) :
    build (fun _ => miss) σ i n = n * (n+2) ∧ build log σ i n = 3*n := by
  induction n with
  | zero => simp [build]
  | succ k ih =>
    rw [build,build,full,shared _ _ _ _ (new k) (old k),ih.1,ih.2]
    simp only [Nat.succ_mul,Nat.mul_succ]
    omega

end Growing

end Mettapedia.Machines.Places.ResolvedValues
