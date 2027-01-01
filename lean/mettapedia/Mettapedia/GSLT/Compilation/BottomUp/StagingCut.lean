module

public import Mettapedia.GSLT.Compilation.BottomUp.StagingCost
public import Mettapedia.GSLT.Compilation.AnswerSearch.Regions

/-!
# Single-use inlining with named shared bodies

For a finite set of static keys, keep every public key and every other
key with incoming multiplicity different from one. The remaining bodies
can be inlined. A cycle that can be reached from the emitted roots must
already contain a cut. A disconnected cycle need not be traversed.

The proof of dead body removal needs coverage of *all* binder replies.
The probe used to measure a syntactic traversal does not by itself prove
this coverage. A dynamic target can instead be marked as a public call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Staging

open AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}

section Depth

variable (edges : Q → List Q)

/-- The next frontier still contains each separate unexpanded site. -/
def frontier : Nat → List Q → List Q
  | 0, xs => xs
  | n+1, xs => frontier n (xs.flatMap edges)

theorem visits_succ (n : Nat) (xs : List Q) :
    visits edges xs (n+1) = visits edges xs n ++ frontier edges (n+1) xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [breadth,ih,breadth edges xs n,List.append_assoc]
    rfl

theorem frontier_bound (n : Nat) (xs : List Q) (h : frontier edges n xs ≠ []) :
    n < (visits edges xs n).length := by
  induction n generalizing xs with
  | zero => exact List.length_pos_iff.mpr h
  | succ n ih =>
    have pos : 0 < xs.length := by
      apply List.length_pos_iff.mpr
      rintro rfl
      have empty (m : Nat) : frontier edges m [] = [] := by
        induction m with
        | zero => rfl
        | succ _ e => exact e
      exact h (empty _)
    have tail := ih (xs.flatMap edges) h
    rw [breadth,List.length_append]
    omega

theorem Budget.exhaust {roots bank : List Q} (h : Budget edges roots bank) :
    frontier edges bank.length roots = [] := by
  by_contra later
  exact Nat.not_lt_of_le (h.bounds _).length_le (frontier_bound edges _ _ later)

end Depth

variable (P : Equations Q V) (probe : Probe V) (bank : List Q) (publicKey : Q → Bool)

section Policy

variable [DecidableEq Q]

/-- A key mentioned by two sites in the *same* body is also shared. -/
def single (q : Q) : Bool :=
  decide (q ∈ bank) && !publicKey q &&
    ((bank.flatMap (fun i => sites probe (P i))).count q == 1)

def roots := bank.filter (fun q => !single P probe bank publicKey q)

def policy (_ : Q) := single P probe bank publicKey

private theorem filter_count (xs : List Q) (f : Q → Bool) (q : Q) :
    (xs.filter f).count q = if f q then xs.count q else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x = q
    · subst x; cases h : f q <;> simp [h,ih]
    · cases h : f x <;> simp [h,ih,eq]

private theorem marked :
    bank.flatMap (next P (policy P probe bank publicKey) probe) =
      (bank.flatMap (fun i => sites probe (P i))).filter (single P probe bank publicKey) := by
  change bank.flatMap (fun i => (sites probe (P i)).filter (single P probe bank publicKey)) = _
  generalize single P probe bank publicKey = f
  induction bank with
  | nil => rfl
  | cons i xs ih => simp only [List.flatMap_cons,List.filter_append,ih]

theorem fits (distinct : bank.Nodup) :
    Budget (next P (policy P probe bank publicKey) probe)
      (roots P probe bank publicKey) bank := by
  rw [per_key,marked]
  intro q
  rw [roots,filter_count,filter_count]
  cases h : single P probe bank publicKey q with
  | false => simp
  | true =>
    have e := h
    simp only [single,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    simp [e.2,List.nodup_iff_count_eq_one.mp distinct q e.1.1]

theorem size_bound (distinct : bank.Nodup) (n : Nat) :
    weight (bodyCost (expand P (policy P probe bank publicKey) n) probe)
        (roots P probe bank publicKey) ≤ weight (bodyCost P probe) bank := by
  obtain ⟨le,upper⟩ := linear _ _ _ _ (fits P probe bank publicKey distinct) n
  exact le.trans upper

end Policy

section Liveness

/-- Every dynamic call must either be retained or be covered by the
syntactic probe. Reachable public targets do not have to be statically
enumerated at *each* binder. All keys still belong to the finite table. -/
def Covered (openEdge : Q → Q → Bool) := ∀ i ∈ bank, (P i).Within
  fun q => (openEdge i q = true → q ∈ sites probe (P i)) ∧ q ∈ bank

theorem subst_within {src dst : Q → Prop} {x : Code Q V} {f : Q → Code Q V}
    (a : x.Within src) (b : ∀ q, src q → (f q).Within dst) : (x.subst f).Within dst := by
  induction x with
  | empty | quote => trivial
  | call q => exact b q a
  | superpose _ _ l r => exact ⟨l a.1,r a.2⟩
  | letE _ _ x k | collapse _ _ x k => exact ⟨x a.1,fun v => k v (a.2 v)⟩
  | once _ x => exact x a

theorem lives (openEdge : Q → Q → Bool) (safe : Covered P probe bank openEdge)
    (keep : Q → Prop) (left : ∀ i ∈ bank, ∀ j ∈ bank, openEdge i j = false → keep j)
    (xs : List Q) (sub : xs ⊆ bank) (n : Nat)
    (closed : frontier (next P openEdge probe) (n+1) xs = []) :
    ∀ q ∈ xs, (expand P openEdge n q).Within keep := by
  induction n generalizing xs with
  | zero =>
    intro i hi
    have no : ∀ j, (openEdge i j = true → j ∈ sites probe (P i)) → openEdge i j = false := by
      intro j hj
      cases h : openEdge i j with
      | false => rfl
      | true =>
        have bad : j ∈ xs.flatMap (next P openEdge probe) :=
          List.mem_flatMap.mpr ⟨i,hi,List.mem_filter.mpr ⟨hj h,h⟩⟩
        change xs.flatMap (next P openEdge probe) = [] at closed
        rw [closed] at bad
        cases bad
    have same : ∀ j, (openEdge i j = true → j ∈ sites probe (P i)) ∧ j ∈ bank → keep j :=
      fun j hj => left i (sub hi) j hj.2 (no j hj.1)
    have mono {e : Code Q V} (h : e.Within fun j => (openEdge i j = true → j ∈ sites probe (P i)) ∧ j ∈ bank) :
        e.Within keep := by
      induction e with
      | empty | quote => trivial
      | call j => exact same j h
      | superpose _ _ l r => exact ⟨l h.1,r h.2⟩
      | letE _ _ x k | collapse _ _ x k => exact ⟨x h.1,fun v => k v (h.2 v)⟩
      | once _ x => exact x h
    exact mono (safe i (sub hi))
  | succ n ih =>
    let ys := xs.flatMap (next P openEdge probe)
    have inside : ∀ i ∈ bank, ∀ j ∈ sites probe (P i), j ∈ bank := by
      intro i hi j hj
      have all {e : Code Q V} (h : e.Within fun k => (openEdge i k = true → k ∈ sites probe (P i)) ∧ k ∈ bank)
          (hit : j ∈ sites probe e) : j ∈ bank := by
        induction e with
        | empty | quote => cases hit
        | call k =>
          obtain rfl : j = k := List.mem_singleton.mp hit
          exact h.2
        | superpose _ _ l r =>
          exact (List.mem_append.mp hit).elim (l h.1) (r h.2)
        | letE _ _ x k => exact (List.mem_append.mp hit).elim (x h.1) (k _ (h.2 _))
        | collapse _ _ x k => exact (List.mem_append.mp hit).elim (x h.1) (k _ (h.2 _))
        | once _ x => exact x h hit
      exact all (safe _ hi) hj
    have sub' : ys ⊆ bank := by
      intro j hj
      obtain ⟨i,hi,inRow⟩ := List.mem_flatMap.mp hj
      exact inside i (sub hi) j (List.mem_filter.mp inRow).1
    have recurse := ih ys sub' closed
    intro i hi
    rw [expand]
    refine subst_within (safe i (sub hi)) ?_
    intro j hj
    split
    · rename_i yes
      exact recurse j (List.mem_flatMap.mpr ⟨i,hi,List.mem_filter.mpr ⟨hj.1 yes,yes⟩⟩)
    · rename_i no
      exact left i (sub hi) j hj.2 (Bool.eq_false_iff.mpr no)

end Liveness

end Mettapedia.GSLT.Compilation.BottomUp.Staging
