module

public import Mettapedia.Logic.LP.PropositionalConnectionCore

/-!
# Clausal tableaux with heterogeneous branch proofs

A branch extends a matrix by one consequence of a case. Each child
retains the original rows. Branches may use the independent connection
calculus or resolve clauses in their own context. Selection, scheduling
and search bounds are absent from this derivability relation.

The completeness argument needs only analytic splitting, the empty
clause and resolution of complementary units.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.LP.ClausalTableau

variable {α : Type*} [DecidableEq α]

inductive Closes : ConnCNF α → Prop where
  | empty {m} : [] ∈ m → Closes m
  | connection {m} (proof : ProofObj α) : checkProof m proof = true → Closes m
  | resolve {m} (x : Lit α) (a b c d : ConnClause α) :
      a ++ x :: b ∈ m → c ++ x.complement :: d ∈ m →
      Closes (m ++ [a ++ b ++ c ++ d]) → Closes m
  | split {m} (x y : Lit α) (xs : ConnClause α) : x :: y :: xs ∈ m →
      Closes (m ++ [[x]]) → Closes (m ++ [y :: xs]) → Closes m

omit [DecidableEq α] in
private theorem append_row {v : α → Bool} {m : ConnCNF α} {row : ConnClause α}
    (model : ConnSatisfies v m) (t : ∃ l ∈ row, l.eval v = true) :
    ConnSatisfies v (m ++ [row]) := by
  intro r mem
  rcases List.mem_append.mp mem with old | new
  · exact model _ old
  · obtain rfl := List.mem_singleton.mp new
    exact t

theorem sound {m : ConnCNF α} (d : Closes m) (v : α → Bool) : ¬ ConnSatisfies v m := by
  induction d with
  | empty h =>
    intro model
    obtain ⟨_,bad,_⟩ := model _ h
    cases bad
  | connection proof ok => exact checkProof_unsatisfiable _ proof ok v
  | resolve x a b c d left right _ ih =>
    intro model
    apply ih
    apply append_row model
    obtain ⟨l,hl,tl⟩ := model _ left
    obtain ⟨r,hr,tr⟩ := model _ right
    simp only [List.mem_append, List.mem_cons] at hl hr
    rcases hl with h | rfl | h
    · exact ⟨l,by simp [h],tl⟩
    · rcases hr with h | rfl | h
      · exact ⟨r,by simp [h],tr⟩
      · simp [tl] at tr
      · exact ⟨r,by simp [h],tr⟩
    · exact ⟨l,by simp [h],tl⟩
  | split x y xs selected _ _ left right =>
    intro model
    obtain ⟨l,hl,t⟩ := model _ selected
    rcases List.mem_cons.mp hl with rfl | tail
    · exact left (append_row model ⟨l,by simp,t⟩)
    · exact right (append_row model ⟨l,tail,t⟩)

omit [DecidableEq α] in
def Units (v : α → Bool) (m : ConnCNF α) : Prop :=
  ∀ x : Lit α, [x] ∈ m → x.eval v = true

private theorem close_units {m : ConnCNF α} (bad : ∀ v, ¬ Units v m) : Closes m := by
  classical
  by_contra openBranch
  apply bad (fun p => decide ([Lit.pos p] ∈ m))
  intro x mem
  cases x with
  | pos p => simp [Lit.eval, mem]
  | neg p =>
    have absent : [Lit.pos p] ∉ m := by
      intro hp
      exact openBranch (.resolve (.pos p) [] [] [] [] hp mem (.empty (by simp)))
    simp [Lit.eval, absent]

omit [DecidableEq α] in
private theorem older {v : α → Bool} {m : ConnCNF α} {r : ConnClause α}
    (h : Units v (m ++ [r])) : Units v m :=
  fun l mem => h l (List.mem_append_left _ mem)

/-- A finite agenda of rows need only cover the remaining non-unit
obligations. Rows already treated can be retained in the matrix. -/
theorem close_agenda (todo : ConnCNF α) {m : ConnCNF α}
    (present : todo ⊆ m)
    (bad : ∀ v, Units v m → ¬ ConnSatisfies v todo) : Closes m := by
  induction todo generalizing m with
  | nil => exact close_units fun v h => bad v h (by simp [ConnSatisfies])
  | cons row rest tail =>
    induction row generalizing m with
    | nil => exact .empty (present List.mem_cons_self)
    | cons x xs shorter =>
      have old : rest ⊆ m := fun _ h => present (List.mem_cons_of_mem _ h)
      have hd := present List.mem_cons_self
      cases xs with
      | nil =>
        apply tail old
        intro v units model
        apply bad v units
        intro r mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨x,by simp,units x hd⟩
        · exact model _ h
      | cons y ys =>
        refine .split x y ys hd (tail (fun _ h => List.mem_append_left _ (old h)) ?_)
          (shorter ?_ ?_)
        · intro v units model
          apply bad v (older units)
          intro r mem
          rcases List.mem_cons.mp mem with rfl | h
          · exact ⟨x,by simp,units x (by simp)⟩
          · exact model _ h
        · intro r mem
          rcases List.mem_cons.mp mem with rfl | h
          · simp
          · exact List.mem_append_left _ (old h)
        · intro v units model
          apply bad v (older units)
          intro r mem
          rcases List.mem_cons.mp mem with rfl | h
          · obtain ⟨l,hl,t⟩ := model _ List.mem_cons_self
            exact ⟨l,List.mem_cons_of_mem _ hl,t⟩
          · exact model _ (List.mem_cons_of_mem _ h)

theorem closes_iff (m : ConnCNF α) : Closes m ↔ ∀ v, ¬ ConnSatisfies v m :=
  ⟨sound, fun h => close_agenda m (fun _ mem => mem) (fun v _ => h v)⟩

end Mettapedia.Logic.LP.ClausalTableau
