module

public import Mettapedia.Languages.HOLLight.RuleModuleComponents
public import Mettapedia.Languages.OpenTheory.AxiomPolicy

/-! # Axiom support in binary HOL inferences

Native support arrays are sorted by declaration serial. When the merged
length equals the length of one operand the native kernel returns that
operand's existing handle. This proves when the shortcut preserves every
declaration, including those outside the standard axiom policy. -/

@[expose] public section

namespace Mettapedia.Languages.HOLLight.NativeAxiomUnion
open RuleModuleComponents
variable {D : Type*} [DecidableEq D]

def order (serial : D → Nat) (a b : D) : RuleModulePrimitives.Ord :=
  if a = b then .eq else if serial a < serial b then .lt else .gt

abbrev merged (serial : D → Nat) := termUnion (order serial)

theorem mem_merged (s : D → Nat) (x : D) (a b : List D) :
    x ∈ merged s a b ↔ x ∈ a ∨ x ∈ b := by
  match a,b with
  | [],bs => simp [merged,termUnion]
  | y::ys,[] => simp [merged,termUnion]
  | y::ys,z::zs =>
    rw [merged,termUnion_cons_cons]
    by_cases same : y = z
    · subst z
      simp only [order,↓reduceIte,termUnionK,List.mem_cons]
      rw [mem_merged s x ys zs]
      tauto
    · by_cases less : s y < s z
      · simp only [order,same,less,↓reduceIte,termUnionK,List.mem_cons]
        rw [mem_merged s x ys (z::zs)]; simp only [List.mem_cons]; tauto
      · simp only [order,same,less,↓reduceIte,termUnionK,List.mem_cons]
        rw [mem_merged s x (y::ys) zs]; simp only [List.mem_cons]; tauto
termination_by a.length+b.length

abbrev Sorted (s : D → Nat) (xs : List D) := xs.Pairwise (fun a b => s a < s b)

theorem sorted_merged (s : D → Nat) (inj : Function.Injective s) (a b : List D)
    (ha : Sorted s a) (hb : Sorted s b) : Sorted s (merged s a b) := by
  match a,b with
  | [],bs => simpa [merged,termUnion] using hb
  | y::ys,[] => simpa [merged,termUnion] using ha
  | y::ys,z::zs =>
    rw [merged,termUnion_cons_cons]
    obtain ⟨left,hl⟩ := List.pairwise_cons.mp ha
    obtain ⟨right,hr⟩ := List.pairwise_cons.mp hb
    by_cases same : y = z
    · subst z
      simp only [order,↓reduceIte,termUnionK]
      refine List.pairwise_cons.mpr ⟨?_,sorted_merged s inj ys zs hl hr⟩
      intro q m; rcases (mem_merged s q _ _).mp m with h | h
      · exact left q h
      · exact right q h
    · by_cases lt : s y < s z
      · simp only [order,same,lt,↓reduceIte,termUnionK]
        refine List.pairwise_cons.mpr ⟨?_,sorted_merged s inj ys (z::zs) hl hb⟩
        intro q m; rcases (mem_merged s q _ _).mp m with h | h
        · exact left q h
        · rcases List.mem_cons.mp h with rfl | hz
          · exact lt
          · exact lt.trans (right q hz)
      · have gt : s z < s y := lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun h => same (inj h.symm))
        simp only [order,same,lt,↓reduceIte,termUnionK]
        refine List.pairwise_cons.mpr ⟨?_,sorted_merged s inj (y::ys) zs ha hr⟩
        intro q m; rcases (mem_merged s q _ _).mp m with h | h
        · rcases List.mem_cons.mp h with rfl | hy
          · exact gt
          · exact gt.trans (left q hy)
        · exact right q h
termination_by a.length+b.length

/-- Selection of an existing dependency vector after the merge. -/
def reuse (a b out : List D) : List D :=
  if out.length = a.length then a else if out.length = b.length then b else out

/-- Equal pointers advance both source cursors. Every other iteration advances
one. Thus both original sequences occur in order, even for an unsorted input. -/
theorem sublists (s : D → Nat) (a b : List D) :
    a.Sublist (merged s a b) ∧ b.Sublist (merged s a b) := by
  match a,b with
  | [],bs => simp [merged,termUnion]
  | y::ys,[] => simp [merged,termUnion]
  | y::ys,z::zs =>
    rw [merged,termUnion_cons_cons]
    by_cases same : y = z
    · subst z
      simp only [order,↓reduceIte,termUnionK]
      obtain ⟨hl,hr⟩ := sublists s ys zs
      exact ⟨hl.cons_cons y,hr.cons_cons y⟩
    · by_cases less : s y < s z
      · simp only [order,same,less,↓reduceIte,termUnionK]
        obtain ⟨hl,hr⟩ := sublists s ys (z::zs)
        exact ⟨hl.cons_cons y,hr.cons y⟩
      · simp only [order,same,less,↓reduceIte,termUnionK]
        obtain ⟨hl,hr⟩ := sublists s (y::ys) zs
        exact ⟨hl.cons z,hr.cons_cons z⟩
termination_by a.length+b.length

theorem reuse_exact (s : D → Nat) (a b : List D) :
    reuse a b (setUnion (order s) a b) = merged s a b := by
  rw [setUnion_eq_termUnion]
  obtain ⟨hl,hr⟩ := sublists s a b
  unfold reuse
  split
  · rename_i h; exact hl.eq_of_length h.symm
  · split
    · rename_i h; exact hr.eq_of_length h.symm
    · rfl

theorem support_exact (s : D → Nat) (a b : List D) :
    (reuse a b (setUnion (order s) a b)).toFinset = a.toFinset ∪ b.toFinset := by
  rw [reuse_exact]; ext x; simp [mem_merged]

theorem standard_iff (s : D → Nat) (licensed : D → Prop) (a b : List D) :
    (∀ i ∈ reuse a b (setUnion (order s) a b), licensed i) ↔
      (∀ i ∈ a, licensed i) ∧ (∀ i ∈ b, licensed i) := by
  rw [reuse_exact]
  constructor
  · intro h; exact ⟨fun i m => h i ((mem_merged ..).mpr (.inl m)),
      fun i m => h i ((mem_merged ..).mpr (.inr m))⟩
  · rintro ⟨left,right⟩ i m
    exact ((mem_merged ..).mp m).elim (left i) (right i)

/-- The receiving theory licenses the actual sequents denoted by the
declaration identities; distinct declarations may denote the same sequent. -/
theorem policy_union (s : D → Nat) (claim : D → Mettapedia.Languages.OpenTheory.Sequent)
    (policy : Mettapedia.Languages.OpenTheory.AxiomPolicy) (a b : List D) :
    (∀ i ∈ reuse a b (setUnion (order s) a b), policy (claim i)) ↔
      (∀ i ∈ a, policy (claim i)) ∧ (∀ i ∈ b, policy (claim i)) :=
  standard_iff s (policy ∘ claim) a b

theorem subset_reuses : reuse [0,2] [2] (merged id [0,2] [2]) = [0,2] := by decide +kernel

/-- Different declarations with colliding serials can change the order of the
array. Each pointer is still retained in the support. -/
theorem collision_changes_order :
    merged (fun _ : Nat => 0) [1] [2] ≠ merged (fun _ : Nat => 0) [2] [1] := by decide +kernel

#print axioms support_exact
#print axioms standard_iff
end Mettapedia.Languages.HOLLight.NativeAxiomUnion
