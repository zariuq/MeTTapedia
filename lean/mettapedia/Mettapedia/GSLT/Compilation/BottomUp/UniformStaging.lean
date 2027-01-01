module

public import Mettapedia.GSLT.Compilation.BottomUp.StagingEmission

/-!
# Staging bounds that hold at every binder opening

A single traversal of a higher-order equation describes that traversal
only. A graph may cover the destinations of every call and underestimate
how often they occur. Here a local certificate bounds both node count and
the multiset of marked occurrences, uniformly over all operands of every
continuation. Different openings can make independent choices.

The policy can safely leave a call opaque without putting its destination
in this size calculation. Retaining enough live definitions for execution
is still a separate obligation of the staging pass.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Staging

open AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}

/-- Choose the formal operand independently at each opened binder. -/
inductive Measured : Code Q V → Nat → Prop
  | empty : Measured .empty 1
  | value {v} : Measured (.quote v) 1
  | call {q} : Measured (.call q) 1
  | choice {a b n m} : Measured a n → Measured b m → Measured (.superpose a b) (1+n+m)
  | bound {x k n m} (v : V) : Measured x n → Measured (k v) m → Measured (.letE x k) (1+n+m)
  | one {x n} : Measured x n → Measured (.once x) (1+n)
  | all {x k n m} (vs : Multiset V) :
      Measured x n → Measured (k vs) m → Measured (.collapse x k) (1+n+m)

theorem measured (probe : Probe V) (x : Code Q V) : Measured x (size probe x) := by
  induction x with
  | empty => exact .empty
  | quote => exact .value
  | call => exact .call
  | superpose _ _ a b => exact .choice a b
  | letE _ _ a k => exact .bound probe.value a (k _)
  | once _ a => exact .one a
  | collapse _ _ a k => exact .all probe.bag a (k _)

/-- The list of slots is a multiset allowance. Two occurrences of the
same call in one continuation need two slots. Different continuations
may share the *allowance*, since each traversal opens one of them. -/
inductive Layout (mark : Q → Bool) : Code Q V → Nat → List Q → Prop
  | empty : Layout mark .empty 1 []
  | value {v} : Layout mark (.quote v) 1 []
  | keep {q} : mark q = false → Layout mark (.call q) 1 []
  | inline {q} : mark q = true → Layout mark (.call q) 1 [q]
  | choice {a b n m l r} : Layout mark a n l → Layout mark b m r →
      Layout mark (.superpose a b) (1+n+m) (l++r)
  | bound {x k n m l r} : Layout mark x n l → (∀ v, Layout mark (k v) m r) →
      Layout mark (.letE x k) (1+n+m) (l++r)
  | one {x n l} : Layout mark x n l → Layout mark (.once x) (1+n) l
  | all {x k n m l r} : Layout mark x n l → (∀ b, Layout mark (k b) m r) →
      Layout mark (.collapse x k) (1+n+m) (l++r)
  | allow {x n m l r} : Layout mark x n l → n ≤ m → l.Subperm r → Layout mark x m r

namespace Layout

variable {mark : Q → Bool} {x : Code Q V} {cap : Nat} {slots : List Q}

theorem original (shape : Layout mark x cap slots) {n : Nat} (obs : Measured x n) : n ≤ cap := by
  induction shape generalizing n with
  | empty | value | keep | inline => cases obs; exact le_rfl
  | one _ ih =>
    cases obs with
    | one h => exact Nat.add_le_add_left (ih h) _
  | choice _ _ a b =>
    cases obs with
    | choice h g => exact Nat.add_le_add (Nat.add_le_add_left (a h) _) (b g)
  | bound _ _ a k =>
    cases obs with
    | bound v h g => exact Nat.add_le_add (Nat.add_le_add_left (a h) _) (k v g)
  | all _ _ a k =>
    cases obs with
    | all vs h g => exact Nat.add_le_add (Nat.add_le_add_left (a h) _) (k vs g)
  | allow _ le _ ih => exact (ih obs).trans le

private theorem join_allowance (cost : Q → Nat) {a b c d : Nat} {xs ys : List Q}
    (l : a ≤ c + weight cost xs) (r : b ≤ d + weight cost ys) :
    1+a+b ≤ 1+c+d + weight cost (xs++ys) := by
  unfold weight at *
  rw [List.map_append,List.sum_append]
  omega

theorem replaced (shape : Layout mark x cap slots) (f : Q → Code Q V)
    (fixed : ∀ q, mark q = false → f q = .call q)
    (cost : Q → Nat) (pay : ∀ q ∈ slots, mark q = true → ∀ n, Measured (f q) n → n ≤ cost q)
    {n : Nat} (obs : Measured (x.subst f) n) :
    n ≤ cap + weight cost slots := by
  induction shape generalizing n with
  | empty | value =>
    rw [Code.subst] at obs
    cases obs
    exact le_rfl
  | @keep q h =>
    rw [Code.subst,fixed q h] at obs
    cases obs
    exact le_rfl
  | @inline q enabled =>
    rw [Code.subst] at obs
    simpa [weight] using (pay q List.mem_cons_self enabled n obs).trans (Nat.le_add_left _ 1)
  | one _ ih =>
    rw [Code.subst] at obs
    cases obs with
    | one h =>
      have bound := ih pay h
      omega
  | choice _ _ a b =>
    rw [Code.subst] at obs
    cases obs with
    | choice h g =>
      exact join_allowance cost (a (fun q m => pay q (List.mem_append_left _ m)) h)
        (b (fun q m => pay q (List.mem_append_right _ m)) g)
  | bound _ _ a k =>
    rw [Code.subst] at obs
    cases obs with
    | bound v h g =>
      exact join_allowance cost (a (fun q m => pay q (List.mem_append_left _ m)) h)
        (k v (fun q m => pay q (List.mem_append_right _ m)) g)
  | all _ _ a k =>
    rw [Code.subst] at obs
    cases obs with
    | all vs h g =>
      exact join_allowance cost (a (fun q m => pay q (List.mem_append_left _ m)) h)
        (k vs (fun q m => pay q (List.mem_append_right _ m)) g)
  | allow _ le sub ih =>
    exact (ih (fun q m => pay q (sub.subset m)) obs).trans
      (Nat.add_le_add le (weight_mono sub cost))

/-- Every single formal traversal uses a submultiset of the slots,
including repeated references to the same target. -/
theorem includes (shape : Layout mark x cap slots) (probe : Probe V) :
    ((sites probe x).filter mark).Subperm slots := by
  induction shape with
  | empty | value => exact .refl _
  | keep h | inline h => simp [sites,h]
  | one _ ih => exact ih
  | choice _ _ a b => rw [sites,List.filter_append]; exact a.append b
  | bound _ _ a b => rw [sites,List.filter_append]; exact a.append (b _)
  | all _ _ a b => rw [sites,List.filter_append]; exact a.append (b _)
  | allow _ _ sub ih => exact ih.trans sub

end Layout

variable (cost : Q → Nat) (edges : Q → List Q)

def ceiling : Nat → Q → Nat
  | 0 => cost
  | n+1 => fun q => cost q + weight (ceiling n) (edges q)

theorem ceiling_total (xs : List Q) (depth : Nat) :
    weight (ceiling cost edges depth) xs = weight cost (visits edges xs depth) := by
  induction depth generalizing xs with
  | zero => rfl
  | succ n ih =>
    have add (l : List Q) : weight (ceiling cost edges (n+1)) l =
        weight cost l + weight (fun x => weight (ceiling cost edges n) (edges x)) l := by
      induction l with
      | nil => rfl
      | cons x xs h =>
        simp only [weight,List.map_cons,List.sum_cons,ceiling] at h ⊢
        omega
    rw [add,weighted_children,ih,breadth]
    simp [weight]

variable {cost edges} {source : Equations Q V} {mark : Q → Q → Bool} {bank roots : List Q}

theorem uniform (fit : Budget edges roots bank)
    (shape : ∀ i ∈ bank, Layout (mark i) (source i) (cost i) (edges i))
    {i : Q} (inside : i ∈ bank) (depth : Nat) {n : Nat}
    (obs : Measured (expand source mark depth i) n) :
    n ≤ ceiling cost edges depth i := by
  induction depth generalizing i n with
  | zero => exact (shape i inside).original obs
  | succ depth ih =>
    rw [expand] at obs
    refine (shape i inside).replaced _ (fun j e => by simp [e]) _ ?_ obs
    intro j h selected k size
    have mem : j ∈ bank := fit.subset <| List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨i,inside,h⟩
    rw [ite_eq_left selected] at size
    exact ih mem size

/-- Each emitted body can make its own choices of formals.
Input allowances can differ from one key to the next. -/
theorem whole (fit : Budget edges roots bank)
    (shape : ∀ i ∈ bank, Layout (mark i) (source i) (cost i) (edges i))
    (depth : Nat) {sizes : List Nat}
    (obs : List.Forall₂ (fun i n => Measured (expand source mark depth i) n) roots sizes) :
    sizes.sum ≤ weight cost bank := by
  have bound : sizes.sum ≤ weight (ceiling cost edges depth) roots := by
    have rootIn : roots ⊆ bank := (fit.bounds 0).subset
    suffices ∀ qs ms, qs ⊆ bank →
        List.Forall₂ (fun q n => Measured (expand source mark depth q) n) qs ms →
          ms.sum ≤ weight (ceiling cost edges depth) qs from this _ _ rootIn obs
    intro qs ms sub all
    induction all with
    | nil => exact le_rfl
    | @cons i n xs ns head tail ih =>
      change n + ns.sum ≤ ceiling cost edges depth i + weight (ceiling cost edges depth) xs
      exact Nat.add_le_add (uniform fit shape (i := i) (sub List.mem_cons_self) depth head)
        (ih fun _ h => sub (List.mem_cons_of_mem _ h))
  rw [ceiling_total] at bound
  exact bound.trans (weight_mono (fit.bounds depth) cost)

/-- Joint operational and cost result for the emitted public entries
of the single-use policy. Coverage alone gives only the first conjunct.
The second explicitly checks all occurrences under the binders. -/
theorem installed_uniform [DecidableEq Q] (probe : Probe V) (publicKey : Q → Bool)
    (unique : bank.Nodup)
    (closed : Covered source probe bank (policy source probe bank publicKey))
    (budgeted : Budget edges (Staging.roots source probe bank publicKey) bank)
    (shape : ∀ i ∈ bank,
      Layout (policy source probe bank publicKey i) (source i) (cost i) (edges i)) :
    (∀ q ∈ bank, publicKey q = true → ∀ o,
      (installed source probe bank publicKey).runs o q = source.runs o q) ∧
    ∀ sizes, List.Forall₂ (fun row n => Measured row.2 n)
       (emittedBodies source probe bank publicKey) sizes →
      sizes.sum ≤ weight cost bank := by
  refine ⟨fun _ h k o => install_correct _ _ _ _ unique closed h k o,?_⟩
  intro sizes obs
  apply whole budgeted shape bank.length
  rw [emittedBodies,List.forall₂_map_left_iff] at obs
  exact obs

end Mettapedia.GSLT.Compilation.BottomUp.Staging
