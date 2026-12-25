module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFreeNoComputableModel
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE

/-!
# Rule systems on binary trees, executed

A `System` is a finite list of rewrite rules between tree patterns, applied at the root, with two
output trees. `System.next` performs one step by matching the patterns and rebuilding the right
side, and leaves every stuck tree unchanged; it is total on all trees, well formed or not. Binary
trees are coded by natural numbers, and `next`, its iterates and tree-shaped clocks are primitive
recursive in this coding (`primrec_next`, `primrec_exec`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

/-! ## Trees as natural numbers -/

/-- `leaf ↦ 0`, `pair a b ↦ ⟨a, b⟩ + 1`. -/
def treeCode : BTree → ℕ
  | .leaf => 0
  | .pair a b => Nat.pair (treeCode a) (treeCode b) + 1

def codeTree : ℕ → BTree
  | 0 => .leaf
  | n + 1 => .pair (codeTree n.unpair.1) (codeTree n.unpair.2)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.unpair_left_le n)
  · exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

theorem codeTree_treeCode : ∀ t : BTree, codeTree (treeCode t) = t
  | .leaf => by simp [treeCode, codeTree]
  | .pair a b => by
      simp [treeCode, codeTree, codeTree_treeCode a, codeTree_treeCode b]

theorem treeCode_codeTree (n : ℕ) : treeCode (codeTree n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [codeTree, treeCode]
    | succ n =>
      rw [codeTree, treeCode, ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le n)),
        ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le n)), Nat.pair_unpair]

/-- Binary trees and natural numbers. -/
def treeEquiv : BTree ≃ ℕ := ⟨treeCode, codeTree, codeTree_treeCode, treeCode_codeTree⟩

instance : Primcodable BTree := Primcodable.ofEquiv ℕ treeEquiv

theorem primrec_treeCode : Primrec treeCode := Primrec.of_equiv (e := treeEquiv)

theorem primrec_codeTree : Primrec codeTree := Primrec.of_equiv_symm (e := treeEquiv)

theorem primrec_of_code {α : Type} [Primcodable α] {f : α → BTree}
    (h : Primrec fun a => treeCode (f a)) : Primrec f :=
  (Primrec.of_equiv_iff treeEquiv).mp h

theorem primrec_pair : Primrec₂ BTree.pair :=
  primrec_of_code (Primrec.succ.comp (Primrec₂.natPair.comp
    (primrec_treeCode.comp Primrec.fst) (primrec_treeCode.comp Primrec.snd)))

/-- The left child; a leaf is its own left child. -/
def left : BTree → BTree
  | .leaf => .leaf
  | .pair a _ => a

/-- The right child; a leaf is its own right child. -/
def right : BTree → BTree
  | .leaf => .leaf
  | .pair _ b => b

theorem primrec_left : Primrec left := by
  apply primrec_of_code
  refine (Primrec.nat_casesOn primrec_treeCode (Primrec.const 0)
    ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂)).of_eq fun t => ?_
  cases t <;> simp [left, treeCode]

theorem primrec_right : Primrec right := by
  apply primrec_of_code
  refine (Primrec.nat_casesOn primrec_treeCode (Primrec.const 0)
    ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to₂)).of_eq fun t => ?_
  cases t <;> simp [right, treeCode]

/-- A structurally recursive function on trees is computable when its cases are. -/
theorem computable_treeRec {σ : Type} [Primcodable σ] {f : BTree → σ} {c : σ} {g : σ → σ → σ}
    (hg : Computable₂ g) (hleaf : f .leaf = c) (hpair : ∀ a b, f (.pair a b) = g (f a) (f b)) :
    Computable f := by
  let F : Unit → ℕ → σ := fun _ n => f (codeTree n)
  let look : List σ → ℕ → σ := fun L i => L[i]?.getD c
  have hlook : Computable₂ look :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const c)).to_comp
  have hF : Computable₂ F := by
    refine Computable.nat_strong_rec F
      (g := fun _ L => some (Nat.casesOn L.length c
        fun n => g (look L n.unpair.1) (look L n.unpair.2))) ?_ ?_
    · refine Computable.option_some.comp (Computable.nat_casesOn
        (Primrec.list_length.to_comp.comp Computable.snd) (Computable.const c) ?_)
      exact hg.comp
        (hlook.comp (Computable.snd.comp Computable.fst)
          (Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.snd)))
        (hlook.comp (Computable.snd.comp Computable.fst)
          (Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.snd)))
    · intro a n
      cases n with
      | zero => simp [F, codeTree, hleaf]
      | succ n =>
        have hl := Nat.lt_succ_of_le (Nat.unpair_left_le n)
        have hr := Nat.lt_succ_of_le (Nat.unpair_right_le n)
        simp only [List.length_map, List.length_range, F, look, List.getElem?_map,
          List.getElem?_range hl, List.getElem?_range hr, Option.map_some, Option.getD_some]
        rw [codeTree, hpair]
  exact ((hF.comp (Computable.const ()) primrec_treeCode.to_comp).of_eq fun t => by
    show f (codeTree (treeCode t)) = f t
    rw [codeTree_treeCode])

/-! ## Matching -/

/-- The subtree found at a position of the variable `n` in the pattern. -/
def read : BPat → BTree → ℕ → BTree
  | .var m, x, n => if n = m then x else .leaf
  | .leaf, _, _ => .leaf
  | .pair a b, x, n => if a.occurs n then read a (left x) n else read b (right x) n

theorem read_subst : ∀ (p : BPat) (θ : ℕ → BTree) (n : ℕ), p.occurs n = true →
    read p (p.subst θ) n = θ n
  | .var m, θ, n, h => by
      have : m = n := by simpa [BPat.occurs] using h
      subst this
      simp [read, BPat.subst]
  | .leaf, _, _, h => by simp [BPat.occurs] at h
  | .pair a b, θ, n, h => by
      by_cases ha : a.occurs n = true
      · simp [read, BPat.subst, left, ha, read_subst a θ n ha]
      · have hb : b.occurs n = true := by simpa [BPat.occurs, ha] using h
        simp [read, BPat.subst, right, ha, read_subst b θ n hb]

/-- A pattern matches `x` exactly when reading its variables and rebuilding returns `x`. Repeated
variables are compared, not assumed absent. -/
theorem matches_iff (p : BPat) (x : BTree) :
    p.subst (read p x) = x ↔ ∃ θ, p.subst θ = x := by
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨θ, rfl⟩
  exact BPat.subst_congr _ _ p fun n hn => read_subst p θ n hn

theorem primrec_read (p : BPat) (n : ℕ) : Primrec fun x => read p x n := by
  induction p with
  | var m =>
    by_cases h : n = m
    · exact (Primrec.id : Primrec (id : BTree → BTree)).of_eq fun x => by simp [read, h]
    · simpa [read, h] using (Primrec.const BTree.leaf : Primrec fun _ : BTree => BTree.leaf)
  | leaf => exact Primrec.const _
  | pair a b iha ihb =>
    by_cases h : a.occurs n = true
    · simpa [read, h] using iha.comp primrec_left
    · simpa [read, h] using ihb.comp primrec_right

theorem primrec_subst {α : Type} [Primcodable α] {θ : α → ℕ → BTree}
    (h : ∀ n, Primrec fun a => θ a n) (p : BPat) : Primrec fun a => p.subst (θ a) := by
  induction p with
  | var n => exact h n
  | leaf => exact Primrec.const _
  | pair a b iha ihb => exact primrec_pair.comp iha ihb

/-! ## Rule systems -/

/-- Root rewrite rules on trees, with two output trees. -/
structure System where
  rules : List (BPat × BPat)
  out0 : BTree
  out1 : BTree

namespace System

variable (S : System)

/-- One rule instance at the root. -/
def Step (x y : BTree) : Prop :=
  ∃ r ∈ S.rules, ∃ θ : ℕ → BTree, x = r.1.subst θ ∧ y = r.2.subst θ

/-- At most one successor; two distinct outputs without successors. -/
structure Deterministic : Prop where
  unique : ∀ {x y y' : BTree}, S.Step x y → S.Step x y' → y = y'
  final0 : ∀ y, ¬ S.Step S.out0 y
  final1 : ∀ y, ¬ S.Step S.out1 y
  ne : S.out0 ≠ S.out1

/-- Apply the first matching rule; a stuck tree is returned unchanged. -/
def fire : List (BPat × BPat) → BTree → BTree
  | [], x => x
  | r :: rs, x => if r.1.subst (read r.1 x) = x then r.2.subst (read r.1 x) else fire rs x

/-- The executable total transition. -/
def next : BTree → BTree := fire S.rules

theorem fire_spec : ∀ (rs : List (BPat × BPat)) (x : BTree),
    (∃ r ∈ rs, ∃ θ : ℕ → BTree, x = r.1.subst θ ∧ fire rs x = r.2.subst θ) ∨
      ((∀ r ∈ rs, ∀ θ : ℕ → BTree, x ≠ r.1.subst θ) ∧ fire rs x = x)
  | [], x => Or.inr ⟨by simp, rfl⟩
  | r :: rs, x => by
      by_cases h : r.1.subst (read r.1 x) = x
      · exact Or.inl ⟨r, List.mem_cons_self, read r.1 x, h.symm, by simp [fire, h]⟩
      · have hno : ∀ θ : ℕ → BTree, x ≠ r.1.subst θ := fun θ hθ =>
          h ((matches_iff r.1 x).mpr ⟨θ, hθ.symm⟩)
        rcases fire_spec rs x with ⟨r', hr', θ, h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨r', List.mem_cons_of_mem _ hr', θ, h1, by simp [fire, h, h2]⟩
        · refine Or.inr ⟨?_, by simp [fire, h, h2]⟩
          intro r' hr' θ
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact hno θ
          · exact h1 r' hr' θ

variable {S}

theorem Deterministic.next_of_step (h : S.Deterministic) {x y : BTree} (hs : S.Step x y) :
    S.next x = y := by
  rcases fire_spec S.rules x with ⟨r, hr, θ, h1, h2⟩ | ⟨h1, _⟩
  · exact h.unique ⟨r, hr, θ, h1, h2⟩ hs
  · obtain ⟨r, hr, θ, hx, _⟩ := hs
    exact absurd hx (h1 r hr θ)

theorem next_of_stuck {x : BTree} (hs : ∀ y, ¬ S.Step x y) : S.next x = x := by
  rcases fire_spec S.rules x with ⟨r, hr, θ, h1, h2⟩ | ⟨_, h2⟩
  · exact absurd ⟨r, hr, θ, h1, rfl⟩ (hs (r.2.subst θ))
  · exact h2

theorem step_or_stuck (x : BTree) : S.Step x (S.next x) ∨ ∀ y, ¬ S.Step x y := by
  rcases fire_spec S.rules x with ⟨r, hr, θ, h1, h2⟩ | ⟨h1, _⟩
  · exact Or.inl ⟨r, hr, θ, h1, h2⟩
  · exact Or.inr fun y ⟨r, hr, θ, hx, _⟩ => h1 r hr θ hx

variable (S)

/-- `y` appears on the executed run from `x`. -/
def Reach (x y : BTree) : Prop := ∃ n, S.next^[n] x = y

variable {S}

/-- The executed run follows rule instances. -/
theorem run_of_iterate (n : ℕ) (x : BTree) : ReflTransGen S.Step x (S.next^[n] x) := by
  induction n generalizing x with
  | zero => exact .refl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases step_or_stuck (S := S) x with h | h
    · exact .head h (ih _)
    · rw [next_of_stuck h]
      exact ih x

/-- For a tree without successors, being reached by execution and by rules is the same. -/
theorem Deterministic.reach_iff (h : S.Deterministic) {x y : BTree} :
    S.Reach x y ↔ ReflTransGen S.Step x y := by
  constructor
  · rintro ⟨n, rfl⟩
    exact run_of_iterate n x
  · intro hr
    induction hr using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hxy _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, h.next_of_step hxy, hn]⟩

theorem iterate_fixed {α : Type} {f : α → α} {x : α} (h : f x = x) (n : ℕ) : f^[n] x = x :=
  Function.iterate_fixed h n

/-- No run meets both outputs. -/
theorem Deterministic.not_both (h : S.Deterministic) {x : BTree} (h0 : S.Reach x S.out0)
    (h1 : S.Reach x S.out1) : False := by
  obtain ⟨n, hn⟩ := h0
  obtain ⟨m, hm⟩ := h1
  have e0 : S.next^[m + n] x = S.out0 := by
    rw [Function.iterate_add_apply, hn, iterate_fixed (next_of_stuck h.final0)]
  have e1 : S.next^[n + m] x = S.out1 := by
    rw [Function.iterate_add_apply, hm, iterate_fixed (next_of_stuck h.final1)]
  rw [Nat.add_comm] at e0
  exact h.ne (e0.symm.trans e1)

variable (S)

theorem primrec_fire (rs : List (BPat × BPat)) : Primrec (fire rs) := by
  induction rs with
  | nil => exact Primrec.id
  | cons r rs ih =>
    exact Primrec.ite (Primrec.eq.comp (primrec_subst (primrec_read r.1) r.1) Primrec.id)
      (primrec_subst (primrec_read r.1) r.2) ih

theorem primrec_next : Primrec S.next := primrec_fire S.rules

end System

/-! ## Clocks -/

/-- Every tree is a clock: its number of left descents. -/
def clockLen : BTree → ℕ
  | .leaf => 0
  | .pair t _ => clockLen t + 1

/-- The clock with `n` ticks. -/
def clockTree : ℕ → BTree
  | 0 => .leaf
  | n + 1 => .pair (clockTree n) .leaf

theorem clockLen_clockTree (n : ℕ) : clockLen (clockTree n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

theorem clockLen_le_code (t : BTree) : clockLen t ≤ treeCode t := by
  induction t with
  | leaf => exact Nat.le_refl 0
  | pair a b iha _ =>
    exact Nat.succ_le_succ (iha.trans (Nat.left_le_pair _ _))

theorem primrec_clockLen : Primrec clockLen := by
  let f : BTree × ℕ → BTree × ℕ := fun q => if q.1 = .leaf then q else (left q.1, q.2 + 1)
  have hf : Primrec f :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const _)) Primrec.id
      (Primrec.pair (primrec_left.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
  have key : ∀ (n : ℕ) (t : BTree) (k : ℕ), clockLen t ≤ n → f^[n] (t, k) = (.leaf, k + clockLen t) := by
    intro n
    induction n with
    | zero =>
      intro t k h
      cases t with
      | leaf => rfl
      | pair a b => simp [clockLen] at h
    | succ n ih =>
      intro t k h
      cases t with
      | leaf =>
        have hfix : f (.leaf, k) = (.leaf, k) := by simp [f]
        rw [System.iterate_fixed hfix]
        rfl
      | pair a b =>
        rw [Function.iterate_succ_apply,
          show f (.pair a b, k) = (a, k + 1) from by simp [f, left],
          ih a (k + 1) (Nat.le_of_succ_le_succ h)]
        simp only [clockLen, Prod.mk.injEq, true_and]
        omega
  exact (Primrec.snd.comp (Primrec.nat_iterate primrec_treeCode
    (Primrec.pair Primrec.id (Primrec.const 0)) (hf.comp Primrec.snd).to₂)).of_eq fun t => by
      show (f^[treeCode t] (t, 0)).2 = clockLen t
      rw [key _ t 0 (clockLen_le_code t), Nat.zero_add]

/-- Running for the time shown by a clock. -/
def System.exec (S : System) (t x : BTree) : BTree := S.next^[clockLen t] x

theorem System.primrec_exec (S : System) : Primrec₂ S.exec :=
  Primrec.nat_iterate (primrec_clockLen.comp Primrec.fst) Primrec.snd
    (S.primrec_next.comp Primrec.snd).to₂

#print axioms System.primrec_exec
#print axioms System.Deterministic.not_both

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
