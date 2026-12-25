module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedSaturation

/-!
# Computable models that no method finds

`restart S t` runs the system `S` with a time limit. When the time is up it starts again from the
fixed tree `t`, with one step more than before. So every run either ends before the first restart or
is decided by the run of `S` from `t`, and the output classes of `restart S t` are separated by a
computable set, whatever `t` is (`restart_separable`). Which set works depends on the output reached
from `t`.

Hence each clocked theory of `restart machine t` has a computable model, and its final clause set is
saturated like the others. These problems differ in one closed term only. Nevertheless

* no computable function gives, for every `t`, the truth value of one closed atom `sep` in some model
  (`no_uniform_answer`);
* take any format of model descriptions such that a program can check whether a description, with the
  evidence that comes with it, gives a model of the problem, and can evaluate that atom in it. Then one
  of these problems has no accepted description (`no_complete_format`).

Finite tables are such a format. So are convergent rewrite systems that come with a checkable proof of
termination and of the clauses.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

/-! ## Patterns with room for three more variables -/

/-- Every variable moved up by three. -/
def shift : BPat → BPat
  | .var n => .var (n + 3)
  | .leaf => .leaf
  | .pair a b => .pair (shift a) (shift b)

theorem shift_subst (θ : ℕ → BTree) : ∀ p : BPat, (shift p).subst θ = p.subst fun n => θ (n + 3)
  | .var _ => rfl
  | .leaf => rfl
  | .pair a b => by simp only [shift, BPat.subst, shift_subst θ a, shift_subst θ b]

theorem shift_clash : ∀ p q : BPat, (shift p).clash (shift q) = p.clash q
  | .pair a b, .pair c d => by simp only [shift, BPat.clash, shift_clash a c, shift_clash b d]
  | .leaf, .pair _ _ | .pair _ _, .leaf | .leaf, .leaf | .leaf, .var _ | .pair _ _, .var _ => rfl
  | .var _, _ => by simp only [shift, BPat.clash]

theorem shift_clash_tree : ∀ (p : BPat) (t : BTree), (shift p).clash (.ofTree t) = p.clash (.ofTree t)
  | .pair a b, .pair c d => by
      simp only [shift, BPat.ofTree, BPat.clash, shift_clash_tree a c, shift_clash_tree b d]
  | .leaf, .pair _ _ | .pair _ _, .leaf | .leaf, .leaf => rfl
  | .var _, _ => by simp only [shift, BPat.clash]

theorem clash_comm : ∀ p q : BPat, p.clash q = q.clash p
  | .pair a b, .pair c d => by simp only [BPat.clash, clash_comm a c, clash_comm b d]
  | .leaf, .pair _ _ | .pair _ _, .leaf | .leaf, .leaf | .leaf, .var _ | .pair _ _, .var _
  | .var _, .leaf | .var _, .pair _ _ | .var _, .var _ => rfl

theorem clash_trees : ∀ {s t : BTree}, s ≠ t → (BPat.ofTree s).clash (.ofTree t) = true
  | .leaf, .leaf, h => absurd rfl h
  | .leaf, .pair _ _, _ | .pair _ _, .leaf, _ => rfl
  | .pair a b, .pair c d, h => by
      simp only [BPat.ofTree, BPat.clash, Bool.or_eq_true]
      by_cases hac : a = c
      · exact Or.inr (clash_trees fun hbd => h (by rw [hac, hbd]))
      · exact Or.inl (clash_trees hac)

theorem occurs_tree (n : ℕ) : ∀ t : BTree, (BPat.ofTree t).occurs n = false
  | .leaf => rfl
  | .pair a b => by simp only [BPat.ofTree, BPat.occurs, occurs_tree n a, occurs_tree n b, Bool.or_false]

theorem varsLt_tree (M : ℕ) : ∀ t : BTree, (BPat.ofTree t).varsLt M = true
  | .leaf => rfl
  | .pair a b => by simp only [BPat.ofTree, BPat.varsLt, varsLt_tree M a, varsLt_tree M b, Bool.and_true]

theorem varsLt_shift {M : ℕ} : ∀ p : BPat, (shift p).varsLt (M + 3) = p.varsLt M
  | .var n => by simp [shift, BPat.varsLt]
  | .leaf => rfl
  | .pair a b => by simp only [shift, BPat.varsLt, varsLt_shift a, varsLt_shift b]

theorem occurs_shift (n : ℕ) : ∀ p : BPat, (shift p).occurs (n + 3) = p.occurs n
  | .var m => by simp [shift, BPat.occurs]
  | .leaf => rfl
  | .pair a b => by simp only [shift, BPat.occurs, occurs_shift n a, occurs_shift n b]

theorem occurs_shift_lt {n : ℕ} (hn : n < 3) : ∀ p : BPat, (shift p).occurs n = false
  | .var m => by simp only [shift, BPat.occurs, beq_eq_false_iff_ne]; omega
  | .leaf => rfl
  | .pair a b => by simp only [shift, BPat.occurs, occurs_shift_lt hn a, occurs_shift_lt hn b, Bool.or_false]

/-! ## The system with restarts -/

/-- `pair a (pair k K)` stands for the tree `a` with as many steps left as `k` has right descents.
At a leaf the next run starts from `t`, one step longer than `K`. -/
def restart (S : System) (t : BTree) : System where
  rules := S.rules.map (fun r => (.pair (shift r.1) (.pair (.pair (.var 0) (.var 1)) (.var 2)),
      .pair (shift r.2) (.pair (.var 1) (.var 2)))) ++
    [(.pair (.var 0) (.pair .leaf (.var 1)),
        .pair (.ofTree t) (.pair (.pair .leaf (.var 1)) (.pair .leaf (.var 1)))),
      (.pair (.ofTree S.out0) (.pair (.pair (.var 0) (.var 1)) (.var 2)), .pair .leaf .leaf),
      (.pair (.ofTree S.out1) (.pair (.pair (.var 0) (.var 1)) (.var 2)), .pair (.pair .leaf .leaf) .leaf)]
  out0 := .pair .leaf .leaf
  out1 := .pair (.pair .leaf .leaf) .leaf

/-- The tree from which the run of `S` from `t` is asked for. -/
def start (t : BTree) : BTree := .pair t (.pair .leaf .leaf)

theorem restart_check {S : System} {M : ℕ} (h : S.check M = true) (t : BTree) :
    (restart S t).check (M + 3) = true := by
  simp only [System.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  obtain ⟨⟨⟨hvars, hclash⟩, hout⟩, hne⟩ := h
  have mem : ∀ r ∈ (restart S t).rules, (∃ r₀ ∈ S.rules,
      r = (.pair (shift r₀.1) (.pair (.pair (.var 0) (.var 1)) (.var 2)),
        .pair (shift r₀.2) (.pair (.var 1) (.var 2)))) ∨
      r = (.pair (.var 0) (.pair .leaf (.var 1)),
        .pair (.ofTree t) (.pair (.pair .leaf (.var 1)) (.pair .leaf (.var 1)))) ∨
      r = (.pair (.ofTree S.out0) (.pair (.pair (.var 0) (.var 1)) (.var 2)), .pair .leaf .leaf) ∨
      r = (.pair (.ofTree S.out1) (.pair (.pair (.var 0) (.var 1)) (.var 2)),
        .pair (.pair .leaf .leaf) .leaf) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
      exact Or.inl ⟨r₀, h₀, rfl⟩
    · simpa only [List.mem_cons, List.not_mem_nil, or_false] using Or.inr hr
  refine ⟨⟨⟨fun r hr => ?_, fun r hr r' hr' => ?_⟩, fun r hr => ?_⟩, by simp [restart]⟩
  · rcases mem r hr with ⟨r₀, h₀, rfl⟩ | rfl | rfl | rfl
    · refine ⟨by simp [BPat.varsLt, varsLt_shift, (hvars r₀ h₀).1], fun x _ => ?_⟩
      rcases Nat.lt_or_ge x 3 with hx | hx
      · simp only [BPat.occurs, occurs_shift_lt hx]
        interval_cases x <;> simp
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hx
        rcases Bool.eq_false_or_eq_true (r₀.2.occurs n) with ho | ho
        · refine Or.inr ?_
          rcases (hvars r₀ h₀).2 n (BPat.occurs_lt _ (hvars r₀ h₀).1 n ho) with h | h
          · rw [ho] at h; exact absurd h (by decide)
          · simp [BPat.occurs, occurs_shift, h]
        · exact Or.inl (by simp [BPat.occurs, occurs_shift, ho])
    · refine ⟨by simp [BPat.varsLt, varsLt_tree], fun x _ => ?_⟩
      simp only [BPat.occurs, occurs_tree]
      by_cases hx : (1 == x) = true <;> simp [hx]
    · exact ⟨by simp [BPat.varsLt], fun x _ => Or.inl (by simp [BPat.occurs])⟩
    · exact ⟨by simp [BPat.varsLt], fun x _ => Or.inl (by simp [BPat.occurs])⟩
  · rcases mem r hr with ⟨r₀, h₀, rfl⟩ | rfl | rfl | rfl <;>
      rcases mem r' hr' with ⟨r₁, h₁, rfl⟩ | rfl | rfl | rfl
    · rcases hclash r₀ h₀ r₁ h₁ with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (by simp [BPat.clash, shift_clash, hc])
    all_goals first
      | exact Or.inl rfl
      | (refine Or.inr ?_
         simp [BPat.clash, shift_clash_tree, (hout r₀ h₀).1, (hout r₀ h₀).2])
      | (refine Or.inr ?_
         simp [BPat.clash, clash_comm _ (shift _), shift_clash_tree, (hout r₁ h₁).1, (hout r₁ h₁).2])
      | (refine Or.inr ?_; simp [BPat.clash, clash_trees hne, clash_trees (Ne.symm hne)])
  · rcases mem r hr with ⟨r₀, h₀, rfl⟩ | rfl | rfl | rfl <;>
      simp [restart, BPat.ofTree, BPat.clash]

/-! ## One step -/

section Runs

variable {S : System} {t : BTree}

theorem restart_step {a b : BTree} (h : S.Step a b) (x k K : BTree) :
    (restart S t).Step (.pair a (.pair (.pair x k) K)) (.pair b (.pair k K)) := by
  obtain ⟨r, hr, θ, rfl, rfl⟩ := h
  refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩),
    fun | 0 => x | 1 => k | 2 => K | n + 3 => θ n, ?_, ?_⟩ <;>
    simp only [BPat.subst, shift_subst]

theorem restart_again (a K : BTree) : (restart S t).Step (.pair a (.pair .leaf K))
    (.pair t (.pair (.pair .leaf K) (.pair .leaf K))) :=
  ⟨_, List.mem_append_right _ List.mem_cons_self, fun | 0 => a | _ => K, rfl,
    by simp only [BPat.subst, BPat.ofTree_subst]⟩

/-- The output of `S` and the output of the system with restarts that belong together. -/
inductive Matches (S : System) (t : BTree) : BTree → BTree → Prop
  | first : Matches S t S.out0 (restart S t).out0
  | second : Matches S t S.out1 (restart S t).out1

variable {o O : BTree}

theorem Matches.step (h : Matches S t o O) (x k K : BTree) :
    (restart S t).Step (.pair o (.pair (.pair x k) K)) O := by
  cases h
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
      fun | 0 => x | 1 => k | _ => K, by simp only [BPat.subst, BPat.ofTree_subst], rfl⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      fun | 0 => x | 1 => k | _ => K, by simp only [BPat.subst, BPat.ofTree_subst], rfl⟩

/-- No output has the form of a running state. -/
theorem Matches.ne (h : Matches S t o O) (a k K : BTree) : BTree.pair a (.pair k K) ≠ O := by
  cases h <;> simp [restart]

theorem Matches.unique {o' : BTree} (h : Matches S t o O) (h' : Matches S t o' O) : o = o' := by
  generalize e : O = O' at h'
  cases h <;> cases h' <;> first | rfl | simp [restart] at e

theorem Matches.final (hR : (restart S t).Deterministic) (h : Matches S t o O) :
    (restart S t).next O = O := by
  cases h
  · exact System.next_of_stuck hR.final0
  · exact System.next_of_stuck hR.final1

/-- A running state that makes a step makes one of these four. -/
theorem restart_cases {a k K y : BTree} (h : (restart S t).Step (.pair a (.pair k K)) y) :
    (k = .leaf ∧ y = .pair t (.pair (.pair .leaf K) (.pair .leaf K))) ∨
      ∃ x k', k = .pair x k' ∧ ((∃ b, S.Step a b ∧ y = .pair b (.pair k' K)) ∨
        ∃ o, a = o ∧ Matches S t o y) := by
  obtain ⟨r, hr, θ, hx, rfl⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
    simp only [BPat.subst, shift_subst, BTree.pair.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact Or.inr ⟨_, _, rfl, Or.inl ⟨_, ⟨r₀, h₀, _, rfl, rfl⟩, by simp only [BPat.subst, shift_subst]⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [BPat.subst, BPat.ofTree_subst, BTree.pair.injEq] at hx
    · obtain ⟨_, rfl, rfl⟩ := hx
      exact Or.inl ⟨rfl, by simp only [BPat.subst, BPat.ofTree_subst]⟩
    · obtain ⟨rfl, rfl, _⟩ := hx
      exact Or.inr ⟨_, _, rfl, Or.inr ⟨_, rfl, .first⟩⟩
    · obtain ⟨rfl, rfl, _⟩ := hx
      exact Or.inr ⟨_, _, rfl, Or.inr ⟨_, rfl, .second⟩⟩

/-- Only running states make steps. -/
theorem restart_form {x y : BTree} (h : (restart S t).Step x y) : ∃ a k K, x = .pair a (.pair k K) := by
  obtain ⟨r, hr, θ, rfl, _⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, _, _, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩

/-! ## Before and after the first restart -/

/-- Number of right descents. -/
def depth : BTree → ℕ
  | .leaf => 0
  | .pair _ b => depth b + 1

theorem depth_le_code : ∀ x : BTree, depth x ≤ treeCode x
  | .leaf => Nat.le_refl 0
  | .pair _ b => Nat.succ_le_succ ((depth_le_code b).trans (Nat.right_le_pair _ _))

/-- Within as many steps as its counter allows, a run that reaches an output of `S` ends, or starts
again with one step more. -/
theorem runs_out (hO : Matches S t o O) (K : BTree) : ∀ (k a : BTree) (n : ℕ), S.next^[n] a = o →
    ReflTransGen (restart S t).Step (.pair a (.pair k K)) O ∨
      (depth k ≤ n ∧ ReflTransGen (restart S t).Step (.pair a (.pair k K))
        (.pair t (.pair (.pair .leaf K) (.pair .leaf K))))
  | .leaf, a, n, _ => Or.inr ⟨Nat.zero_le n, .single (restart_again a K)⟩
  | .pair x k, a, n, h => by
    rcases System.step_or_stuck (S := S) a with hs | hs
    · cases n with
      | zero =>
        obtain rfl : a = o := h
        exact Or.inl (.single (hO.step x k K))
      | succ n =>
        rw [Function.iterate_succ_apply] at h
        exact (runs_out hO K k _ n h).imp (.head (restart_step hs x k K))
          fun ⟨h1, h2⟩ => ⟨Nat.succ_le_succ h1, .head (restart_step hs x k K) h2⟩
    · rw [System.iterate_fixed (System.next_of_stuck hs)] at h
      subst h
      exact Or.inl (.single (hO.step x k K))

/-- If `S` reaches an output from `t`, so does the run with restarts, from every time limit. -/
theorem reaches_of_start (hO : Matches S t o O) {n : ℕ} (h : S.next^[n] t = o) : ∀ (d : ℕ) (K : BTree),
    n < depth K + d → ReflTransGen (restart S t).Step (.pair t (.pair K K)) O := by
  intro d
  induction d with
  | zero =>
    intro K hK
    exact (runs_out hO K K t n h).elim id fun h => absurd h.1 (by omega)
  | succ d ih =>
    intro K hK
    exact (runs_out hO K K t n h).elim id fun h => h.2.trans (ih _ (by
      show n < depth K + 1 + d
      omega))

variable (hS : S.Deterministic) (hR : (restart S t).Deterministic)
include hS hR

/-- A run that ends does so before the first restart, or `S` reaches the same output from `t`. -/
theorem output_cases (hO : Matches S t o O) (n : ℕ) : ∀ a k K : BTree,
    (restart S t).next^[n] (.pair a (.pair k K)) = O →
      ((restart S t).next^[depth k + 1] (.pair a (.pair k K)) = O ∧ S.Reach a o) ∨ S.Reach t o := by
  induction n with
  | zero => exact fun a k K h => absurd h (hO.ne a k K)
  | succ n ih =>
    intro a k K h
    rcases System.step_or_stuck (S := restart S t) (.pair a (.pair k K)) with hs | hs
    · rw [Function.iterate_succ_apply] at h
      rcases restart_cases hs with ⟨rfl, e⟩ | ⟨x, k', rfl, ⟨b, hb, e⟩ | ⟨o', rfl, ho⟩⟩
      · rw [e] at h
        exact Or.inr ((ih _ _ _ h).elim And.right id)
      · rw [e] at h
        refine (ih _ _ _ h).imp_left fun ⟨h1, m, hm⟩ => ⟨?_, m + 1, ?_⟩
        · rw [Function.iterate_succ_apply, e]; exact h1
        · rw [Function.iterate_succ_apply, hS.next_of_step hb, hm]
      · have hx : (restart S t).next (.pair a (.pair (.pair x k') K)) = O := by
          rwa [System.iterate_fixed (ho.final hR)] at h
        rw [hx] at ho
        exact Or.inl ⟨by rw [Function.iterate_succ_apply, hx, System.iterate_fixed (hO.final hR)], 0,
          ho.unique hO⟩
    · rw [System.iterate_fixed (System.next_of_stuck hs)] at h
      exact absurd h (hO.ne a k K)

/-- **From `start t` the system with restarts reaches the output that `S` reaches from `t`.** -/
theorem start_iff (hO : Matches S t o O) : (restart S t).Reach (start t) O ↔ S.Reach t o := by
  constructor
  · rintro ⟨n, hn⟩
    exact (output_cases hS hR hO n _ _ _ hn).elim And.right id
  · rintro ⟨n, hn⟩
    exact hR.reach_iff.mpr (reaches_of_start hO hn (n + 1) .leaf (by omega))

/-- An output not reached from `t` is reached within a number of steps known in advance. -/
theorem settled (hO : Matches S t o O) (ht : ¬ S.Reach t o) {x : BTree}
    (hx : (restart S t).Reach x O) : (restart S t).next^[treeCode x] x = O := by
  rcases System.step_or_stuck (S := restart S t) x with hs | hs
  · obtain ⟨a, k, K, rfl⟩ := restart_form hs
    obtain ⟨n, hn⟩ := hx
    have h := ((output_cases hS hR hO n _ _ _ hn).resolve_right ht).1
    have hk : depth k + 1 ≤ treeCode (.pair a (.pair k K)) :=
      Nat.succ_le_succ (((depth_le_code k).trans (Nat.left_le_pair _ (treeCode K))).trans
        ((Nat.le_succ _).trans (Nat.right_le_pair _ _)))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
    rw [hm, Function.iterate_add_apply, h, System.iterate_fixed (hO.final hR)]
  · obtain ⟨n, hn⟩ := hx
    rw [System.iterate_fixed (System.next_of_stuck hs)] at hn ⊢
    exact hn

/-- **The output classes of the system with restarts are always separable.** The separating set is
chosen by the output that `S` reaches from `t`. -/
theorem restart_separable : Separable (restart S t) := by
  have dec : ∀ O : BTree, Primrec fun x => decide ((restart S t).next^[treeCode x] x = O) := fun O =>
    (Primrec.eq.comp (Primrec.nat_iterate primrec_treeCode Primrec.id
      ((restart S t).primrec_next.comp Primrec.snd).to₂) (Primrec.const O)).decide
  by_cases h : S.Reach t S.out1
  · refine ⟨fun x => (restart S t).next^[treeCode x] x = (restart S t).out0,
      ComputablePred.computable_iff.mpr ⟨_, (dec (restart S t).out0).to_comp, by funext x; simp⟩,
      fun x => settled hS hR .first fun h0 => hS.not_both h0 h,
      fun x h1 h0 => hR.not_both ⟨_, h0⟩ h1⟩
  · refine ⟨fun x => ¬ (restart S t).next^[treeCode x] x = (restart S t).out1,
      ComputablePred.computable_iff.mpr ⟨_, (Primrec.not.comp (dec (restart S t).out1)).to_comp, by funext x; simp⟩,
      fun x h0 h1 => hR.not_both h0 ⟨_, h1⟩,
      fun x h1 => not_not_intro (settled hS hR .second h h1)⟩

end Runs

/-! ## No uniform answers -/

section Uniform

variable {S : System} {M : ℕ}

/-- Every problem of the family has a computable model. -/
theorem restart_computable_model (h : S.check M = true) (t : BTree) (d : Bool) :
    ∃ (I : Structure) (_ : Primcodable I.D), Theory (restart S t) ⟨d, true, true⟩ I ∧ ComputableModel I :=
  have hR := System.deterministic_of_check (restart_check h t)
  (computable_model_iff hR d).mpr (restart_separable (System.deterministic_of_check h) hR)

/-- **No computable function answers one closed question per problem**, right in some model of each. -/
theorem no_uniform_answer (h : S.check M = true) {q : ℕ → BTree} (hq : InseparableAlong S q)
    {f : ℕ → Bool} (hf : Computable f) : ∃ e, ∀ (d : Bool) (I : Structure),
      Theory (restart S (q e)) ⟨d, true, true⟩ I → ¬ (f e = true ↔ I.sep (term I (start (q e)))) := by
  by_contra hc
  push Not at hc
  have hS := System.deterministic_of_check h
  have hR := fun t => System.deterministic_of_check (restart_check h t)
  refine hq ⟨fun e => f e = true, ComputablePred.computable_iff.mpr ⟨f, hf, rfl⟩, fun e he => ?_,
    fun e he => ?_⟩ <;> obtain ⟨d, I, hI, h⟩ := hc e
  · exact h.mpr (hI.sep_of_reach rfl ((start_iff hS (hR _) .first).mpr he))
  · exact fun hf => hI.not_sep_of_reach rfl ((start_iff hS (hR _) .second).mpr he) (h.mp hf)

/-- **No checkable format of model descriptions covers the family.** `accepts e r` checks the
description `r` for problem `e`; `value e r` evaluates one closed atom in it. If acceptance is sound,
some problem has no accepted description. -/
theorem no_complete_format (h : S.check M = true) {q : ℕ → BTree} (hq : InseparableAlong S q)
    {accepts value : ℕ → ℕ → Bool} (ha : Computable₂ accepts) (hv : Computable₂ value)
    (sound : ∀ e r, accepts e r = true → ∃ (d : Bool) (I : Structure),
      Theory (restart S (q e)) ⟨d, true, true⟩ I ∧ (value e r = true ↔ I.sep (term I (start (q e))))) :
    ∃ e, ∀ r, accepts e r = false := by
  by_contra hc
  push Not at hc
  have hr : ∀ e, ∃ r, accepts e r = true := fun e => (hc e).imp fun r => by simp
  have hfind : Computable fun e => Nat.find (hr e) :=
    (Partrec.rfind ha.partrec₂).of_eq_tot fun e => Nat.mem_rfind.mpr
      ⟨by simpa using (Nat.find_spec (hr e)).symm, fun hm => by simpa using Nat.find_min (hr e) hm⟩
  obtain ⟨e, he⟩ := no_uniform_answer h hq (hv.comp Computable.id hfind)
  obtain ⟨d, I, hI, h'⟩ := sound e _ (Nat.find_spec (hr e))
  exact he d I hI h'

end Uniform

/-- **Saturated problems with computable models that no method finds.** The family is
`restart machine (q e)`. Each final clause set is saturated and each problem has a computable model;
no computable function gives the value of one closed atom in a model of each, and every sound checkable
format of model descriptions leaves one of the problems without a description. -/
theorem machine_family : ∃ q : ℕ → BTree, Primrec q ∧
    (∀ t, SelSaturated (Clauses.selection (restart machine t)) (Clauses.final (restart machine t))) ∧
    (∀ t d, ∃ (I : Structure) (_ : Primcodable I.D),
      Theory (restart machine t) ⟨d, true, true⟩ I ∧ ComputableModel I) ∧
    (∀ f : ℕ → Bool, Computable f → ∃ e, ∀ (d : Bool) (I : Structure),
      Theory (restart machine (q e)) ⟨d, true, true⟩ I →
        ¬ (f e = true ↔ I.sep (term I (start (q e))))) ∧
    ∀ accepts value : ℕ → ℕ → Bool, Computable₂ accepts → Computable₂ value →
      (∀ e r, accepts e r = true → ∃ (d : Bool) (I : Structure),
        Theory (restart machine (q e)) ⟨d, true, true⟩ I ∧
          (value e r = true ↔ I.sep (term I (start (q e))))) →
      ∃ e, ∀ r, accepts e r = false := by
  have h : machine.check 7 = true := by decide
  obtain ⟨c, hc⟩ := exists_hard_queries
  exact ⟨query c, primrec_query c,
    fun t => Clauses.saturated (Clauses.orthogonal_of_check (restart_check h t)),
    fun t d => restart_computable_model h t d, fun _ hf => no_uniform_answer h hc hf,
    fun _ _ ha hv sound => no_complete_format h hc ha hv sound⟩

#print axioms restart_check
#print axioms restart_separable
#print axioms no_uniform_answer
#print axioms no_complete_format
#print axioms machine_family

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
