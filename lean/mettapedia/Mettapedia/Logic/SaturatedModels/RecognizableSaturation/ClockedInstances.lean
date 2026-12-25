module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedLadder
public import Mathlib.Data.Fintype.EquivFin

/-!
# Three systems on the ladder

The same clocked theory, with all clauses kept, for three rule systems:

| system | finite model | computable model | model |
|---|---|---|---|
| `parity` (is a numeral even?) | yes (`parity_finite`) | yes | yes |
| `compare` (are two numerals equal?) | no (`compare_no_finite_core`) | yes (`compare_computable`) | yes |
| `machine` (the 18 universal rules) | no | no (`machine_no_computable`) | yes |

`models_iff` identifies the theory of `machine` with the 29 clauses `Models`; `machine_ladder`
collects what happens to them when single clauses are deleted.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

/-! ## A syntactic test for determinism -/

/-- Right-side variables occur on the left, different rules clash, and no rule matches an output. -/
def System.check (S : System) (M : ℕ) : Bool :=
  (S.rules.all fun r => r.2.varsLt M && (List.range M).all fun x => !r.2.occurs x || r.1.occurs x) &&
  (S.rules.all fun r => S.rules.all fun r' => decide (r = r') || r.1.clash r'.1) &&
  (S.rules.all fun r => r.1.clash (BPat.ofTree S.out0) && r.1.clash (BPat.ofTree S.out1)) &&
  !decide (S.out0 = S.out1)

theorem System.deterministic_of_check {S : System} {M : ℕ} (h : S.check M = true) :
    S.Deterministic := by
  simp only [System.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hvars, hclash⟩, hout⟩, hne⟩ := h
  have final : ∀ o : BTree, (∀ r ∈ S.rules, r.1.clash (BPat.ofTree o) = true) →
      ∀ y, ¬ S.Step o y := by
    rintro o ho y ⟨r, hr, θ, hx, _⟩
    exact BPat.clash_sound _ _ θ θ (ho r hr) (by rw [BPat.ofTree_subst]; exact hx.symm)
  refine ⟨?_, final _ fun r hr => (hout r hr).1, final _ fun r hr => (hout r hr).2, hne⟩
  rintro x y y' ⟨r, hr, θ, rfl, rfl⟩ ⟨r', hr', θ', hx, rfl⟩
  rcases hclash r hr r' hr' with rfl | hc
  · refine BPat.subst_congr θ θ' r.2 fun n hn => BPat.subst_eq_vars θ θ' r.1 hx n ?_
    have hlt := BPat.occurs_lt r.2 (hvars r hr).1 n hn
    rcases (hvars r hr).2 n hlt with h | h
    · rw [hn] at h; exact absurd h (by decide)
    · exact h
  · exact absurd hx (BPat.clash_sound _ _ θ θ' hc)

theorem System.RhsPairs.built {S : System} (h : S.RhsPairs) : S.RhsBuilt := fun r hr n hn => by
  obtain ⟨a, b, hb⟩ := h r hr
  rw [hb] at hn
  cases hn

/-- If the code of a tree drops at every proper step, the output reached is computable, so the
classes are separable. -/
theorem separable_of_decreasing {S : System} (hS : S.Deterministic)
    (h : ∀ x y, S.Step x y → treeCode y < treeCode x) : Separable S := by
  have stop : ∀ (n : ℕ) (x : BTree), treeCode x ≤ n → S.next (S.next^[n] x) = S.next^[n] x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rcases System.step_or_stuck (S := S) x with hs | hs
      · exact absurd (h _ _ hs) (by omega)
      · exact System.next_of_stuck hs
    | succ n ih =>
      intro x hx
      rcases System.step_or_stuck (S := S) x with hs | hs
      · have := h _ _ hs
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
      · have hf := System.next_of_stuck hs
        rw [System.iterate_fixed hf]
        exact hf
  have settle : ∀ (x y : BTree), S.next y = y → S.Reach x y → S.next^[treeCode x] x = y := by
    rintro x y hy ⟨m, hm⟩
    have e1 : S.next^[m + treeCode x] x = y := by
      rw [Nat.add_comm, Function.iterate_add_apply, hm, System.iterate_fixed hy]
    rw [Function.iterate_add_apply, System.iterate_fixed (stop _ x (Nat.le_refl _))] at e1
    exact e1
  have dec : Primrec fun x => decide (S.next^[treeCode x] x = S.out0) :=
    (Primrec.eq.comp (Primrec.nat_iterate primrec_treeCode Primrec.id
      (S.primrec_next.comp Primrec.snd).to₂) (Primrec.const _)).decide
  refine ⟨fun x => S.next^[treeCode x] x = S.out0,
    ComputablePred.computable_iff.mpr ⟨_, dec.to_comp, by funext x; simp⟩,
    fun x => settle x _ (System.next_of_stuck hS.final0), fun x h1 h0 => ?_⟩
  exact hS.ne (h0.symm.trans (settle x _ (System.next_of_stuck hS.final1) h1))

/-! ## The universal machine -/

/-- The 18 rules and the two output configurations. -/
def machine : System where
  rules := (List.finRange 18).map fun i => (mL i, mR i)
  out0 := cR .halt [0]
  out1 := cR .halt [1]

theorem machine_step_iff {x y : BTree} : machine.Step x y ↔ MStep x y := by
  constructor
  · rintro ⟨r, hr, θ, h1, h2⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨i, θ, h1, h2⟩
  · rintro ⟨i, θ, h1, h2⟩
    exact ⟨(mL i, mR i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, θ, h1, h2⟩

theorem machine_deterministic : machine.Deterministic where
  unique h h' := mstep_det (machine_step_iff.mp h) (machine_step_iff.mp h')
  final0 y h := no_succ_halt [0] y (machine_step_iff.mp h)
  final1 y h := no_succ_halt [1] y (machine_step_iff.mp h)
  ne := cR_halt_ne

theorem machine_rhsPairs : machine.RhsPairs := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  fin_cases i <;> exact ⟨_, _, rfl⟩

/-- The 29 clauses are the clocked theory of the machine with every clause kept. -/
theorem models_iff (I : Structure) : Models I ↔ Theory machine ⟨true, true, true⟩ I := by
  constructor
  · intro h
    exact { h with
      rule := fun r hr ρ => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
        exact h.machine i ρ
      dist := fun _ => h.dist
      c1 := fun _ => h.c1
      c2 := fun _ => h.c2 }
  · intro h
    exact { h with
      machine := fun i ρ => h.rule (mL i, mR i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) ρ
      dist := h.dist rfl
      c1 := h.c1 rfl
      c2 := h.c2 rfl }

/-- Program `c` on input `e`, as a closed term. -/
def query (c : Turing.ToPartrec.Code) (e : ℕ) : BTree := initTree c (bNum e)

theorem primrec_bNum : Primrec bNum :=
  (Primrec.nat_rec₁ BTree.leaf (primrec_pair.comp (Primrec.const _) Primrec.snd).to₂).of_eq
    fun n => by induction n with
      | zero => rfl
      | succ n ih => exact congrArg (BTree.pair .leaf) ih

theorem primrec_query (c : Turing.ToPartrec.Code) : Primrec (query c) :=
  primrec_pair.comp (Primrec.const _) (primrec_pair.comp (Primrec.const _)
    (primrec_pair.comp (Primrec.const _) (primrec_pair.comp primrec_bNum (Primrec.const _))))

/-- One fixed program whose questions have no computable answers. -/
theorem exists_hard_queries : ∃ c, InseparableAlong machine (query c) := by
  obtain ⟨c, hc⟩ := exists_cU
  refine ⟨c, ?_⟩
  rintro ⟨R, hR, h0, h1⟩
  have reach : ∀ {e n : ℕ}, n ∈ U e → ReflTransGen machine.Step (query c e) (cR .halt [n]) :=
    fun he => ReflTransGen.mono (fun _ _ => machine_step_iff.mpr) _ _ (halts_of_U hc he)
  exact U_inseparable ⟨R, hR,
    fun e he => h0 e (machine_deterministic.reach_iff.mpr (reach he)),
    fun e he => h1 e (machine_deterministic.reach_iff.mpr (reach he))⟩

theorem machine_not_separable : ¬ Separable machine := by
  obtain ⟨c, hc⟩ := exists_hard_queries
  exact hc.not_separable (primrec_query c).to_comp

/-- **No model of the 29 clauses answers a fixed primitive recursive list of closed questions
computably**, whatever its carrier. -/
theorem machine_no_computable_answers :
    ∃ q : ℕ → BTree, Primrec q ∧ ∀ I, Models I → ¬ ComputablePred fun e => I.sep (term I (q e)) := by
  obtain ⟨c, hc⟩ := exists_hard_queries
  exact ⟨query c, primrec_query c, fun I hI =>
    Theory.no_computable_answers hc ((models_iff I).mp hI)⟩

theorem machine_no_computable (d : Bool) :
    ¬ ∃ (I : Structure) (_ : Primcodable I.D),
      Theory machine ⟨d, true, true⟩ I ∧ ComputableModel I :=
  fun h => machine_not_separable ((computable_model_iff machine_deterministic d).mp h)

/-- **What single deletions do to the 29 clauses.** The switches are `dist`, `c1`, `c2`; the 26
equations always stay.

1. With both separator clauses: models exist, none is computable, and `dist` is redundant.
2. Without one of them, but with `dist`: a computable model exists, a finite one does not.
3. Without one of them and without `dist`: there is a finite model that still tells the leaf from
   a pair. -/
theorem machine_ladder :
    (∀ d, (∃ I, Theory machine ⟨d, true, true⟩ I) ∧
      ¬ ∃ (I : Structure) (_ : Primcodable I.D),
        Theory machine ⟨d, true, true⟩ I ∧ ComputableModel I) ∧
    (∀ I, Theory machine ⟨false, true, true⟩ I ↔ Theory machine ⟨true, true, true⟩ I) ∧
    (∀ c1 c2, ¬ (c1 = true ∧ c2 = true) →
      (∃ (I : Structure) (_ : Primcodable I.D),
        Theory machine ⟨true, c1, c2⟩ I ∧ ComputableModel I) ∧
      (¬ ∃ I : Structure, Finite I.D ∧ Theory machine ⟨true, c1, c2⟩ I) ∧
      ∃ I : Structure, Finite I.D ∧ Theory machine ⟨false, c1, c2⟩ I ∧ I.l ≠ I.p I.l I.l) := by
  refine ⟨fun d => ⟨exists_model machine_deterministic _, machine_no_computable d⟩,
    fun I => theory_dist_redundant false, fun c1 c2 h =>
      ⟨weak_computable_model machine_deterministic h, ?_, ?_⟩⟩
  · rintro ⟨I, hI, hT⟩
    exact hT.dist rfl (no_finite_core machine_not_separable I hT.toCore)
  · exact ⟨twoPoint (c1 = true), inferInstanceAs (Finite Bool), twoPoint_theory machine_rhsPairs h,
      twoPoint_distinguishes _⟩

/-- Already the 22 equations without clocks have no finite model in which the outputs differ. -/
theorem machine_no_finite_core (I : Structure) [Finite I.D] (h : Core machine I) : I.h0 = I.h1 :=
  no_finite_core machine_not_separable I h

/-! ## Comparing two numerals: computable but not finite -/

/-- The question "are `a` and `b` equal?". -/
def ask (a b : BTree) : BTree := .pair (.pair .leaf .leaf) (.pair a b)

/-- Strip one successor from both sides until one side is empty. -/
def compare : System where
  rules :=
    [(.pair (.pair .leaf .leaf) (.pair .leaf .leaf), .pair .leaf .leaf),
     (.pair (.pair .leaf .leaf) (.pair (.pair .leaf (.var 0)) (.pair .leaf (.var 1))),
      .pair (.pair .leaf .leaf) (.pair (.var 0) (.var 1))),
     (.pair (.pair .leaf .leaf) (.pair .leaf (.pair (.var 0) (.var 1))),
      .pair .leaf (.pair .leaf .leaf)),
     (.pair (.pair .leaf .leaf) (.pair (.pair (.var 0) (.var 1)) .leaf),
      .pair .leaf (.pair .leaf .leaf))]
  out0 := .pair .leaf .leaf
  out1 := .pair .leaf (.pair .leaf .leaf)

theorem compare_deterministic : compare.Deterministic :=
  System.deterministic_of_check (M := 2) (by decide)

theorem compare_rhsPairs : compare.RhsPairs := by
  intro r hr
  simp only [compare, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem compare_equal (n : ℕ) : ReflTransGen compare.Step (ask (bNum n) (bNum n)) compare.out0 := by
  induction n with
  | zero => exact .single ⟨_, by simp [compare]; exact Or.inl rfl, fun _ => .leaf, rfl, rfl⟩
  | succ n ih =>
    exact .head ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ => bNum n, rfl, rfl⟩ ih

theorem compare_less (n k : ℕ) :
    ReflTransGen compare.Step (ask (bNum n) (bNum (n + k + 1))) compare.out1 := by
  induction n with
  | zero =>
    exact .single ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      fun i => if i = 0 then .leaf else bNum (0 + k), rfl, rfl⟩
  | succ n ih =>
    have e : n + 1 + k + 1 = (n + k + 1) + 1 := by omega
    rw [e]
    exact .head ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      fun i => if i = 0 then bNum n else bNum (n + k + 1), rfl, rfl⟩ ih

/-- A finite carrier confuses two numerals, and then equality with one and inequality with the other
have the same answer. -/
theorem compare_no_finite_core (I : Structure) [Finite I.D] (h : Core compare I) :
    I.h0 = I.h1 := by
  by_contra hd
  have key : ∀ n m : ℕ, n < m → term I (bNum n) ≠ term I (bNum m) := by
    intro n m hnm e
    obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
    obtain ⟨i, hi⟩ := h.hits0 (compare_deterministic.reach_iff.mpr (compare_equal n))
    obtain ⟨j, hj⟩ := h.hits1 (compare_deterministic.reach_iff.mpr (compare_less n k))
    have same : term I (ask (bNum n) (bNum (n + k + 1))) = term I (ask (bNum n) (bNum n)) := by
      simp only [ask, term, e]
    rw [same] at hj
    exact h.not_both hd hi hj
  obtain ⟨n, m, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => term I (bNum n)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key n m hlt e
  · exact key m n hlt e.symm

theorem treeCode_pair_lt_left {a a' : BTree} (b : BTree) (h : treeCode a < treeCode a') :
    treeCode (.pair a b) < treeCode (.pair a' b) :=
  Nat.succ_lt_succ (Nat.pair_lt_pair_left _ h)

theorem treeCode_pair_lt_right (a : BTree) {b b' : BTree} (h : treeCode b < treeCode b') :
    treeCode (.pair a b) < treeCode (.pair a b') :=
  Nat.succ_lt_succ (Nat.pair_lt_pair_right _ h)

theorem treeCode_lt_left (a b : BTree) : treeCode a < treeCode (.pair a b) :=
  Nat.lt_succ_of_le (Nat.left_le_pair _ _)

theorem treeCode_lt_right (a b : BTree) : treeCode b < treeCode (.pair a b) :=
  Nat.lt_succ_of_le (Nat.right_le_pair _ _)

theorem compare_decreasing (x y : BTree) (h : compare.Step x y) : treeCode y < treeCode x := by
  obtain ⟨r, hr, θ, rfl, rfl⟩ := h
  simp only [compare, List.mem_cons, List.not_mem_nil, or_false] at hr
  have small : ∀ b, treeCode (BTree.pair .leaf b) < treeCode (.pair (.pair .leaf .leaf) b) :=
    fun b => treeCode_pair_lt_left b (treeCode_lt_left _ _)
  have grow : ∀ a b : BTree, treeCode (.pair .leaf .leaf) ≤ treeCode (BTree.pair a b) := by
    intro a b
    have e : treeCode (.pair .leaf .leaf) = 1 := rfl
    rw [e]
    exact Nat.succ_le_succ (Nat.zero_le _)
  rcases hr with rfl | rfl | rfl | rfl
  · exact treeCode_lt_left _ _
  · exact treeCode_pair_lt_right _ ((treeCode_pair_lt_left _ (treeCode_lt_right _ _)).trans
      (treeCode_pair_lt_right _ (treeCode_lt_right _ _)))
  · refine lt_of_le_of_lt ?_ (small _)
    rcases Nat.lt_or_ge (treeCode (.pair .leaf .leaf))
      (treeCode ((BPat.pair .leaf (.pair (.var 0) (.var 1))).subst θ)) with hlt | hge
    · exact (treeCode_pair_lt_right _ hlt).le
    · exact absurd (treeCode_lt_right .leaf ((BPat.pair (.var 0) (.var 1)).subst θ))
        (not_lt.mpr (hge.trans (grow _ _)))
  · refine lt_of_le_of_lt ?_ (small _)
    rcases Nat.lt_or_ge (treeCode (.pair .leaf .leaf))
      (treeCode ((BPat.pair (.pair (.var 0) (.var 1)) .leaf).subst θ)) with hlt | hge
    · exact (treeCode_pair_lt_right _ hlt).le
    · exact absurd (treeCode_lt_left ((BPat.pair (.var 0) (.var 1)).subst θ) .leaf)
        (not_lt.mpr (hge.trans (grow _ _)))

/-- **Strictly between: a computable model of all clauses, but no finite one.** -/
theorem compare_computable :
    (∃ (I : Structure) (_ : Primcodable I.D),
      Theory compare ⟨true, true, true⟩ I ∧ ComputableModel I) ∧
    ¬ ∃ I : Structure, Finite I.D ∧ Theory compare ⟨true, true, true⟩ I :=
  ⟨(computable_model_iff compare_deterministic true).mpr
    (separable_of_decreasing compare_deterministic compare_decreasing), by
    rintro ⟨I, hI, h⟩
    exact h.dist rfl (compare_no_finite_core I h.toCore)⟩

/-! ## Parity: a finite model of all clauses -/

/-- The question "is `a` even?". -/
def askEven (a : BTree) : BTree := .pair (.pair .leaf .leaf) a

def parity : System where
  rules :=
    [(.pair (.pair .leaf .leaf) .leaf, .pair (.pair (.pair .leaf .leaf) .leaf) .leaf),
     (.pair (.pair .leaf .leaf) (.pair .leaf .leaf),
      .pair (.pair (.pair .leaf .leaf) (.pair .leaf .leaf)) .leaf),
     (.pair (.pair .leaf .leaf) (.pair .leaf (.pair .leaf (.var 0))),
      .pair (.pair .leaf .leaf) (.var 0))]
  out0 := .pair (askEven .leaf) .leaf
  out1 := .pair (askEven (.pair .leaf .leaf)) .leaf

theorem parity_deterministic : parity.Deterministic :=
  System.deterministic_of_check (M := 1) (by decide)

theorem parity_rhsPairs : parity.RhsPairs := by
  intro r hr
  simp only [parity, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- Four values: even, odd, and the two answers. -/
def parityCore : Structure where
  D := Fin 4
  l := 0
  p a b := match a, b with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0
    | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 2 | 1, 3 => 3
    | 2, _ => 2 | 3, _ => 3
  z := 0
  s := id
  h0 := 2
  h1 := 3
  step := id
  run _ x := x
  sep x := x = 2

theorem parityCore_core : Core parity parityCore where
  st0 := rfl
  st1 := rfl
  rule r hr ρ := by
    simp only [parity, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rfl
    · rfl
    · simp only [pattern]
      generalize ρ 0 = x
      revert x
      intro (x : Fin 4)
      fin_cases x <;> rfl
  halt0 := rfl
  halt1 := rfl

/-- **All clauses, including both separator clauses and `h0 ≠ h1`, in a finite model.** -/
theorem parity_finite : ∃ I : Structure, Finite I.D ∧ Theory parity ⟨true, true, true⟩ I :=
  (finite_model_iff parity_rhsPairs.built true true).mpr
    ⟨parityCore, inferInstanceAs (Finite (Fin 4)), parityCore_core, by
      show (2 : Fin 4) ≠ 3
      decide⟩

#print axioms models_iff
#print axioms machine_no_computable_answers
#print axioms machine_ladder
#print axioms machine_no_finite_core
#print axioms compare_computable
#print axioms parity_finite

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
