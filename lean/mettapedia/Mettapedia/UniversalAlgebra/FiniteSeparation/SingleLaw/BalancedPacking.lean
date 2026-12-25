module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Effective

/-!
# The undecidable law with a balanced packing

`undecidableLaw = tarskiOneLaw baseLaws` packs its 60 equations with a right-nested fold; written
out as a tree it has about `3·10^159` symbols. Here the same equations are packed with a balanced
fold (`foldT`). The result, `undecidableLawCompact`, has about `1.1·10^46` symbols, depth 249
instead of 726, and 27,958 distinct subterms.

The packing theorem is proved again for the balanced fold (`tarskiOneLawBal_iff`). Its right side is
the same as that of `tarskiOneLaw_iff`, so both laws have the same models
(`models_undecidableLawCompact_iff`), and every statement about models, finite separation and
derivability carries over.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.BalancedPacking

open Magma Encodings.BinaryConstantFree Magma.EffectiveConsequences Magma.Variables
open SingleLaw.DefinableRetractOneBasing SingleLaw.Undecidable SingleLaw.Effective

/-! ## 1. The balanced fold -/

/-- Balanced fold of Tarski differences: the list is halved at each level. -/
def foldT (l : List MagmaTerm) : MagmaTerm :=
  if h : 2 ≤ l.length then xorT (foldT (l.take (l.length / 2))) (foldT (l.drop (l.length / 2)))
  else l.headD (rT (.var 3))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

theorem foldT_split {l : List MagmaTerm} (h : 2 ≤ l.length) :
    foldT l = xorT (foldT (l.take (l.length / 2))) (foldT (l.drop (l.length / 2))) := by
  rw [foldT]; simp only [h, ↓reduceDIte]

theorem foldT_nil : foldT [] = rT (.var 3) := by
  rw [foldT]; rfl

theorem foldT_single (a : MagmaTerm) : foldT [a] = a := by
  rw [foldT]; rfl

/-- Strong induction along the halving. -/
theorem halving_induction (P : List MagmaTerm → Prop) (small : ∀ l : List MagmaTerm, l.length < 2 → P l)
    (split : ∀ l : List MagmaTerm, 2 ≤ l.length → P (l.take (l.length / 2)) → P (l.drop (l.length / 2)) → P l) :
    ∀ (n : ℕ) (l : List MagmaTerm), l.length ≤ n → P l
  | 0, l, h => small l (by omega)
  | n + 1, l, h => by
      by_cases two : 2 ≤ l.length
      · exact split l two
          (halving_induction P small split n _ (by simp only [List.length_take]; omega))
          (halving_induction P small split n _ (by simp only [List.length_drop]; omega))
      · exact small l (by omega)

theorem take_half_ne_nil {α : Type} {l : List α} (h : 2 ≤ l.length) : l.take (l.length / 2) ≠ [] := by
  intro e
  have := congrArg List.length e
  simp only [List.length_take, List.length_nil] at this
  omega

theorem drop_half_ne_nil {α : Type} {l : List α} (h : 2 ≤ l.length) : l.drop (l.length / 2) ≠ [] := by
  intro e
  have := congrArg List.length e
  simp only [List.length_drop, List.length_nil] at this
  omega

theorem inRetract_foldT (l : List MagmaTerm) (h : ∀ x ∈ l, InRetract x) : InRetract (foldT l) := by
  by_cases two : 2 ≤ l.length
  · rw [foldT_split two]; exact inRetract_xorT _ _
  · match l, two with
    | [], _ => rw [foldT_nil]; exact inRetract_rT _
    | [a], _ => rw [foldT_single]; exact h a (List.mem_singleton_self a)
    | _ :: _ :: _, two => simp at two

theorem varsIn_foldT {lo hi : ℕ} : ∀ l : List MagmaTerm, l ≠ [] → (∀ x ∈ l, varsIn lo hi x) →
    varsIn lo hi (foldT l) := by
  intro l
  refine halving_induction (fun l => l ≠ [] → (∀ x ∈ l, varsIn lo hi x) → varsIn lo hi (foldT l))
    ?_ ?_ l.length l le_rfl
  · intro l short ne all
    match l, short, ne with
    | [a], _, _ => rw [foldT_single]; exact all a (List.mem_singleton_self a)
    | [], _, ne => exact absurd rfl ne
    | _ :: _ :: _, short, _ => simp only [List.length_cons] at short; omega
  · intro l two ihA ihB _ all
    rw [foldT_split two]
    exact varsIn_xorT (ihA (take_half_ne_nil two) fun x hx => all x (List.mem_of_mem_take hx))
      (ihB (drop_half_ne_nil two) fun x hx => all x (List.mem_of_mem_drop hx))

/-- With the empty list allowed, as for the right-nested fold. -/
theorem varsIn_foldT_any {lo hi : ℕ} (hlo : 3 ≤ lo) (hhi : 4 ≤ hi) (l : List MagmaTerm)
    (all : ∀ x ∈ l, varsIn lo hi x) : varsIn 3 hi (foldT l) := by
  by_cases ne : l = []
  · subst ne; rw [foldT_nil]; exact varsIn_rT ⟨le_refl 3, by omega⟩
  · exact varsIn_mono hlo (le_refl _) _ (varsIn_foldT l ne all)

/-- Entries with equal values give folds with equal values. -/
theorem eval_foldT_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} :
    ∀ l l' : List MagmaTerm, List.Forall₂ (fun a b => a.eval op γ = b.eval op γ') l l' → l ≠ [] →
      (foldT l).eval op γ = (foldT l').eval op γ' := by
  intro l
  refine halving_induction (fun l => ∀ l' : List MagmaTerm,
      List.Forall₂ (fun a b => a.eval op γ = b.eval op γ') l l' → l ≠ [] →
      (foldT l).eval op γ = (foldT l').eval op γ') ?_ ?_ l.length l le_rfl
  · intro l short l' rel ne
    match l, short, ne, l', rel with
    | [a], _, _, [b], .cons hab .nil => rw [foldT_single, foldT_single]; exact hab
    | [], _, ne, _, _ => exact absurd rfl ne
    | _ :: _ :: _, short, _, _, _ => simp only [List.length_cons] at short; omega
  · intro l two ihA ihB l' rel _
    have len : l.length = l'.length := rel.length_eq
    have two' : 2 ≤ l'.length := len ▸ two
    rw [foldT_split two, foldT_split two', eval_xorT, eval_xorT, ← len]
    rw [ihA _ (List.forall₂_take _ rel) (take_half_ne_nil two),
      ihB _ (List.forall₂_drop _ rel) (drop_half_ne_nil two)]

/-- If every pair has equal sides, the folds of the two sides are equal. -/
theorem eval_foldT_sides {M : Type} (op : M → M → M) (γ : ℕ → M) (l : List (MagmaTerm × MagmaTerm))
    (each : ∀ x ∈ l, x.1.eval op γ = x.2.eval op γ) :
    (foldT (l.map Prod.fst)).eval op γ = (foldT (l.map Prod.snd)).eval op γ := by
  by_cases ne : l = []
  · subst ne; rfl
  · apply eval_foldT_congr op
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr each
    · simpa using ne

/-! ## 2. Splitting the packing -/

theorem length_packMul (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm), (packMul off L).1.length = L.length
  | [] => rfl
  | (p, q) :: rest => by
      rw [packMul_cons_1, List.length_cons, length_packMul _ rest, List.length_cons]

theorem length_packMulStar (off : ℕ) : ∀ L : List (MagmaTerm × MagmaTerm), (packMulStar off L).1.length = L.length
  | [] => rfl
  | (p, q) :: rest => by
      rw [packMulStar_cons_1, List.length_cons, length_packMulStar _ rest, List.length_cons]

theorem packMul_append (off : ℕ) : ∀ L1 L2 : List (MagmaTerm × MagmaTerm),
    (packMul off (L1 ++ L2)).1 = (packMul off L1).1 ++ (packMul (packMul off L1).2 L2).1 ∧
    (packMul off (L1 ++ L2)).2 = (packMul (packMul off L1).2 L2).2
  | [], _ => ⟨rfl, rfl⟩
  | (p, q) :: rest, L2 => by
      have ih := packMul_append (off + max (maxVar p) (maxVar q) + 1) rest L2
      refine ⟨?_, ?_⟩
      · rw [List.cons_append, packMul_cons_1, packMul_cons_1, packMul_cons_2, ih.1, List.cons_append]
      · rw [List.cons_append, packMul_cons_2, packMul_cons_2, ih.2]

theorem packMulStar_append (off : ℕ) : ∀ L1 L2 : List (MagmaTerm × MagmaTerm),
    (packMulStar off (L1 ++ L2)).1 = (packMulStar off L1).1 ++ (packMulStar (packMulStar off L1).2 L2).1
  | [], _ => rfl
  | (p, q) :: rest, L2 => by
      rw [List.cons_append, packMulStar_cons_1, packMulStar_cons_1, packMulStar_cons_2,
        packMulStar_append _ rest L2, List.cons_append]

/-! ## 3. Matching main blocks with star blocks, entry by entry -/

/-- Changing an assignment outside the variables of the entries changes nothing. -/
theorem forall₂_reassign {M : Type} (op : M → M → M) {γ γ' γb : ℕ → M} {lo hi : ℕ} :
    ∀ {l1 l2 : List (MagmaTerm × MagmaTerm)}, (∀ x ∈ l1, varsIn lo hi x.1 ∧ varsIn lo hi x.2) →
      (∀ n, lo ≤ n → n < hi → γ n = γ' n) →
      List.Forall₂ (fun a b => a.1.eval op γ = b.1.eval op γb ∧ a.2.eval op γ = b.2.eval op γb) l1 l2 →
      List.Forall₂ (fun a b => a.1.eval op γ' = b.1.eval op γb ∧ a.2.eval op γ' = b.2.eval op γb) l1 l2
  | _, _, _, _, .nil => .nil
  | x :: xs, y :: ys, vars, agree, .cons hxy rest => by
      have hx := vars x (List.mem_cons_self ..)
      refine .cons ⟨?_, ?_⟩ (forall₂_reassign op (fun z hz => vars z (List.mem_cons_of_mem _ hz)) agree rest)
      · rw [← eval_congr_varsIn op _ hx.1 agree]; exact hxy.1
      · rw [← eval_congr_varsIn op _ hx.2 agree]; exact hxy.2

/-- For any assignment `γbase` there is one that agrees with it outside the main blocks and makes
every main entry evaluate like the corresponding star entry under `γbase`. -/
theorem exists_assign_match_entries {M : Type} (op : M → M → M) (γbase : ℕ → M) :
    ∀ (off1 off2 : ℕ) (L : List (MagmaTerm × MagmaTerm)), (packMul off1 L).2 ≤ off2 →
      ∃ γ : ℕ → M, (∀ n, n < off1 ∨ (packMul off1 L).2 ≤ n → γ n = γbase n) ∧
        List.Forall₂ (fun a b => a.1.eval op γ = b.1.eval op γbase ∧ a.2.eval op γ = b.2.eval op γbase)
          (packMul off1 L).1 (packMulStar off2 L).1
  | _, _, [], _ => ⟨γbase, fun _ _ => rfl, .nil⟩
  | off1, off2, (p, q) :: rest, hdisj => by
      set m := max (maxVar p) (maxVar q)
      set z1 := off1 + m
      set w2 := off2 + m
      have hge1 : z1 + 1 ≤ (packMul (z1 + 1) rest).2 := packMul_snd_ge (z1 + 1) rest
      rw [packMul_cons_2] at hdisj
      have hdisj' : (packMul (z1 + 1) rest).2 ≤ w2 + 1 := by
        change (packMul (z1 + 1) rest).2 ≤ off2 at hdisj
        omega
      obtain ⟨γrest, hrest_eq, hrest⟩ := exists_assign_match_entries op γbase (z1 + 1) (w2 + 1) rest hdisj'
      let γ : ℕ → M := fun n =>
        if off1 ≤ n ∧ n < z1 then γbase (off2 + (n - off1))
        else if n = z1 then xorInnerEval op (rEval op (γbase w2)) (rEval op (γbase w2))
        else γrest n
      have hγ_out : ∀ n, n < off1 ∨ (packMul (z1 + 1) rest).2 ≤ n → γ n = γbase n := by
        intro n hn
        have h1 : ¬ (off1 ≤ n ∧ n < z1) := by omega
        have h2 : n ≠ z1 := by omega
        simp only [γ, h1, h2, ↓reduceIte]
        exact hrest_eq n (by omega)
      have hγ_p : (shift off1 p).eval op γ = (shift off2 p).eval op γbase := by
        rw [eval_shift, eval_shift]
        apply eval_congr_varsLt op p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))
        intro n hn
        have hcond : off1 ≤ n + off1 ∧ n + off1 < z1 := by omega
        simp only [γ, ite_eq_left hcond]
        congr 1; omega
      have hγ_q : (shift off1 q).eval op γ = (shift off2 q).eval op γbase := by
        rw [eval_shift, eval_shift]
        apply eval_congr_varsLt op q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))
        intro n hn
        have hcond : off1 ≤ n + off1 ∧ n + off1 < z1 := by omega
        simp only [γ, ite_eq_left hcond]
        congr 1; omega
      have hγ_z : rEval op (γ z1) = xorEval op (rEval op (γbase w2)) (rEval op (γbase w2)) := by
        have hcond : ¬ (off1 ≤ z1 ∧ z1 < z1) := by omega
        simp only [γ, hcond, ↓reduceIte]
        rfl
      have hhead1 : (andT (shift off1 p) (rT (.var z1))).eval op γ =
          (andT (shift off2 p) (xorT (rT (.var w2)) (rT (.var w2)))).eval op γbase := by
        simp only [eval_andT, eval_rT, eval_xorT, MagmaTerm.eval, hγ_p, hγ_z]
      have hhead2 : (andT (shift off1 q) (rT (.var z1))).eval op γ =
          (andT (shift off2 q) (xorT (rT (.var w2)) (rT (.var w2)))).eval op γbase := by
        simp only [eval_andT, eval_rT, eval_xorT, MagmaTerm.eval, hγ_q, hγ_z]
      have hrest' := forall₂_reassign op (lo := z1 + 1) (hi := (packMul (z1 + 1) rest).2)
          (packMul_varsIn (z1 + 1) rest) (γ' := γ) (fun n hlo _ => by
            have h1 : ¬ (off1 ≤ n ∧ n < z1) := by omega
            have h2 : n ≠ z1 := by omega
            simp [γ, h1, h2]) hrest
      refine ⟨γ, fun n hn => hγ_out n (by rw [packMul_cons_2] at hn; exact hn), ?_⟩
      rw [packMul_cons_1, packMulStar_cons_1]
      exact .cons ⟨hhead1, hhead2⟩ hrest'

/-- Under the zero law every star entry has equal sides. -/
theorem star_sides {M : Type} (op : M → M → M)
    (hzero : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
      andEval op a (xorEval op w w) = andEval op b (xorEval op w w)) (γ : ℕ → M) :
    ∀ (off : ℕ) (L : List (MagmaTerm × MagmaTerm)), (∀ r ∈ L, InRetract r.1 ∧ InRetract r.2) →
      ∀ x ∈ (packMulStar off L).1, x.1.eval op γ = x.2.eval op γ
  | _, [], _, x, hx => absurd hx List.not_mem_nil
  | off, (p, q) :: rest, hR, x, hx => by
      rw [packMulStar_cons_1, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hpq := hR (p, q) (List.mem_cons_self ..)
        simp only [eval_andT, eval_xorT, eval_rT, MagmaTerm.eval, eval_shift]
        exact hzero _ (hpq.1 op _) _ (hpq.2 op _) _ (rEval_mem op _)
      · exact star_sides op hzero γ _ rest (fun r hr => hR r (List.mem_cons_of_mem _ hr)) x hx

/-! ## 4. Peeling the balanced fold -/

theorem mem_retract_fold_main {M : Type} (op : M → M → M) (γ : ℕ → M) (off : ℕ) (L : List (MagmaTerm × MagmaTerm))
    (proj : MagmaTerm × MagmaTerm → MagmaTerm) (hproj : ∀ r : MagmaTerm × MagmaTerm, InRetract r.1 ∧ InRetract r.2 → InRetract (proj r)) :
    (foldT ((packMul off L).1.map proj)).eval op γ ∈ Retract op :=
  inRetract_foldT _ (fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hproj r (packMul_inRetract off L r hr)) op γ

theorem peel_bal {M : Type} (op : M → M → M)
    (heps : SubsetEps (Retract op) (xorEval op))
    (hone : ∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a)
    (hzero : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
      andEval op a (xorEval op w w) = andEval op b (xorEval op w w)) :
    ∀ (n off : ℕ) (L : List (MagmaTerm × MagmaTerm)), L.length ≤ n →
      (∀ r ∈ L, InRetract r.1 ∧ InRetract r.2) →
      (∀ γ : ℕ → M, (foldT ((packMul off L).1.map Prod.fst)).eval op γ =
        (foldT ((packMul off L).1.map Prod.snd)).eval op γ) →
      MModels op L
  | 0, off, L, hlen, _, _ => by
      have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      intro r hr
      exact absurd hr List.not_mem_nil
  | n + 1, off, L, hlen, hR, hfold => by
      have hB : ∀ x ∈ Retract op, ∀ y ∈ Retract op, xorEval op x y ∈ Retract op :=
        fun _ _ _ _ => xorEval_mem op _ _
      by_cases two : 2 ≤ L.length
      · set k := L.length / 2 with hk
        set L1 := L.take k with hL1
        set L2 := L.drop k with hL2
        have hL : L = L1 ++ L2 := (List.take_append_drop k L).symm
        have len1 : L1.length = k := by rw [hL1, List.length_take]; omega
        have len2 : L2.length = L.length - k := by rw [hL2, List.length_drop]
        have ne1 : L1 ≠ [] := by intro e; have := congrArg List.length e; simp only [List.length_nil] at this; omega
        have ne2 : L2 ≠ [] := by intro e; have := congrArg List.length e; simp only [List.length_nil] at this; omega
        set off' := (packMul off L1).2 with hoff'
        have hsplit := packMul_append off L1 L2
        rw [← hL] at hsplit
        have hR1 : ∀ r ∈ L1, InRetract r.1 ∧ InRetract r.2 :=
          fun r hr => hR r (List.mem_of_mem_take (show r ∈ L.take k from hr))
        have hR2 : ∀ r ∈ L2, InRetract r.1 ∧ InRetract r.2 :=
          fun r hr => hR r (List.mem_of_mem_drop (show r ∈ L.drop k from hr))
        -- the fold of the whole main list splits into the folds of the two halves
        have hfoldSplit : ∀ (proj : MagmaTerm × MagmaTerm → MagmaTerm),
            foldT ((packMul off L).1.map proj) =
              xorT (foldT ((packMul off L1).1.map proj)) (foldT ((packMul off' L2).1.map proj)) := by
          intro proj
          have lenAll : ((packMul off L).1.map proj).length = L.length := by
            rw [List.length_map, length_packMul]
          rw [foldT_split (by rw [lenAll]; exact two), lenAll, ← hk, hsplit.1, List.map_append]
          have lenA : ((packMul off L1).1.map proj).length = k := by
            rw [List.length_map, length_packMul, len1]
          rw [List.take_left' lenA, List.drop_left' lenA]
        have neMain1 : (packMul off L1).1 ≠ [] := by
          intro e; have := congrArg List.length e; rw [length_packMul] at this; exact ne1 (List.eq_nil_of_length_eq_zero this)
        have neMain2 : (packMul off' L2).1 ≠ [] := by
          intro e; have := congrArg List.length e; rw [length_packMul] at this; exact ne2 (List.eq_nil_of_length_eq_zero this)
        have varsA : ∀ (proj : MagmaTerm × MagmaTerm → MagmaTerm), (∀ r : MagmaTerm × MagmaTerm, varsIn off off' r.1 → varsIn off off' r.2 →
            varsIn off off' (proj r)) → varsIn off off' (foldT ((packMul off L1).1.map proj)) := by
          intro proj hproj
          apply varsIn_foldT
          · simpa using neMain1
          · intro x hx
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            exact hproj r (packMul_varsIn off L1 r hr).1 (packMul_varsIn off L1 r hr).2
        -- first half: hide the second half behind its star version
        have halfA : ∀ γ : ℕ → M, (foldT ((packMul off L1).1.map Prod.fst)).eval op γ =
            (foldT ((packMul off L1).1.map Prod.snd)).eval op γ := by
          intro γ
          obtain ⟨δ, hδ_out, hδ⟩ :=
            exists_assign_match_entries op γ off' (packMul off' L2).2 L2 le_rfl
          have b1 : (foldT ((packMul off' L2).1.map Prod.fst)).eval op δ =
              (foldT ((packMulStar (packMul off' L2).2 L2).1.map Prod.fst)).eval op γ := by
            apply eval_foldT_congr op
            · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
              exact hδ.imp fun _ _ h => h.1
            · simpa using neMain2
          have b2 : (foldT ((packMul off' L2).1.map Prod.snd)).eval op δ =
              (foldT ((packMulStar (packMul off' L2).2 L2).1.map Prod.snd)).eval op γ := by
            apply eval_foldT_congr op
            · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
              exact hδ.imp fun _ _ h => h.2
            · simpa using neMain2
          have bStar := eval_foldT_sides op γ _ (star_sides op hzero γ (packMul off' L2).2 L2 hR2)
          have h := hfold δ
          rw [hfoldSplit, hfoldSplit, eval_xorT, eval_xorT, b1, b2, ← bStar] at h
          have cancel := subset_eps_right_cancel (Retract op) (xorEval op) hB heps
            (inRetract_foldT _ (fun x hx => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              exact (packMulStar_inRetract _ L2 r hr).1) op γ)
            (mem_retract_fold_main op δ off L1 Prod.fst fun r h => h.1)
            (mem_retract_fold_main op δ off L1 Prod.snd fun r h => h.2) h
          have agree : ∀ n, off ≤ n → n < off' → δ n = γ n := fun n _ hn => hδ_out n (Or.inl hn)
          rwa [eval_congr_varsIn op _ (varsA Prod.fst fun _ h _ => h) agree,
            eval_congr_varsIn op _ (varsA Prod.snd fun _ _ h => h) agree] at cancel
        -- second half: cancel the first
        have halfB : ∀ γ : ℕ → M, (foldT ((packMul off' L2).1.map Prod.fst)).eval op γ =
            (foldT ((packMul off' L2).1.map Prod.snd)).eval op γ := by
          intro γ
          have h := hfold γ
          rw [hfoldSplit, hfoldSplit, eval_xorT, eval_xorT, halfA γ] at h
          exact subset_eps_left_cancel (Retract op) (xorEval op) heps
            (mem_retract_fold_main op γ off L1 Prod.snd fun r h => h.2)
            (mem_retract_fold_main op γ off' L2 Prod.fst fun r h => h.1)
            (mem_retract_fold_main op γ off' L2 Prod.snd fun r h => h.2) h
        have m1 := peel_bal op heps hone hzero n off L1 (by omega) hR1 halfA
        have m2 := peel_bal op heps hone hzero n off' L2 (by omega) hR2 halfB
        intro r hr
        rw [hL, List.mem_append] at hr
        rcases hr with hr | hr
        · exact m1 r hr
        · exact m2 r hr
      · rcases L with _ | ⟨⟨p, q⟩, _ | ⟨x, rest⟩⟩
        · intro r hr
          exact absurd hr List.not_mem_nil
        · have hpq := hR (p, q) (List.mem_singleton_self _)
          set z := off + max (maxVar p) (maxVar q)
          intro r hr γ
          rw [List.mem_singleton] at hr
          subst hr
          let δ : ℕ → M := fun n =>
            if off ≤ n ∧ n < z then γ (n - off) else oneInnerEval op (rEval op (γ 0))
          have h := hfold δ
          rw [packMul_cons_1] at h
          simp only [packMul, List.map_cons, List.map_nil, foldT_single, eval_andT, eval_rT, MagmaTerm.eval] at h
          have hpδ : (shift off p).eval op δ = p.eval op γ := by
            rw [eval_shift]
            apply eval_congr_varsLt op p (varsLt_mono (Nat.le_max_left (maxVar p) (maxVar q)) p (varsLt_maxVar p))
            intro n hn
            have hc : off ≤ n + off ∧ n + off < z := by omega
            simp only [δ, ite_eq_left hc]
            congr 1; omega
          have hqδ : (shift off q).eval op δ = q.eval op γ := by
            rw [eval_shift]
            apply eval_congr_varsLt op q (varsLt_mono (Nat.le_max_right (maxVar p) (maxVar q)) q (varsLt_maxVar q))
            intro n hn
            have hc : off ≤ n + off ∧ n + off < z := by omega
            simp only [δ, ite_eq_left hc]
            congr 1; omega
          have hzδ : rEval op (δ z) = oneEval op (rEval op (γ 0)) := by
            have hc : ¬ (off ≤ z ∧ z < z) := by omega
            simp only [δ, hc, ↓reduceIte]; rfl
          rw [hpδ, hqδ, hzδ, hone _ (hpq.1 op γ) _ (rEval_mem op _),
            hone _ (hpq.2 op γ) _ (rEval_mem op _)] at h
          exact h
        · simp only [List.length_cons] at two
          omega

/-! ## 5. The packed law and its models -/

/-- The two sides of the packing, with the balanced fold in place of the right-nested one. -/
def tarskiPairBal (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm × MagmaTerm :=
  (xorT pGamma (xorT (foldT ((packMul 8 E).1.map Prod.fst))
      (foldT ((packMulStar (packMul 8 E).2 E).1.map Prod.fst))),
   xorT qGamma (xorT (foldT ((packMul 8 E).1.map Prod.snd))
      (foldT ((packMulStar (packMul 8 E).2 E).1.map Prod.snd))))

/-- The single equation with the balanced packing. The outer form is that of `tarskiOneLaw`. -/
def tarskiOneLawBal (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm × MagmaTerm :=
  (rT (.var 1),
   xorT (xorT (xorT (rT (.var 2)) (rT (.var 2))) (xorT (rT (.var 0)) (rT (.var 1))))
        (xorT (xorT (tarskiPairBal E).1 (tarskiPairBal E).2) (rT (.var 0))))

theorem tarskiPairBal_varsIn (E : List (MagmaTerm × MagmaTerm)) :
    ∃ hi, 8 ≤ hi ∧ varsIn 3 hi (tarskiPairBal E).1 ∧ varsIn 3 hi (tarskiPairBal E).2 := by
  let off1 := (packMul 8 E).2
  let off2 := (packMulStar off1 E).2
  have h1 : 8 ≤ off1 := packMul_snd_ge 8 E
  have h2 : off1 ≤ off2 := packMulStar_snd_ge off1 E
  have main : ∀ (proj : MagmaTerm × MagmaTerm → MagmaTerm), (∀ r : MagmaTerm × MagmaTerm, varsIn 8 off2 r.1 → varsIn 8 off2 r.2 →
      varsIn 8 off2 (proj r)) → varsIn 3 off2 (foldT ((packMul 8 E).1.map proj)) := by
    intro proj hproj
    apply varsIn_foldT_any (lo := 8) (by omega) (by omega)
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have h := packMul_varsIn 8 E r hr
    exact hproj r (varsIn_mono (le_refl _) h2 _ h.1) (varsIn_mono (le_refl _) h2 _ h.2)
  have star : ∀ (proj : MagmaTerm × MagmaTerm → MagmaTerm), (∀ r : MagmaTerm × MagmaTerm, varsIn off1 off2 r.1 → varsIn off1 off2 r.2 →
      varsIn off1 off2 (proj r)) → varsIn 3 off2 (foldT ((packMulStar off1 E).1.map proj)) := by
    intro proj hproj
    apply varsIn_foldT_any (lo := off1) (by omega) (by omega)
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have h := packMulStar_varsIn off1 E r hr
    exact hproj r h.1 h.2
  refine ⟨off2, by omega, ?_, ?_⟩
  · exact varsIn_xorT (varsIn_mono (le_refl 3) (by omega) _ pGamma_varsIn)
      (varsIn_xorT (main Prod.fst fun _ h _ => h) (star Prod.fst fun _ h _ => h))
  · exact varsIn_xorT (varsIn_mono (le_refl 3) (by omega) _ qGamma_varsIn)
      (varsIn_xorT (main Prod.snd fun _ _ h => h) (star Prod.snd fun _ _ h => h))

/-- Forward direction. -/
theorem models_tarskiOneLawBal_of {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm))
    (heps : SubsetEps (Retract op) (xorEval op))
    (hone : ∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a)
    (hzero : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
      andEval op a (xorEval op w w) = andEval op b (xorEval op w w))
    (hR : ∀ r ∈ E, InRetract r.1 ∧ InRetract r.2)
    (hE : MModels op E) : MModels op [tarskiOneLawBal E] := by
  have hB : ∀ x ∈ Retract op, ∀ y ∈ Retract op, xorEval op x y ∈ Retract op :=
    fun _ _ _ _ => xorEval_mem op _ _
  obtain ⟨hconst, -, -⟩ := subset_eps_identities (Retract op) (xorEval op) hB heps
  have hpqG : ∀ γ : ℕ → M, pGamma.eval op γ = qGamma.eval op γ := by
    intro γ
    simp only [pGamma, qGamma, eval_xorT, eval_andT, eval_oneT, eval_rT, MagmaTerm.eval]
    rw [hone _ (rEval_mem op _) _ (rEval_mem op _),
        hzero _ (rEval_mem op _) _ (rEval_mem op _) _ (rEval_mem op _)]
    exact hconst _ (rEval_mem op _) _ (andEval_mem op _ _)
  have mainSides : ∀ (off : ℕ) (γ : ℕ → M), ∀ x ∈ (packMul off E).1, x.1.eval op γ = x.2.eval op γ := by
    intro off γ
    suffices ∀ (off : ℕ) (L : List (MagmaTerm × MagmaTerm)), MModels op L →
        ∀ x ∈ (packMul off L).1, x.1.eval op γ = x.2.eval op γ from this off E hE
    intro off L
    induction L generalizing off with
    | nil => intro _ x hx; exact absurd hx List.not_mem_nil
    | cons r0 rest ih =>
        obtain ⟨p, q⟩ := r0
        intro hL x hx
        rw [packMul_cons_1, List.mem_cons] at hx
        rcases hx with rfl | hx
        · have hpq : (shift off p).eval op γ = (shift off q).eval op γ := by
            rw [eval_shift, eval_shift]
            exact hL (p, q) (List.mem_cons_self ..) _
          simp only [eval_andT, eval_rT, hpq]
        · exact ih _ (fun r hr => hL r (List.mem_cons_of_mem _ hr)) x hx
  have hst : ∀ γ : ℕ → M, (tarskiPairBal E).1.eval op γ = (tarskiPairBal E).2.eval op γ := by
    intro γ
    simp only [tarskiPairBal, eval_xorT]
    rw [hpqG γ, eval_foldT_sides op γ _ (mainSides 8 γ),
      eval_foldT_sides op γ _ (star_sides op hzero γ _ E hR)]
  intro r hr γ
  simp only [List.mem_singleton] at hr
  subst hr
  simp only [tarskiOneLawBal, eval_rT, eval_xorT, MagmaTerm.eval]
  rw [hst γ]
  exact heps _ (rEval_mem op (γ 0)) _ (rEval_mem op (γ 1)) _ (rEval_mem op (γ 2))
    _ (xorEval_mem op _ _)

/-- Backward direction. -/
theorem models_of_tarskiOneLawBal {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm))
    (hR : ∀ r ∈ E, InRetract r.1 ∧ InRetract r.2)
    (hlaw : MModels op [tarskiOneLawBal E]) :
    SubsetEps (Retract op) (xorEval op) ∧
    (∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a) ∧
    (∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
      andEval op a (xorEval op w w) = andEval op b (xorEval op w w)) ∧
    MModels op E := by
  have hB : ∀ x ∈ Retract op, ∀ y ∈ Retract op, xorEval op x y ∈ Retract op :=
    fun _ _ _ _ => xorEval_mem op _ _
  obtain ⟨hi, _, hvar1, hvar2⟩ := tarskiPairBal_varsIn E
  have hstep1 : ∀ γ₀ : ℕ → M,
      SubsetEps (Retract op) (xorEval op) ∧
      (tarskiPairBal E).1.eval op γ₀ = (tarskiPairBal E).2.eval op γ₀ := by
    intro γ₀
    let S := (tarskiPairBal E).1.eval op γ₀
    let T := (tarskiPairBal E).2.eval op γ₀
    have hS : S ∈ Retract op := xorEval_mem op _ _
    have hT : T ∈ Retract op := xorEval_mem op _ _
    have hdelta : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ u ∈ Retract op,
        b = xorEval op (xorEval op (xorEval op u u) (xorEval op a b))
              (xorEval op (xorEval op S T) a) := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xu, rfl⟩
      let γ : ℕ → M := fun n => if n = 0 then xa else if n = 1 then xb else if n = 2 then xu else γ₀ n
      have h := hlaw _ (List.mem_singleton.mpr rfl) γ
      simp only [tarskiOneLawBal, eval_rT, eval_xorT, MagmaTerm.eval] at h
      have hS' : (tarskiPairBal E).1.eval op γ = S :=
        eval_congr_varsIn op _ hvar1 (fun n hlo _ => by
          have h0 : n ≠ 0 := by omega
          have h1 : n ≠ 1 := by omega
          have h2 : n ≠ 2 := by omega
          simp [γ, h0, h1, h2])
      have hT' : (tarskiPairBal E).2.eval op γ = T :=
        eval_congr_varsIn op _ hvar2 (fun n hlo _ => by
          have h0 : n ≠ 0 := by omega
          have h1 : n ≠ 1 := by omega
          have h2 : n ≠ 2 := by omega
          simp [γ, h0, h1, h2])
      simpa [γ, hS', hT'] using h
    obtain ⟨hc_zero, heps⟩ := subset_lemma9 (Retract op) (xorEval op) hB (xorEval_mem op S T) hdelta
    exact ⟨heps, subset_eps_eq_of_diff_eq_zero (Retract op) (xorEval op) hB heps hS hT hT (hc_zero T hT)⟩
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have heps : SubsetEps (Retract op) (xorEval op) := (hstep1 (fun _ => x₀)).1
    have hst : ∀ γ : ℕ → M, (tarskiPairBal E).1.eval op γ = (tarskiPairBal E).2.eval op γ :=
      fun γ => (hstep1 γ).2
    obtain ⟨_, hrid, -⟩ := subset_eps_identities (Retract op) (xorEval op) hB heps
    -- the folds of the star blocks lie in the image of `r`
    have starMem : ∀ (proj : MagmaTerm × MagmaTerm → MagmaTerm), (∀ r : MagmaTerm × MagmaTerm, InRetract r.1 ∧ InRetract r.2 →
        InRetract (proj r)) → ∀ γ : ℕ → M,
        (foldT ((packMulStar (packMul 8 E).2 E).1.map proj)).eval op γ ∈ Retract op :=
      fun proj hproj γ => inRetract_foldT _ (fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact hproj r (packMulStar_inRetract _ E r hr)) op γ
    -- and do not see the main blocks
    have star_same : ∀ (proj : MagmaTerm × MagmaTerm → MagmaTerm), (∀ r : MagmaTerm × MagmaTerm, ∀ lo hi : ℕ, varsIn lo hi r.1 → varsIn lo hi r.2 →
        varsIn lo hi (proj r)) → ∀ γ γ' : ℕ → M, (∀ n, n < 8 ∨ (packMul 8 E).2 ≤ n → γ' n = γ n) →
        (foldT ((packMulStar (packMul 8 E).2 E).1.map proj)).eval op γ' =
          (foldT ((packMulStar (packMul 8 E).2 E).1.map proj)).eval op γ := by
      intro proj hproj γ γ' out
      by_cases ne : E = []
      · subst ne
        simp only [packMulStar, List.map_nil, foldT_nil, eval_rT, MagmaTerm.eval]
        rw [out 3 (Or.inl (by omega))]
      · refine eval_congr_varsIn op _ (lo := (packMul 8 E).2) (hi := (packMulStar (packMul 8 E).2 E).2)
          (varsIn_foldT _ (by simpa [← List.length_eq_zero_iff, length_packMulStar] using ne) ?_)
          (fun n hlo _ => out n (Or.inr hlo))
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        have h := packMulStar_varsIn _ E r hr
        exact hproj r _ _ h.1 h.2
    have hgamma : ∀ γ : ℕ → M, pGamma.eval op γ = qGamma.eval op γ := by
      intro γ
      obtain ⟨γ', hγ'_out, hmatch⟩ := exists_assign_match_entries op γ 8 (packMul 8 E).2 E le_rfl
      have fold_match : ∀ (proj : MagmaTerm × MagmaTerm → MagmaTerm), (∀ a b : MagmaTerm × MagmaTerm,
          (a.1.eval op γ' = b.1.eval op γ ∧ a.2.eval op γ' = b.2.eval op γ) →
          (proj a).eval op γ' = (proj b).eval op γ) →
          (foldT ((packMul 8 E).1.map proj)).eval op γ' =
            (foldT ((packMulStar (packMul 8 E).2 E).1.map proj)).eval op γ := by
        intro proj hproj
        by_cases ne : E = []
        · subst ne
          simp only [packMul, packMulStar, List.map_nil, foldT_nil, eval_rT, MagmaTerm.eval]
          rw [hγ'_out 3 (Or.inl (by omega))]
        · apply eval_foldT_congr op
          · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
            exact hmatch.imp fun a b h => hproj a b h
          · simpa [← List.length_eq_zero_iff, length_packMul] using ne
      have h := hst γ'
      simp only [tarskiPairBal, eval_xorT] at h
      rw [fold_match Prod.fst (fun _ _ h => h.1), fold_match Prod.snd (fun _ _ h => h.2),
        star_same Prod.fst (fun _ _ _ h _ => h) γ γ' hγ'_out,
        star_same Prod.snd (fun _ _ _ _ h => h) γ γ' hγ'_out,
        eval_congr_varsIn op _ pGamma_varsIn (fun n _ hn => hγ'_out n (Or.inl hn)),
        eval_congr_varsIn op _ qGamma_varsIn (fun n _ hn => hγ'_out n (Or.inl hn))] at h
      rw [hrid (pGamma.eval op γ) (inRetract_xorT _ _ op γ) _ (starMem Prod.fst (fun _ h => h.1) γ),
        hrid (qGamma.eval op γ) (inRetract_xorT _ _ op γ) _ (starMem Prod.snd (fun _ h => h.2) γ)] at h
      exact h
    have hone : ∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xu, rfl⟩
      let γ : ℕ → M := fun n => if n = 4 then xu else xa
      have h := hgamma γ
      simp only [pGamma, qGamma, eval_xorT, eval_andT, eval_oneT, eval_rT, MagmaTerm.eval, γ] at h
      exact subset_eps_eq_of_diff_eq_zero (Retract op) (xorEval op) hB heps
        (andEval_mem op _ _) (rEval_mem op _) (andEval_mem op _ _) h
    have hzero : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
        andEval op a (xorEval op w w) = andEval op b (xorEval op w w) := by
      rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xw, rfl⟩
      let γ : ℕ → M := fun n =>
        if n = 5 then xa else if n = 6 then xb else if n = 7 then xw else xa
      have h := hgamma γ
      simp only [pGamma, qGamma, eval_xorT, eval_andT, eval_oneT, eval_rT, MagmaTerm.eval, γ] at h
      rw [hone _ (rEval_mem op _) _ (rEval_mem op _)] at h
      exact subset_eps_eq_of_diff_eq_zero (Retract op) (xorEval op) hB heps
        (andEval_mem op _ _) (andEval_mem op _ _) (rEval_mem op _) h.symm
    have hUV : ∀ γ : ℕ → M, (foldT ((packMul 8 E).1.map Prod.fst)).eval op γ =
        (foldT ((packMul 8 E).1.map Prod.snd)).eval op γ := by
      intro γ
      have h := hst γ
      simp only [tarskiPairBal, eval_xorT] at h
      rw [hgamma γ] at h
      have h1 := subset_eps_left_cancel (Retract op) (xorEval op) heps
        (inRetract_xorT _ _ op γ) (xorEval_mem op _ _) (xorEval_mem op _ _) h
      rw [eval_foldT_sides op γ _ (star_sides op hzero γ _ E hR)] at h1
      exact subset_eps_right_cancel (Retract op) (xorEval op) hB heps
        (starMem Prod.snd (fun _ h => h.2) γ)
        (inRetract_foldT _ (fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact (packMul_inRetract 8 E r hr).1) op γ)
        (inRetract_foldT _ (fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact (packMul_inRetract 8 E r hr).2) op γ) h1
    exact ⟨heps, hone, hzero, peel_bal op heps hone hzero E.length 8 E le_rfl hR hUV⟩
  · have hempty : ∀ x : M, False := fun x => hM ⟨x⟩
    refine ⟨fun x => (hempty x).elim, fun a => (hempty a).elim,
            fun a => (hempty a).elim, fun _ _ γ => (hempty (γ 0)).elim⟩

/-- Packing with the balanced fold: the same characterization as `tarskiOneLaw_iff`. -/
theorem tarskiOneLawBal_iff {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm))
    (hR : ∀ r ∈ E, InRetract r.1 ∧ InRetract r.2) :
    MModels op [tarskiOneLawBal E] ↔
      SubsetEps (Retract op) (xorEval op) ∧
      (∀ a ∈ Retract op, ∀ u ∈ Retract op, andEval op a (oneEval op u) = a) ∧
      (∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ w ∈ Retract op,
        andEval op a (xorEval op w w) = andEval op b (xorEval op w w)) ∧
      MModels op E :=
  ⟨models_of_tarskiOneLawBal op E hR, fun ⟨he, h1, h0, hE⟩ =>
    models_tarskiOneLawBal_of op E he h1 h0 hR hE⟩

/-! ## 6. The law `undecidableLawCompact` has the models of `undecidableLaw` -/

/-- The single law with the balanced packing. -/
def undecidableLawCompact : MagmaTerm × MagmaTerm := tarskiOneLawBal baseLaws

theorem models_undecidableLawCompact_iff {M : Type} (op : M → M → M) : MModels op [undecidableLawCompact] ↔ MModels op [undecidableLaw] := by
  rw [undecidableLawCompact, undecidableLaw, tarskiOneLawBal_iff op baseLaws baseLaws_inRetract,
    tarskiOneLaw_iff op baseLaws baseLaws_inRetract]

theorem finSepM_undecidableLawCompact_iff (s t : MagmaTerm) : FinSepM [undecidableLawCompact] s t ↔ FinSepM [undecidableLaw] s t := by
  simp only [FinSepM, models_undecidableLawCompact_iff]

theorem finSepWithin_undecidableLawCompact_iff (s t : MagmaTerm) (n : ℕ) :
    FinSepWithin [undecidableLawCompact] s t n ↔ FinSepWithin [undecidableLaw] s t n := by
  simp only [FinSepWithin, models_undecidableLawCompact_iff]

theorem derives_undecidableLawCompact_iff (s t : MagmaTerm) : Derives [undecidableLawCompact] s t ↔ Derives [undecidableLaw] s t := by
  simp only [derives_iff_valid, models_undecidableLawCompact_iff]

/-- Theorem 4 for the balanced law: one-variable pairs, never derivable, finite separation not
computable. -/
theorem undecidableLawCompact_not_derives_and_finSep_not_computable :
    (∀ e n, n ≠ 0 → (lawInputTerm e).occurs n = false ∧ lawAcceptTerm.occurs n = false) ∧
    (∀ e, ¬ Derives [undecidableLawCompact] (lawInputTerm e) lawAcceptTerm) ∧
    ¬ ComputablePred (fun e => FinSepM [undecidableLawCompact] (lawInputTerm e) lawAcceptTerm) := by
  obtain ⟨h1, h2, h3⟩ := undecidableLaw_not_derives_and_finSep_not_computable
  exact ⟨h1, fun e => by rw [derives_undecidableLawCompact_iff]; exact h2 e, by simpa only [finSepM_undecidableLawCompact_iff] using h3⟩

theorem undecidableLawCompact_query_pairs_not_computable :
    ¬ ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM [undecidableLawCompact] p.1 p.2) := by
  simpa only [finSepM_undecidableLawCompact_iff] using undecidableLaw_query_pairs_not_computable

theorem undecidableLawCompact_effective :
    REPred (fun e => FinSepM [undecidableLawCompact] (lawInputTerm e) lawAcceptTerm) ∧
    ¬ REPred (fun e => ¬ FinSepM [undecidableLawCompact] (lawInputTerm e) lawAcceptTerm) ∧
    ¬ (∃ C : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => C p.1 p.2) ∧
        ∀ e, (¬ FinSepM [undecidableLawCompact] (lawInputTerm e) lawAcceptTerm) ↔ ∃ c, C e c) ∧
    ¬ (∃ b : ℕ → ℕ, Computable b ∧
        ∀ e, FinSepM [undecidableLawCompact] (lawInputTerm e) lawAcceptTerm → FinSepWithin [undecidableLawCompact] (lawInputTerm e) lawAcceptTerm (b e)) := by
  simpa only [finSepM_undecidableLawCompact_iff, finSepWithin_undecidableLawCompact_iff] using undecidableLaw_effective

theorem undecidableLawCompact_one_generated_separator :
    Countable GenInf ∧
    (∀ x : GenInf, ∃ t : MagmaTerm, (∀ n, n ≠ 0 → t.occurs n = false) ∧ t.eval genOp (fun _ => generator) = x) ∧
    MModels genOp [undecidableLawCompact] ∧
    ∀ e : ℕ, (lawInputTerm e).eval genOp (fun _ => generator) ≠ lawAcceptTerm.eval genOp (fun _ => generator) := by
  obtain ⟨h1, h2, h3, h4⟩ := undecidableLaw_fixed_one_generated_separator
  exact ⟨h1, h2, (models_undecidableLawCompact_iff genOp).mpr h3, h4⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.BalancedPacking
