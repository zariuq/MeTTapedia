module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.SizeOrder
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionKBO

/-!
# Every Knuth–Bendix order

`no_saturation_bounded` restates `no_saturation_effective` for an order whose comparison is primitive
recursive and whose terms below `m` have numbers at most `bnd m`, for a primitive recursive `bnd`:
the increasing lists of smaller terms are then made by insertion sort (`belowBy`).

Every Knuth–Bendix order on the clocked terms, for any positive weights and any precedence, meets
these conditions (`no_saturation_kbo`). Its comparison reads weighted Polish codes lexicographically
(`primrecRel_kboLt`). A term below `m` weighs at most `m`, so it has at most `gw m` symbols and its
number is at most `bound (gw m)` (`code_le_kbo`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-! ## Insertion sort is primitive recursive -/

section Sorting

variable {α : Type} [Primcodable α] (r : α → α → Prop) [DecidableRel r]

/-- Insertion into a list, returned together with the list. -/
def insertCarry (a : α) (l : List α) : List α × List α :=
  l.foldr (fun b q => (b :: q.1, if r a b then a :: b :: q.1 else b :: q.2)) ([], [a])

omit [Primcodable α] in
theorem insertCarry_eq (a : α) (l : List α) : insertCarry r a l = (l, l.orderedInsert r a) := by
  induction l with
  | nil => rw [List.orderedInsert_nil]; rfl
  | cons b l ih =>
    show (b :: (insertCarry r a l).1,
      if r a b then a :: b :: (insertCarry r a l).1 else b :: (insertCarry r a l).2) = _
    simp only [ih, List.orderedInsert_cons]

theorem primrec_orderedInsert (hr : PrimrecRel r) :
    Primrec₂ fun (a : α) (l : List α) => l.orderedInsert r a := by
  have ha : Primrec fun x : (α × List α) × (α × (List α × List α)) => x.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun x : (α × List α) × (α × (List α × List α)) => x.2.1 := Primrec.fst.comp Primrec.snd
  have h1 : Primrec fun x : (α × List α) × (α × (List α × List α)) => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h2 : Primrec fun x : (α × List α) × (α × (List α × List α)) => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hh : Primrec₂ fun (p : α × List α) (q : α × (List α × List α)) =>
      (q.1 :: q.2.1, if r p.1 q.1 then p.1 :: q.1 :: q.2.1 else q.1 :: q.2.2) :=
    (Primrec.pair (Primrec.list_cons.comp hb h1)
      (Primrec.ite (PrimrecRel.comp hr ha hb) (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb h1))
        (Primrec.list_cons.comp hb h2))).to₂
  have hg : Primrec fun p : α × List α => (([] : List α), [p.1]) :=
    Primrec.pair (Primrec.const []) (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
  have h := Primrec.list_foldr (f := fun p : α × List α => p.2) Primrec.snd hg hh
  show Primrec fun p : α × List α => p.2.orderedInsert r p.1
  refine (Primrec.snd.comp h).of_eq fun p => ?_
  show (insertCarry r p.1 p.2).2 = _
  rw [insertCarry_eq]

omit [Primcodable α] in
theorem insertionSort_eq_foldr (l : List α) :
    l.insertionSort r = l.foldr (fun b s => s.orderedInsert r b) [] := by
  induction l with
  | nil => simp only [List.insertionSort_nil, List.foldr_nil]
  | cons b l ih => simp only [List.insertionSort_cons, ih, List.foldr_cons]

theorem primrec_insertionSort (hr : PrimrecRel r) : Primrec fun l : List α => l.insertionSort r := by
  have hi : Primrec₂ fun (_ : List α) (q : α × List α) => q.2.orderedInsert r q.1 :=
    ((primrec_orderedInsert r hr).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const []) hi).of_eq fun l => (insertionSort_eq_foldr r l).symm

end Sorting

/-! ## Orders with a bound on the smaller terms -/

section Bounded

/- The order is a parameter: the statements hold for every order of the calculus, as in
`FiniteDownsets`. -/
set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)]

/-- The terms at or below `m` among the numbers up to `bnd m`. -/
def candidates (bnd : T → ℕ) (m : T) : List T :=
  (List.range (bnd m + 1)).filterMap fun c => if decode c ≤ m then some (decode c) else none

/-- The same terms in increasing order. -/
def belowBy (bnd : T → ℕ) (m : T) : List T := (candidates bnd m).insertionSort (· ≤ ·)

theorem mem_belowBy {bnd : T → ℕ} (hb : ∀ m u : T, u ≤ m → code u ≤ bnd m) (m u : T) :
    u ∈ belowBy bnd m ↔ u ≤ m := by
  unfold belowBy candidates
  rw [List.mem_insertionSort]
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨c, -, h⟩
    split at h
    · next hc => cases h; exact hc
    · cases h
  · intro h
    refine ⟨code u, by have := hb m u h; omega, ?_⟩
    rw [decode_code]
    simp [h]

theorem candidates_nodup (bnd : T → ℕ) (m : T) : (candidates bnd m).Nodup := by
  unfold candidates
  refine List.Nodup.filterMap (fun c c' x hx hx' => ?_) List.nodup_range
  rw [Option.mem_def] at hx hx'
  split at hx
  · split at hx'
    · cases hx
      have e := Option.some.inj hx'
      rw [← code_decode c, ← code_decode c', e]
    · cases hx'
  · cases hx

theorem belowBy_sorted (bnd : T → ℕ) (m : T) : (belowBy bnd m).Pairwise (· < ·) := by
  have h1 : (belowBy bnd m).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have h2 : (belowBy bnd m).Nodup := (List.perm_insertionSort _ _).nodup_iff.mpr (candidates_nodup bnd m)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

theorem primrec_belowBy (hlt : PrimrecRel fun a b : T => a < b) {bnd : T → ℕ} (hbp : Primrec bnd) :
    Primrec (belowBy bnd) := by
  have hle := primrecRel_le hlt
  have hb : Primrec fun m : T => List.range (bnd m + 1) := Primrec.list_range.comp (Primrec.succ.comp hbp)
  have hd : Primrec fun p : T × ℕ => decode p.2 := primrec_decode.comp Primrec.snd
  have hg : Primrec₂ fun (m : T) (c : ℕ) => if decode c ≤ m then some (decode c) else none :=
    (Primrec.ite (PrimrecRel.comp hle hd Primrec.fst) (Primrec.option_some.comp hd) (Primrec.const none)).to₂
  have hc : Primrec (candidates bnd) := Primrec.listFilterMap hb hg
  exact (primrec_insertionSort _ hle).comp hc

variable [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig]

/-- **No saturation, for an order with a computable bound on smaller terms.** If the comparison is
primitive recursive and the numbers of the terms below `m` are at most `bnd m`, for a primitive
recursive `bnd`, then for every primitive recursive selection and every finite clause set whose data
instances imply the clocked theory of the universal machine, those instances are not saturated, or
contain the empty clause. -/
theorem no_saturation_bounded (hlt : PrimrecRel fun a b : T => a < b) {bnd : T → ℕ} (hbp : Primrec bnd)
    (hb : ∀ m u : T, u ≤ m → code u ≤ bnd m) (S : Selection T) {sel : List Trip → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel) (F : List (VClause sig))
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) :=
  no_saturation_effective hlt (belowBy_sorted bnd) (mem_belowBy hb) (primrec_belowBy hlt hbp) S hsel hselp F hF

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
/-- **The empty clause is the only way out.** The clause set made of the empty clause meets the
hypothesis on the theory (nothing satisfies the empty clause), and its instances are saturated; so the
conclusion of `no_saturation_bounded` cannot drop the empty clause. -/
theorem empty_clause_escape (S : Selection T) :
    (∀ I : Congruence sig,
      (∀ C ∈ instances Data [([] : VClause sig)],
        Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) ∧
    SelSaturated S (instances Data [([] : VClause sig)]) ∧
      (0 : Clause T) ∈ instances Data [([] : VClause sig)] := by
  have h0 : (0 : Clause T) ∈ instances Data [([] : VClause sig)] :=
    ⟨[], List.mem_singleton_self _, fun _ => L, fun _ => data_L, by simp [VClause.inst]⟩
  have hsub : ∀ D ∈ instances Data [([] : VClause sig)], D = 0 := by
    rintro D ⟨C, hC, θ, -, rfl⟩
    rw [List.mem_singleton] at hC
    subst hC
    simp [VClause.inst]
  refine ⟨fun I hI => ?_, fun side main concl inf _ hmain => ?_, h0⟩
  · obtain ⟨M, hM, -⟩ := hI 0 h0
    exact absurd hM (Multiset.notMem_zero M)
  · have := hsub main hmain
    cases inf <;> simp_all

end Bounded

/-! ## Lexicographic comparison of lists of numbers -/

/-- Lexicographic comparison by bounded quantifiers. -/
def lexLt (l₁ l₂ : List ℕ) : Prop :=
  (l₁.length < l₂.length ∧ ∀ j < l₁.length, l₁[j]? = l₂[j]?) ∨
    ∃ i < min l₁.length l₂.length, (∀ j < i, l₁[j]? = l₂[j]?) ∧ l₁.getD i 0 < l₂.getD i 0

theorem lt_iff_lexLt (l₁ l₂ : List ℕ) : l₁ < l₂ ↔ lexLt l₁ l₂ := by
  rw [List.lt_iff_exists]
  unfold lexLt
  apply or_congr
  · constructor
    · rintro ⟨e, hl⟩
      refine ⟨hl, fun j hj => ?_⟩
      conv_lhs => rw [e]
      exact List.getElem?_take_of_lt hj
    · rintro ⟨hl, hj⟩
      refine ⟨List.ext_getElem? fun n => ?_, hl⟩
      by_cases h : n < l₁.length
      · rw [List.getElem?_take_of_lt h]; exact hj n h
      · rw [List.getElem?_eq_none (by omega), List.getElem?_take_eq_none (by omega)]
  · constructor
    · rintro ⟨i, h₁, h₂, hj, hi⟩
      refine ⟨i, lt_min h₁ h₂, fun j hji => ?_, ?_⟩
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hj j hji]
      · rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
          List.getElem?_eq_getElem h₂, Option.getD_some, Option.getD_some]
    · rintro ⟨i, hi, hj, hlt⟩
      have h₁ : i < l₁.length := lt_of_lt_of_le hi (min_le_left _ _)
      have h₂ : i < l₂.length := lt_of_lt_of_le hi (min_le_right _ _)
      refine ⟨i, h₁, h₂, fun j hji => ?_, ?_⟩
      · have := hj j hji
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      · rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
          List.getElem?_eq_getElem h₂, Option.getD_some, Option.getD_some] at hlt

theorem forall_lt_rel {β : Type} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) :
    PrimrecRel fun (n : ℕ) (b : β) => ∀ j < n, R j b :=
  (PrimrecRel.comp (PrimrecRel.forall_mem_list hR) (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq
    fun x => by simp

theorem exists_lt_rel {β : Type} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) :
    PrimrecRel fun (n : ℕ) (b : β) => ∃ j < n, R j b :=
  (PrimrecRel.comp (PrimrecRel.exists_mem_list hR) (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq
    fun x => by simp

theorem primrecRel_lexLt : PrimrecRel lexLt := by
  have hR : PrimrecRel fun (j : ℕ) (p : List ℕ × List ℕ) => p.1[j]? = p.2[j]? :=
    Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have hAll := forall_lt_rel hR
  have hd : PrimrecRel fun (i : ℕ) (p : List ℕ × List ℕ) => p.1.getD i 0 < p.2.getD i 0 :=
    Primrec.nat_lt.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have hR2 : PrimrecRel fun (i : ℕ) (p : List ℕ × List ℕ) =>
      (∀ j < i, p.1[j]? = p.2[j]?) ∧ p.1.getD i 0 < p.2.getD i 0 := PrimrecPred.and hAll hd
  have hl1 : Primrec fun p : List ℕ × List ℕ => p.1.length := Primrec.list_length.comp Primrec.fst
  have hl2 : Primrec fun p : List ℕ × List ℕ => p.2.length := Primrec.list_length.comp Primrec.snd
  have first : PrimrecPred fun p : List ℕ × List ℕ =>
      p.1.length < p.2.length ∧ ∀ j < p.1.length, p.1[j]? = p.2[j]? :=
    PrimrecPred.and (Primrec.nat_lt.comp hl1 hl2) (PrimrecRel.comp hAll hl1 Primrec.id)
  have second : PrimrecPred fun p : List ℕ × List ℕ =>
      ∃ i < min p.1.length p.2.length, (∀ j < i, p.1[j]? = p.2[j]?) ∧ p.1.getD i 0 < p.2.getD i 0 :=
    PrimrecRel.comp (exists_lt_rel hR2) (Primrec.nat_min.comp hl1 hl2) Primrec.id
  exact PrimrecPred.or first second

/-! ## Knuth–Bendix orders -/

/-- A function of numbers that is constant from `k` on is primitive recursive. -/
theorem primrec_of_min {f : ℕ → ℕ} (k : ℕ) (h : ∀ i, f i = f (min i k)) : Primrec f := by
  have hp : Primrec fun i => ((List.range (k + 1)).map f).getD (min i k) 0 :=
    (Primrec.list_getD 0).comp (Primrec.const _) (Primrec.nat_min.comp Primrec.id (Primrec.const k))
  refine hp.of_eq fun i => ?_
  rw [h i, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem conOf_min (i : ℕ) : conOf (min i 4) = conOf i := by
  rcases i with _ | _ | _ | _ | i
  all_goals first | rfl | (rw [min_eq_right (by omega)]; rfl)

theorem fnOf_min (i : ℕ) : fnOf (min i 4) = fnOf i := by
  rcases i with _ | _ | _ | _ | i
  all_goals first | rfl | (rw [min_eq_right (by omega)]; rfl)

section KnuthBendix

variable (κ : KBOParams sig)

theorem primrec_wCon : Primrec fun i => κ.weight (.inl (conOf i)) :=
  primrec_of_min 4 fun i => by rw [conOf_min]

theorem primrec_wFn : Primrec fun i => κ.weight (.inr (fnOf i)) :=
  primrec_of_min 4 fun i => by rw [fnOf_min]

theorem primrec_pCon : Primrec fun i => κ.prec (.inl (conOf i)) :=
  primrec_of_min 4 fun i => by rw [conOf_min]

theorem primrec_pFn : Primrec fun i => κ.prec (.inr (fnOf i)) :=
  primrec_of_min 4 fun i => by rw [fnOf_min]

/-! ### The weight on numbers -/

/-- The weight of the term with number `n`. -/
def gwN (n : ℕ) : ℕ :=
  if h : n < 5 then κ.weight (.inl (conOf n))
  else
    have hk : (n - 5) / 5 < n := by omega
    have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
    have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
    if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      κ.weight (.inr (fnOf ((n - 5) % 5))) + gwN (Nat.unpair ((n - 5) / 5)).1 + gwN (Nat.unpair ((n - 5) / 5)).2
    else κ.weight (.inr (fnOf ((n - 5) % 5))) + gwN ((n - 5) / 5)
termination_by n

theorem gwN_eq (n : ℕ) : gwN κ n = if n < 5 then κ.weight (.inl (conOf n))
    else if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      κ.weight (.inr (fnOf ((n - 5) % 5))) + gwN κ (Nat.unpair ((n - 5) / 5)).1 + gwN κ (Nat.unpair ((n - 5) / 5)).2
    else κ.weight (.inr (fnOf ((n - 5) % 5))) + gwN κ ((n - 5) / 5) := by
  rw [gwN]
  by_cases h : n < 5 <;> simp [h]

theorem gwN_code (t : T) : gwN κ (code t) = κ.gw t := by
  induction t with
  | const c =>
    rw [gwN_eq]
    simp only [code, conIndex_lt c, ↓reduceIte, conOf_index]
    rfl
  | app f args ih =>
    cases f with
    | p =>
      show gwN κ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0) = _
      rw [gwN_eq]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 < 5) by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, ih 0, ih 1, ↓reduceIte, true_or]
      simp [KBOParams.gw, Fin.sum_univ_two, fnOf]; omega
    | step =>
      show gwN κ (5 + 5 * code (args 0) + 1) = _
      rw [gwN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 1 < 5) by omega, show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega,
        show (5 + 5 * code (args 0) + 1 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte]
      simp [KBOParams.gw, fnOf]
    | run =>
      show gwN κ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2) = _
      rw [gwN_eq]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 < 5) by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, ih 0, ih 1, ↓reduceIte, or_true]
      simp [KBOParams.gw, Fin.sum_univ_two, fnOf]; omega
    | s =>
      show gwN κ (5 + 5 * code (args 0) + 3) = _
      rw [gwN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 3 < 5) by omega, show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega,
        show (5 + 5 * code (args 0) + 3 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte]
      simp [KBOParams.gw, fnOf]
    | sep =>
      show gwN κ (5 + 5 * code (args 0) + 4) = _
      rw [gwN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 4 < 5) by omega, show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega,
        show (5 + 5 * code (args 0) + 4 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte]
      simp [KBOParams.gw, fnOf]

def gwStep (L : List ℕ) : ℕ :=
  if L.length < 5 then κ.weight (.inl (conOf L.length))
  else if (L.length - 5) % 5 = 0 ∨ (L.length - 5) % 5 = 2 then
    κ.weight (.inr (fnOf ((L.length - 5) % 5))) + L.getD (Nat.unpair ((L.length - 5) / 5)).1 0 +
      L.getD (Nat.unpair ((L.length - 5) / 5)).2 0
  else κ.weight (.inr (fnOf ((L.length - 5) % 5))) + L.getD ((L.length - 5) / 5) 0

theorem primrec_gwStep : Primrec (gwStep κ) := by
  have hn : Primrec fun L : List ℕ => L.length := Primrec.list_length
  have hq : Primrec fun L : List ℕ => (L.length - 5) / 5 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have hk : Primrec fun L : List ℕ => (L.length - 5) % 5 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have g1 : Primrec fun L : List ℕ => L.getD (Nat.unpair ((L.length - 5) / 5)).1 0 :=
    (Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq))
  have g2 : Primrec fun L : List ℕ => L.getD (Nat.unpair ((L.length - 5) / 5)).2 0 :=
    (Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))
  have g3 : Primrec fun L : List ℕ => L.getD ((L.length - 5) / 5) 0 :=
    (Primrec.list_getD 0).comp Primrec.id hq
  have wf : Primrec fun L : List ℕ => κ.weight (.inr (fnOf ((L.length - 5) % 5))) := (primrec_wFn κ).comp hk
  unfold gwStep
  refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 5)) ((primrec_wCon κ).comp hn) ?_
  exact Primrec.ite (PrimrecPred.or (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.eq.comp hk (Primrec.const 2)))
    (Primrec.nat_add.comp (Primrec.nat_add.comp wf g1) g2) (Primrec.nat_add.comp wf g3)

theorem primrec_gwN : Primrec (gwN κ) := by
  have : Primrec₂ fun (_ : Unit) (n : ℕ) => gwN κ n := by
    refine Primrec.nat_strong_rec (fun _ n => gwN κ n) (g := fun _ L => some (gwStep κ L))
      (Primrec.option_some.comp ((primrec_gwStep κ).comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    rw [gwN_eq κ n]
    unfold gwStep
    simp only [List.length_map, List.length_range]
    by_cases h : n < 5
    · simp [h]
    · have hk : (n - 5) / 5 < n := by omega
      have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
      have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
      simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
        List.getElem?_range h2, List.getElem?_range hk, Option.map_some, Option.getD_some]
  exact this.comp (Primrec.const ()) Primrec.id

theorem primrec_gw : Primrec fun t : T => κ.gw t :=
  ((primrec_gwN κ).comp primrec_code).of_eq (gwN_code κ)

/-! ### The weighted Polish code on numbers -/

/-- The weighted Polish code of the term with number `n`. -/
def encN (n : ℕ) : List ℕ :=
  if h : n < 5 then [κ.weight (.inl (conOf n)), κ.prec (.inl (conOf n))]
  else
    have hk : (n - 5) / 5 < n := by omega
    have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
    have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
    if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      gwN κ n :: κ.prec (.inr (fnOf ((n - 5) % 5))) ::
        (encN (Nat.unpair ((n - 5) / 5)).1 ++ encN (Nat.unpair ((n - 5) / 5)).2)
    else gwN κ n :: κ.prec (.inr (fnOf ((n - 5) % 5))) :: encN ((n - 5) / 5)
termination_by n

theorem encN_eq (n : ℕ) : encN κ n = if n < 5 then [κ.weight (.inl (conOf n)), κ.prec (.inl (conOf n))]
    else if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      gwN κ n :: κ.prec (.inr (fnOf ((n - 5) % 5))) ::
        (encN κ (Nat.unpair ((n - 5) / 5)).1 ++ encN κ (Nat.unpair ((n - 5) / 5)).2)
    else gwN κ n :: κ.prec (.inr (fnOf ((n - 5) % 5))) :: encN κ ((n - 5) / 5) := by
  rw [encN]
  by_cases h : n < 5 <;> simp [h]

theorem encN_code (t : T) : encN κ (code t) = κ.enc t := by
  induction t with
  | const c =>
    rw [encN_eq]
    simp only [code, conIndex_lt c, ↓reduceIte, conOf_index]
    rfl
  | app f args ih =>
    have hg := gwN_code κ (.app f args)
    cases f with
    | p =>
      change gwN κ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0) = _ at hg
      show encN κ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0) = _
      rw [encN_eq]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 < 5) by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, ih 0, ih 1, ↓reduceIte, true_or, hg]
      simp [KBOParams.enc, List.ofFn_succ, fnOf]
    | step =>
      change gwN κ (5 + 5 * code (args 0) + 1) = _ at hg
      show encN κ (5 + 5 * code (args 0) + 1) = _
      rw [encN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 1 < 5) by omega, show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega,
        show (5 + 5 * code (args 0) + 1 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte, hg]
      simp [KBOParams.enc, List.ofFn_succ, fnOf]
    | run =>
      change gwN κ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2) = _ at hg
      show encN κ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2) = _
      rw [encN_eq]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 < 5) by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, ih 0, ih 1, ↓reduceIte, or_true, hg]
      simp [KBOParams.enc, List.ofFn_succ, fnOf]
    | s =>
      change gwN κ (5 + 5 * code (args 0) + 3) = _ at hg
      show encN κ (5 + 5 * code (args 0) + 3) = _
      rw [encN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 3 < 5) by omega, show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega,
        show (5 + 5 * code (args 0) + 3 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte, hg]
      simp [KBOParams.enc, List.ofFn_succ, fnOf]
    | sep =>
      change gwN κ (5 + 5 * code (args 0) + 4) = _ at hg
      show encN κ (5 + 5 * code (args 0) + 4) = _
      rw [encN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 4 < 5) by omega, show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega,
        show (5 + 5 * code (args 0) + 4 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte, hg]
      simp [KBOParams.enc, List.ofFn_succ, fnOf]

def encStep (L : List (List ℕ)) : List ℕ :=
  if L.length < 5 then [κ.weight (.inl (conOf L.length)), κ.prec (.inl (conOf L.length))]
  else if (L.length - 5) % 5 = 0 ∨ (L.length - 5) % 5 = 2 then
    gwN κ L.length :: κ.prec (.inr (fnOf ((L.length - 5) % 5))) ::
      (L.getD (Nat.unpair ((L.length - 5) / 5)).1 [] ++ L.getD (Nat.unpair ((L.length - 5) / 5)).2 [])
  else gwN κ L.length :: κ.prec (.inr (fnOf ((L.length - 5) % 5))) :: L.getD ((L.length - 5) / 5) []

theorem primrec_encStep : Primrec (encStep κ) := by
  have hn : Primrec fun L : List (List ℕ) => L.length := Primrec.list_length
  have hq : Primrec fun L : List (List ℕ) => (L.length - 5) / 5 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have hk : Primrec fun L : List (List ℕ) => (L.length - 5) % 5 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have g1 : Primrec fun L : List (List ℕ) => L.getD (Nat.unpair ((L.length - 5) / 5)).1 [] :=
    (Primrec.list_getD []).comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq))
  have g2 : Primrec fun L : List (List ℕ) => L.getD (Nat.unpair ((L.length - 5) / 5)).2 [] :=
    (Primrec.list_getD []).comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))
  have g3 : Primrec fun L : List (List ℕ) => L.getD ((L.length - 5) / 5) [] :=
    (Primrec.list_getD []).comp Primrec.id hq
  have hw : Primrec fun L : List (List ℕ) => gwN κ L.length := (primrec_gwN κ).comp hn
  have pf : Primrec fun L : List (List ℕ) => κ.prec (.inr (fnOf ((L.length - 5) % 5))) := (primrec_pFn κ).comp hk
  have hc : Primrec fun L : List (List ℕ) => [κ.weight (.inl (conOf L.length)), κ.prec (.inl (conOf L.length))] :=
    Primrec.list_cons.comp ((primrec_wCon κ).comp hn)
      (Primrec.list_cons.comp ((primrec_pCon κ).comp hn) (Primrec.const []))
  unfold encStep
  refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 5)) hc ?_
  exact Primrec.ite (PrimrecPred.or (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.eq.comp hk (Primrec.const 2)))
    (Primrec.list_cons.comp hw (Primrec.list_cons.comp pf (Primrec.list_append.comp g1 g2)))
    (Primrec.list_cons.comp hw (Primrec.list_cons.comp pf g3))

theorem primrec_encN : Primrec (encN κ) := by
  have : Primrec₂ fun (_ : Unit) (n : ℕ) => encN κ n := by
    refine Primrec.nat_strong_rec (fun _ n => encN κ n) (g := fun _ L => some (encStep κ L))
      (Primrec.option_some.comp ((primrec_encStep κ).comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    rw [encN_eq κ n]
    unfold encStep
    simp only [List.length_map, List.length_range]
    by_cases h : n < 5
    · simp [h]
    · have hk : (n - 5) / 5 < n := by omega
      have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
      have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
      simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
        List.getElem?_range h2, List.getElem?_range hk, Option.map_some, Option.getD_some]
  exact this.comp (Primrec.const ()) Primrec.id

theorem primrec_enc : Primrec fun t : T => κ.enc t :=
  ((primrec_encN κ).comp primrec_code).of_eq (encN_code κ)

theorem tsize_le_gw (t : T) : tsize t ≤ κ.gw t := by
  induction t with
  | const c =>
    have := κ.weight_pos (.inl c)
    show 1 ≤ κ.weight (.inl c)
    omega
  | app f args ih =>
    show 1 + ∑ i, tsize (args i) ≤ κ.weight (.inr f) + ∑ i, κ.gw (args i)
    have := κ.weight_pos (.inr f)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ih i
    omega

/-! ### The conditions -/

section Generic

/- The order is any order of the calculus that compares terms as the Knuth–Bendix order of `κ`
does; `κ.order` is one (`no_saturation_kbo_order`). -/
set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)]

/-- **The comparison of a Knuth–Bendix order is primitive recursive.** -/
theorem primrecRel_kboLt (hκ : ∀ a b : T, a < b ↔ List.Lex (· < ·) (κ.enc a) (κ.enc b)) :
    PrimrecRel fun a b : T => a < b :=
  (PrimrecRel.comp primrecRel_lexLt ((primrec_enc κ).comp Primrec.fst) ((primrec_enc κ).comp Primrec.snd)).of_eq
    fun _ => ((lt_iff_lexLt _ _).symm.trans List.lex_lt.symm).trans (hκ _ _).symm

/-- **Smaller terms have numbers below a bound.** A term below `m` weighs at most `m`, so it has at
most `gw m` symbols. -/
theorem code_le_kbo (hκ : ∀ a b : T, a < b ↔ List.Lex (· < ·) (κ.enc a) (κ.enc b)) (m u : T) (h : u ≤ m) :
    code u ≤ bound (κ.gw m) := by
  have hg : κ.gw u ≤ κ.gw m := by
    rcases h.lt_or_eq with h | rfl
    · exact κ.gw_le_of_lt ((hκ _ _).mp h)
    · exact le_rfl
  exact (code_le_bound u).trans (bound_mono ((tsize_le_gw κ u).trans hg))

variable [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig]

/-- **With a Knuth–Bendix order, the universal machine has no saturated set.** For any positive
weights and any precedence `κ`, if the order compares terms by the weighted Polish codes of `κ`, then
for every primitive recursive selection and every finite clause set whose data instances imply the
clocked theory of the universal machine, those instances are not saturated, or contain the empty
clause. -/
theorem no_saturation_kbo (hκ : ∀ a b : T, a < b ↔ List.Lex (· < ·) (κ.enc a) (κ.enc b))
    (S : Selection T) {sel : List Trip → Bool} (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none)
    (hselp : Primrec sel) (F : List (VClause sig))
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) :=
  no_saturation_bounded (primrecRel_kboLt κ hκ) (primrec_bound.comp (primrec_gw κ)) (code_le_kbo κ hκ)
    S hsel hselp F hF

end Generic

/-- The Knuth–Bendix order of `κ` meets the hypotheses of `no_saturation_kbo`. -/
theorem no_saturation_kbo_order :
    letI := κ.order
    haveI := κ.order_wellFounded
    haveI := κ.order_simplification
    ∀ (S : Selection T) {sel : List Trip → Bool}, (∀ D, sel D = true ↔ S.sel (clauseOf D) = none) →
      Primrec sel → ∀ F : List (VClause sig), (∀ I : Congruence sig,
        (∀ C ∈ instances Data F,
          Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
            Theory machine ⟨true, true, true⟩ (quotient I)) →
        ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) := by
  let _ := κ.order
  have _ := κ.order_wellFounded
  have _ := κ.order_simplification
  exact fun S _ hsel hselp F hF => no_saturation_kbo κ (fun _ _ => κ.lt_iff) S hsel hselp F hF

end KnuthBendix

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_bounded
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_kbo
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_kbo_order
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.empty_clause_escape
