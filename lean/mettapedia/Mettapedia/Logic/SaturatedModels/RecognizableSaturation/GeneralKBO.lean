module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTriples
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionKBO

/-!
# Knuth–Bendix orders give computable candidate models, for every finite signature

* If every term at or below `m` has a number at most `bnd m`, with `bnd` primitive recursive, the
  terms at or below `m` are listed in increasing order, primitive recursively (`belowBy`,
  `primrec_belowBy`), so the candidate model of the instances without selected literal is computable
  (`computable_candidate_bounded`).
* For a finite signature, numbered as in `GeneralTerms`, and a Knuth–Bendix order: the weight and the
  weighted Polish code are primitive recursive (`primrec_gw`, `primrec_enc`), hence so is the
  comparison (`primrecRel_kboLt`); a term below `m` has at most `gw m` symbols, so its number is at
  most `bound (gw m)` (`code_le_kbo`). **The candidate model is computable** for every finite list of
  clauses with variables and every selection decided primitive recursively
  (`computable_candidate_kbo`, and `computable_candidate_kbo_order` for the library's order itself).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

universe u v

/-! ## Insertion sort is primitive recursive -/

section Sorting

variable {α : Type*} [Primcodable α] (r : α → α → Prop) [DecidableRel r]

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

/-! ## Orders with a bound on the numbers of smaller terms -/

section Bounded

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [Primcodable (GroundTerm σ)]

/-- The terms at or below `m` among the numbers up to `bnd m`. -/
def candidates (bnd : GroundTerm σ → ℕ) (m : GroundTerm σ) : List (GroundTerm σ) :=
  ((List.range (bnd m + 1)).filterMap (Encodable.decode₂ (GroundTerm σ))).filter fun u => decide (u ≤ m)

/-- The same terms in increasing order. -/
def belowBy (bnd : GroundTerm σ → ℕ) (m : GroundTerm σ) : List (GroundTerm σ) :=
  (candidates bnd m).insertionSort (· ≤ ·)

theorem mem_belowBy {bnd : GroundTerm σ → ℕ} (hb : ∀ m u : GroundTerm σ, u ≤ m → Encodable.encode u ≤ bnd m)
    (m u : GroundTerm σ) : u ∈ belowBy bnd m ↔ u ≤ m := by
  unfold belowBy candidates
  rw [List.mem_insertionSort, List.mem_filter, List.mem_filterMap]
  constructor
  · rintro ⟨-, h⟩
    exact of_decide_eq_true h
  · intro h
    refine ⟨⟨Encodable.encode u, List.mem_range.mpr (by have := hb m u h; omega), Encodable.decode₂_encode u⟩,
      decide_eq_true h⟩

theorem candidates_nodup (bnd : GroundTerm σ → ℕ) (m : GroundTerm σ) : (candidates bnd m).Nodup := by
  unfold candidates
  refine List.Nodup.filter _ (List.Nodup.filterMap (fun c c' x hx hx' => ?_) List.nodup_range)
  rw [Option.mem_def, Encodable.decode₂_eq_some] at hx hx'
  rw [← hx, ← hx']

theorem belowBy_sorted (bnd : GroundTerm σ → ℕ) (m : GroundTerm σ) : (belowBy bnd m).Pairwise (· < ·) := by
  have h1 : (belowBy bnd m).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have h2 : (belowBy bnd m).Nodup := (List.perm_insertionSort _ _).nodup_iff.mpr (candidates_nodup bnd m)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

theorem primrec_belowBy (hlt : PrimrecRel fun a b : GroundTerm σ => a < b) {bnd : GroundTerm σ → ℕ}
    (hbp : Primrec bnd) : Primrec (belowBy bnd) := by
  have hle := primrecRel_le hlt
  have hb : Primrec fun m : GroundTerm σ => List.range (bnd m + 1) := Primrec.list_range.comp (Primrec.succ.comp hbp)
  have hd : Primrec fun m : GroundTerm σ => (List.range (bnd m + 1)).filterMap (Encodable.decode₂ (GroundTerm σ)) :=
    Primrec.listFilterMap hb (Primrec.decode₂.comp Primrec.snd).to₂
  have hc : Primrec (candidates bnd) := (PrimrecRel.listFilter hle).comp hd Primrec.id
  exact (primrec_insertionSort _ hle).comp hc

variable [TermPrimrec σ] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars]

/-- **With a primitive recursive bound on the numbers of smaller terms, the candidate model is
computable.** -/
theorem computable_candidate_bounded (hlt : PrimrecRel fun a b : GroundTerm σ => a < b)
    {P : GroundTerm σ → Prop} [DecidablePred P] (hP : PrimrecPred P) {d : GroundTerm σ} (hd : P d)
    {bnd : GroundTerm σ → ℕ} (hbp : Primrec bnd) (hb : ∀ m u : GroundTerm σ, u ≤ m → Encodable.encode u ≤ bnd m)
    {S : Selection (GroundTerm σ)} {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel) (F : List (VClause σ)) :
    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (free S (instances P F))).rel p.1 p.2 :=
  computable_candidate_below hlt hP hd (belowBy_sorted bnd) (mem_belowBy hb) (primrec_belowBy hlt hbp) hsel hselp F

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

theorem forall_lt_rel {β : Type*} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) :
    PrimrecRel fun (n : ℕ) (b : β) => ∀ j < n, R j b :=
  (PrimrecRel.comp (PrimrecRel.forall_mem_list hR) (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq
    fun x => by simp

theorem exists_lt_rel {β : Type*} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) :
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

/-! ## Knuth–Bendix orders on a finite signature -/

section KnuthBendix

variable {σ : LPSignature.{u, u, v, u}} (Sg : FiniteSig σ) (κ : KBOParams σ)

/-- A value of the head symbol, read from the number of a term. -/
def symN (g : σ.constants ⊕ σ.functionSymbols → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then (List.ofFn fun j : Fin Sg.nc => g (.inl (Sg.econ.symm j))).getD (n / 2) 0
  else (List.ofFn fun j : Fin Sg.nf => g (.inr (Sg.efn.symm j))).getD (Nat.unpair (n / 2)).1 0

theorem primrec_symN (g : σ.constants ⊕ σ.functionSymbols → ℕ) : Primrec (symN Sg g) :=
  Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)))
    ((Primrec.list_getD 0).comp (Primrec.const _) (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
    ((Primrec.list_getD 0).comp (Primrec.const _) (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))))

theorem symN_code (g : σ.constants ⊕ σ.functionSymbols → ℕ) (t : GroundTerm σ) :
    symN Sg g (Sg.code t) = g (KBOParams.head t) := by
  unfold symN
  cases t with
  | const c =>
    have he : Sg.code (.const c) % 2 = 0 := by simp only [FiniteSig.code]; omega
    have h2 : Sg.code (.const c) / 2 = (Sg.econ c).val := by simp only [FiniteSig.code]; omega
    rw [ite_eq_left he, h2, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [(Sg.econ c).isLt, KBOParams.head]
  | app f args =>
    have ho : ¬ Sg.code (.app f args) % 2 = 0 := by simp only [FiniteSig.code]; omega
    have h2 : Sg.code (.app f args) / 2 =
        Nat.pair (Sg.efn f).val (Encodable.encode (List.ofFn fun i => Sg.code (args i))) := by
      simp only [FiniteSig.code]; omega
    rw [ite_eq_right ho, h2, Nat.unpair_pair, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [(Sg.efn f).isLt, KBOParams.head]

/-- The weight, by recursion on numbers. -/
def gwN : ℕ → ℕ := foldN fun n L => symN Sg κ.weight n + L.sum

theorem gwN_code : ∀ t : GroundTerm σ, gwN Sg κ (Sg.code t) = κ.gw t
  | .const c => by
    rw [gwN, Sg.foldN_code_const, symN_code]
    rfl
  | .app f args => by
    rw [gwN, Sg.foldN_code_app, symN_code]
    simp only [KBOParams.head, KBOParams.gw, List.sum_ofFn]
    congr 1
    exact Finset.sum_congr rfl fun i _ => gwN_code (args i)

theorem primrec_gwN : Primrec (gwN Sg κ) := by
  have := primrec_foldN (α := Unit) (β := ℕ) (g := fun _ n L => symN Sg κ.weight n + L.sum)
    (Primrec.nat_add.comp ((primrec_symN Sg κ.weight).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_sum (Primrec.snd.comp Primrec.snd)))
  exact this.comp (Primrec.const ()) Primrec.id

/-- The weighted Polish code, by recursion on numbers. -/
def encN : ℕ → List ℕ := foldN fun n L => gwN Sg κ n :: symN Sg κ.prec n :: L.flatten

theorem encN_code : ∀ t : GroundTerm σ, encN Sg κ (Sg.code t) = κ.enc t
  | .const c => by
    rw [encN, Sg.foldN_code_const, gwN_code, symN_code]
    rfl
  | .app f args => by
    rw [encN, Sg.foldN_code_app, gwN_code, symN_code]
    simp only [KBOParams.head, KBOParams.enc]
    congr 3
    congr 1
    funext i
    exact encN_code (args i)

theorem primrec_encN : Primrec (encN Sg κ) := by
  have := primrec_foldN (α := Unit) (β := List ℕ) (g := fun _ n L => gwN Sg κ n :: symN Sg κ.prec n :: L.flatten)
    (Primrec.list_cons.comp ((primrec_gwN Sg κ).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp ((primrec_symN Sg κ.prec).comp (Primrec.fst.comp Primrec.snd))
        (Primrec.list_flatten.comp (Primrec.snd.comp Primrec.snd))))
  exact this.comp (Primrec.const ()) Primrec.id

theorem primrec_gw : letI := Sg.primcodable; Primrec κ.gw := by
  let _ := Sg.primcodable
  exact ((primrec_gwN Sg κ).comp Sg.primrec_code).of_eq (gwN_code Sg κ)

theorem primrec_enc : letI := Sg.primcodable; Primrec κ.enc := by
  let _ := Sg.primcodable
  exact ((primrec_encN Sg κ).comp Sg.primrec_code).of_eq (encN_code Sg κ)

/-! ### Sizes and a bound on numbers -/

/-- The number of symbols of a term. -/
def tsize : GroundTerm σ → ℕ
  | .const _ => 1
  | .app _ args => 1 + ∑ i, tsize (args i)

theorem tsize_le_gw : ∀ t : GroundTerm σ, tsize t ≤ κ.gw t
  | .const c => κ.weight_pos _
  | .app f args => by
    simp only [tsize, KBOParams.gw]
    have h1 := κ.weight_pos (.inr f)
    have h2 : ∑ i, tsize (args i) ≤ ∑ i, κ.gw (args i) :=
      Finset.sum_le_sum fun i _ => tsize_le_gw (args i)
    omega

/-- A bound on the arities. -/
def arSum : ℕ := (List.ofFn fun j : Fin Sg.nf => σ.functionArity (Sg.efn.symm j)).sum

theorem arity_le_arSum (f : σ.functionSymbols) : σ.functionArity f ≤ arSum Sg :=
  List.le_sum_of_mem (List.mem_ofFn.mpr ⟨Sg.efn f, by simp⟩)

theorem pair_le_pair {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  have h1 : Nat.pair a b ≤ Nat.pair a' b := by
    rcases ha.lt_or_eq with h | rfl
    · exact (Nat.pair_lt_pair_left b h).le
    · exact le_rfl
  have h2 : Nat.pair a' b ≤ Nat.pair a' b' := by
    rcases hb.lt_or_eq with h | rfl
    · exact (Nat.pair_lt_pair_right a' h).le
    · exact le_rfl
  exact h1.trans h2

theorem encode_le_replicate : ∀ (l : List ℕ) (k X : ℕ), l.length ≤ k → (∀ a ∈ l, a ≤ X) →
    Encodable.encode l ≤ Encodable.encode (List.replicate k X)
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l, k + 1, X, hl, hX => by
    simp only [List.replicate_succ, Encodable.encode_list_cons, Encodable.encode_nat]
    exact Nat.succ_le_succ (pair_le_pair (hX a List.mem_cons_self)
      (encode_le_replicate l k X (by simpa using hl) fun b hb => hX b (List.mem_cons_of_mem _ hb)))
  | _ :: _, 0, _, hl, _ => by simp at hl

/-- One step of the bound. -/
def boundStep (b : ℕ) : ℕ :=
  max b (2 * Sg.nc + 2 * Nat.pair Sg.nf (Encodable.encode (List.replicate (arSum Sg) b)) + 1)

/-- A bound on the numbers of the terms with at most `n` symbols. -/
def bound (n : ℕ) : ℕ := (boundStep Sg)^[n] 0

theorem bound_succ (n : ℕ) : bound Sg (n + 1) = boundStep Sg (bound Sg n) := by
  unfold bound
  rw [Function.iterate_succ_apply']

theorem bound_mono : Monotone (bound Sg) :=
  monotone_nat_of_le_succ fun n => by rw [bound_succ]; exact le_max_left _ _

theorem primrec_bound : Primrec (bound Sg) := by
  have hrep : Primrec fun b : ℕ => List.replicate (arSum Sg) b :=
    (Primrec.list_map (Primrec.const (List.range (arSum Sg))) Primrec₂.left).of_eq fun b => by simp
  have hs : Primrec (boundStep Sg) := by
    unfold boundStep
    exact Primrec.nat_max.comp Primrec.id (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const _)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.const _)
        (Primrec.encode.comp hrep)))) (Primrec.const 1))
  exact (Primrec.nat_iterate Primrec.id (Primrec.const 0) (hs.comp Primrec.snd).to₂).of_eq fun n => rfl

/-- **Numbers grow with size.** -/
theorem code_le_bound : ∀ t : GroundTerm σ, Sg.code t ≤ bound Sg (tsize t)
  | .const c => by
    have := (Sg.econ c).isLt
    simp only [FiniteSig.code, tsize, bound_succ, boundStep]
    refine le_trans ?_ (le_max_right _ _)
    omega
  | .app f args => by
    have hk : ∀ i, Sg.code (args i) ≤ bound Sg (∑ j, tsize (args j)) := fun i =>
      (code_le_bound (args i)).trans (bound_mono Sg (Finset.single_le_sum
        (f := fun j => tsize (args j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))
    have hl : Encodable.encode (List.ofFn fun i => Sg.code (args i)) ≤
        Encodable.encode (List.replicate (arSum Sg) (bound Sg (∑ j, tsize (args j)))) :=
      encode_le_replicate _ _ _ (by simpa using arity_le_arSum Sg f) fun a ha => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact hk i
    have hp := pair_le_pair (Sg.efn f).isLt.le hl
    simp only [FiniteSig.code, tsize]
    rw [show 1 + ∑ i, tsize (args i) = (∑ i, tsize (args i)) + 1 from Nat.add_comm _ _, bound_succ, boundStep]
    refine le_trans ?_ (le_max_right _ _)
    omega

/-! ### The comparison and the bound -/

section Order

set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm σ)]

/-- **The comparison of a Knuth–Bendix order is primitive recursive.** -/
theorem primrecRel_kboLt (hκ : ∀ a b : GroundTerm σ, a < b ↔ List.Lex (· < ·) (κ.enc a) (κ.enc b)) :
    letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b := by
  let _ := Sg.primcodable
  exact (PrimrecRel.comp primrecRel_lexLt ((primrec_enc Sg κ).comp Primrec.fst)
    ((primrec_enc Sg κ).comp Primrec.snd)).of_eq
    fun _ => ((lt_iff_lexLt _ _).symm.trans List.lex_lt.symm).trans (hκ _ _).symm

/-- **Smaller terms have numbers below a bound**: a term below `m` weighs at most `gw m`, so it has
at most `gw m` symbols. -/
theorem code_le_kbo (hκ : ∀ a b : GroundTerm σ, a < b ↔ List.Lex (· < ·) (κ.enc a) (κ.enc b))
    (m u : GroundTerm σ) (h : u ≤ m) : Sg.code u ≤ bound Sg (κ.gw m) := by
  have hg : κ.gw u ≤ κ.gw m := by
    rcases h.lt_or_eq with h | rfl
    · exact κ.gw_le_of_lt ((hκ _ _).mp h)
    · exact le_rfl
  exact (code_le_bound Sg u).trans (bound_mono Sg ((tsize_le_gw κ u).trans hg))

variable [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars]

/-- **For every finite signature and every Knuth–Bendix order, the candidate model is computable**:
for every finite list of clauses with variables, values in a primitive recursive `P`, and every
selection decided primitive recursively, the candidate model of the instances without selected
literal is computable. Saturation is not needed. -/
theorem computable_candidate_kbo (hκ : ∀ a b : GroundTerm σ, a < b ↔ List.Lex (· < ·) (κ.enc a) (κ.enc b))
    {P : GroundTerm σ → Prop} [DecidablePred P] (hP : letI := Sg.primcodable; PrimrecPred P)
    {d : GroundTerm σ} (hd : P d) {S : Selection (GroundTerm σ)} {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : letI := Sg.primcodable; Primrec sel)
    (F : List (VClause σ)) :
    letI := Sg.primcodable
    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (free S (instances P F))).rel p.1 p.2 := by
  let _ := Sg.primcodable
  have := Sg.termPrimrec
  exact computable_candidate_bounded (primrecRel_kboLt Sg κ hκ) hP hd
    ((primrec_bound Sg).comp (primrec_gw Sg κ)) (fun m u h => (Sg.encode_eq u).trans_le (code_le_kbo Sg κ hκ m u h))
    hsel hselp F

end Order

/-- **The library's Knuth–Bendix order itself.** -/
theorem computable_candidate_kbo_order [DecidableEq σ.vars] {P : GroundTerm σ → Prop} [DecidablePred P]
    (hP : letI := Sg.primcodable; PrimrecPred P) {d : GroundTerm σ} (hd : P d) :
    letI := κ.order
    letI : WellFoundedLT (GroundTerm σ) := κ.order_wellFounded
    letI : GroundSimplification σ := κ.order_simplification
    ∀ {S : Selection (GroundTerm σ)} {sel : List (Trip σ) → Bool},
      (∀ D, sel D = true ↔ S.sel (clauseOf D) = none) → (letI := Sg.primcodable; Primrec sel) →
      ∀ F : List (VClause σ), letI := Sg.primcodable
        ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (free S (instances P F))).rel p.1 p.2 := by
  let _ := κ.order
  let _ : WellFoundedLT (GroundTerm σ) := κ.order_wellFounded
  let _ : GroundSimplification σ := κ.order_simplification
  intro S sel hsel hselp F
  exact computable_candidate_kbo Sg κ (fun _ _ => Iff.rfl) hP hd hsel hselp F

end KnuthBendix

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General
