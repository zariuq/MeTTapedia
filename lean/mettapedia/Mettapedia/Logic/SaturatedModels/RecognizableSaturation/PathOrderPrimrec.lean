module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.UnitTables

/-!
# The path order of the clocked terms is primitive recursive

`lpoN` computes the path order on pairs of term numbers, by recursion over the pairs. On terms the
three cases of the path order read the same for constants and applications: `s > t` if an argument
of `s` is `t` or above it; or the head of `t` comes before that of `s` and `s` is above every argument
of `t`; or the heads agree, the arguments of `s` are larger from left to right, and `s` is above every
argument of `t` (`lpoN_code`). So the comparison of the order of the recorded prover run is primitive
recursive (`primrecRel_lpo`), although this order has infinitely many terms below some terms. The
theorems for orders with a primitive recursive comparison therefore hold for it: after negative
selection the model is computable (`computable_units_lpo`), and such a selection does not finish on
the universal machine (`no_saturation_negative_lpo`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-! ## Heads and arguments by number -/

/-- The head symbol of a term. -/
def hd : T → Con ⊕ Fn
  | .const c => .inl c
  | .app f _ => .inr f

/-- The precedence of the head of the term with number `c`. -/
def headN (c : ℕ) : ℕ := if c < 5 then prec (.inl (conOf c)) else prec (.inr (fnOf ((c - 5) % 5)))

theorem headN_code (t : T) : headN (code t) = prec (hd t) := by
  cases t with
  | const c => simp [headN, code, conIndex_lt c, conOf_index, hd]
  | app f args =>
    cases f with
    | p =>
      show headN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0) = _
      unfold headN
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 < 5) by omega, ↓reduceIte,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega]
      rfl
    | step =>
      show headN (5 + 5 * code (args 0) + 1) = _
      unfold headN
      simp only [show ¬ (5 + 5 * code (args 0) + 1 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega]
      rfl
    | run =>
      show headN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2) = _
      unfold headN
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 < 5) by omega, ↓reduceIte,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega]
      rfl
    | s =>
      show headN (5 + 5 * code (args 0) + 3) = _
      unfold headN
      simp only [show ¬ (5 + 5 * code (args 0) + 3 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega]
      rfl
    | sep =>
      show headN (5 + 5 * code (args 0) + 4) = _
      unfold headN
      simp only [show ¬ (5 + 5 * code (args 0) + 4 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega]
      rfl

theorem primrec_headN : Primrec headN := by
  have hc : Primrec fun c => prec (.inl (conOf c)) := primrec_of_min 4 fun i => by rw [conOf_min]
  have hf : Primrec fun i => prec (.inr (fnOf i)) := primrec_of_min 4 fun i => by rw [fnOf_min]
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 5)) hc
    (hf.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 5)) (Primrec.const 5)))

/-- The numbers of the arguments of the term with number `c`. -/
def kidsN (c : ℕ) : List ℕ := (argList (decode c)).map code

theorem kidsN_code (t : T) : kidsN (code t) = (argList t).map code := by
  unfold kidsN
  rw [decode_code]

theorem primrec_kidsN : Primrec kidsN :=
  Primrec.list_map (primrec_argList.comp primrec_decode) (primrec_code.comp Primrec.snd).to₂

theorem code_arg_lt (f : Fn) (args : Fin (arity f) → T) (i : Fin (arity f)) :
    code (args i) < code (GroundTerm.app f args) := by
  cases f with
  | p =>
    show code (args i) < 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have := Nat.left_le_pair (code (args 0)) (code (args 1)); omega
    · have := Nat.right_le_pair (code (args 0)) (code (args 1)); omega
  | step =>
    show code (args i) < 5 + 5 * code (args 0) + 1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    omega
  | run =>
    show code (args i) < 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have := Nat.left_le_pair (code (args 0)) (code (args 1)); omega
    · have := Nat.right_le_pair (code (args 0)) (code (args 1)); omega
  | s =>
    show code (args i) < 5 + 5 * code (args 0) + 3
    obtain rfl : i = 0 := Subsingleton.elim _ _
    omega
  | sep =>
    show code (args i) < 5 + 5 * code (args 0) + 4
    obtain rfl : i = 0 := Subsingleton.elim _ _
    omega

/-! ## The order on numbers -/

/-- One step of the path order on numbers, from its values `val` at smaller pairs. -/
def lpoStep (val : ℕ → ℕ → Bool) (cs ct : ℕ) : Bool := decide (
  (∃ c ∈ kidsN cs, c = ct ∨ val c ct = true) ∨
  (headN ct < headN cs ∧ ∀ c ∈ kidsN ct, val cs c = true) ∨
  (headN cs = headN ct ∧
    (∃ i < (kidsN cs).length, (∀ k < i, (kidsN cs).getD k 0 = (kidsN ct).getD k 0) ∧
      val ((kidsN cs).getD i 0) ((kidsN ct).getD i 0) = true) ∧
    ∀ c ∈ kidsN ct, val cs c = true))

/-- **The path order on numbers**: is the term numbered by the first component of `n` above the term
numbered by its second? -/
def lpoN (n : ℕ) : Bool :=
  lpoStep (fun a b => if _h : Nat.pair a b < n then lpoN (Nat.pair a b) else false)
    (Nat.unpair n).1 (Nat.unpair n).2
termination_by n

theorem lpoN_eq (n : ℕ) : lpoN n = lpoStep (fun a b => if Nat.pair a b < n then lpoN (Nat.pair a b) else false)
    (Nat.unpair n).1 (Nat.unpair n).2 := by
  rw [lpoN]
  simp only [dite_eq_ite]

theorem mem_argList_lt {s c : T} (h : c ∈ argList s) : code c < code s := by
  cases s with
  | const _ => simp [argList] at h
  | app f args =>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact code_arg_lt f args i

theorem length_argList_of_hd {s t : T} (h : hd s = hd t) : (argList s).length = (argList t).length := by
  cases s with
  | const c =>
    cases t with
    | const d => simp [argList]
    | app g ts => simp [hd] at h
  | app f ss =>
    cases t with
    | const d => simp [hd] at h
    | app g ts =>
      simp only [hd, Sum.inr.injEq] at h
      subst h
      simp [argList]

theorem getD_ofFn {n : ℕ} (g : Fin n → T) (d : T) {k : ℕ} (hk : k < n) : (List.ofFn g).getD k d = g ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hk]

/-- **The path order in one form for constants and applications.** -/
theorem lpo_uniform (s t : T) : lpoGroundGt spec s t ↔
    (∃ c ∈ argList s, c = t ∨ lpoGroundGt spec c t) ∨
    (prec (hd t) < prec (hd s) ∧ ∀ c ∈ argList t, lpoGroundGt spec s c) ∨
    (hd s = hd t ∧ (∃ i < (argList s).length, (∀ k < i, (argList s).getD k s = (argList t).getD k s) ∧
        lpoGroundGt spec ((argList s).getD i s) ((argList t).getD i s)) ∧
      ∀ c ∈ argList t, lpoGroundGt spec s c) := by
  cases s with
  | const c =>
    cases t with
    | const d =>
      rw [lpoGroundGt]
      simp [argList, hd]
      rfl
    | app g ts =>
      rw [lpoGroundGt]
      simp [argList, hd, List.mem_ofFn]
      exact fun _ => Iff.rfl
  | app f ss =>
    cases t with
    | const d =>
      rw [lpoGroundGt]
      simp [argList, hd, List.mem_ofFn]
      rfl
    | app g ts =>
      rw [lpoGroundGt]
      simp only [argList, hd, List.mem_ofFn, Sum.inr.injEq, List.length_ofFn]
      apply or_congr
      · constructor
        · rintro ⟨i, h⟩; exact ⟨ss i, ⟨i, rfl⟩, h⟩
        · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
      apply or_congr
      · apply and_congr Iff.rfl
        constructor
        · rintro h _ ⟨j, rfl⟩; exact h j
        · intro h j; exact h _ ⟨j, rfl⟩
      constructor
      · rintro ⟨rfl, ⟨i, hk, hi⟩, hall⟩
        refine ⟨rfl, ⟨i.val, i.isLt, fun k hk' => ?_, ?_⟩, fun _ ⟨j, hj⟩ => hj ▸ hall j⟩
        · rw [getD_ofFn ss _ (lt_trans hk' i.isLt), getD_ofFn ts _ (lt_trans hk' i.isLt)]
          exact hk ⟨k, lt_trans hk' i.isLt⟩ hk'
        · rw [getD_ofFn ss _ i.isLt, getD_ofFn ts _ i.isLt]
          exact hi
      · rintro ⟨rfl, ⟨i, hi, hk, hv⟩, hall⟩
        refine ⟨rfl, ⟨⟨i, hi⟩, fun k hk' => ?_, ?_⟩, fun j => hall _ ⟨j, rfl⟩⟩
        · have := hk k.val hk'
          rwa [getD_ofFn ss _ (lt_trans hk' hi), getD_ofFn ts _ (lt_trans hk' hi)] at this
        · rwa [getD_ofFn ss _ hi, getD_ofFn ts _ hi] at hv

theorem getD_mem' {l : List T} (d : T) {i : ℕ} (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem exists_mem_map_code {l : List T} {P : ℕ → Prop} : (∃ c ∈ l.map code, P c) ↔ ∃ a ∈ l, P (code a) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨code a, List.mem_map_of_mem ha, h⟩

theorem getD_map_code {l : List T} (d : T) {k : ℕ} (hk : k < l.length) : (l.map code).getD k 0 = code (l.getD k d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- **The path order, computed.** -/
theorem lpoN_code (s t : T) : lpoN (Nat.pair (code s) (code t)) = true ↔ lpoGroundGt spec s t := by
  induction hn : Nat.pair (code s) (code t) using Nat.strong_induction_on generalizing s t with
  | _ n ih =>
  have val : ∀ x y : T, Nat.pair (code x) (code y) < n →
      ((if Nat.pair (code x) (code y) < n then lpoN (Nat.pair (code x) (code y)) else false) = true ↔
        lpoGroundGt spec x y) := by
    intro x y hxy
    simp only [hxy, ↓reduceIte]
    exact ih _ hxy x y rfl
  have hu : Nat.unpair n = (code s, code t) := by rw [← hn, Nat.unpair_pair]
  rw [lpoN_eq, hu]
  simp only [lpoStep, decide_eq_true_iff]
  rw [kidsN_code, kidsN_code, headN_code, headN_code, lpo_uniform]
  have hleft : ∀ c ∈ argList s, Nat.pair (code c) (code t) < n := fun c hc => by
    rw [← hn]; exact Nat.pair_lt_pair_left _ (mem_argList_lt hc)
  have hright : ∀ c ∈ argList t, Nat.pair (code s) (code c) < n := fun c hc => by
    rw [← hn]; exact Nat.pair_lt_pair_right _ (mem_argList_lt hc)
  have hall : (∀ c ∈ (argList t).map code,
        (if Nat.pair (code s) c < n then lpoN (Nat.pair (code s) c) else false) = true) ↔
      ∀ c ∈ argList t, lpoGroundGt spec s c := by
    simp only [List.forall_mem_map]
    exact forall₂_congr fun c hc => val _ _ (hright c hc)
  have hfirst : (∃ c ∈ (argList s).map code, c = code t ∨
        (if Nat.pair c (code t) < n then lpoN (Nat.pair c (code t)) else false) = true) ↔
      ∃ c ∈ argList s, c = t ∨ lpoGroundGt spec c t := by
    rw [exists_mem_map_code]
    refine exists_congr fun c => and_congr_right fun hc => or_congr ?_ (val _ _ (hleft c hc))
    exact ⟨fun h => termEquiv.injective h, fun h => by rw [h]⟩
  rw [hall, hfirst]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  have hhd : prec (hd s) = prec (hd t) ↔ hd s = hd t := ⟨fun h => prec_injective h, fun h => by rw [h]⟩
  rw [hhd]
  constructor
  · rintro ⟨heq, ⟨i, hi, hk, hv⟩, hall'⟩
    have hlen := length_argList_of_hd heq
    rw [List.length_map] at hi
    refine ⟨heq, ⟨i, hi, fun k hk' => ?_, ?_⟩, hall'⟩
    · have := hk k hk'
      rw [getD_map_code s (lt_trans hk' hi), getD_map_code s (by omega)] at this
      exact termEquiv.injective this
    · have hi' : i < (argList t).length := by omega
      have e1 := getD_map_code (l := argList s) s hi
      have e2 := getD_map_code (l := argList t) s hi'
      simp only [e1, e2] at hv
      refine (val _ _ ?_).mp hv
      rw [← hn]
      calc Nat.pair (code ((argList s).getD i s)) (code ((argList t).getD i s))
          < Nat.pair (code s) (code ((argList t).getD i s)) :=
            Nat.pair_lt_pair_left _ (mem_argList_lt (getD_mem' s hi))
        _ < Nat.pair (code s) (code t) := Nat.pair_lt_pair_right _ (mem_argList_lt (getD_mem' s hi'))
  · rintro ⟨heq, ⟨i, hi, hk, hv⟩, hall'⟩
    have hlen := length_argList_of_hd heq
    refine ⟨heq, ⟨i, by rw [List.length_map]; exact hi, fun k hk' => ?_, ?_⟩, hall'⟩
    · rw [getD_map_code s (lt_trans hk' hi), getD_map_code s (by omega), hk k hk']
    · have hi' : i < (argList t).length := by omega
      have e1 := getD_map_code (l := argList s) s hi
      have e2 := getD_map_code (l := argList t) s hi'
      simp only [e1, e2]
      refine (val _ _ ?_).mpr hv
      rw [← hn]
      calc Nat.pair (code ((argList s).getD i s)) (code ((argList t).getD i s))
          < Nat.pair (code s) (code ((argList t).getD i s)) :=
            Nat.pair_lt_pair_left _ (mem_argList_lt (getD_mem' s hi))
        _ < Nat.pair (code s) (code t) := Nat.pair_lt_pair_right _ (mem_argList_lt (getD_mem' s hi'))

/-! ## Primitive recursion -/

def lpoStepL (L : List Bool) : Bool :=
  lpoStep (fun a b => L.getD (Nat.pair a b) false) (Nat.unpair L.length).1 (Nat.unpair L.length).2

theorem primrec_lpoStepL : Primrec lpoStepL := by
  have hcs : Primrec fun L : List Bool => (Nat.unpair L.length).1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length)
  have hct : Primrec fun L : List Bool => (Nat.unpair L.length).2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.list_length)
  have hks : Primrec fun L : List Bool => kidsN (Nat.unpair L.length).1 := primrec_kidsN.comp hcs
  have hkt : Primrec fun L : List Bool => kidsN (Nat.unpair L.length).2 := primrec_kidsN.comp hct
  have hv : ∀ {α : Type} [Primcodable α] {a b : α → ℕ} {M : α → List Bool}, Primrec a → Primrec b → Primrec M →
      PrimrecPred fun x => (M x).getD (Nat.pair (a x) (b x)) false = true := fun ha hb hM =>
    Primrec.eq.comp ((Primrec.list_getD false).comp hM (Primrec₂.natPair.comp ha hb)) (Primrec.const true)
  have first : PrimrecPred fun L : List Bool => ∃ c ∈ kidsN (Nat.unpair L.length).1,
      c = (Nat.unpair L.length).2 ∨ L.getD (Nat.pair c (Nat.unpair L.length).2) false = true := by
    have hR : PrimrecRel fun (c : ℕ) (L : List Bool) =>
        c = (Nat.unpair L.length).2 ∨ L.getD (Nat.pair c (Nat.unpair L.length).2) false = true :=
      PrimrecPred.or (Primrec.eq.comp Primrec.fst (hct.comp Primrec.snd))
        (hv Primrec.fst (hct.comp Primrec.snd) Primrec.snd)
    exact PrimrecRel.comp (PrimrecRel.exists_mem_list hR) hks Primrec.id
  have hall : PrimrecPred fun L : List Bool => ∀ c ∈ kidsN (Nat.unpair L.length).2,
      L.getD (Nat.pair (Nat.unpair L.length).1 c) false = true := by
    have hR : PrimrecRel fun (c : ℕ) (L : List Bool) => L.getD (Nat.pair (Nat.unpair L.length).1 c) false = true :=
      hv (hcs.comp Primrec.snd) Primrec.fst Primrec.snd
    exact PrimrecRel.comp (PrimrecRel.forall_mem_list hR) hkt Primrec.id
  have hlex : PrimrecPred fun L : List Bool => ∃ i < (kidsN (Nat.unpair L.length).1).length,
      (∀ k < i, (kidsN (Nat.unpair L.length).1).getD k 0 = (kidsN (Nat.unpair L.length).2).getD k 0) ∧
      L.getD (Nat.pair ((kidsN (Nat.unpair L.length).1).getD i 0) ((kidsN (Nat.unpair L.length).2).getD i 0)) false = true := by
    have hE : PrimrecRel fun (k : ℕ) (L : List Bool) =>
        (kidsN (Nat.unpair L.length).1).getD k 0 = (kidsN (Nat.unpair L.length).2).getD k 0 :=
      Primrec.eq.comp ((Primrec.list_getD 0).comp (hks.comp Primrec.snd) Primrec.fst)
        ((Primrec.list_getD 0).comp (hkt.comp Primrec.snd) Primrec.fst)
    have hI : PrimrecRel fun (i : ℕ) (L : List Bool) =>
        (∀ k < i, (kidsN (Nat.unpair L.length).1).getD k 0 = (kidsN (Nat.unpair L.length).2).getD k 0) ∧
        L.getD (Nat.pair ((kidsN (Nat.unpair L.length).1).getD i 0) ((kidsN (Nat.unpair L.length).2).getD i 0)) false = true :=
      PrimrecPred.and (forall_lt_rel hE)
        (hv ((Primrec.list_getD 0).comp (hks.comp Primrec.snd) Primrec.fst)
          ((Primrec.list_getD 0).comp (hkt.comp Primrec.snd) Primrec.fst) Primrec.snd)
    exact PrimrecRel.comp (exists_lt_rel hI) (Primrec.list_length.comp hks) Primrec.id
  have hP := PrimrecPred.or first (PrimrecPred.or
    (PrimrecPred.and (Primrec.nat_lt.comp (primrec_headN.comp hct) (primrec_headN.comp hcs)) hall)
    (PrimrecPred.and (Primrec.eq.comp (primrec_headN.comp hcs) (primrec_headN.comp hct)) (PrimrecPred.and hlex hall)))
  exact hP.decide

theorem primrec_lpoN : Primrec lpoN := by
  have : Primrec₂ fun (_ : Unit) (n : ℕ) => lpoN n := by
    refine Primrec.nat_strong_rec (fun _ n => lpoN n) (g := fun _ L => some (lpoStepL L))
      (Primrec.option_some.comp (primrec_lpoStepL.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    rw [lpoN_eq n]
    unfold lpoStepL
    simp only [List.length_map, List.length_range]
    congr 1
    funext a b
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases h : Nat.pair a b < n
    · rw [List.getElem?_range h]; simp [h]
    · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]
  exact this.comp (Primrec.const ()) Primrec.id

/-! ## The order of the recorded run -/

/-- **The comparison of the path order is primitive recursive.** -/
theorem primrecRel_lpo : PrimrecRel fun a b : T => a < b :=
  (Primrec.eq.comp (primrec_lpoN.comp (Primrec₂.natPair.comp (primrec_code.comp Primrec.snd)
    (primrec_code.comp Primrec.fst))) (Primrec.const true)).of_eq fun p => by
      rw [lpoN_code]
      exact lt_iff_gt.symm

/-- **With the path order, after negative selection the model is computable.** -/
theorem computable_units_lpo {S : Selection T} {F : List (VClause sig)}
    (horn : ∀ C ∈ instances Data F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances Data F)) (noEmpty : (0 : Clause T) ∉ instances Data F) :
    ComputablePred fun p : T × T => (candidateModel (dataUnits F)).rel p.1 p.2 :=
  computable_units primrecRel_lpo horn picks saturated noEmpty

/-- **With the path order of the recorded run, negative selection does not finish on the universal
machine.** -/
theorem no_saturation_negative_lpo {S : Selection T} {F : List (VClause sig)}
    (horn : ∀ C ∈ instances Data F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) :=
  no_saturation_negative primrecRel_lpo horn picks hF

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.lpoN_code
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.primrecRel_lpo
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_negative_lpo
