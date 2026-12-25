module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralSeparations
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.MissingVariables

/-!
# The general theorems, applied to the universal machine

The signature of the clocked universal machine is finite (`machineSig`). Its terms are numbered in two
ways: by `ClockedCoding` and by `GeneralTerms`. Each number is computed from the other primitive
recursively (`gN_code`, `mN_code`), so the terms with the general numbering (`TG`) and the terms with
the machine's are primitive recursively equivalent (`primrec_toG`, `primrec_ofG`).

Consequence: the data instances of a clause list that imply the clocked theory have **no computable
model** in the sense of the general theorems (`noComputableModel_machine`), so their hypothesis is
met. The general separation for missing variables then gives the machine's again
(`no_saturation_noMissing_general`, the statement of `no_saturation_noMissing_lpo`, by another
proof), and so does the one for negative selection (`no_saturation_negative_general`, the statement of
`no_saturation_negative_lpo`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-- **The symbols of the machine, numbered.** -/
def machineSig : FiniteSig sig where
  nc := 5
  nf := 5
  econ := { toFun := fun c => ⟨conIndex c, conIndex_lt c⟩, invFun := fun i => conOf i,
            left_inv := conOf_index, right_inv := fun i => Fin.ext (conIndex_of i.isLt) }
  efn := { toFun := fun f => ⟨fnIndex f, fnIndex_lt f⟩, invFun := fun i => fnOf i,
           left_inv := fnOf_index, right_inv := fun i => Fin.ext (fnIndex_of i.isLt) }

/-- The terms of the machine with the general numbering. -/
def TG : Type := T

instance : Primcodable TG := machineSig.primcodable

/-- A term with the general numbering. -/
def toG (t : T) : TG := t

/-- A term with the machine's numbering. -/
def ofG (t : TG) : T := t

/-! ## From the machine's numbers to the general ones -/

/-- The general number of the term with the machine's number `n`. -/
def gN (n : ℕ) : ℕ :=
  if h : n < 5 then 2 * n
  else
    have hk : (n - 5) / 5 < n := by omega
    have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
    have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
    if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      2 * Nat.pair ((n - 5) % 5) (Encodable.encode [gN (Nat.unpair ((n - 5) / 5)).1, gN (Nat.unpair ((n - 5) / 5)).2]) + 1
    else 2 * Nat.pair ((n - 5) % 5) (Encodable.encode [gN ((n - 5) / 5)]) + 1
termination_by n

theorem gN_eq (n : ℕ) : gN n = if n < 5 then 2 * n
    else if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      2 * Nat.pair ((n - 5) % 5) (Encodable.encode [gN (Nat.unpair ((n - 5) / 5)).1, gN (Nat.unpair ((n - 5) / 5)).2]) + 1
    else 2 * Nat.pair ((n - 5) % 5) (Encodable.encode [gN ((n - 5) / 5)]) + 1 := by
  rw [gN]
  by_cases h : n < 5 <;> simp [h]

theorem gN_binary {a b k : ℕ} (hk : k = 0 ∨ k = 2) :
    gN (5 + 5 * Nat.pair a b + k) = 2 * Nat.pair k (Encodable.encode [gN a, gN b]) + 1 := by
  rw [gN_eq]
  rw [ite_eq_right (by omega), show (5 + 5 * Nat.pair a b + k - 5) % 5 = k by omega,
    show (5 + 5 * Nat.pair a b + k - 5) / 5 = Nat.pair a b by omega, Nat.unpair_pair, ite_eq_left hk]

theorem gN_unary {a k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 4) :
    gN (5 + 5 * a + k) = 2 * Nat.pair k (Encodable.encode [gN a]) + 1 := by
  rw [gN_eq]
  rw [ite_eq_right (by omega), show (5 + 5 * a + k - 5) % 5 = k by omega,
    show (5 + 5 * a + k - 5) / 5 = a by omega, ite_eq_right (by omega)]

theorem gN_code (t : T) : gN (code t) = machineSig.code t := by
  induction t with
  | const c =>
    show gN (conIndex c) = 2 * conIndex c
    rw [gN_eq, ite_eq_left (conIndex_lt c)]
  | app f args ih =>
    cases f with
    | p =>
      show gN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0) = _
      rw [gN_binary (Or.inl rfl), ih 0, ih 1]
      rfl
    | step =>
      show gN (5 + 5 * code (args 0) + 1) = _
      rw [gN_unary (Or.inl rfl), ih 0]
      rfl
    | run =>
      show gN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2) = _
      rw [gN_binary (Or.inr rfl), ih 0, ih 1]
      rfl
    | s =>
      show gN (5 + 5 * code (args 0) + 3) = _
      rw [gN_unary (Or.inr (Or.inl rfl)), ih 0]
      rfl
    | sep =>
      show gN (5 + 5 * code (args 0) + 4) = _
      rw [gN_unary (Or.inr (Or.inr rfl)), ih 0]
      rfl

/-- One step of `gN`: `L` holds the values below its length. -/
def gStep (L : List ℕ) : ℕ :=
  if L.length < 5 then 2 * L.length
  else if (L.length - 5) % 5 = 0 ∨ (L.length - 5) % 5 = 2 then
    2 * Nat.pair ((L.length - 5) % 5) (Encodable.encode [L.getD (Nat.unpair ((L.length - 5) / 5)).1 0,
      L.getD (Nat.unpair ((L.length - 5) / 5)).2 0]) + 1
  else 2 * Nat.pair ((L.length - 5) % 5) (Encodable.encode [L.getD ((L.length - 5) / 5) 0]) + 1

theorem primrec_gStep : Primrec gStep := by
  have hn : Primrec fun L : List ℕ => L.length := Primrec.list_length
  have hq : Primrec fun L : List ℕ => (L.length - 5) / 5 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have hk : Primrec fun L : List ℕ => (L.length - 5) % 5 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have g1 : Primrec fun L : List ℕ => L.getD (Nat.unpair ((L.length - 5) / 5)).1 0 :=
    (Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq))
  have g2 : Primrec fun L : List ℕ => L.getD (Nat.unpair ((L.length - 5) / 5)).2 0 :=
    (Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))
  have g3 : Primrec fun L : List ℕ => L.getD ((L.length - 5) / 5) 0 := (Primrec.list_getD 0).comp Primrec.id hq
  have node : ∀ {e : List ℕ → ℕ}, Primrec e → Primrec fun L : List ℕ => 2 * Nat.pair ((L.length - 5) % 5) (e L) + 1 :=
    fun he => Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp hk he)) (Primrec.const 1)
  unfold gStep
  refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 5)) (Primrec.nat_mul.comp (Primrec.const 2) hn) ?_
  exact Primrec.ite (PrimrecPred.or (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.eq.comp hk (Primrec.const 2)))
    (node (Primrec.encode.comp (Primrec.list_cons.comp g1 (Primrec.list_cons.comp g2 (Primrec.const [])))))
    (node (Primrec.encode.comp (Primrec.list_cons.comp g3 (Primrec.const []))))

theorem primrec_gN : Primrec gN := by
  have : Primrec₂ fun (_ : Unit) (n : ℕ) => gN n := by
    refine Primrec.nat_strong_rec (fun _ n => gN n) (g := fun _ L => some (gStep L))
      (Primrec.option_some.comp (primrec_gStep.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    rw [gN_eq n]
    unfold gStep
    simp only [List.length_map, List.length_range]
    by_cases h : n < 5
    · simp [h]
    · have hk : (n - 5) / 5 < n := by omega
      have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
      have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
      simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
        List.getElem?_range h2, List.getElem?_range hk, Option.map_some, Option.getD_some]
  exact this.comp (Primrec.const ()) Primrec.id

/-- **From the machine's numbering to the general one, primitive recursively.** -/
theorem primrec_toG : Primrec toG :=
  Primrec.encode_iff.mp ((primrec_gN.comp primrec_code).of_eq fun t => gN_code t)

/-! ## From the general numbers to the machine's -/

/-- One step of `mN`. -/
def mStep (n : ℕ) (L : List ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else 5 + 5 * (if L.length = 2 then Nat.pair (L.getD 0 0) (L.getD 1 0) else L.getD 0 0) + (Nat.unpair (n / 2)).1

/-- The machine's number of the term with the general number `n`. -/
def mN : ℕ → ℕ := foldN mStep

theorem mN_code (t : T) : mN (machineSig.code t) = code t := by
  induction t with
  | const c =>
    rw [mN, machineSig.foldN_code_const]
    show mStep (2 * conIndex c) [] = conIndex c
    unfold mStep
    rw [ite_eq_left (by omega)]
    omega
  | app f args ih =>
    rw [mN, machineSig.foldN_code_app]
    have hk : ∀ i, foldN mStep (machineSig.code (args i)) = code (args i) := ih
    simp only [hk]
    have ho : ¬ machineSig.code (.app f args) % 2 = 0 := by simp only [FiniteSig.code]; omega
    have h2 : machineSig.code (.app f args) / 2 =
        Nat.pair (machineSig.efn f).val (Encodable.encode (List.ofFn fun i => machineSig.code (args i))) := by
      simp only [FiniteSig.code]; omega
    unfold mStep
    rw [ite_eq_right ho, h2, Nat.unpair_pair]
    cases f with
    | p => simp [List.ofFn_succ]; rfl
    | step => simp [List.ofFn_succ]; rfl
    | run => simp [List.ofFn_succ]; rfl
    | s => simp [List.ofFn_succ]; rfl
    | sep => simp [List.ofFn_succ]; rfl

theorem primrec_mN : Primrec mN := by
  have hn : Primrec fun p : Unit × ℕ × List ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun p : Unit × ℕ × List ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hstep : Primrec fun p : Unit × ℕ × List ℕ => mStep p.2.1 p.2.2 := by
    unfold mStep
    refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hn (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_div.comp hn (Primrec.const 2)) ?_
    refine Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 5) ?_))
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp hn (Primrec.const 2))))
    exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.const 2))
      (Primrec₂.natPair.comp ((Primrec.list_getD 0).comp hl (Primrec.const 0))
        ((Primrec.list_getD 0).comp hl (Primrec.const 1)))
      ((Primrec.list_getD 0).comp hl (Primrec.const 0))
  exact (primrec_foldN (α := Unit) (g := fun _ => mStep) hstep).comp (Primrec.const ()) Primrec.id

/-- **From the general numbering to the machine's, primitive recursively.** -/
theorem primrec_ofG : Primrec ofG := by
  have hc : Primrec fun t : TG => machineSig.code t := machineSig.primrec_code
  exact Primrec.encode_iff.mp ((primrec_mN.comp hc).of_eq fun t => mN_code t)

/-! ## The hypotheses of the general theorems, for the machine -/

/-- A relation decided with the general numbering is decided with the machine's. -/
theorem computablePred_of_TG {p : T × T → Prop} (h : ComputablePred fun q : TG × TG => p (ofG q.1, ofG q.2)) :
    ComputablePred p := by
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  have hid : Computable fun q : T × T => (toG q.1, toG q.2) :=
    ((primrec_toG.comp Primrec.fst).pair (primrec_toG.comp Primrec.snd)).to_comp
  refine ComputablePred.computable_iff.mpr ⟨fun q => f (toG q.1, toG q.2), hf.comp hid, ?_⟩
  funext q
  exact congrFun he (toG q.1, toG q.2)

section AnyOrder

set_option linter.concreteInstances false

/-- **For every order of the calculus**, the data instances of a clause list that imply the clocked theory
have no computable model, in the sense of the general theorems. -/
theorem noComputableModel_machine_of [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)]
    [GroundSimplification sig] {F : List (VClause sig)}
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.NoComputableModel machineSig Data F := by
  intro I hI hcomp
  have theory := hF I hI
  obtain ⟨q, hq, hno⟩ := machine_no_computable_answers
  apply hno _ ((models_iff _).mpr theory)
  have hc : ComputablePred fun p : T × T => I.rel p.1 p.2 := computablePred_of_TG (p := fun p => I.rel p.1 p.2) hcomp
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hc
  have hemb : Computable emb := ClockedMachine.computable_treeRec primrec_P.to_comp rfl fun _ _ => rfl
  refine ComputablePred.computable_iff.mpr
    ⟨fun e => f (Sp (emb (q e)), Tt), hf.comp ((primrec_Sp.to_comp.comp (hemb.comp hq.to_comp)).pair
      (Computable.const Tt)), ?_⟩
  funext e
  rw [← congrFun hfe (Sp (emb (q e)), Tt), quotient_term]
  rfl

end AnyOrder

/-- **The data instances of a clause list that imply the clocked theory have no computable model**, in
the sense of the general theorems. -/
theorem noComputableModel_machine {F : List (VClause sig)}
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.NoComputableModel machineSig Data F :=
  noComputableModel_machine_of hF

theorem primrecPred_data_TG : PrimrecPred fun t : TG => Data (ofG t) := primrecPred_data.comp primrec_ofG

theorem primrecRel_lpo_TG : PrimrecRel fun a b : TG => ofG a < ofG b :=
  PrimrecRel.comp primrecRel_lpo (primrec_ofG.comp Primrec.fst) (primrec_ofG.comp Primrec.snd)

theorem primrec_sel_TG {sel : List Trip → Bool} (hselp : Primrec sel) :
    Primrec fun D : List (Bool × TG × TG) => sel D := by
  have hx : Primrec fun x : Bool × TG × TG => ((x.1, ofG x.2.1, ofG x.2.2) : Trip) :=
    Primrec.pair Primrec.fst (Primrec.pair (primrec_ofG.comp (Primrec.fst.comp Primrec.snd))
      (primrec_ofG.comp (Primrec.snd.comp Primrec.snd)))
  refine (hselp.comp (Primrec.list_map Primrec.id (hx.comp Primrec.snd).to₂)).of_eq fun D => ?_
  congr 1
  show List.map (fun b : Bool × TG × TG => ((b.1, ofG b.2.1, ofG b.2.2) : Trip)) D = D
  induction D with
  | nil => rfl
  | cons x D ih => rw [List.map_cons, ih]; rfl

/-! ## The machine's separations, again -/

/-- **The general theorem gives again `no_saturation_noMissing_lpo`.** -/
theorem no_saturation_noMissing_general {S : Selection T} {F : List (VClause sig)} {sel : List Trip → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel)
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I))
    (saturated : SelSaturated S (instances Data F)) (noEmpty : (0 : Clause T) ∉ instances Data F) :
    ¬ NoMissing S F :=
  Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_saturation_noMissing machineSig primrecRel_lpo_TG primrecPred_data_TG data_L hsel
    (primrec_sel_TG hselp) (noComputableModel_machine hF) saturated noEmpty

/-- **The general theorem gives again `no_saturation_negative_lpo`.** -/
theorem no_saturation_negative_general {S : Selection T} {F : List (VClause sig)}
    (horn : ∀ C ∈ instances Data F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) :=
  Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_saturation_negative machineSig primrecRel_lpo_TG primrecPred_data_TG data_L horn picks
    (noComputableModel_machine hF)

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.noComputableModel_machine
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_noMissing_general
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_negative_general
