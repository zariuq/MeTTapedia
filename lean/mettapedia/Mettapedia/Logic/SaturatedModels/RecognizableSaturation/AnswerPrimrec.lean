module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.AnswerLists

/-!
# Primitive recursive pieces of the run

Clocked terms are coded by numbers (`ClockedCoding`). Here: `Data` is primitive recursive
(`primrecPred_data`, by strong recursion on numbers); so are rebuilding a term with new arguments
(`primrec_build`), replacing its arguments by recorded values (`primrec_withArgs`), and looking up
a table (`primrec_look`). With a primitive recursive order, `max`, `min` and the order of triples are
primitive recursive too.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-! ## `Data` on numbers -/

/-- `Data` read off the number of a term. -/
def dataN (n : ℕ) : Bool :=
  if h : n < 5 then decide (n ≠ 0)
  else
    have hk : (n - 5) / 5 < n := by omega
    have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
    have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
    if (n - 5) % 5 = 4 then false
    else if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      dataN (Nat.unpair ((n - 5) / 5)).1 && dataN (Nat.unpair ((n - 5) / 5)).2
    else dataN ((n - 5) / 5)
termination_by n

theorem dataN_eq (n : ℕ) : dataN n = if n < 5 then decide (n ≠ 0)
    else if (n - 5) % 5 = 4 then false
    else if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      dataN (Nat.unpair ((n - 5) / 5)).1 && dataN (Nat.unpair ((n - 5) / 5)).2
    else dataN ((n - 5) / 5) := by
  rw [dataN]
  by_cases h : n < 5 <;> simp [h]

theorem dataN_code (t : T) : dataN (code t) = decide (Data t) := by
  induction t with
  | const c =>
    rw [dataN_eq]
    have := conIndex_lt c
    simp only [code, this, ↓reduceIte]
    cases c <;> decide
  | app f args ih =>
    cases f with
    | p =>
      show dataN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0) = _
      rw [dataN_eq]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 < 5) by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, ih 0, ih 1,
        ↓reduceIte, true_or, OfNat.zero_ne_ofNat]
      show (decide (Data (args 0)) && decide (Data (args 1))) = decide (Fn.p ≠ Fn.sep ∧ ∀ i, Data (args i))
      simp [Fin.forall_fin_two]
    | step =>
      show dataN (5 + 5 * code (args 0) + 1) = _
      rw [dataN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 1 < 5) by omega, show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega,
        show (5 + 5 * code (args 0) + 1 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte]
      show (if 1 = 4 then false else if 1 = 0 ∨ 1 = 2 then _ else decide (Data (args 0))) =
        decide (Fn.step ≠ Fn.sep ∧ ∀ i, Data (args i))
      simp [Fin.forall_fin_one]
    | run =>
      show dataN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2) = _
      rw [dataN_eq]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 < 5) by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, ih 0, ih 1, ↓reduceIte]
      simp [Data, Fin.forall_fin_two]
    | s =>
      show dataN (5 + 5 * code (args 0) + 3) = _
      rw [dataN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 3 < 5) by omega, show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega,
        show (5 + 5 * code (args 0) + 3 - 5) / 5 = code (args 0) by omega, ih 0, ↓reduceIte]
      show (if 3 = 4 then false else if 3 = 0 ∨ 3 = 2 then _ else decide (Data (args 0))) =
        decide (Fn.s ≠ Fn.sep ∧ ∀ i, Data (args i))
      simp [Fin.forall_fin_one]
    | sep =>
      show dataN (5 + 5 * code (args 0) + 4) = _
      rw [dataN_eq]
      simp only [show ¬ (5 + 5 * code (args 0) + 4 < 5) by omega, show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega,
        ↓reduceIte]
      show false = decide (Fn.sep ≠ Fn.sep ∧ ∀ i, Data (args i))
      simp

/-- One step of `dataN`, from the values at all smaller numbers. -/
def dataStep (L : List Bool) : Bool :=
  if L.length < 5 then decide (L.length ≠ 0)
  else if (L.length - 5) % 5 = 4 then false
  else if (L.length - 5) % 5 = 0 ∨ (L.length - 5) % 5 = 2 then
    L.getD (Nat.unpair ((L.length - 5) / 5)).1 false && L.getD (Nat.unpair ((L.length - 5) / 5)).2 false
  else L.getD ((L.length - 5) / 5) false

theorem primrec_dataStep : Primrec dataStep := by
  have hn : Primrec fun L : List Bool => L.length := Primrec.list_length
  have hq : Primrec fun L : List Bool => (L.length - 5) / 5 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have hk : Primrec fun L : List Bool => (L.length - 5) % 5 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have g1 : Primrec fun L : List Bool => L.getD (Nat.unpair ((L.length - 5) / 5)).1 false :=
    (Primrec.list_getD false).comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq))
  have g2 : Primrec fun L : List Bool => L.getD (Nat.unpair ((L.length - 5) / 5)).2 false :=
    (Primrec.list_getD false).comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))
  have g3 : Primrec fun L : List Bool => L.getD ((L.length - 5) / 5) false :=
    (Primrec.list_getD false).comp Primrec.id hq
  unfold dataStep
  refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 5)) ?_ ?_
  · exact (PrimrecPred.not (Primrec.eq.comp hn (Primrec.const 0))).decide
  · refine Primrec.ite (Primrec.eq.comp hk (Primrec.const 4)) (Primrec.const false) ?_
    refine Primrec.ite (PrimrecPred.or (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.eq.comp hk (Primrec.const 2)))
      (Primrec.and.comp g1 g2) g3

theorem primrec_dataN : Primrec dataN := by
  have : Primrec₂ fun (_ : Unit) (n : ℕ) => dataN n := by
    refine Primrec.nat_strong_rec (fun _ n => dataN n) (g := fun _ L => some (dataStep L))
      (Primrec.option_some.comp (primrec_dataStep.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    rw [dataN_eq n]
    unfold dataStep
    simp only [List.length_map, List.length_range]
    by_cases h : n < 5
    · simp [h]
    · have hk : (n - 5) / 5 < n := by omega
      have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
      have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
      simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
        List.getElem?_range h2, List.getElem?_range hk, Option.map_some, Option.getD_some]
  exact this.comp (Primrec.const ()) Primrec.id

theorem primrecPred_data : PrimrecPred fun t : T => Data t := by
  refine PrimrecPred.of_eq (p := fun t => dataN (code t) = true) ?_ fun t => by rw [dataN_code]; simp
  exact Primrec.eq.comp (primrec_dataN.comp primrec_code) (Primrec.const true)

/-! ## Rebuilding terms -/

theorem build_eq (k : ℕ) (a b c : T) : build k a b c =
    decode (5 + 5 * (if k = 0 ∨ k = 2 then Nat.pair (code a) (code b) else code c) + min k 4) := by
  rcases k with _ | _ | _ | _ | k
  · exact eq_decode_of_code (by simp [build, code_P])
  · exact eq_decode_of_code (by simp [build, code_St])
  · exact eq_decode_of_code (by simp [build, code_Rn])
  · exact eq_decode_of_code (by simp [build, code_Sc])
  · exact eq_decode_of_code (by
      simp only [build, code_Sp, show ¬ (k + 1 + 1 + 1 + 1 = 0 ∨ k + 1 + 1 + 1 + 1 = 2) by omega, ↓reduceIte,
        show min (k + 1 + 1 + 1 + 1) 4 = 4 by omega])

theorem primrec_build : Primrec fun x : ℕ × T × T × T => build x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hk : Primrec fun x : ℕ × T × T × T => x.1 := Primrec.fst
  have ha : Primrec fun x : ℕ × T × T × T => code x.2.1 := primrec_code.comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec fun x : ℕ × T × T × T => code x.2.2.1 :=
    primrec_code.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hc : Primrec fun x : ℕ × T × T × T => code x.2.2.2 :=
    primrec_code.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have inner : Primrec fun x : ℕ × T × T × T =>
      if x.1 = 0 ∨ x.1 = 2 then Nat.pair (code x.2.1) (code x.2.2.1) else code x.2.2.2 :=
    Primrec.ite (PrimrecPred.or (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.eq.comp hk (Primrec.const 2)))
      (Primrec₂.natPair.comp ha hb) hc
  have whole := primrec_decode.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
    (Primrec.nat_mul.comp (Primrec.const 5) inner)) (Primrec.nat_min.comp hk (Primrec.const 4)))
  exact whole.of_eq fun x => (build_eq _ _ _ _).symm

section Order

set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)]

/-! ## Tables -/

theorem look_eq_lookup (table : Table sig) (u : T) : look table u = (table.lookup u).getD u := by
  induction table with
  | nil => rfl
  | cons p table ih =>
    obtain ⟨k, v⟩ := p
    unfold look at ih ⊢
    simp only [List.find?_cons, List.lookup_cons]
    by_cases e : k = u
    · subst e; simp
    · have e' : (u == k) = false := by simp [Ne.symm e]
      simp only [e, decide_false, e']
      exact ih

theorem primrec_look : Primrec₂ (look : Table sig → T → T) := by
  have : Primrec₂ fun (table : Table sig) (u : T) => (table.lookup u).getD u :=
    Primrec.option_getD.comp₂ (Primrec.listLookup.comp₂ Primrec₂.right Primrec₂.left) Primrec₂.right
  exact this.of_eq fun table u => (look_eq_lookup table u).symm

theorem withArgs_eq (table : Table sig) (t : T) : withArgs table t =
    if code t < 5 then t else build ((code t - 5) % 5) (look table (decode (Nat.unpair ((code t - 5) / 5)).1))
      (look table (decode (Nat.unpair ((code t - 5) / 5)).2)) (look table (decode ((code t - 5) / 5))) := by
  cases t with
  | const c => simp [withArgs, code, conIndex_lt c]
  | app f args =>
    cases f with
    | p =>
      have hcode : code (GroundTerm.app Fn.p args) = 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 := rfl
      rw [hcode]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 < 5) by omega, ↓reduceIte]
      rw [show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, decode_code, decode_code]
      show GroundTerm.app Fn.p _ = P _ _
      unfold P
      congr 1
      funext i
      fin_cases i <;> rfl
    | step =>
      have hcode : code (GroundTerm.app Fn.step args) = 5 + 5 * code (args 0) + 1 := rfl
      rw [hcode]
      simp only [show ¬ (5 + 5 * code (args 0) + 1 < 5) by omega, ↓reduceIte]
      rw [show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega,
        show (5 + 5 * code (args 0) + 1 - 5) / 5 = code (args 0) by omega, decode_code]
      show GroundTerm.app Fn.step _ = St _
      unfold St
      congr 1
      funext i
      fin_cases i; rfl
    | run =>
      have hcode : code (GroundTerm.app Fn.run args) = 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 := rfl
      rw [hcode]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 < 5) by omega, ↓reduceIte]
      rw [show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, decode_code, decode_code]
      show GroundTerm.app Fn.run _ = Rn _ _
      unfold Rn
      congr 1
      funext i
      fin_cases i <;> rfl
    | s =>
      have hcode : code (GroundTerm.app Fn.s args) = 5 + 5 * code (args 0) + 3 := rfl
      rw [hcode]
      simp only [show ¬ (5 + 5 * code (args 0) + 3 < 5) by omega, ↓reduceIte]
      rw [show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega,
        show (5 + 5 * code (args 0) + 3 - 5) / 5 = code (args 0) by omega, decode_code]
      show GroundTerm.app Fn.s _ = Sc _
      unfold Sc
      congr 1
      funext i
      fin_cases i; rfl
    | sep =>
      have hcode : code (GroundTerm.app Fn.sep args) = 5 + 5 * code (args 0) + 4 := rfl
      rw [hcode]
      simp only [show ¬ (5 + 5 * code (args 0) + 4 < 5) by omega, ↓reduceIte]
      rw [show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega,
        show (5 + 5 * code (args 0) + 4 - 5) / 5 = code (args 0) by omega, decode_code]
      show GroundTerm.app Fn.sep _ = Sp _
      unfold Sp
      congr 1
      funext i
      fin_cases i; rfl

theorem primrec_withArgs : Primrec₂ (withArgs : Table sig → T → T) := by
  have hc : Primrec₂ fun (_ : Table sig) (t : T) => code t := primrec_code.comp₂ Primrec₂.right
  have hq : Primrec₂ fun (_ : Table sig) (t : T) => (code t - 5) / 5 :=
    Primrec.nat_div.comp₂ (Primrec.nat_sub.comp₂ hc (Primrec₂.const 5)) (Primrec₂.const 5)
  have hk : Primrec₂ fun (_ : Table sig) (t : T) => (code t - 5) % 5 :=
    Primrec.nat_mod.comp₂ (Primrec.nat_sub.comp₂ hc (Primrec₂.const 5)) (Primrec₂.const 5)
  have l1 : Primrec₂ fun (table : Table sig) (t : T) => look table (decode (Nat.unpair ((code t - 5) / 5)).1) :=
    primrec_look.comp₂ Primrec₂.left (primrec_decode.comp₂ (Primrec.fst.comp₂ (Primrec.unpair.comp₂ hq)))
  have l2 : Primrec₂ fun (table : Table sig) (t : T) => look table (decode (Nat.unpair ((code t - 5) / 5)).2) :=
    primrec_look.comp₂ Primrec₂.left (primrec_decode.comp₂ (Primrec.snd.comp₂ (Primrec.unpair.comp₂ hq)))
  have l3 : Primrec₂ fun (table : Table sig) (t : T) => look table (decode ((code t - 5) / 5)) :=
    primrec_look.comp₂ Primrec₂.left (primrec_decode.comp₂ hq)
  have hb : Primrec₂ fun (table : Table sig) (t : T) => build ((code t - 5) % 5)
      (look table (decode (Nat.unpair ((code t - 5) / 5)).1))
      (look table (decode (Nat.unpair ((code t - 5) / 5)).2)) (look table (decode ((code t - 5) / 5))) :=
    primrec_build.comp₂ (Primrec₂.pair.comp₂ hk (Primrec₂.pair.comp₂ l1 (Primrec₂.pair.comp₂ l2 l3)))
  have : Primrec₂ fun (table : Table sig) (t : T) => if code t < 5 then t else build ((code t - 5) % 5)
      (look table (decode (Nat.unpair ((code t - 5) / 5)).1))
      (look table (decode (Nat.unpair ((code t - 5) / 5)).2)) (look table (decode ((code t - 5) / 5))) :=
    Primrec.ite (Primrec.nat_lt.comp hc (Primrec₂.const 5)) Primrec₂.right hb
  exact this.of_eq fun table t => (withArgs_eq table t).symm

/-! ## The order -/

variable (hlt : PrimrecRel fun a b : T => a < b)
include hlt

theorem primrecRel_le : PrimrecRel fun a b : T => a ≤ b :=
  (PrimrecPred.not (PrimrecPred.comp hlt (Primrec.pair Primrec.snd Primrec.fst))).of_eq fun _ => not_lt

theorem primrec_max : Primrec₂ (max : T → T → T) :=
  (Primrec.ite (primrecRel_le hlt) Primrec.snd Primrec.fst).of_eq fun p => (max_def p.1 p.2).symm

theorem primrec_min : Primrec₂ (min : T → T → T) :=
  (Primrec.ite (primrecRel_le hlt) Primrec.fst Primrec.snd).of_eq fun p => (min_def p.1 p.2).symm

theorem primrec_normT : Primrec (normT : Trip → Trip) :=
  Primrec.pair Primrec.fst (Primrec.pair ((primrec_max hlt).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    ((primrec_min hlt).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem primrecRel_tripLt : PrimrecRel tripLt := by
  have lt1 : PrimrecRel fun x y : Trip => x.2.1 < y.2.1 :=
    PrimrecPred.comp hlt (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have eq1 : PrimrecRel fun x y : Trip => x.2.1 = y.2.1 :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have lt0 : PrimrecRel fun x y : Trip => x.1 = false ∧ y.1 = true :=
    PrimrecPred.and (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const false)))
      (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const true)))
  have eq0 : PrimrecRel fun x y : Trip => x.1 = y.1 :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have lt2 : PrimrecRel fun x y : Trip => x.2.2 < y.2.2 :=
    PrimrecPred.comp hlt (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (PrimrecPred.or lt1 (PrimrecPred.and eq1 (PrimrecPred.or lt0 (PrimrecPred.and eq0 lt2)))).of_eq ?_
  intro p
  unfold tripLt
  have : (p.1.1 < p.2.1) ↔ (p.1.1 = false ∧ p.2.1 = true) := by
    cases p.1.1 <;> cases p.2.1 <;> decide
  rw [this]

/-! ## Values below `s` -/

variable {α : Type} [Primcodable α]

omit hlt in
theorem primrec_nfBelow {table : α → Table sig} {s : α → T} (h1 : Primrec table) (h2 : Primrec s) :
    Primrec fun a => nfBelow (table a) (s a) := by
  unfold nfBelow
  have hw := primrec_withArgs.comp h1 h2
  exact Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair hw h2)) h2 (primrec_look.comp h1 hw)

omit hlt in
theorem primrec_valBelow {table : α → Table sig} {s u : α → T} (h1 : Primrec table) (h2 : Primrec s)
    (h3 : Primrec u) : Primrec fun a => valBelow (table a) (s a) (u a) := by
  unfold valBelow
  exact Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair h3 h2)) (primrec_nfBelow h1 h2)
    (primrec_look.comp h1 h3)

omit hlt in
theorem primrec_holdsT {table : α → Table sig} {s : α → T} {x : α → Trip} (h1 : Primrec table) (h2 : Primrec s)
    (h3 : Primrec x) : Primrec fun a => holdsT (valBelow (table a) (s a)) (x a) := by
  unfold holdsT
  have v1 := primrec_valBelow h1 h2 (Primrec.fst.comp (Primrec.snd.comp h3))
  have v2 := primrec_valBelow h1 h2 (Primrec.snd.comp (Primrec.snd.comp h3))
  have e := PrimrecPred.comp Primrec.eq (Primrec.pair v1 v2)
  refine Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp h3) (Primrec.const true)))
    (PrimrecPred.not e).decide e.decide |>.of_eq fun a => ?_
  cases (x a).1 <;> simp

/-! ## Counting -/

omit hlt [LinearOrder (GroundTerm sig)] in
theorem count_eq_foldr {β : Type} [DecidableEq β] (x : β) (l : List β) :
    l.count x = l.foldr (fun a n => n + if a = x then 1 else 0) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.count_cons, List.foldr_cons, ih]; simp

omit hlt [LinearOrder (GroundTerm sig)] in
theorem primrec_count {β : Type} [Primcodable β] [DecidableEq β] {l : α → List β} {x : α → β}
    (hl : Primrec l) (hx : Primrec x) : Primrec fun a => (l a).count (x a) := by
  have : Primrec fun a => (l a).foldr (fun b n => n + if b = x a then 1 else 0) 0 :=
    Primrec.list_foldr hl (Primrec.const 0) (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.snd) (hx.comp Primrec.fst)))
        (Primrec.const 1) (Primrec.const 0))).to₂
  exact this.of_eq fun a => (count_eq_foldr _ _).symm

/-! ## Production and the run -/

variable [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig]

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_producesT {table : α → Table sig} {s : α → T} {D : α → List Trip} {r : α → T}
    (h1 : Primrec table) (h2 : Primrec s) (h3 : Primrec D) (h4 : Primrec r) :
    Primrec fun a => producesT (table a) (s a) (D a) (r a) := by
  unfold producesT
  have hx : Primrec fun a => ((false, s a, r a) : Trip) := Primrec.pair (Primrec.const false) (Primrec.pair h2 h4)
  have c1 : Primrec fun a => decide (r a < s a) := (PrimrecPred.comp hlt (Primrec.pair h4 h2)).decide
  have c2 : Primrec fun a => decide ((false, s a, r a) ∈ D a) :=
    ((PrimrecPred.comp (PrimrecRel.exists_mem_list (Primrec.eq (α := Trip))) (Primrec.pair h3 hx)).decide).of_eq
      fun a => by simp
  have c3 : Primrec fun a => decide ((D a).count (false, s a, r a) = 1) :=
    (PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_count h3 hx) (Primrec.const 1))).decide
  have rel4 : PrimrecRel fun (M x : Trip) => M ≠ x → tripLt M x :=
    (PrimrecPred.or Primrec.eq (primrecRel_tripLt hlt)).of_eq fun p => by
      by_cases e : p.1 = p.2 <;> simp [e]
  have c4 : Primrec fun a => decide (∀ M ∈ D a, M ≠ (false, s a, r a) → tripLt M (false, s a, r a)) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel4) (Primrec.pair h3 hx)).decide
  have rel5 : PrimrecRel fun (M : Trip) (b : Table sig × T) => holdsT (valBelow b.1 b.2) M = false :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_holdsT (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd) Primrec.fst) (Primrec.const false))
  have c5 : Primrec fun a => decide (∀ M ∈ D a, holdsT (valBelow (table a) (s a)) M = false) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel5) (Primrec.pair h3 (Primrec.pair h1 h2))).decide
  have c6 : Primrec fun a => decide (withArgs (table a) (s a) = s a) :=
    (PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_withArgs.comp h1 h2) h2)).decide
  have rel7 : PrimrecRel fun (M : Trip) (b : Trip × Table sig × T × T) =>
      M ≠ b.1 → M.2.1 = b.2.2.1 → look b.2.1 b.2.2.2 ≠ look b.2.1 M.2.2 := by
    have e1 : PrimrecRel fun (M : Trip) (b : Trip × Table sig × T × T) => M = b.1 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
    have e2 : PrimrecRel fun (M : Trip) (b : Trip × Table sig × T × T) => M.2.1 = b.2.2.1 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    have e3 : PrimrecRel fun (M : Trip) (b : Trip × Table sig × T × T) => look b.2.1 b.2.2.2 = look b.2.1 M.2.2 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair
        (primrec_look.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (primrec_look.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    refine (PrimrecPred.or e1 (PrimrecPred.or (PrimrecPred.not e2) (PrimrecPred.not e3))).of_eq fun p => ?_
    by_cases a : p.1 = p.2.1 <;> by_cases b : p.1.2.1 = p.2.2.2.1 <;> simp [a, b]
  have c7 : Primrec fun a => decide (∀ M ∈ D a, M ≠ (false, s a, r a) → M.2.1 = s a →
      look (table a) (r a) ≠ look (table a) M.2.2) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel7) (Primrec.pair h3 (Primrec.pair hx
      (Primrec.pair h1 (Primrec.pair h2 h4))))).decide
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp c1 c2) c3) c4) c5) c6) c7

omit hlt [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem find?_eq_getElem?_findIdx {β : Type} (p : β → Bool) : ∀ l : List β, l.find? p = l[l.findIdx p]?
  | [] => rfl
  | a :: l => by
      rw [List.find?_cons, List.findIdx_cons]
      cases p a
      · simp [find?_eq_getElem?_findIdx p l]
      · simp

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_ruleAtT {terms : α → List T} {cutLT : α → List (List Trip)} {table : α → Table sig} {s : α → T}
    (h1 : Primrec terms) (h2 : Primrec cutLT) (h3 : Primrec table) (h4 : Primrec s) :
    Primrec fun a => ruleAtT (terms a) (cutLT a) (table a) (s a) := by
  unfold ruleAtT
  have hp : Primrec₂ fun a r => (cutLT a).any fun D => producesT (table a) (s a) D r :=
    (Primrec.list_any (h2.comp Primrec.fst) (primrec_producesT hlt (h3.comp (Primrec.fst.comp Primrec.fst))
      (h4.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
  refine (Primrec.list_getElem?.comp h1 (Primrec.list_findIdx h1 hp)).of_eq fun a => ?_
  rw [find?_eq_getElem?_findIdx]

omit hlt [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem nfAt_eq (table : Table sig) (rule : Option T) (s : T) :
    nfAt table rule s = if withArgs table s = s then (rule.map (look table)).getD s else look table (withArgs table s) := by
  unfold nfAt
  cases rule <;> rfl

omit hlt [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_nfAt {table : α → Table sig} {rule : α → Option T} {s : α → T} (h1 : Primrec table)
    (h2 : Primrec rule) (h3 : Primrec s) : Primrec fun a => nfAt (table a) (rule a) (s a) := by
  have hw := primrec_withArgs.comp h1 h3
  refine (Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair hw h3))
    (Primrec.option_getD.comp (Primrec.option_map h2 (primrec_look.comp (h1.comp Primrec.fst) Primrec.snd).to₂) h3)
    (primrec_look.comp h1 hw)).of_eq fun a => (nfAt_eq _ _ _).symm

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_evaluateT {terms : α → List T} {cutLT : α → List (List Trip)} (h1 : Primrec terms)
    (h2 : Primrec cutLT) : Primrec fun a => evaluateT (terms a) (cutLT a) := by
  unfold evaluateT
  have hrule : Primrec fun p : α × ((Table sig × Table sig) × T) =>
      ruleAtT (terms p.1) (cutLT p.1) p.2.1.1 p.2.2 :=
    primrec_ruleAtT hlt (h1.comp Primrec.fst) (h2.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ fun (a : α) (p : (Table sig × Table sig) × T) => evalStepT (terms a) (cutLT a) p.1 p.2 := by
    unfold evalStepT
    refine (Primrec.pair (Primrec.list_append.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (primrec_nfAt (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) hrule (Primrec.snd.comp Primrec.snd)))
        (Primrec.const [])))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.optionToList.comp (Primrec.option_map hrule
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂)))).to₂
  exact Primrec.list_foldl h1 (Primrec.const ([], [])) hstep

/-! ## Instances by position -/

/-- The assignment of the values to the variables by position, `L` elsewhere. -/
def θN (xs : List ℕ) (vals : List T) (x : ℕ) : T := vals.getD (xs.idxOf x) L

omit hlt [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem θOf_eq_θN : ∀ {xs : List ℕ} {vals : List T}, vals.length = xs.length → ∀ x, θOf xs vals L x = θN xs vals x
  | [], [], _, x => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | y :: ys, v :: vs, h, x => by
      simp only [List.length_cons, add_left_inj] at h
      have ih := θOf_eq_θN h x
      unfold θOf θN at ih ⊢
      rw [List.zip_cons_cons, List.lookup_cons, List.idxOf_cons]
      by_cases e : x = y
      · subst e; simp
      · have e1 : (x == y) = false := by simp [e]
        have e2 : (y == x) = false := by simp [Ne.symm e]
        rw [e1, e2]
        simpa using ih

/-- `instL` with the assignment by position. -/
def instLN (C : VClause sig) (vals : List T) : List Trip :=
  C.map fun l => normT (l.1, termInst (θN (VClause.vars C) vals) l.2.1, termInst (θN (VClause.vars C) vals) l.2.2)

omit hlt [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem instL_eq (C : VClause sig) {vals : List T} (h : vals.length = (VClause.vars C).length) :
    instL C vals = instLN C vals := by
  unfold instL instLN
  rw [show θOf (VClause.vars C) vals L = θN (VClause.vars C) vals from funext (θOf_eq_θN h)]

omit hlt [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_termInst (xs : List ℕ) (t : Mettapedia.Logic.LP.Term sig) :
    Primrec fun vals : List T => termInst (θN xs vals) t := by
  induction t with
  | var x => exact (Primrec.list_getD L).comp Primrec.id (Primrec.const _)
  | const c => exact Primrec.const _
  | app f args ih =>
    cases f with
    | p =>
      refine (primrec_P.comp (ih 0) (ih 1)).of_eq fun vals => ?_
      unfold P
      simp only [termInst]
      congr 1; funext i; fin_cases i <;> rfl
    | step =>
      refine (primrec_St.comp (ih 0)).of_eq fun vals => ?_
      unfold St
      simp only [termInst]
      congr 1; funext i; fin_cases i; rfl
    | run =>
      refine (primrec_Rn.comp (ih 0) (ih 1)).of_eq fun vals => ?_
      unfold Rn
      simp only [termInst]
      congr 1; funext i; fin_cases i <;> rfl
    | s =>
      refine (primrec_Sc.comp (ih 0)).of_eq fun vals => ?_
      unfold Sc
      simp only [termInst]
      congr 1; funext i; fin_cases i; rfl
    | sep =>
      refine (primrec_Sp.comp (ih 0)).of_eq fun vals => ?_
      unfold Sp
      simp only [termInst]
      congr 1; funext i; fin_cases i; rfl

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_instLN_list (xs : List ℕ) : ∀ C : VClause sig, Primrec fun vals : List T =>
    C.map fun l => normT (l.1, termInst (θN xs vals) l.2.1, termInst (θN xs vals) l.2.2)
  | [] => Primrec.const []
  | l :: C => by
      simp only [List.map_cons]
      exact Primrec.list_cons.comp ((primrec_normT hlt).comp (Primrec.pair (Primrec.const l.1)
        (Primrec.pair (primrec_termInst xs l.2.1) (primrec_termInst xs l.2.2)))) (primrec_instLN_list xs C)

omit hlt [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_tuplesOf : ∀ k : ℕ, Primrec fun L : List T => tuplesOf L k
  | 0 => Primrec.const _
  | k + 1 => Primrec.list_flatMap Primrec.id
      (Primrec.list_map ((primrec_tuplesOf k).comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

omit hlt [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem cutListT_eq (F : List (VClause sig)) (sel : List Trip → Bool) (m : T) (terms : List T) :
    cutListT F sel m terms = F.flatMap fun C =>
      (tuplesOf (terms.filter fun u => decide (Data u)) (VClause.vars C).length).filterMap fun vals =>
        if (instLN C vals).all (fun M => decide (M.2.1 ≤ m)) && sel (instLN C vals) then some (instLN C vals)
        else none := by
  unfold cutListT
  congr 1
  funext C
  apply List.filterMap_congr
  intro vals hv
  rw [instL_eq C (mem_tuplesOf.mp hv).1]

omit hlt [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_flatMap_const {β γ : Type} [Primcodable γ] (g : β → α → List γ) :
    ∀ F : List β, (∀ C ∈ F, Primrec (g C)) → Primrec fun a => F.flatMap fun C => g C a
  | [], _ => Primrec.const []
  | C :: F, h => by
      simp only [List.flatMap_cons]
      exact Primrec.list_append.comp (h C List.mem_cons_self)
        (primrec_flatMap_const g F fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_cutListT (F : List (VClause sig)) {sel : List Trip → Bool} (hsel : Primrec sel) :
    Primrec fun x : T × List T => cutListT F sel x.1 x.2 := by
  refine (primrec_flatMap_const (α := T × List T) _ F fun C _ => ?_).of_eq fun x => (cutListT_eq F sel x.1 x.2).symm
  have hi := (primrec_instLN_list hlt (VClause.vars C) C)
  have hcond : PrimrecPred fun p : (T × List T) × List T =>
      ((instLN C p.2).all (fun M => decide (M.2.1 ≤ p.1.1)) && sel (instLN C p.2)) = true := by
    refine PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.and.comp ?_ (hsel.comp (hi.comp Primrec.snd)))
      (Primrec.const true))
    exact Primrec.list_all (hi.comp Primrec.snd) ((PrimrecPred.comp (primrecRel_le hlt)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).decide).to₂
  exact Primrec.listFilterMap ((primrec_tuplesOf _).comp ((Primrec.listFilter primrecPred_data).comp Primrec.snd))
    (Primrec.ite hcond (Primrec.option_some.comp (hi.comp Primrec.snd)) (Primrec.const none)).to₂

/-! ## The answer is computable -/

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
/-- **The computed answers are computable**, if the order, its lists and the selection are. -/
theorem computable_answerT {below : T → List T} (hbelow : Primrec below) {sel : List Trip → Bool}
    (hsel : Primrec sel) (F : List (VClause sig)) : Computable (answerT below sel F) := by
  have hm : Primrec fun e : T => max (Sp e) Tt := (primrec_max hlt).comp primrec_Sp (Primrec.const Tt)
  have hrun : Primrec fun e : T => evaluateT (below (max (Sp e) Tt))
      (cutListT F sel (max (Sp e) Tt) (below (max (Sp e) Tt))) :=
    primrec_evaluateT hlt (hbelow.comp hm) ((primrec_cutListT hlt F hsel).comp (Primrec.pair hm (hbelow.comp hm)))
  have hG : Primrec fun e : T => decide (look (evaluateT (below (max (Sp e) Tt))
      (cutListT F sel (max (Sp e) Tt) (below (max (Sp e) Tt)))).1 (Sp e) =
      look (evaluateT (below (max (Sp e) Tt)) (cutListT F sel (max (Sp e) Tt) (below (max (Sp e) Tt)))).1 Tt) :=
    (PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_look.comp (Primrec.fst.comp hrun) primrec_Sp)
      (primrec_look.comp (Primrec.fst.comp hrun) (Primrec.const Tt)))).decide
  have hemb : Computable emb := ClockedMachine.computable_treeRec primrec_P.to_comp rfl fun _ _ => rfl
  exact hG.to_comp.comp hemb

/-- **The answers of the candidate model are computable**, if the order, its lists and the selection
are primitive recursive. -/
theorem computablePred_answer {below : T → List T} (sorted : ∀ m, (below m).Pairwise (· < ·))
    (hall : ∀ m u, u ∈ below m ↔ u ≤ m) (hbelow : Primrec below) {S : Selection T} {sel : List Trip → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel) (F : List (VClause sig)) :
    ComputablePred (answer below S F) :=
  ComputablePred.computable_iff.mpr ⟨answerT below sel F, computable_answerT hlt hbelow hselp F,
    funext fun t => propext (answer_iff_answerT below sorted hall hsel F t)⟩

/-- **No saturation under an effective order with finitely many smaller terms.** Let the order of a
complete calculus on the clocked ground terms be primitive recursive and list, primitive recursively,
the terms at or below each term; let a selection be decided primitive recursively; let the data
instances of a finite clause set `F` imply the clocked theory of the universal machine. Then those
instances are not saturated, or contain the empty clause. -/
theorem no_saturation_effective {below : T → List T} (sorted : ∀ m, (below m).Pairwise (· < ·))
    (hall : ∀ m u, u ∈ below m ↔ u ≤ m) (hbelow : Primrec below) (S : Selection T) {sel : List Trip → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel) (F : List (VClause sig))
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) :=
  no_saturation below sorted hall S F hF (computablePred_answer hlt sorted hall hbelow hsel hselp F)

end Order

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.computablePred_answer
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_effective
