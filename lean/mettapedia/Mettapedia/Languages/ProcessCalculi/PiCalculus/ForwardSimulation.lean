module

public import Mettapedia.OSLF.MeTTaIL.NameSubstitutionLaws
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.RhoEncoding
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.MultiStep
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.MultiStep
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedRepNu

/-!
# Forward Simulation for Restriction-Free π→ρ Encoding

Proves the forward direction of operational correspondence (Prop 4) for the
restriction-free fragment of the π-calculus: processes built from nil, par,
input, and output (no ν, no replication).

## Key Results

- `forward_single_step_rf`: single-step forward simulation (fully proved)
- `forward_multi_step_rf`: multi-step forward simulation (fully proved)

## Structure

1. `RestrictionFree` predicate + preservation lemmas
2. `encode_rf_ns_independent`: namespace parameter doesn't matter for RF
3. Metatheory: closeFVar/applySubst commutation, openBVar SC replacement
4. `encode_rf_applySubst`: encoding commutes with substitution
5. Assembly: forward simulation from ρ-COMM + congruence

## References

- S. Lybech, *Encodability Criteria for Process Calculi*, JLAMP 128, 2022 (§6, pp. 104–107).
- L. G. Meredith and M. Radestock, *A Reflective Higher-Order Calculus*,
  ENTCS 141(5):49–67, 2005 (ρ-calculus).
- R. Milner, J. Parrow, and D. Walker, *A Calculus of Mobile Processes*, I&C 100(1):1–77, 1992.
- A. Charguéraud, *The Locally Nameless Representation*, JAR 49(3):363–408, 2012.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.ForwardSimulation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.Languages.ProcessCalculi.PiCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus hiding StructuralCongruence NameEquiv
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedRepNu
-- Import SC constructors (not the type name, to avoid clash with π-calc SC)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.StructuralCongruence
  (refl symm trans alpha apply_cong lambda_cong multiLambda_cong subst_cong
   collection_general_cong par_singleton par_comm par_perm par_cong
   par_nil_left par_nil_right par_assoc par_flatten quote_drop)

/-- Abbreviation to disambiguate ρ-calculus SC from π-calculus SC. -/
local notation:50 p " ≡ᵨ " q => Mettapedia.Languages.ProcessCalculi.RhoCalculus.StructuralCongruence p q

/-! ## Restriction-Free Processes -/

/-- A π-calculus process is restriction-free: no ν or replication. -/
def RestrictionFree : Process → Prop
  | .nil => True
  | .par P Q => RestrictionFree P ∧ RestrictionFree Q
  | .input _ _ P => RestrictionFree P
  | .output _ _ => True
  | .nu _ _ => False
  | .replicate _ _ _ => False

/-- Restriction-freeness is a name-insensitive structural observation. -/
theorem restrictionFree_eq_fold (P : Process) :
    RestrictionFree P = P.fold True And id True (fun _ => False) (fun _ => False) := by
  induction P with
  | nil | output | nu | replicate => rfl
  | par P Q ihP ihQ => exact congrArg₂ And ihP ihQ
  | input x w P ih => exact ih

/-- RF is preserved by capture-avoiding π-substitution. -/
theorem rf_substitute {P : Process} (hrf : RestrictionFree P) (y z : Name) :
    RestrictionFree (P.substitute y z) := by
  rw [restrictionFree_eq_fold, Process.fold_substitute, ← restrictionFree_eq_fold]
  exact hrf

/-! ## Namespace Independence for RF Processes -/

/-- For RF processes, the encoding is independent of the namespace parameter. -/
theorem encode_rf_ns_independent {P : Process} (hrf : RestrictionFree P)
    (n₁ n₂ v : String) :
    encode P n₁ v = encode P n₂ v := by
  induction P generalizing n₁ n₂ with
  | nil => rfl
  | par P Q ihP ihQ =>
    show rhoPar (encode P (n₁ ++ "_L") v) (encode Q (n₁ ++ "_R") v) =
         rhoPar (encode P (n₂ ++ "_L") v) (encode Q (n₂ ++ "_R") v)
    rw [ihP hrf.1, ihQ hrf.2]
  | input x y P ihP =>
    show rhoInput (piNameToRhoName x) y (encode P n₁ v) =
         rhoInput (piNameToRhoName x) y (encode P n₂ v)
    rw [ihP hrf]
  | output _ _ => rfl
  | nu _ _ => exact absurd hrf id
  | replicate _ _ _ => exact absurd hrf id

/-! ## Locally Nameless Metatheory -/

/-! ## SC Propagation Through openBVar -/

/-- If SC u u', then SC (openBVar k u body) (openBVar k u' body).
    SC on the substituted term propagates through openBVar. -/
theorem openBVar_SC_replacement {u u' : Pattern}
    (hsc : u ≡ᵨ u') (body : Pattern) (k : Nat) :
    openBVar k u body ≡ᵨ openBVar k u' body := by
  induction body using Pattern.inductionOn generalizing k with
  | hbvar n =>
    simp only [openBVar]; split
    · exact hsc
    · exact refl _
  | hfvar _ => simp only [openBVar]; exact refl _
  | happly c args ih =>
    simp only [openBVar]
    apply apply_cong c _ _ (by simp [List.length_map])
    intro i h₁ h₂
    simp only [List.length_map] at h₁ h₂
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ih _ (List.getElem_mem h₁) k
  | hlambda _ body ih =>
    simp only [openBVar]; exact lambda_cong _ _ _ (ih (k + 1))
  | hmultiLambda n _ body ih =>
    simp only [openBVar]; exact multiLambda_cong n _ _ _ (ih (k + n))
  | hsubst body repl ihb ihr =>
    simp only [openBVar]; exact subst_cong _ _ _ _ (ihb (k + 1)) (ihr k)
  | hcollection ct elems rest ih =>
    simp only [openBVar]
    apply collection_general_cong ct _ _ rest (by simp [List.length_map])
    intro i h₁ h₂
    simp only [List.length_map] at h₁ h₂
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ih _ (List.getElem_mem h₁) k

/-! ## Generic rhoPar Invariant Preservation -/

/-- Any boolean predicate on patterns that checks `hashBag` bags elementwise via a list
    predicate is preserved by `rhoPar`. -/
private theorem rhoPar_preserves_bool (Pred : Pattern → Bool) (PredList : List Pattern → Bool)
    (hNil : PredList [] = true)
    (hCons : ∀ a as, PredList (a :: as) = (Pred a && PredList as))
    (hBag : ∀ ps, Pred (.collection .hashBag ps none) = PredList ps)
    {P Q : Pattern} (hp : Pred P = true) (hq : Pred Q = true) :
    Pred (rhoPar P Q) = true := by
  have hApp : ∀ {ps qs}, PredList ps = true → PredList qs = true → PredList (ps ++ qs) = true := by
    intro ps qs hps hqs
    induction ps with
    | nil => exact hqs
    | cons a as ih =>
        simp only [List.cons_append, hCons, Bool.and_eq_true] at hps ⊢
        exact ⟨hps.1, ih hps.2⟩
  unfold rhoPar
  split
  · rw [hBag]; rw [hBag] at hp hq; exact hApp hp hq
  · rw [hBag]; rw [hBag] at hp; exact hApp hp (by simp [hCons, hNil, hq])
  · rw [hBag]; rw [hBag] at hq; simp [hCons, hp, hq]
  · rw [hBag]; simp [hCons, hNil, hp, hq]

/-! ## Encoding Preserves noExplicitSubst -/

/-- rhoPar preserves noExplicitSubst. -/
private theorem noExplicitSubst_rhoPar {P Q : Pattern}
    (hp : noExplicitSubst P = true) (hq : noExplicitSubst Q = true) :
    noExplicitSubst (rhoPar P Q) = true :=
  rhoPar_preserves_bool noExplicitSubst allNoExplicitSubst rfl (fun _ _ => rfl) (fun _ => rfl) hp hq

/-- The encoding of any process is subst-free. -/
theorem encode_noExplicitSubst (P : Process) (n v : String) :
    noExplicitSubst (encode P n v) = true := by
  induction P generalizing n with
  | nil => rfl
  | par P Q ihP ihQ => exact noExplicitSubst_rhoPar (ihP (n ++ "_L")) (ihQ (n ++ "_R"))
  | input x y Q ih =>
    show noExplicitSubst (.apply "PInput" [piNameToRhoName x,
           .lambda none (closeFVar 0 y (encode Q n v))]) = true
    simp only [noExplicitSubst, allNoExplicitSubst, piNameToRhoName, Bool.true_and, Bool.and_eq_true]
    exact ⟨noExplicitSubst_closeFVar (ih n), trivial⟩
  | output x z =>
    simp only [encode, rhoOutput, rhoDrop, piNameToRhoName, noExplicitSubst,
               allNoExplicitSubst, Bool.true_and]
  | nu x Q ih =>
    exact noExplicitSubst_rhoPar
      (by simp [rhoOutput, noExplicitSubst, allNoExplicitSubst])
      (by simp only [rhoInput, noExplicitSubst, allNoExplicitSubst, Bool.true_and, Bool.and_eq_true]
          exact ⟨noExplicitSubst_closeFVar (ih (n ++ "_" ++ n)), trivial⟩)
  | replicate x y Q ih =>
    simp only [encode, rhoReplicate, rhoInput, piNameToRhoName, noExplicitSubst,
               allNoExplicitSubst, Bool.true_and, Bool.and_eq_true]
    exact ⟨⟨noExplicitSubst_closeFVar (ih (n ++ "_rep")), trivial⟩, trivial⟩

/-! ## Local Closure for closeFVar and Encoding -/

/-- rhoPar preserves lc_at. -/
private theorem lc_at_rhoPar {k : Nat} {P Q : Pattern}
    (hp : lc_at k P = true) (hq : lc_at k Q = true) :
    lc_at k (rhoPar P Q) = true :=
  rhoPar_preserves_bool (lc_at k) (lc_at_list k) rfl (fun _ _ => rfl) (fun _ => rfl) hp hq

/-- The encoding of an RF process is locally closed. -/
theorem encode_rf_lc {P : Process} (hrf : RestrictionFree P) (n v : String) :
    lc_at 0 (encode P n v) = true := by
  induction P generalizing n with
  | nil => rfl
  | par P Q ihP ihQ => exact lc_at_rhoPar (ihP hrf.1 (n ++ "_L")) (ihQ hrf.2 (n ++ "_R"))
  | input x y Q ih =>
    show lc_at 0 (.apply "PInput" [piNameToRhoName x,
           .lambda none (closeFVar 0 y (encode Q n v))]) = true
    simp only [lc_at, lc_at_list, piNameToRhoName, Bool.true_and, Bool.and_true]
    exact lc_at_closeFVar (ih hrf n)
  | output x z =>
    simp only [encode, rhoOutput, rhoDrop, piNameToRhoName, lc_at, lc_at_list, Bool.true_and]
  | nu _ _ | replicate _ _ _ => exact absurd hrf id

/-! ## Barendregt Convention -/

/-- Barendregt condition for substitution y → z in Q:
    neither y nor z equals any binding variable in Q. -/
def BarendregtFor (y z : Name) : Process → Prop
  | .nil => True
  | .par P Q => BarendregtFor y z P ∧ BarendregtFor y z Q
  | .input _ w P => y ≠ w ∧ z ≠ w ∧ BarendregtFor y z P
  | .output _ _ => True
  | .nu _ _ => True   -- RF processes don't have nu
  | .replicate _ _ _ => True

/-- Disjoint binders retain the Barendregt convention after substitution. -/
theorem barendregt_substitute {P : Process} {y z : Name}
    (hb : BarendregtFor y z P) (hrf : RestrictionFree P) :
    BarendregtFor y z (P.substitute y z) := by
  induction P with
  | nil => simpa only [Process.substitute_nil] using hb
  | par P Q ihP ihQ => rw [Process.substitute_par]; exact ⟨ihP hb.1 hrf.1, ihQ hb.2 hrf.2⟩
  | input x w R ih =>
      have ⟨hyw, hzw, hbR⟩ := hb
      rw [Process.substitute_input_of_disjoint x w R y z (Ne.symm hyw) (Ne.symm hzw)]
      exact ⟨hyw, hzw, ih hbR hrf⟩
  | output _ _ => rw [Process.substitute]; trivial
  | nu _ _ | replicate _ _ _ => exact absurd hrf id

/-! ## rhoPar case lemmas -/

/-- Predicate: P is a hashBag-none collection. -/
private def IsHashBagNone (P : Pattern) : Prop :=
  ∃ ps, P = .collection .hashBag ps none

private instance : DecidablePred IsHashBagNone := fun p =>
  match p with
  | .collection .hashBag elems none => isTrue ⟨elems, rfl⟩
  | .collection .hashBag _ (some _) | .collection .vec _ _ | .collection .hashSet _ _
  | .bvar _ | .fvar _ | .apply _ _ | .lambda _ _ | .multiLambda _ _ _ | .subst _ _ =>
      isFalse fun ⟨_, h⟩ => by cases h

private theorem not_isHashBagNone_iff {P : Pattern} :
    ¬IsHashBagNone P ↔ (∀ ps, P ≠ .collection .hashBag ps none) := by
  simp only [IsHashBagNone, not_exists]

/-- If Q is not a hashBag-none collection, rhoPar with hashBag-none LHS appends [Q]. -/
private theorem rhoPar_hashBag_left {ps : List Pattern} {Q : Pattern}
    (hQ : ∀ qs, Q ≠ .collection .hashBag qs none) :
    rhoPar (.collection .hashBag ps none) Q = .collection .hashBag (ps ++ [Q]) none := by
  unfold rhoPar; split <;> simp_all

/-- If P is not a hashBag-none collection, rhoPar with hashBag-none RHS prepends P. -/
private theorem rhoPar_hashBag_right {P : Pattern} {qs : List Pattern}
    (hP : ∀ ps, P ≠ .collection .hashBag ps none) :
    rhoPar P (.collection .hashBag qs none) = .collection .hashBag (P :: qs) none := by
  unfold rhoPar; split <;> simp_all

/-- If neither is a hashBag-none collection, rhoPar creates a pair list. -/
private theorem rhoPar_neither {P Q : Pattern}
    (hP : ∀ ps, P ≠ .collection .hashBag ps none)
    (hQ : ∀ qs, Q ≠ .collection .hashBag qs none) :
    rhoPar P Q = .collection .hashBag [P, Q] none := by
  unfold rhoPar; split <;> first | exact absurd rfl (hP _) | exact absurd rfl (hQ _) | rfl

/-- For noExplicitSubst patterns with fvar→fvar substitution:
    if P is not hashBag-none, then applySubst P is also not hashBag-none. -/
private theorem applySubst_fvar_preserves_non_hashBag {y z : String} {P : Pattern}
    (hnes : noExplicitSubst P = true)
    (hP : ∀ ps, P ≠ .collection .hashBag ps none) :
    ∀ ps', applySubst (SubstEnv.extend SubstEnv.empty y (.fvar z)) P ≠
      .collection .hashBag ps' none := by
  intro ps' heq
  cases P with
  | fvar x =>
    by_cases hxy : x = y
    · subst hxy; simp [applySubst, SubstEnv.find_extend_empty_eq] at heq
    · simp [applySubst, SubstEnv.find_extend_empty_ne (Ne.symm hxy)] at heq
  | subst _ _ => exact absurd hnes Bool.false_ne_true
  | collection _ elems _ => simp only [applySubst] at heq; cases heq; exact hP elems rfl
  | _ => simp only [applySubst] at heq; cases heq

/-- applySubst with fvar→fvar env distributes through rhoPar for noExplicitSubst patterns. -/
theorem applySubst_fvar_rhoPar_comm (y z : String) (P Q : Pattern)
    (hnesP : noExplicitSubst P = true) (hnesQ : noExplicitSubst Q = true) :
    applySubst (SubstEnv.extend SubstEnv.empty y (.fvar z)) (rhoPar P Q) =
      rhoPar (applySubst (SubstEnv.extend SubstEnv.empty y (.fvar z)) P)
             (applySubst (SubstEnv.extend SubstEnv.empty y (.fvar z)) Q) := by
  by_cases hPb : IsHashBagNone P <;> by_cases hQb : IsHashBagNone Q
  · obtain ⟨ps, rfl⟩ := hPb; obtain ⟨qs, rfl⟩ := hQb
    simp [rhoPar, applySubst, List.map_append]
  · obtain ⟨ps, rfl⟩ := hPb; have hQb' := not_isHashBagNone_iff.mp hQb
    rw [rhoPar_hashBag_left hQb']
    simp only [applySubst, List.map_append, List.map_cons, List.map_nil]
    exact (rhoPar_hashBag_left (applySubst_fvar_preserves_non_hashBag hnesQ hQb')).symm
  · obtain ⟨qs, rfl⟩ := hQb; have hPb' := not_isHashBagNone_iff.mp hPb
    rw [rhoPar_hashBag_right hPb']
    simp only [applySubst, List.map_cons]
    exact (rhoPar_hashBag_right (applySubst_fvar_preserves_non_hashBag hnesP hPb')).symm
  · have hPb' := not_isHashBagNone_iff.mp hPb; have hQb' := not_isHashBagNone_iff.mp hQb
    rw [rhoPar_neither hPb' hQb']
    simp only [applySubst, List.map_cons, List.map_nil]
    exact (rhoPar_neither (applySubst_fvar_preserves_non_hashBag hnesP hPb')
                          (applySubst_fvar_preserves_non_hashBag hnesQ hQb')).symm

/-! ## Encoding commutes with free-variable substitution -/

private theorem applySubst_fvar_eq_ite (x y z : String) :
    applySubst (SubstEnv.extend SubstEnv.empty y (.fvar z)) (.fvar x) =
      .fvar (if x = y then z else x) := by
  by_cases hxy : x = y
  · subst hxy; simp [applySubst, SubstEnv.find_extend_empty_eq]
  · simp [applySubst, SubstEnv.find_extend_empty_ne (Ne.symm hxy), hxy]

set_option backward.isDefEq.respectTransparency false in
/-- Core lemma: fvar→fvar substitution on encoding equals encoding of π-substituted process.

    `applySubst [(y, .fvar z)] (encode Q n v) = encode (Q.substitute y z) n v`

    Requires Barendregt: y and z are distinct from all binding variables in Q. -/
theorem encode_rf_subst_fvar {Q : Process} (hrf : RestrictionFree Q)
    (y z : Name) (n v : String) (hyz : y ≠ z) (hb : BarendregtFor y z Q) :
    applySubst (SubstEnv.extend SubstEnv.empty y (.fvar z)) (encode Q n v) =
      encode (Q.substitute y z) n v := by
  have _ := hyz
  induction Q generalizing n with
  | nil => simp [encode, rhoNil, applySubst]
  | par P R ihP ihR =>
    simp only [encode, Process.substitute]
    conv_rhs => rw [← ihP hrf.1 (n ++ "_L") hb.1, ← ihR hrf.2 (n ++ "_R") hb.2]
    exact applySubst_fvar_rhoPar_comm y z _ _
      (encode_noExplicitSubst P (n ++ "_L") v) (encode_noExplicitSubst R (n ++ "_R") v)
  | input x w R ih =>
    have ⟨hyw, hzw, hbR⟩ := hb
    show applySubst _ (.apply "PInput" [piNameToRhoName x,
           .lambda none (closeFVar 0 w (encode R n v))]) = _
    simp only [applySubst, List.map_cons, List.map_nil, piNameToRhoName]
    rw [applySubst_closeFVar_comm_single hyw hzw (encode_noExplicitSubst R n v), ih hrf n hbR,
      Process.substitute_input_of_disjoint x w R y z (Ne.symm hyw) (Ne.symm hzw)]
    simp only [Process.replaceName, encode, rhoInput, piNameToRhoName]
    congr 1; congr 1
    simpa [applySubst] using applySubst_fvar_eq_ite x y z
  | output x w =>
    simp only [encode, rhoOutput, rhoDrop, piNameToRhoName, Process.substitute,
               applySubst, List.map_cons, List.map_nil]
    have hx := applySubst_fvar_eq_ite x y z
    have hw := applySubst_fvar_eq_ite w y z
    simp only [applySubst] at hx hw
    simp only [hx, hw]
  | nu _ _ | replicate _ _ _ => exact absurd hrf id

/-! ## Open-Close-Subst: the key encoding-substitution commutation -/

/-- Encoding commutes with open/close substitution (Barendregt). -/
theorem encode_rf_open_close_subst {Q : Process} (hrf : RestrictionFree Q)
    (y z : Name) (n v : String) (hyz : y ≠ z) (hb : BarendregtFor y z Q) :
    openBVar 0 (.fvar z) (closeFVar 0 y (encode Q n v)) =
      encode (Q.substitute y z) n v := by
  have h1 := subst_intro (z := y) (u := .fvar z) (p := closeFVar 0 y (encode Q n v))
    (isFresh_closeFVar_self 0 y (encode Q n v))
    (noExplicitSubst_closeFVar (k := 0) (x := y) (encode_noExplicitSubst Q n v))
  rw [← h1, open_close_id 0 y (encode Q n v) (encode_rf_lc hrf n v)]
  exact encode_rf_subst_fvar hrf y z n v hyz hb

/-! ## RF Encoding Shape and Semantic COMM Substitution -/

private theorem struct_refl (p : Pattern) : p ≡ᵨ p :=
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.StructuralCongruence.refl p

private theorem struct_apply_cong_single {f : String} {p q : Pattern} (hpq : p ≡ᵨ q) :
    .apply f [p] ≡ᵨ .apply f [q] :=
  apply_cong f [p] [q] rfl fun i h₁ _ => by
    have : i = 0 := by simp at h₁; omega
    subst this; exact hpq

private theorem struct_apply_cong_two {f : String} {p₁ p₂ q₁ q₂ : Pattern}
    (h₁ : p₁ ≡ᵨ q₁) (h₂ : p₂ ≡ᵨ q₂) :
    .apply f [p₁, p₂] ≡ᵨ .apply f [q₁, q₂] :=
  apply_cong f [p₁, p₂] [q₁, q₂] rfl fun i hi _ => by
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption

private theorem par_cong_two {A A' B B' : Pattern} (hA : A ≡ᵨ A') (hB : B ≡ᵨ B') :
    .collection .hashBag [A, B] none ≡ᵨ .collection .hashBag [A', B'] none :=
  par_cong [A, B] [A', B'] rfl fun i hi _ => by
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption

private theorem pdrop_quote_drop_sc (z : String) :
    (.apply "PDrop" [.apply "NQuote" [.apply "PDrop" [.fvar z]]]) ≡ᵨ
      (.apply "PDrop" [.fvar z]) :=
  struct_apply_cong_single (quote_drop (.fvar z))

mutual
  private def rhoNoLiteralQuote : Pattern → Bool
    | .bvar _ => true
    | .fvar _ => true
    | .apply "NQuote" _ => false
    | .apply _ args => rhoNoLiteralQuoteList args
    | .lambda _ body => rhoNoLiteralQuote body
    | .multiLambda _ _ body => rhoNoLiteralQuote body
    | .subst body repl => rhoNoLiteralQuote body && rhoNoLiteralQuote repl
    | .collection _ elems _ => rhoNoLiteralQuoteList elems

  private def rhoNoLiteralQuoteList : List Pattern → Bool
    | [] => true
    | p :: ps => rhoNoLiteralQuote p && rhoNoLiteralQuoteList ps
end

mutual
  private theorem rhoNoLiteralQuote_closeFVar (k : Nat) (x : String) :
      ∀ p : Pattern, rhoNoLiteralQuote (closeFVar k x p) = rhoNoLiteralQuote p
    | .bvar _ => by simp [closeFVar, rhoNoLiteralQuote]
    | .fvar y => by by_cases hy : y = x <;> simp [closeFVar, rhoNoLiteralQuote, hy]
    | .apply c args => by
        by_cases hc : c = "NQuote"
        · subst hc; simp [closeFVar, rhoNoLiteralQuote]
        · simp [closeFVar, rhoNoLiteralQuote, rhoNoLiteralQuoteList_closeFVar]
    | .lambda _ _ | .multiLambda _ _ _ | .subst _ _ => by
        simp [closeFVar, rhoNoLiteralQuote, rhoNoLiteralQuote_closeFVar]
    | .collection _ _ _ => by simp [closeFVar, rhoNoLiteralQuote, rhoNoLiteralQuoteList_closeFVar]

  private theorem rhoNoLiteralQuoteList_closeFVar (k : Nat) (x : String) :
      ∀ ps : List Pattern, rhoNoLiteralQuoteList (ps.map (closeFVar k x)) =
        rhoNoLiteralQuoteList ps
    | [] => rfl
    | _ :: _ => by
        simp [rhoNoLiteralQuoteList, rhoNoLiteralQuote_closeFVar, rhoNoLiteralQuoteList_closeFVar]
end

mutual
  private theorem noBoundUnderQuote_of_rhoNoLiteralQuote (j : Nat) :
      ∀ {p : Pattern}, rhoNoLiteralQuote p = true → noBoundUnderQuote j p = true
    | .bvar _, _ | .fvar _, _ => rfl
    | .apply c args, h => by
        by_cases hc : c = "NQuote"
        · subst hc; simp [rhoNoLiteralQuote] at h
        · simp [noBoundUnderQuote, hc,
            noBoundUnderQuoteList_of_rhoNoLiteralQuoteList j (by simpa [rhoNoLiteralQuote, hc] using h)]
    | .lambda _ _, h => by
        simp [rhoNoLiteralQuote] at h
        simp [noBoundUnderQuote, noBoundUnderQuote_of_rhoNoLiteralQuote (j + 1) h]
    | .multiLambda n _ _, h => by
        simp [rhoNoLiteralQuote] at h
        simp [noBoundUnderQuote, noBoundUnderQuote_of_rhoNoLiteralQuote (j + n) h]
    | .subst _ _, h => by
        simp [rhoNoLiteralQuote, Bool.and_eq_true] at h
        simp [noBoundUnderQuote, noBoundUnderQuote_of_rhoNoLiteralQuote (j + 1) h.1,
          noBoundUnderQuote_of_rhoNoLiteralQuote j h.2]
    | .collection _ _ _, h => by
        simp [rhoNoLiteralQuote] at h
        simp [noBoundUnderQuote, noBoundUnderQuoteList_of_rhoNoLiteralQuoteList j h]

  private theorem noBoundUnderQuoteList_of_rhoNoLiteralQuoteList (j : Nat) :
      ∀ {ps : List Pattern}, rhoNoLiteralQuoteList ps = true →
        noBoundUnderQuoteList j ps = true
    | [], _ => rfl
    | _ :: _, h => by
        simp [rhoNoLiteralQuoteList, Bool.and_eq_true] at h
        simp [noBoundUnderQuoteList, noBoundUnderQuote_of_rhoNoLiteralQuote j h.1,
          noBoundUnderQuoteList_of_rhoNoLiteralQuoteList j h.2]
end

private theorem rhoNoLiteralQuote_rhoPar {P Q : Pattern}
    (hP : rhoNoLiteralQuote P = true) (hQ : rhoNoLiteralQuote Q = true) :
    rhoNoLiteralQuote (rhoPar P Q) = true :=
  rhoPar_preserves_bool rhoNoLiteralQuote rhoNoLiteralQuoteList rfl (fun _ _ => rfl) (fun _ => rfl) hP hQ

private theorem rhoProcCoreShape_rhoPar {P Q : Pattern}
    (hP : rhoProcCoreShape P = true) (hQ : rhoProcCoreShape Q = true) :
    rhoProcCoreShape (rhoPar P Q) = true :=
  rhoPar_preserves_bool rhoProcCoreShape rhoProcCoreShapeList rfl (fun _ _ => rfl) (fun _ => rfl) hP hQ

private theorem rhoNameCoreShape_apply_inv_local {c : String} {args : List Pattern}
    (hshape : rhoNameCoreShape (.apply c args) = true) :
    ∃ p, c = "NQuote" ∧ args = [p] ∧ rhoProcCoreShape p = true := by
  unfold rhoNameCoreShape at hshape
  split at hshape
  · rename_i _ _ heq; cases heq
  · rename_i _ _ heq; cases heq
  · rename_i _ p heq; cases heq; exact ⟨p, rfl, rfl, hshape⟩
  · cases hshape

private theorem rhoProcCoreShape_apply_cases_local {c : String} {args : List Pattern}
    (hshape : rhoProcCoreShape (.apply c args) = true) :
    (c = "PZero" ∧ args = []) ∨
    (∃ n, c = "PDrop" ∧ args = [n] ∧ rhoNameCoreShape n = true) ∨
    (∃ n payload, c = "POutput" ∧ args = [n, payload] ∧
      rhoNameCoreShape n = true ∧ rhoProcCoreShape payload = true) ∨
    (∃ n body, c = "PInput" ∧ args = [n, .lambda none body] ∧
      rhoNameCoreShape n = true ∧ rhoProcCoreShape body = true) := by
  cases args with
  | nil =>
      by_cases hzero : c = "PZero"
      · exact Or.inl ⟨hzero, rfl⟩
      · simp [rhoProcCoreShape, hzero] at hshape
  | cons a as =>
      cases as with
      | nil =>
          by_cases hdrop : c = "PDrop"
          · exact Or.inr <| Or.inl ⟨a, hdrop, rfl, by simpa [rhoProcCoreShape, hdrop] using hshape⟩
          · simp [rhoProcCoreShape, hdrop] at hshape
      | cons b bs =>
          cases bs with
          | nil =>
              by_cases hout : c = "POutput"
              · exact Or.inr <| Or.inr <| Or.inl
                  ⟨a, b, hout, rfl, by simpa [rhoProcCoreShape, hout] using hshape⟩
              · cases b with
                | lambda nm body =>
                    cases nm with
                    | none =>
                        by_cases hin : c = "PInput"
                        · exact Or.inr <| Or.inr <| Or.inr
                            ⟨a, body, hin, rfl, by simpa [rhoProcCoreShape, hout, hin] using hshape⟩
                        · simp [rhoProcCoreShape, hout, hin] at hshape
                    | some _ => simp [rhoProcCoreShape, hout] at hshape
                | _ => simp [rhoProcCoreShape, hout] at hshape
          | cons _ _ => simp [rhoProcCoreShape] at hshape

mutual
  private theorem rhoNameCoreShape_closeFVar (k : Nat) (x : String) :
      ∀ {n : Pattern}, rhoNameCoreShape n = true → rhoNameCoreShape (closeFVar k x n) = true
    | .bvar _, _ => by simp [closeFVar, rhoNameCoreShape]
    | .fvar y, _ => by by_cases hy : y = x <;> simp [closeFVar, rhoNameCoreShape, hy]
    | .apply _ _, hshape => by
        rcases rhoNameCoreShape_apply_inv_local hshape with ⟨p, rfl, rfl, hp⟩
        simpa [closeFVar, rhoNameCoreShape] using rhoProcCoreShape_closeFVar k x hp
    | .lambda _ _, hshape | .multiLambda _ _ _, hshape | .subst _ _, hshape
    | .collection _ _ _, hshape => by simp [rhoNameCoreShape] at hshape

  private theorem rhoProcCoreShape_closeFVar (k : Nat) (x : String) :
      ∀ {p : Pattern}, rhoProcCoreShape p = true → rhoProcCoreShape (closeFVar k x p) = true
    | .bvar _, _ => by simp [closeFVar, rhoProcCoreShape]
    | .fvar y, _ => by by_cases hy : y = x <;> simp [closeFVar, rhoProcCoreShape, hy]
    | .lambda _ _, hshape | .multiLambda _ _ _, hshape | .subst _ _, hshape => by
        simp [rhoProcCoreShape] at hshape
    | .collection ct elems rest, hshape => by
        cases ct <;> cases rest <;> try simp [rhoProcCoreShape] at hshape
        simpa [closeFVar, rhoProcCoreShape] using
          rhoProcCoreShapeList_closeFVar k x (by simpa [rhoProcCoreShape] using hshape)
    | .apply _ _, hshape => by
        rcases rhoProcCoreShape_apply_cases_local hshape with
          ⟨rfl, rfl⟩ | ⟨n, rfl, rfl, hn⟩ | ⟨n, payload, rfl, rfl, hn, hp⟩ |
          ⟨n, body, rfl, rfl, hn, hb⟩
        · simp [closeFVar, rhoProcCoreShape]
        · simpa [closeFVar, rhoProcCoreShape] using rhoNameCoreShape_closeFVar k x hn
        · simpa [closeFVar, rhoProcCoreShape] using
            ⟨rhoNameCoreShape_closeFVar k x hn, rhoProcCoreShape_closeFVar k x hp⟩
        · simpa [closeFVar, rhoProcCoreShape] using
            ⟨rhoNameCoreShape_closeFVar k x hn, rhoProcCoreShape_closeFVar (k + 1) x hb⟩

  private theorem rhoProcCoreShapeList_closeFVar (k : Nat) (x : String) :
      ∀ {ps : List Pattern}, rhoProcCoreShapeList ps = true →
        rhoProcCoreShapeList (ps.map (closeFVar k x)) = true
    | [], _ => rfl
    | _ :: _, h => by
        simp [rhoProcCoreShapeList, Bool.and_eq_true] at h ⊢
        exact ⟨rhoProcCoreShape_closeFVar k x h.1, rhoProcCoreShapeList_closeFVar k x h.2⟩
end

private theorem encode_rf_rhoProcCoreShape {P : Process}
    (hrf : RestrictionFree P) (n v : String) :
    rhoProcCoreShape (encode P n v) = true := by
  induction P generalizing n with
  | nil => rfl
  | par P Q ihP ihQ =>
      simp only [encode]
      exact rhoProcCoreShape_rhoPar (ihP hrf.1 (n ++ "_L")) (ihQ hrf.2 (n ++ "_R"))
  | input x y Q ih =>
      simp [encode, rhoInput, piNameToRhoName, rhoProcCoreShape, rhoNameCoreShape,
        rhoProcCoreShape_closeFVar 0 y (ih hrf n)]
  | output x z =>
      simp [encode, rhoOutput, rhoDrop, piNameToRhoName, rhoProcCoreShape, rhoNameCoreShape]
  | nu _ _ | replicate _ _ _ => exact absurd hrf id

private theorem encode_rf_rhoNoLiteralQuote {P : Process}
    (hrf : RestrictionFree P) (n v : String) :
    rhoNoLiteralQuote (encode P n v) = true := by
  induction P generalizing n with
  | nil => rfl
  | par P Q ihP ihQ =>
      simp only [encode]
      exact rhoNoLiteralQuote_rhoPar (ihP hrf.1 (n ++ "_L")) (ihQ hrf.2 (n ++ "_R"))
  | input x y Q ih =>
      simp only [encode, rhoInput, piNameToRhoName]
      change rhoNoLiteralQuoteList [.fvar x, .lambda none (closeFVar 0 y (encode Q n v))] = true
      simp [rhoNoLiteralQuoteList, rhoNoLiteralQuote]
      exact (rhoNoLiteralQuote_closeFVar 0 y (encode Q n v)).trans (ih hrf n)
  | output x z =>
      simp [encode, rhoOutput, rhoDrop, piNameToRhoName, rhoNoLiteralQuote, rhoNoLiteralQuoteList]
  | nu _ _ | replicate _ _ _ => exact absurd hrf id

private theorem closeFVar_encode_rf_rhoProcCoreShape {P : Process}
    (hrf : RestrictionFree P) (k : Nat) (x n v : String) :
    rhoProcCoreShape (closeFVar k x (encode P n v)) = true :=
  rhoProcCoreShape_closeFVar k x (encode_rf_rhoProcCoreShape hrf n v)

private theorem closeFVar_encode_rf_noBoundUnderQuote {P : Process}
    (hrf : RestrictionFree P) (k : Nat) (x n v : String) (j : Nat) :
    noBoundUnderQuote j (closeFVar k x (encode P n v)) = true :=
  noBoundUnderQuote_of_rhoNoLiteralQuote j
    (by simpa [rhoNoLiteralQuote_closeFVar] using encode_rf_rhoNoLiteralQuote hrf n v)

private theorem semanticSubstName_dropPayload_SC_openBVar (k : Nat) (z : String)
    {n : Pattern}
    (hshape : rhoNameCoreShape n = true)
    (hopaque : noBoundUnderQuote k n = true) :
    semanticSubstName k (.apply "NQuote" [.apply "PDrop" [.fvar z]]) n ≡ᵨ
      openBVar k (.fvar z) n := by
  have hstruct := nameEquiv_implies_struct
    (semanticSubstName_equiv_rhoOpenNameBVar_of_rhoNameCoreShape
      k (.apply "PDrop" [.fvar z]) hshape hopaque)
  have hrho := rhoOpenNameBVar_eq_openBVar_of_noBoundUnderQuote
    (u := .apply "NQuote" [.apply "PDrop" [.fvar z]]) hopaque
  exact trans _ _ _ hstruct (hrho ▸ openBVar_SC_replacement (quote_drop (.fvar z)) n k)

mutual
  private theorem semanticSubstProc_dropPayload_SC_openBVar (k : Nat) (z : String)
      {p : Pattern}
      (hshape : rhoProcCoreShape p = true)
      (hopaque : noBoundUnderQuote k p = true) :
      semanticSubstProc k (.apply "NQuote" [.apply "PDrop" [.fvar z]]) p ≡ᵨ
        openBVar k (.fvar z) p := by
    match p with
    | .bvar n =>
        by_cases hEq : n = k
        · subst hEq
          simpa [semanticSubstProc, openBVar, beq_self_eq_true] using quote_drop (.fvar z)
        · simpa [semanticSubstProc, openBVar, beq_eq_false_iff_ne.mpr hEq] using struct_refl (.bvar n)
    | .fvar x => simpa [semanticSubstProc, openBVar] using struct_refl (Pattern.fvar x)
    | .lambda _ _ | .multiLambda _ _ _ | .subst _ _ => simp [rhoProcCoreShape] at hshape
    | .collection ct elems rest =>
        cases ct <;> cases rest <;> try simp [rhoProcCoreShape] at hshape
        have hlen :
            (semanticSubstProcList k (.apply "NQuote" [.apply "PDrop" [.fvar z]]) elems).length =
              (elems.map (openBVar k (.fvar z))).length := by
          rw [semanticSubstProcList_length, List.length_map]
        simpa [semanticSubstProc, openBVar] using
          collection_general_cong .hashBag _ _ none hlen fun i h₁ h₂ => by
            simpa [semanticSubstProcList] using
              semanticSubstProcList_dropPayload_SC_openBVarList k z elems
                (by simpa [rhoProcCoreShape] using hshape)
                (by simpa [noBoundUnderQuote] using hopaque) i h₁ h₂
    | .apply _ _ =>
        rcases rhoProcCoreShape_apply_cases_local hshape with
          ⟨rfl, rfl⟩ | ⟨n, rfl, rfl, hshapeN⟩ | ⟨n, payload, rfl, rfl, hshapeN, hshapePayload⟩ |
          ⟨n, body, rfl, rfl, hshapeN, hshapeBody⟩
        · simpa [semanticSubstProc, openBVar] using struct_refl (.apply "PZero" [])
        · have hname0 := semanticSubstName_dropPayload_SC_openBVar k z hshapeN
            (by simpa [noBoundUnderQuote, noBoundUnderQuoteList] using hopaque)
          unfold semanticSubstProc
          cases hmark : semanticSubstNameMark k (.apply "NQuote" [.apply "PDrop" [.fvar z]]) n with
          | mk name' matched =>
              cases matched with
              | false =>
                  simpa [hmark, openBVar] using
                    struct_apply_cong_single (f := "PDrop") (by simpa [semanticSubstName, hmark] using hname0)
              | true =>
                  have hname' := semanticSubstNameMark_true_eq_replacement
                    k (.apply "NQuote" [.apply "PDrop" [.fvar z]]) n name' hmark
                  have hname : (.apply "NQuote" [.apply "PDrop" [.fvar z]]) ≡ᵨ openBVar k (.fvar z) n := by
                    simpa [semanticSubstName, hmark, hname'] using hname0
                  simpa [hmark, hname', openBVar] using
                    trans _ _ _ (symm _ _ (pdrop_quote_drop_sc z))
                      (struct_apply_cong_single (f := "PDrop") hname)
        · have hopaqueSplit : noBoundUnderQuote k n = true ∧ noBoundUnderQuote k payload = true := by
            simpa [noBoundUnderQuote, noBoundUnderQuoteList] using hopaque
          simpa [semanticSubstProc, openBVar] using struct_apply_cong_two (f := "POutput")
            (semanticSubstName_dropPayload_SC_openBVar k z hshapeN hopaqueSplit.1)
            (semanticSubstProc_dropPayload_SC_openBVar k z hshapePayload hopaqueSplit.2)
        · have hopaqueSplit : noBoundUnderQuote k n = true ∧ noBoundUnderQuote (k + 1) body = true := by
            simpa [noBoundUnderQuote, noBoundUnderQuoteList] using hopaque
          simpa [semanticSubstProc, openBVar] using struct_apply_cong_two (f := "PInput")
            (semanticSubstName_dropPayload_SC_openBVar k z hshapeN hopaqueSplit.1)
            (lambda_cong none _ _ (semanticSubstProc_dropPayload_SC_openBVar (k + 1) z hshapeBody hopaqueSplit.2))
  termination_by sizeOf p

  private theorem semanticSubstProcList_dropPayload_SC_openBVarList (k : Nat) (z : String) :
      ∀ elems : List Pattern,
        rhoProcCoreShapeList elems = true →
        noBoundUnderQuoteList k elems = true →
        ∀ i h₁ h₂,
          ((semanticSubstProcList k (.apply "NQuote" [.apply "PDrop" [.fvar z]]) elems).get ⟨i, h₁⟩) ≡ᵨ
            ((elems.map (openBVar k (.fvar z))).get ⟨i, h₂⟩)
    | [], _, _, _, h₁, _ => nomatch h₁
    | _ :: ps, hshape, hopaque, 0, _, _ => by
        simp only [rhoProcCoreShapeList, noBoundUnderQuoteList, Bool.and_eq_true] at hshape hopaque
        simpa [semanticSubstProcList] using
          semanticSubstProc_dropPayload_SC_openBVar k z hshape.1 hopaque.1
    | _ :: ps, hshape, hopaque, i + 1, h₁, h₂ => by
        simp only [rhoProcCoreShapeList, noBoundUnderQuoteList, Bool.and_eq_true] at hshape hopaque
        simpa [semanticSubstProcList] using
          semanticSubstProcList_dropPayload_SC_openBVarList k z ps hshape.2 hopaque.2 i
            (by simpa [semanticSubstProcList] using h₁) (by simpa using h₂)
  termination_by elems => sizeOf elems
end

/-! ## Forward COMM Case -/

open Mettapedia.Languages.ProcessCalculi.RhoCalculus (ReducesStar)

/-- The encoding of `par (input x y P) (output x z)` is a 2-element hashBag. -/
private theorem encode_par_io (x y : Name) (P : Process) (z : Name) (n v : String) :
    encode (.par (.input x y P) (.output x z)) n v =
      .collection .hashBag
        [rhoInput (.fvar x) y (encode P (n ++ "_L") v),
         rhoOutput (.fvar x) (rhoDrop (.fvar z))] none := by
  show rhoPar (rhoInput (piNameToRhoName x) y (encode P (n ++ "_L") v))
              (rhoOutput (piNameToRhoName x) (rhoDrop (piNameToRhoName z))) = _
  rfl

/-- COMM case of forward simulation for RF processes.

    π-COMM: `(input x y P) | (output x z) ⇝ P.substitute y z`
    ρ-encoding: reduces in one step (via equiv + COMM + SC) to encode of result.

    The proof chain:
    1. par_comm swaps PInput/POutput to match ρ-COMM order
    2. ρ-COMM fires, producing semanticCommSubst body (PDrop(.fvar z))
    3. quote_drop: NQuote(PDrop(.fvar z)) ≡ .fvar z
    4. openBVar_SC_replacement bridges to openBVar 0 (.fvar z) body
    5. encode_rf_open_close_subst gives encode(P.substitute y z)
    6. encode_rf_ns_independent removes namespace dependency
    7. par_singleton unwraps the singleton bag -/
theorem forward_comm_rf {P : Process} (hrf : RestrictionFree P)
    (x y z : Name) (n v : String)
    (hyz : y ≠ z) (hb : BarendregtFor y z P) :
    ∃ T, Nonempty (ReducesStar (encode (.par (.input x y P) (.output x z)) n v) T) ∧
         (T ≡ᵨ encode (P.substitute y z) n v) := by
  set nL := n ++ "_L"
  set body := closeFVar 0 y (encode P nL v)
  -- The encoding unfolds to a 2-element hashBag [PInput, POutput]
  rw [encode_par_io]
  refine ⟨encode (P.substitute y z) n v, ?_, refl _⟩
  constructor
  apply ReducesStar.single
  apply Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction.Reduces.equiv
  -- Pre-SC: swap PInput/POutput to match ρ-COMM order
  · exact par_comm _ _
  -- ρ-COMM fires (rest = [])
  · exact Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction.Reduces.comm
  -- Post-SC: {semanticCommSubst body (PDrop(.fvar z))} ≡ᵨ encode(P.subst y z) n v
  · -- Key intermediate facts
    have h_comm_sc :
        semanticCommSubst body (.apply "PDrop" [.fvar z]) ≡ᵨ
          openBVar 0 (.fvar z) body := by
      have hshape : rhoProcCoreShape body = true := by
        simpa [body] using closeFVar_encode_rf_rhoProcCoreShape hrf 0 y nL v
      have hopaque : noBoundUnderQuote 0 body = true := by
        simpa [body] using closeFVar_encode_rf_noBoundUnderQuote hrf 0 y nL v 0
      simpa [semanticCommSubst, semanticNormalizeProc, semanticNormalizeName] using
        semanticSubstProc_dropPayload_SC_openBVar 0 z hshape hopaque
    have h_target : openBVar 0 (.fvar z) body = encode (P.substitute y z) n v :=
      (encode_rf_open_close_subst hrf y z nL v hyz hb).trans
        (encode_rf_ns_independent (rf_substitute hrf y z) nL n v)
    -- Element-wise SC: semanticCommSubst body q ≡ᵨ encode(P.subst y z) n v
    have h_elt : semanticCommSubst body (.apply "PDrop" [.fvar z]) ≡ᵨ
                 encode (P.substitute y z) n v := by
      rw [← h_target]
      exact h_comm_sc
    -- Lift to singleton bag, then unwrap via par_singleton
    set target := encode (P.substitute y z) n v
    exact trans _ (.collection .hashBag [target] none) _
      (par_cong _ _ (by simp) (fun i h₁ h₂ => by
        have h₁' : i < 1 := h₁
        have : i = 0 := by omega
        subst this; exact h_elt))
      (par_singleton _)

/-! ## Lifting Reductions Through rhoPar -/

/-- rhoPar A B is SC-equivalent to the "two-element" collection {[A, B]}.
    This lets us lift component-wise reductions uniformly. -/
private theorem rhoPar_to_two (A B : Pattern) :
    rhoPar A B ≡ᵨ .collection .hashBag [A, B] none := by
  by_cases hA : IsHashBagNone A <;> by_cases hB : IsHashBagNone B
  · -- Both hashBag: {as ++ bs} ≡ {[{as}, {bs}]}
    obtain ⟨as, rfl⟩ := hA; obtain ⟨bs, rfl⟩ := hB
    show .collection .hashBag (as ++ bs) none ≡ᵨ _
    -- Chain: {as ++ bs} ≡ {bs ++ as} ≡ {bs ++ [{as}]} ≡ {{as} :: bs} ≡ {[{as}, {bs}]}
    exact trans _ _ _ (par_perm _ _ List.perm_append_comm)
      (trans _ _ _ (symm _ _ (par_flatten bs as))
        (trans _ _ _ (par_perm _ _ List.perm_append_comm)
          (symm _ _ (par_flatten [.collection .hashBag as none] bs))))
  · -- A hashBag, B not: {as ++ [B]} ≡ {[{as}, B]}
    obtain ⟨as, rfl⟩ := hA
    rw [rhoPar_hashBag_left (not_isHashBagNone_iff.mp hB)]
    -- Chain: {as ++ [B]} ≡ {B :: as} ≡ {[B, {as}]} ≡ {[{as}, B]}
    exact trans _ _ _ (par_perm _ _ List.perm_append_comm)
      (trans _ _ _ (symm _ _ (par_flatten [B] as))
        (par_comm _ _))
  · -- A not, B hashBag: {A :: bs} ≡ {[A, {bs}]}
    obtain ⟨bs, rfl⟩ := hB
    rw [rhoPar_hashBag_right (not_isHashBagNone_iff.mp hA)]
    exact symm _ _ (par_flatten [A] bs)
  · -- Neither: {[A, B]} = {[A, B]}
    rw [rhoPar_neither (not_isHashBagNone_iff.mp hA) (not_isHashBagNone_iff.mp hB)]
    exact refl _

/-- Lifting ReducesStar to the head of a 2-element collection. -/
private noncomputable def ReducesStar_two_left {A T B : Pattern}
    (h : ReducesStar A T) :
    ReducesStar (.collection .hashBag [A, B] none) (.collection .hashBag [T, B] none) := by
  induction h with
  | refl => exact ReducesStar.refl _
  | step h_red _ ih =>
    exact ReducesStar.step
      (Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction.Reduces.par h_red) ih

/-- Lifting ReducesStar to the second element of a 2-element collection. -/
private noncomputable def ReducesStar_two_right {A B T : Pattern}
    (h : ReducesStar B T) :
    ReducesStar (.collection .hashBag [A, B] none) (.collection .hashBag [A, T] none) := by
  induction h with
  | refl => exact ReducesStar.refl _
  | step h_red _ ih =>
    exact ReducesStar.step
      (Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction.Reduces.par_any
        (before := [A]) (after := []) h_red) ih

/-- SC on the source can be folded into the first reduction step. -/
private theorem ReducesStar_equiv_pre {p p' q : Pattern}
    (hsc : p ≡ᵨ p') (h : Nonempty (ReducesStar p' q)) :
    ∃ T, Nonempty (ReducesStar p T) ∧ (T ≡ᵨ q) := by
  obtain ⟨h⟩ := h
  match h with
  | .refl _ => exact ⟨p, ⟨ReducesStar.refl p⟩, hsc⟩
  | .step h_first h_rest =>
    exact ⟨q, ⟨ReducesStar.step
      (Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction.Reduces.equiv hsc h_first (refl _))
      h_rest⟩, refl _⟩

/-! ## PAR Congruence: Lifting through rhoPar -/

/-- SC on the left component propagates through rhoPar. -/
private theorem rhoPar_SC_left {A A' B : Pattern} (h : A ≡ᵨ A') :
    rhoPar A B ≡ᵨ rhoPar A' B :=
  trans _ _ _ (rhoPar_to_two A B)
    (trans _ _ _ (par_cong_two h (refl _)) (symm _ _ (rhoPar_to_two A' B)))

/-- SC on the right component propagates through rhoPar. -/
private theorem rhoPar_SC_right {A B B' : Pattern} (h : B ≡ᵨ B') :
    rhoPar A B ≡ᵨ rhoPar A B' :=
  trans _ _ _ (rhoPar_to_two A B)
    (trans _ _ _ (par_cong_two (refl _) h) (symm _ _ (rhoPar_to_two A B')))

/-- Forward simulation lifts through left component of par. -/
theorem forward_par_left_rf (P₁' : Process) {Q : Process}
    (_hrfQ : RestrictionFree Q) (n v : String)
    (ih : ∃ T, Nonempty (ReducesStar (encode P₁ (n ++ "_L") v) T) ∧
               (T ≡ᵨ encode P₁' (n ++ "_L") v)) :
    ∃ T, Nonempty (ReducesStar (encode (.par P₁ Q) n v) T) ∧
         (T ≡ᵨ encode (.par P₁' Q) n v) := by
  obtain ⟨T₁, ⟨hT₁⟩, hsc₁⟩ := ih
  set eQ := encode Q (n ++ "_R") v
  obtain ⟨T, ⟨hT⟩, hsc⟩ := ReducesStar_equiv_pre
    (rhoPar_to_two (encode P₁ (n ++ "_L") v) eQ) ⟨ReducesStar_two_left hT₁⟩
  exact ⟨T, ⟨hT⟩, trans _ _ _ hsc (trans _ _ _ (par_cong_two hsc₁ (refl _))
    (symm _ _ (rhoPar_to_two (encode P₁' (n ++ "_L") v) eQ)))⟩

/-- Forward simulation lifts through right component of par. -/
theorem forward_par_right_rf {P₁ : Process} (Q' : Process)
    (_hrf₁ : RestrictionFree P₁) (n v : String)
    (ih : ∃ T, Nonempty (ReducesStar (encode Q (n ++ "_R") v) T) ∧
               (T ≡ᵨ encode Q' (n ++ "_R") v)) :
    ∃ T, Nonempty (ReducesStar (encode (.par P₁ Q) n v) T) ∧
         (T ≡ᵨ encode (.par P₁ Q') n v) := by
  obtain ⟨T₁, ⟨hT₁⟩, hsc₁⟩ := ih
  set eP := encode P₁ (n ++ "_L") v
  obtain ⟨T, ⟨hT⟩, hsc⟩ := ReducesStar_equiv_pre
    (rhoPar_to_two eP (encode Q (n ++ "_R") v)) ⟨ReducesStar_two_right hT₁⟩
  exact ⟨T, ⟨hT⟩, trans _ _ _ hsc (trans _ _ _ (par_cong_two (refl _) hsc₁)
    (symm _ _ (rhoPar_to_two eP (encode Q' (n ++ "_R") v))))⟩

/-! ## Restriction-Free Structural Congruence and Reduction -/

/-- Structural congruence restricted to the RF fragment.
    Excludes: input_cong, nu_cong, replicate_cong, nu_nil, nu_par,
    nu_swap, alpha_input, alpha_nu, alpha_replicate, replicate_unfold.
    This ensures `rfsc_preserves_rf` holds as an iff. -/
inductive StructuralCongruenceRF : Process → Process → Type where
  | refl (P : Process) :
      StructuralCongruenceRF P P
  | symm (P Q : Process) :
      StructuralCongruenceRF P Q →
      StructuralCongruenceRF Q P
  | trans (P Q R : Process) :
      StructuralCongruenceRF P Q →
      StructuralCongruenceRF Q R →
      StructuralCongruenceRF P R
  | par_cong (P P' Q Q' : Process) :
      StructuralCongruenceRF P P' →
      StructuralCongruenceRF Q Q' →
      StructuralCongruenceRF (P ||| Q) (P' ||| Q')
  | par_comm (P Q : Process) :
      StructuralCongruenceRF (P ||| Q) (Q ||| P)
  | par_assoc (P Q R : Process) :
      StructuralCongruenceRF ((P ||| Q) ||| R) (P ||| (Q ||| R))
  | par_nil_left (P : Process) :
      StructuralCongruenceRF (Process.nil ||| P) P
  | par_nil_right (P : Process) :
      StructuralCongruenceRF (P ||| Process.nil) P

local notation:50 P " ≡ᵣ " Q => StructuralCongruenceRF P Q

/-- RFSC preserves the RestrictionFree predicate (iff). -/
theorem rfsc_preserves_rf : (P ≡ᵣ Q) → (RestrictionFree P ↔ RestrictionFree Q) := by
  intro h
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_cong _ _ _ _ _ _ ih₁ ih₂ =>
    show RestrictionFree _ ∧ RestrictionFree _ ↔ RestrictionFree _ ∧ RestrictionFree _
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨ih₁.mp h₁, ih₂.mp h₂⟩,
           fun ⟨h₁, h₂⟩ => ⟨ih₁.mpr h₁, ih₂.mpr h₂⟩⟩
  | par_comm P Q =>
    show RestrictionFree P ∧ RestrictionFree Q ↔ RestrictionFree Q ∧ RestrictionFree P
    exact And.comm
  | par_assoc P Q R =>
    show (RestrictionFree P ∧ RestrictionFree Q) ∧ RestrictionFree R ↔
         RestrictionFree P ∧ (RestrictionFree Q ∧ RestrictionFree R)
    exact and_assoc
  | par_nil_left P =>
    show True ∧ RestrictionFree P ↔ RestrictionFree P
    simp
  | par_nil_right P =>
    show RestrictionFree P ∧ True ↔ RestrictionFree P
    simp

/-- Reduction restricted to the RF fragment. Uses RFSC instead of full SC,
    and drops the `res` rule. -/
inductive ReducesRF : Process → Process → Type where
  | comm (x : Name) (y z : Name) (P : Process) :
      ReducesRF
        (Process.par (Process.input x y P) (Process.output x z))
        (P.substitute y z)
  | par_left (P P' Q : Process) :
      ReducesRF P P' →
      ReducesRF (P ||| Q) (P' ||| Q)
  | par_right (P Q Q' : Process) :
      ReducesRF Q Q' →
      ReducesRF (P ||| Q) (P ||| Q')
  | struct (P P' Q Q' : Process) :
      StructuralCongruenceRF P P' →
      ReducesRF P' Q' →
      StructuralCongruenceRF Q' Q →
      ReducesRF P Q

notation:50 P " ⇝ᵣ " Q => ReducesRF P Q

/-- RF is preserved by RF-reduction. -/
theorem reducesRF_preserves_rf : (P ⇝ᵣ Q) → RestrictionFree P → RestrictionFree Q := by
  intro h hrf
  induction h with
  | comm _ y z P => exact rf_substitute (P := P) hrf.1 y z
  | par_left _ _ Q _ ih => exact ⟨ih hrf.1, hrf.2⟩
  | par_right P _ _ _ ih => exact ⟨hrf.1, ih hrf.2⟩
  | struct _ P' _ _ hsc₁ _ hsc₂ ih =>
    exact (rfsc_preserves_rf hsc₂).mp (ih ((rfsc_preserves_rf hsc₁).mp hrf))

/-! ## rhoPar SC Lemmas -/

/-- Commutativity of rhoPar under ρ-SC. -/
private theorem rhoPar_comm_sc (A B : Pattern) : rhoPar A B ≡ᵨ rhoPar B A :=
  trans _ (.collection .hashBag [A, B] none) _
    (rhoPar_to_two A B)
    (trans _ (.collection .hashBag [B, A] none) _
      (par_comm _ _)
      (symm _ _ (rhoPar_to_two B A)))

/-- rhoPar with rhoNil on the left is SC to P. -/
private theorem rhoPar_nil_left_sc (P : Pattern) : rhoPar rhoNil P ≡ᵨ P := by
  by_cases hP : IsHashBagNone P
  · obtain ⟨ps, rfl⟩ := hP
    -- rhoPar {[]} {ps} = {[] ++ ps} = {ps}
    show .collection .hashBag ([] ++ ps) none ≡ᵨ .collection .hashBag ps none
    exact refl _
  · -- rhoPar {[]} P = {[P]} (since P is not hashBag)
    rw [show rhoNil = .collection .hashBag [] none from rfl,
        rhoPar_hashBag_left (not_isHashBagNone_iff.mp hP)]
    -- {[] ++ [P]} = {[P]} ≡ P
    exact par_singleton _

/-- rhoPar with rhoNil on the right is SC to P. -/
private theorem rhoPar_nil_right_sc (P : Pattern) : rhoPar P rhoNil ≡ᵨ P :=
  trans _ (rhoPar rhoNil P) _
    (rhoPar_comm_sc P rhoNil)
    (rhoPar_nil_left_sc P)

/-- Associativity of rhoPar under ρ-SC. -/
private theorem rhoPar_assoc_sc (A B C : Pattern) :
    rhoPar (rhoPar A B) C ≡ᵨ rhoPar A (rhoPar B C) := by
  have lhs : rhoPar (rhoPar A B) C ≡ᵨ .collection .hashBag [A, B, C] none :=
    trans _ _ _ (rhoPar_to_two _ _)
      (trans _ _ _ (par_comm _ _)
        (trans _ _ _ (par_cong_two (refl _) (rhoPar_to_two A B))
          (trans _ _ _ (par_flatten_two C A B)
            (par_perm _ _ (@List.perm_append_comm Pattern [C] [A, B])))))
  have rhs : rhoPar A (rhoPar B C) ≡ᵨ .collection .hashBag [A, B, C] none :=
    trans _ _ _ (rhoPar_to_two _ _)
      (trans _ _ _ (par_cong_two (refl _) (rhoPar_to_two B C)) (par_flatten_two A B C))
  exact trans _ _ _ lhs (symm _ _ rhs)

/-! ## Encoding Preserves RFSC -/

/-- The encoding preserves restriction-free structural congruence. -/
theorem encode_preserves_rfsc (h : P ≡ᵣ Q) (hrf : RestrictionFree P)
    (n v : String) : encode P n v ≡ᵨ encode Q n v := by
  induction h generalizing n v with
  | refl _ => exact refl _
  | symm P Q hPQ ih =>
    exact symm _ _ (ih ((rfsc_preserves_rf hPQ).mpr hrf) n v)
  | trans P Q R hPQ hQR ihPQ ihQR =>
    exact trans _ (encode Q n v) _
      (ihPQ hrf n v)
      (ihQR ((rfsc_preserves_rf hPQ).mp hrf) n v)
  | par_cong P P' Q Q' _ _ ihP ihQ =>
    show rhoPar (encode P (n ++ "_L") v) (encode Q (n ++ "_R") v) ≡ᵨ
         rhoPar (encode P' (n ++ "_L") v) (encode Q' (n ++ "_R") v)
    exact trans _ (rhoPar (encode P' (n ++ "_L") v) (encode Q (n ++ "_R") v)) _
      (rhoPar_SC_left (ihP hrf.1 (n ++ "_L") v))
      (rhoPar_SC_right (ihQ hrf.2 (n ++ "_R") v))
  | par_comm P Q =>
    show rhoPar (encode P (n ++ "_L") v) (encode Q (n ++ "_R") v) ≡ᵨ
         rhoPar (encode Q (n ++ "_L") v) (encode P (n ++ "_R") v)
    rw [encode_rf_ns_independent hrf.1 (n ++ "_L") (n ++ "_R") v,
        encode_rf_ns_independent hrf.2 (n ++ "_R") (n ++ "_L") v]
    exact rhoPar_comm_sc _ _
  | par_assoc P Q R =>
    have hrfP := hrf.1.1; have hrfQ := hrf.1.2; have hrfR := hrf.2
    show rhoPar (rhoPar (encode P ((n ++ "_L") ++ "_L") v)
                        (encode Q ((n ++ "_L") ++ "_R") v))
               (encode R (n ++ "_R") v) ≡ᵨ
         rhoPar (encode P (n ++ "_L") v)
               (rhoPar (encode Q ((n ++ "_R") ++ "_L") v)
                       (encode R ((n ++ "_R") ++ "_R") v))
    rw [encode_rf_ns_independent hrfP ((n ++ "_L") ++ "_L") n v,
        encode_rf_ns_independent hrfQ ((n ++ "_L") ++ "_R") n v,
        encode_rf_ns_independent hrfR (n ++ "_R") n v,
        encode_rf_ns_independent hrfP (n ++ "_L") n v,
        encode_rf_ns_independent hrfQ ((n ++ "_R") ++ "_L") n v,
        encode_rf_ns_independent hrfR ((n ++ "_R") ++ "_R") n v]
    exact rhoPar_assoc_sc _ _ _
  | par_nil_left P =>
    show rhoPar rhoNil (encode P (n ++ "_R") v) ≡ᵨ encode P n v
    rw [encode_rf_ns_independent hrf.2 (n ++ "_R") n v]
    exact rhoPar_nil_left_sc _
  | par_nil_right P =>
    show rhoPar (encode P (n ++ "_L") v) rhoNil ≡ᵨ encode P n v
    rw [encode_rf_ns_independent hrf.1 (n ++ "_L") n v]
    exact rhoPar_nil_right_sc _

/-! ## Barendregt Condition for RF Reductions -/

/-- Barendregt condition on an RF reduction derivation: every COMM step has
    `y ≠ z` and `BarendregtFor y z P`. -/
def CommSafe : ReducesRF P Q → Prop
  | .comm _ y z P => y ≠ z ∧ BarendregtFor y z P
  | .par_left _ _ _ h => CommSafe h
  | .par_right _ _ _ h => CommSafe h
  | .struct _ _ _ _ _ h _ => CommSafe h

/-! ## Forward Simulation Theorems -/

/-- Single-step forward simulation for the RF fragment.
    If `P ⇝ᵣ Q` (via ReducesRF), RF P holds, and every COMM is safe,
    then the ρ-encoding simulates the step. -/
theorem forward_single_step_rf {P Q : Process}
    (h : P ⇝ᵣ Q) (hrf : RestrictionFree P) (hsafe : CommSafe h)
    (n v : String) :
    ∃ T, Nonempty (ReducesStar (encode P n v) T) ∧
         (T ≡ᵨ encode Q n v) := by
  induction h generalizing n v with
  | comm x y z R =>
    exact forward_comm_rf (P := R) hrf.1 x y z n v hsafe.1 hsafe.2
  | par_left P P' Q h ih =>
    exact forward_par_left_rf P' (hrf.2) n v (ih hrf.1 hsafe (n ++ "_L") v)
  | par_right P Q Q' h ih =>
    exact forward_par_right_rf Q' (hrf.1) n v (ih hrf.2 hsafe (n ++ "_R") v)
  | struct P₀ P₀' Q₀ Q₀' hsc₁ hred hsc₂ ih =>
    have hrf' := (rfsc_preserves_rf hsc₁).mp hrf
    obtain ⟨T, ⟨hT⟩, hscT⟩ := ih hrf' hsafe n v
    have henc₁ := encode_preserves_rfsc hsc₁ hrf n v
    have hrfQ₀' := reducesRF_preserves_rf hred hrf'
    have henc₂ := encode_preserves_rfsc hsc₂ hrfQ₀' n v
    obtain ⟨T', ⟨hT'⟩, hscT'⟩ := ReducesStar_equiv_pre henc₁ ⟨hT⟩
    have s1 : T' ≡ᵨ encode Q₀ n v :=
      let a := trans _ T _ hscT' hscT
      trans _ (encode Q₀' n v) _ a henc₂
    exact ⟨T', ⟨hT'⟩, s1⟩

/-- Multi-step RF reduction -/
inductive MultiStepRF : Process → Process → Type where
  | refl (P : Process) : MultiStepRF P P
  | step {P Q R : Process} : ReducesRF P Q → MultiStepRF Q R → MultiStepRF P R

/-- CommSafe for multi-step: every step is safe. -/
def MultiCommSafe : MultiStepRF P Q → Prop
  | .refl _ => True
  | .step h rest => CommSafe h ∧ MultiCommSafe rest

/-- Multi-step forward simulation for the RF fragment. -/
theorem forward_multi_step_rf {P Q : Process}
    (h : MultiStepRF P Q) (hrf : RestrictionFree P) (hsafe : MultiCommSafe h)
    (n v : String) :
    ∃ T, Nonempty (ReducesStar (encode P n v) T) ∧
         (T ≡ᵨ encode Q n v) := by
  induction h generalizing n v with
  | refl P => exact ⟨encode P n v, ⟨ReducesStar.refl _⟩, refl _⟩
  | step h rest ih =>
    obtain ⟨T₁, ⟨hT₁⟩, hsc₁⟩ :=
      forward_single_step_rf h hrf hsafe.1 n v
    have hrfQ := reducesRF_preserves_rf h hrf
    obtain ⟨T₂, ⟨hT₂⟩, hsc₂⟩ := ih hrfQ hsafe.2 n v
    obtain ⟨T', ⟨hT'⟩, hsc'⟩ := ReducesStar_equiv_pre hsc₁ ⟨hT₂⟩
    exact ⟨T', ⟨hT₁.trans hT'⟩, trans _ T₂ _ hsc' hsc₂⟩

/-! ## Safe Generic Reductions to RF -/

/-- RF structural congruence embeds into full structural congruence. -/
theorem rfsc_to_sc : (P ≡ᵣ Q) → Nonempty (P ≡ Q) := by
  intro h
  induction h with
  | refl P => exact ⟨.refl P⟩
  | symm P Q _ ih => obtain ⟨h'⟩ := ih; exact ⟨.symm P Q h'⟩
  | trans P Q R _ _ ihPQ ihQR => obtain ⟨h1⟩ := ihPQ; obtain ⟨h2⟩ := ihQR; exact ⟨.trans P Q R h1 h2⟩
  | par_cong P P' Q Q' _ _ ihP ihQ => obtain ⟨h1⟩ := ihP; obtain ⟨h2⟩ := ihQ; exact ⟨.par_cong P P' Q Q' h1 h2⟩
  | par_comm P Q => exact ⟨.par_comm P Q⟩
  | par_assoc P Q R => exact ⟨.par_assoc P Q R⟩
  | par_nil_left P => exact ⟨.par_nil_left P⟩
  | par_nil_right P => exact ⟨.par_nil_right P⟩

/-- Generic π-reductions that stay inside the RF-friendly fragment:
    no `res`, RF structural-congruence wrappers only, and COMM safety data. -/
inductive ReducesSafe : Process → Process → Type where
  | comm (x : Name) (y z : Name) (P : Process)
      (hyz : y ≠ z) (hb : BarendregtFor y z P) :
      ReducesSafe
        (Process.par (Process.input x y P) (Process.output x z))
        (P.substitute y z)
  | par_left (P P' Q : Process) :
      ReducesSafe P P' →
      ReducesSafe (P ||| Q) (P' ||| Q)
  | par_right (P Q Q' : Process) :
      ReducesSafe Q Q' →
      ReducesSafe (P ||| Q) (P ||| Q')
  | struct (P P' Q Q' : Process) :
      StructuralCongruenceRF P P' →
      ReducesSafe P' Q' →
      StructuralCongruenceRF Q' Q →
      ReducesSafe P Q

notation:50 P " ⇝ₛ " Q => ReducesSafe P Q

/-! ### Safe-Trace Cookbook

Use this layer to build compact traces for the forward π→ρ theorem:

1. Build one-step safe reductions with:
   `ReducesSafe.of_comm`, `ReducesSafe.of_par_left`, `ReducesSafe.of_par_right`,
   `ReducesSafe.of_struct`.
2. Lift to multi-step with `MultiStepSafe.single`.
3. Compose traces with `MultiStepSafe.trans`.
4. Convert to RF with `MultiStepSafe.toRF`, then apply the RF-forward theorem.
-/

/-- Replication + communication pattern in the derived ρ layer.

One replication unfold exposes an input; one core COMM (wrapped via `equiv`)
consumes the matching output and keeps the replicated listener.
-/
theorem rep_comm_after_unfold (n q p : Pattern) :
    Nonempty
      ((.collection .hashBag
          [.apply "POutput" [n, q],
           .apply "PReplicate" [.apply "PInput" [n, .lambda none p]]] none) ⇝ᵈ*
          (.collection .hashBag
            [semanticCommSubst p q, .apply "PReplicate" [.apply "PInput" [n, .lambda none p]]] none)) := by
  let inp : Pattern := .apply "PInput" [n, .lambda none p]
  let rep : Pattern := .apply "PReplicate" [inp]
  let src : Pattern := .collection .hashBag [.apply "POutput" [n, q], rep] none
  let mid : Pattern := .collection .hashBag [.apply "POutput" [n, q], .collection .hashBag [inp, rep] none] none
  let tgt : Pattern := .collection .hashBag [semanticCommSubst p q, rep] none
  have h₁ : src ⇝ᵈ* mid := by
    simpa [src, mid, inp, rep] using
      (Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedRepNu.rep_unfold_par_any
        (before := [.apply "POutput" [n, q]]) (after := ([] : List Pattern)) inp)
  have h₂core : mid ⇝ tgt := by
    have hpre : mid ≡ᵨ (.collection .hashBag [.apply "POutput" [n, q], inp, rep] none) := by
      simpa [mid, inp, rep] using
        (par_flatten [.apply "POutput" [n, q]] [inp, rep])
    have hcomm :
        (.collection .hashBag [.apply "POutput" [n, q], inp, rep] none) ⇝
          (.collection .hashBag [semanticCommSubst p q, rep] none) := by
      simpa [inp, rep] using
        (show (.collection .hashBag
            ([.apply "POutput" [n, q], .apply "PInput" [n, .lambda none p]] ++ [rep]) none) ⇝
              (.collection .hashBag ([semanticCommSubst p q] ++ [rep]) none) from
          (Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction.Reduces.comm
            (n := n) (q := q) (p := p) (rest := [rep])))
    exact Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction.Reduces.equiv hpre hcomm (refl _)
  have h₂ : mid ⇝ᵈ* tgt := ReducesDerivedStar.single (.core h₂core)
  exact ⟨ReducesDerivedStar.trans h₁ h₂⟩

/-- Ergonomic constructor for safe COMM steps. -/
def ReducesSafe.of_comm (x : Name) (y z : Name) (P : Process)
    (hyz : y ≠ z) (hb : BarendregtFor y z P) :
    (Process.par (Process.input x y P) (Process.output x z)) ⇝ₛ (P.substitute y z) :=
  ReducesSafe.comm x y z P hyz hb

/-- Ergonomic constructor for safe left parallel context steps. -/
def ReducesSafe.of_par_left (P P' Q : Process) (h : P ⇝ₛ P') :
    (P ||| Q) ⇝ₛ (P' ||| Q) :=
  ReducesSafe.par_left P P' Q h

/-- Ergonomic constructor for safe right parallel context steps. -/
def ReducesSafe.of_par_right (P Q Q' : Process) (h : Q ⇝ₛ Q') :
    (P ||| Q) ⇝ₛ (P ||| Q') :=
  ReducesSafe.par_right P Q Q' h

/-- Ergonomic constructor for safe structural-congruence wrapped steps. -/
def ReducesSafe.of_struct (P P' Q Q' : Process)
    (hsc₁ : P ≡ᵣ P') (hred : P' ⇝ₛ Q') (hsc₂ : Q' ≡ᵣ Q) :
    P ⇝ₛ Q :=
  ReducesSafe.struct P P' Q Q' hsc₁ hred hsc₂

/-- Common trace pattern: one COMM step under a left parallel context. -/
def ReducesSafe.comm_par_left (x y z : Name) (P Q : Process)
    (hyz : y ≠ z) (hb : BarendregtFor y z P) :
    ((Process.par (Process.input x y P) (Process.output x z)) ||| Q) ⇝ₛ
      ((P.substitute y z) ||| Q) :=
  ReducesSafe.of_par_left _ _ _ (ReducesSafe.of_comm x y z P hyz hb)

/-- Common trace pattern: one COMM step under a right parallel context. -/
def ReducesSafe.comm_par_right (x y z : Name) (P Q : Process)
    (hyz : y ≠ z) (hb : BarendregtFor y z P) :
    (Q ||| (Process.par (Process.input x y P) (Process.output x z))) ⇝ₛ
      (Q ||| (P.substitute y z)) :=
  ReducesSafe.of_par_right _ _ _ (ReducesSafe.of_comm x y z P hyz hb)

/-- A safe generic step converts to an RF step, carrying `CommSafe` evidence. -/
theorem ReducesSafe.toRF : (h : P ⇝ₛ Q) → ∃ hrf : P ⇝ᵣ Q, CommSafe hrf := by
  intro h
  induction h with
  | comm x y z R hyz hb => exact ⟨.comm x y z R, ⟨hyz, hb⟩⟩
  | par_left P P' Q _ ih => obtain ⟨hRF, hSafe⟩ := ih; exact ⟨.par_left P P' Q hRF, hSafe⟩
  | par_right P Q Q' _ ih => obtain ⟨hRF, hSafe⟩ := ih; exact ⟨.par_right P Q Q' hRF, hSafe⟩
  | struct P P' Q Q' hsc₁ _ hsc₂ ih => obtain ⟨hRF, hSafe⟩ := ih; exact ⟨.struct P P' Q Q' hsc₁ hRF hsc₂, hSafe⟩

/-- A safe generic step is also a standard π-step. -/
theorem ReducesSafe.toReduces : (h : P ⇝ₛ Q) → Nonempty (P ⇝ Q) := by
  intro h
  induction h with
  | comm x y z R _ _ => exact ⟨.comm x y z R⟩
  | par_left P P' Q _ ih => obtain ⟨ih'⟩ := ih; exact ⟨.par_left P P' Q ih'⟩
  | par_right P Q Q' _ ih => obtain ⟨ih'⟩ := ih; exact ⟨.par_right P Q Q' ih'⟩
  | struct P P' Q Q' hsc₁ _ hsc₂ ih =>
      obtain ⟨h1⟩ := rfsc_to_sc hsc₁; obtain ⟨ih'⟩ := ih; obtain ⟨h2⟩ := rfsc_to_sc hsc₂
      exact ⟨.struct P P' Q Q' h1 ih' h2⟩

/-- Multi-step closure of safe generic reductions. -/
inductive MultiStepSafe : Process → Process → Type where
  | refl (P : Process) : MultiStepSafe P P
  | step {P Q R : Process} : ReducesSafe P Q → MultiStepSafe Q R → MultiStepSafe P R

notation:50 P " ⇝ₛ* " Q => MultiStepSafe P Q

/-- Single safe step embeds into safe multi-step. -/
def MultiStepSafe.single {P Q : Process} (h : P ⇝ₛ Q) : P ⇝ₛ* Q :=
  MultiStepSafe.step h (MultiStepSafe.refl Q)

/-- Transitivity for safe multi-step reduction. -/
noncomputable def MultiStepSafe.trans {P Q R : Process} :
    (P ⇝ₛ* Q) → (Q ⇝ₛ* R) → (P ⇝ₛ* R) := fun hPQ hQR => by
  induction hPQ with
  | refl _ => exact hQR
  | step hPX _ ih => exact .step hPX (ih hQR)

/-- Common repeated-left-context chain:
    perform one COMM redex reduction inside two nested left parallel contexts. -/
def MultiStepSafe.of_comm_par_left_chain
    (x y z : Name) (P Q R : Process)
    (hyz : y ≠ z) (hb : BarendregtFor y z P) :
    (((Process.par (Process.input x y P) (Process.output x z)) ||| Q) ||| R) ⇝ₛ*
      (((P.substitute y z) ||| Q) ||| R) :=
  MultiStepSafe.single
    (ReducesSafe.of_par_left _ _ _ (ReducesSafe.comm_par_left x y z P Q hyz hb))

/-- A safe generic multi-step converts to an RF multi-step with safety proof. -/
theorem MultiStepSafe.toRF : (h : P ⇝ₛ* Q) → ∃ hrf : MultiStepRF P Q, MultiCommSafe hrf := by
  intro h
  induction h with
  | refl P => exact ⟨.refl P, trivial⟩
  | step hstep _ ih =>
      obtain ⟨hRF, hSafe⟩ := ReducesSafe.toRF hstep
      obtain ⟨restRF, restSafe⟩ := ih
      exact ⟨.step hRF restRF, ⟨hSafe, restSafe⟩⟩

/-- A safe generic multi-step is also a standard π multi-step. -/
theorem MultiStepSafe.toMultiStep : (h : P ⇝ₛ* Q) → Nonempty (P ⇝* Q) := by
  intro h
  induction h with
  | refl P => exact ⟨.refl P⟩
  | @step P Q R hstep _ ih =>
      obtain ⟨hstep'⟩ := ReducesSafe.toReduces hstep
      obtain ⟨ih'⟩ := ih
      exact ⟨.step P Q R hstep' ih'⟩

end Mettapedia.Languages.ProcessCalculi.PiCalculus.ForwardSimulation
