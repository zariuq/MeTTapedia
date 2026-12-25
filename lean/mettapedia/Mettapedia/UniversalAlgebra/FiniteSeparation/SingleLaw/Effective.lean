module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BoundedChecking
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Coding
public import Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Undecidable

/-!
# The undecidable law: enumeration and bounds

For the law `undecidableLaw` and its pairs of terms `(lawInputTerm e, lawAcceptTerm)`:

* `lawTermPair_primrec`: the pair is primitive recursive in `e`.
* `undecidableLaw_query_pairs_not_computable`: finite separation of arbitrary pairs of terms is not
  computable.
* `undecidableLaw_effective`: finite separation is recursively enumerable on the pairs, its
  complement is not, no computable system of certificates is complete for the complement, and no
  computable function bounds the size of a least separating model.
* `undecidableLaw_free_not_resFin`: the free algebra on one generator is not residually finite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Effective

open Magma.Coding FixedRewriteSystem Turing.ToPartrec Encodings.BinaryWithConstants Magma
open Encodings.BoundedChecking Magma.EffectiveConsequences Magma.Tables Magma.Variables
open SingleLaw.DefinableRetractOneBasing SingleLaw.Undecidable

/-! ## 1. The pairs of terms are primitive recursive, and finite separation of pairs is not computable -/

/-- Numeral `suc^e(z)` translated via `tag1`. -/
def numT1 : ℕ → MagmaTerm
  | 0 => tag1 .z
  | e + 1 => .ap (tag1 .suc) (numT1 e)

theorem numT1_eq : ∀ e : ℕ, trG1 (enc (enNum e)) = numT1 e
  | 0 => by simp [enNum, enc, trG1, numT1]
  | e + 1 => by
      simp only [enNum, enc, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
      simp only [trG1, numT1]
      rw [← numT1_eq e]
      rfl

theorem numT1_primrec : Primrec numT1 := by
  have h : numT1 = fun e => (MagmaTerm.ap (tag1 .suc))^[e] (tag1 .z) := by
    funext e
    induction e with
    | zero => rfl
    | succ e ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  rw [h]
  exact Primrec.nat_iterate Primrec.id (Primrec.const (tag1 .z))
    (primrec_term_ap.comp (Primrec.const (tag1 .suc)) Primrec.snd)

/-- The context of the numeral term in `lawInputTerm e`. -/
noncomputable def wrapLawInput (numTerm : MagmaTerm) : MagmaTerm :=
  andT guardT (obsT (.ap (.ap (.ap (.ap (tag1 .N) (trG1 (enc (enCode cU))))
    (trG1 (enc (enCont .halt)))) (.ap (.ap (tag1 .cons) numTerm) (tag1 .nil)))
    (trG1 (enc hnilT))))

theorem lawInputTerm_eq_wrap (e : ℕ) : lawInputTerm e = wrapLawInput (numT1 e) := by
  rw [lawInputTerm, enc_input]
  simp only [trG1, wrapLawInput, numT1_eq]

theorem primrec_rT : Primrec rT :=
  primrec_term_ap.comp (primrec_term_ap.comp Primrec.id Primrec.id)
    (primrec_term_ap.comp Primrec.id Primrec.id)

theorem primrec_obsT : Primrec obsT :=
  primrec_rT.comp (primrec_term_ap.comp (Primrec.const tagNb) Primrec.id)

theorem primrec_shT : Primrec₂ shT :=
  primrec_rT.comp (primrec_term_ap.comp Primrec.fst Primrec.snd)

theorem primrec_notT : Primrec notT :=
  primrec_shT.comp Primrec.id Primrec.id

theorem primrec_andT : Primrec₂ andT :=
  primrec_notT.comp (primrec_shT.comp Primrec.fst Primrec.snd)

/-- `e ↦ (lawInputTerm e, lawAcceptTerm)` is primitive recursive. -/
theorem lawTermPair_primrec : Primrec (fun e : ℕ => (lawInputTerm e, lawAcceptTerm)) := by
  have h1 : Primrec lawInputTerm := by
    have heq : lawInputTerm = fun e => wrapLawInput (numT1 e) := funext lawInputTerm_eq_wrap
    rw [heq]
    have hwrap : Primrec wrapLawInput := by
      unfold wrapLawInput
      exact primrec_andT.comp (Primrec.const guardT)
        (primrec_obsT.comp
          (primrec_term_ap.comp
            (primrec_term_ap.comp
              (Primrec.const (MagmaTerm.ap (MagmaTerm.ap (tag1 .N) (trG1 (enc (enCode cU)))) (trG1 (enc (enCont .halt)))))
              (primrec_term_ap.comp (primrec_term_ap.comp (Primrec.const (tag1 .cons)) Primrec.id)
                (Primrec.const (tag1 .nil))))
            (Primrec.const (trG1 (enc hnilT)))))
    exact hwrap.comp numT1_primrec
  exact h1.pair (Primrec.const lawAcceptTerm)

/-- The set of pairs of terms that finite models of the law separate is not computable. -/
theorem undecidableLaw_query_pairs_not_computable :
    ¬ ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM [undecidableLaw] p.1 p.2) := by
  rintro ⟨hdec, hcomp⟩
  exact undecidableLaw_finSep_not_computable ⟨fun e => hdec (lawInputTerm e, lawAcceptTerm), hcomp.comp lawTermPair_primrec.to_comp⟩

/-! ## 2. Checking all models of a given size is primitive recursive -/

/-- Strict upper bound on all variable indices appearing in `undecidableLaw`. -/
def lawVariableBound : ℕ := max (maxVar undecidableLaw.1) (maxVar undecidableLaw.2)

/-- All assignments of length `lawVariableBound` over `0 .. N - 1`. -/
def lawAssignments (N : ℕ) : List (List ℕ) := allOver (List.range N) lawVariableBound

private theorem occurs_lt_maxVar : ∀ (t : MagmaTerm) (i : ℕ), t.occurs i = true → i < maxVar t
  | .var n, i, h => by
      have : n = i := by simpa [MagmaTerm.occurs] using h
      subst this; exact Nat.lt_succ_self n
  | .ap a b, i, h => by
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Nat.lt_of_lt_of_le (occurs_lt_maxVar a i h) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (occurs_lt_maxVar b i h) (Nat.le_max_right _ _)

private theorem asgOf_law_getD {n : ℕ} {γl : List ℕ} (h : γl ∈ lawAssignments (n + 1)) (i : ℕ) :
    γl.getD i 0 = (asgOf n γl i).val := by
  simp only [asgOf]
  symm
  apply Nat.mod_eq_of_lt
  obtain ⟨-, hents⟩ := (mem_allOver _ _ _).mp h
  by_cases hi : i < γl.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.mem_range.mp (hents _ (List.getElem_mem hi))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

def lawAssignmentList {N : ℕ} (γ : ℕ → Fin N) : List ℕ :=
  List.ofFn fun i : Fin lawVariableBound => (γ i).val

private theorem lawAssignmentList_mem {N : ℕ} (γ : ℕ → Fin N) : lawAssignmentList γ ∈ lawAssignments N := by
  refine (mem_allOver _ _ _).mpr ⟨by simp [lawAssignmentList], ?_⟩
  intro a ha
  simp only [lawAssignmentList, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact List.mem_range.mpr (γ i).2

private theorem lawAssignmentList_getD {N : ℕ} (γ : ℕ → Fin N) (i : ℕ) (hi : i < lawVariableBound) :
    (lawAssignmentList γ).getD i 0 = (γ i).val := by
  simp only [lawAssignmentList]
  rw [Magma.Tables.getD_ofFn _ _ _ hi]

private theorem modelsLaw_iff {n : ℕ} (op : Fin (n + 1) → Fin (n + 1) → Fin (n + 1))
    (T : List (List ℕ)) (hT : ∀ i j : Fin (n + 1), (T.getD i []).getD j 0 = (op i j).val) :
    MModels op [undecidableLaw] ↔ (lawAssignments (n + 1)).all (fun γl => allPairs T γl [undecidableLaw]) = true := by
  simp only [List.all_eq_true, allPairs, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
  constructor
  · intro hM γl hγl
    have key := hM undecidableLaw (List.mem_singleton.mpr rfl) (asgOf n γl)
    rw [evalT_eq op T hT (asgOf n γl) γl undecidableLaw.1 (fun i _ => asgOf_law_getD hγl i),
        evalT_eq op T hT (asgOf n γl) γl undecidableLaw.2 (fun i _ => asgOf_law_getD hγl i), key]
  · intro h r hr γ
    simp only [List.mem_singleton] at hr
    subst hr
    have key := h (lawAssignmentList γ) (lawAssignmentList_mem γ)
    have h1 : ∀ i, undecidableLaw.1.occurs i = true → (lawAssignmentList γ).getD i 0 = (γ i).val := fun i hi =>
      lawAssignmentList_getD γ i (Nat.lt_of_lt_of_le (occurs_lt_maxVar undecidableLaw.1 i hi) (Nat.le_max_left _ _))
    have h2 : ∀ i, undecidableLaw.2.occurs i = true → (lawAssignmentList γ).getD i 0 = (γ i).val := fun i hi =>
      lawAssignmentList_getD γ i (Nat.lt_of_lt_of_le (occurs_lt_maxVar undecidableLaw.2 i hi) (Nat.le_max_right _ _))
    rw [evalT_eq op T hT γ _ undecidableLaw.1 h1, evalT_eq op T hT γ _ undecidableLaw.2 h2] at key
    exact Fin.ext key

/-- Context with variable `1` for the numeral inside `lawInputTerm e`. -/
noncomputable def lawInputContext : MagmaTerm := wrapLawInput (.var 1)

theorem lawInputTerm_eval_ctx {M : Type} (op : M → M → M) (γ : ℕ → M) (e : ℕ) :
    (lawInputTerm e).eval op γ =
      lawInputContext.eval op (fun i => if i = 1 then (numT1 e).eval op γ else γ i) := by
  let δ : ℕ → M := fun i => if i = 1 then (numT1 e).eval op γ else γ i
  have h0 : δ 0 = γ 0 := rfl
  rw [lawInputTerm_eq_wrap, lawInputContext, wrapLawInput, wrapLawInput]
  simp only [eval_andT, obsT, eval_rT, MagmaTerm.eval]
  rw [guardT_eval_congr op h0, tagNb_eval_congr op h0,
      tag1_eval_congr op h0, tag1_eval_congr op h0, tag1_eval_congr op h0,
      trG1_eval_congr op h0, trG1_eval_congr op h0, trG1_eval_congr op h0]
  simp

theorem numT1_eval {M : Type} (op : M → M → M) (γ : ℕ → M) :
    ∀ e, (numT1 e).eval op γ = (fun v => op ((tag1 .suc).eval op γ) v)^[e] ((tag1 .z).eval op γ)
  | 0 => rfl
  | e + 1 => by rw [Function.iterate_succ_apply', ← numT1_eval op γ e]; rfl

def numVal1 (T : List (List ℕ)) (c e : ℕ) : ℕ :=
  (fun v => (T.getD (evalT T [c] (tag1 .suc)) []).getD v 0)^[e] (evalT T [c] (tag1 .z))

noncomputable def lawInputValue (T : List (List ℕ)) (c e : ℕ) : ℕ :=
  evalT T [c, numVal1 T c e] lawInputContext

private theorem qOneCtx_occurs (i : ℕ) (h : lawInputContext.occurs i = true) : i = 0 ∨ i = 1 := by
  by_contra hne
  have h0 : i ≠ 0 := fun h0 => hne (Or.inl h0)
  have h1 : i ≠ 1 := fun h1 => hne (Or.inr h1)
  have hf : lawInputContext.occurs i = false := by
    simp [lawInputContext, wrapLawInput, occurs_andT, guardT_occurs i h0, obsT, tagNb, occurs_rT,
      MagmaTerm.occurs, comb1_occurs i h0, tag1_occurs _ i h0, trG1_occurs i h0, Ne.symm h1]
  rw [hf] at h
  exact Bool.false_ne_true h

private theorem lawInputValue_eq {N : ℕ} (op : Fin N → Fin N → Fin N) (T : List (List ℕ))
    (hT : ∀ i j : Fin N, (T.getD i []).getD j 0 = (op i j).val) (c : Fin N) (e : ℕ) :
    lawInputValue T c e = ((lawInputTerm e).eval op (fun _ => c)).val := by
  have htag0 : ∀ s i, (tag1 s).occurs i = true → i = 0 := fun s i hi => by
    by_contra h0; rw [tag1_occurs s i h0] at hi; exact Bool.false_ne_true hi
  have hz : evalT T [c] (tag1 .z) = ((tag1 .z).eval op (fun _ => c)).val :=
    evalT_eq op T hT _ [c] _ (fun i hi => by rw [htag0 _ _ hi]; rfl)
  have hs : evalT T [c] (tag1 .suc) = ((tag1 .suc).eval op (fun _ => c)).val :=
    evalT_eq op T hT _ [c] _ (fun i hi => by rw [htag0 _ _ hi]; rfl)
  have hnum : ∀ k, (fun v => (T.getD (evalT T [c] (tag1 .suc)) []).getD v 0)^[k]
      (evalT T [c] (tag1 .z)) = ((numT1 k).eval op (fun _ => c)).val := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hs, numT1_eval op _ (k + 1),
            Function.iterate_succ_apply', ← numT1_eval]
        exact hT _ _
  rw [lawInputTerm_eval_ctx, lawInputValue, numVal1, hnum]
  apply evalT_eq op T hT
  intro i hi
  rcases qOneCtx_occurs i hi with rfl | rfl <;> rfl

private theorem lawAcceptTerm_eq {N : ℕ} (op : Fin N → Fin N → Fin N) (T : List (List ℕ))
    (hT : ∀ i j : Fin N, (T.getD i []).getD j 0 = (op i j).val) (c : Fin N) :
    evalT T [c] lawAcceptTerm = (lawAcceptTerm.eval op (fun _ => c)).val :=
  evalT_eq op T hT _ [c] _ (fun i hi => by
    have h0 : i = 0 := by
      by_contra hne
      rw [(undecidableLaw_terms_one_var 0 i hne).2] at hi
      exact Bool.false_ne_true hi
    rw [h0]; rfl)

/-- Checks all tables of a given size for a model of the law that separates the pair of `e`. -/
noncomputable def checkLaw (p : ℕ × ℕ) : Bool :=
  (tablesN (p.2 + 1)).any fun T =>
    (lawAssignments (p.2 + 1)).all (fun γl => allPairs T γl [undecidableLaw]) &&
      (List.range (p.2 + 1)).any fun c => !(lawInputValue T c p.1 == evalT T [c] lawAcceptTerm)

theorem checkLaw_iff (e n : ℕ) : checkLaw (e, n) = true ↔ FinSepWithin [undecidableLaw] (lawInputTerm e) lawAcceptTerm n := by
  simp only [checkLaw, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    List.mem_range]
  constructor
  · rintro ⟨T, hT, hall, c, hc, hne⟩
    let op := opOf n T
    have hlook := opOf_lookup hT
    refine ⟨op, (modelsLaw_iff op T hlook).mpr hall, fun _ => ⟨c, hc⟩, ?_⟩
    intro heq
    apply hne
    rw [lawInputValue_eq op T hlook ⟨c, hc⟩ e, lawAcceptTerm_eq op T hlook ⟨c, hc⟩, heq]
  · rintro ⟨op, hM, γ, hne⟩
    refine ⟨tableList op, tableList_mem op, (modelsLaw_iff op _ (tableList_lookup op)).mp hM,
      γ 0, (γ 0).2, ?_⟩
    intro heq
    apply hne
    have hd1 : (lawInputTerm e).eval op γ = (lawInputTerm e).eval op (fun _ => γ 0) := by
      simp only [lawInputTerm, eval_andT, obsT, eval_rT, MagmaTerm.eval]
      rw [guardT_eval_congr op (γ := γ) (γ' := fun _ => γ 0) rfl,
          tagNb_eval_congr op (γ := γ) (γ' := fun _ => γ 0) rfl,
          trG1_eval_congr op (γ := γ) (γ' := fun _ => γ 0) rfl]
    have hd2 : lawAcceptTerm.eval op γ = lawAcceptTerm.eval op (fun _ => γ 0) := by
      simp only [lawAcceptTerm, eval_andT, obsT, eval_rT, MagmaTerm.eval]
      rw [guardT_eval_congr op (γ := γ) (γ' := fun _ => γ 0) rfl,
          tagNb_eval_congr op (γ := γ) (γ' := fun _ => γ 0) rfl,
          trG1_eval_congr op (γ := γ) (γ' := fun _ => γ 0) rfl]
    rw [hd1, hd2]
    apply Fin.ext
    rw [← lawInputValue_eq op _ (tableList_lookup op), ← lawAcceptTerm_eq op _ (tableList_lookup op)]
    exact heq

theorem checkLaw_primrec : Primrec checkLaw := by
  have hN : Primrec (fun p : ℕ × ℕ => p.2 + 1) := Primrec.succ.comp Primrec.snd
  have hrows : Primrec (fun N : ℕ => rowsN N) :=
    allOver_primrec.comp Primrec.list_range Primrec.id
  have htables : Primrec (fun p : ℕ × ℕ => tablesN (p.2 + 1)) :=
    allOver_primrec.comp (hrows.comp hN) hN
  have hassigns : Primrec (fun p : ℕ × ℕ => lawAssignments (p.2 + 1)) :=
    allOver_primrec.comp (Primrec.list_range.comp hN) (Primrec.const lawVariableBound)
  have hlaws : Primrec₂ (fun (p : ℕ × ℕ) (T : List (List ℕ)) =>
      (lawAssignments (p.2 + 1)).all (fun γl => allPairs T γl [undecidableLaw])) :=
    Primrec.list_all (hassigns.comp Primrec.fst)
      ((allPairs_primrec [undecidableLaw]).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hval : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => numVal1 x.1.2 x.2 x.1.1.1) := by
    have hT : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hc1 : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => [x.2]) :=
      Primrec.list_cons.comp Primrec.snd (Primrec.const [])
    have hsuc : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => evalT x.1.2 [x.2] (tag1 .suc)) :=
      (evalT_primrec _).comp (Primrec.pair hT hc1)
    have hzer : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => evalT x.1.2 [x.2] (tag1 .z)) :=
      (evalT_primrec _).comp (Primrec.pair hT hc1)
    exact Primrec.nat_iterate (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hzer
      ((Primrec.list_getD 0).comp ((Primrec.list_getD []).comp (hT.comp Primrec.fst)
        (hsuc.comp Primrec.fst)) Primrec.snd)
  have hq : Primrec₂ (fun (pT : (ℕ × ℕ) × List (List ℕ)) (c : ℕ) =>
      !(lawInputValue pT.2 c pT.1.1 == evalT pT.2 [c] lawAcceptTerm)) := by
    have hT : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hin : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => lawInputValue x.1.2 x.2 x.1.1.1) :=
      (evalT_primrec lawInputContext).comp (Primrec.pair hT
        (Primrec.list_cons.comp Primrec.snd (Primrec.list_cons.comp hval (Primrec.const []))))
    have hacc : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => evalT x.1.2 [x.2] lawAcceptTerm) :=
      (evalT_primrec lawAcceptTerm).comp (Primrec.pair hT (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
    exact Primrec.not.comp (Primrec.beq.comp hin hacc)
  have hinner : Primrec₂ (fun (p : ℕ × ℕ) (T : List (List ℕ)) =>
      (lawAssignments (p.2 + 1)).all (fun γl => allPairs T γl [undecidableLaw]) &&
        (List.range (p.2 + 1)).any fun c => !(lawInputValue T c p.1 == evalT T [c] lawAcceptTerm)) :=
    Primrec.and.comp hlaws (Primrec.list_any (Primrec.list_range.comp (hN.comp Primrec.fst)) hq)
  exact Primrec.list_any htables hinner

theorem undecidableLaw_boundedCheck_computable :
    ComputablePred (fun p : ℕ × ℕ => FinSepWithin [undecidableLaw] (lawInputTerm p.1) lawAcceptTerm p.2) := by
  refine ⟨fun p => decidable_of_iff (checkLaw p = true) (checkLaw_iff p.1 p.2), ?_⟩
  refine checkLaw_primrec.to_comp.of_eq fun p => ?_
  cases h : checkLaw p
  · symm
    apply @decide_eq_false _ (decidable_of_iff (checkLaw p = true) (checkLaw_iff p.1 p.2))
    intro hp
    have := (checkLaw_iff p.1 p.2).mpr hp
    rw [h] at this; exact Bool.false_ne_true this
  · symm
    exact @decide_eq_true _ (decidable_of_iff (checkLaw p = true) (checkLaw_iff p.1 p.2))
      ((checkLaw_iff p.1 p.2).mp h)

/-- For `undecidableLaw` and its pairs of terms:
1. finite separation is recursively enumerable;
2. its complement is not;
3. no computable system of certificates is complete for the complement;
4. no computable function bounds the size of a least separating model. -/
theorem undecidableLaw_effective :
    REPred (fun e => FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm) ∧
    ¬ REPred (fun e => ¬ FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm) ∧
    ¬ (∃ C : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => C p.1 p.2) ∧
        ∀ e, (¬ FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm) ↔ ∃ c, C e c) ∧
    ¬ (∃ b : ℕ → ℕ, Computable b ∧
        ∀ e, FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm → FinSepWithin [undecidableLaw] (lawInputTerm e) lawAcceptTerm (b e)) := by
  have hiff : (fun e => FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm) =
      (fun e => ∃ n, FinSepWithin [undecidableLaw] (lawInputTerm e) lawAcceptTerm n) :=
    funext fun e => propext (finSepM_iff_within [undecidableLaw] _ _)
  have hnot : ¬ ComputablePred (fun e => ∃ n, FinSepWithin [undecidableLaw] (lawInputTerm e) lawAcceptTerm n) := by
    rw [← hiff]; exact undecidableLaw_finSep_not_computable
  have hB : ComputablePred (fun p : ℕ × ℕ => FinSepWithin [undecidableLaw] (lawInputTerm p.1) lawAcceptTerm p.2) :=
    undecidableLaw_boundedCheck_computable
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hiff]; exact re_of_exists hB
  · have h := compl_not_re hB hnot
    intro hc; apply h
    have heq : (fun e => ¬ FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm) =
        (fun e => ¬ ∃ n, FinSepWithin [undecidableLaw] (lawInputTerm e) lawAcceptTerm n) :=
      funext fun e => by rw [finSepM_iff_within]
    rwa [heq] at hc
  · rintro ⟨C, hC, hCiff⟩
    exact no_complete_negative_system hB hnot ⟨C, hC, fun e => by rw [← finSepM_iff_within]; exact hCiff e⟩
  · rintro ⟨b, hb, hbound⟩
    exact no_computable_bound hB hnot
      ⟨b, hb, fun e he => hbound e ((finSepM_iff_within [undecidableLaw] _ _).mpr he)⟩

/-! ## 3. The free algebra on one generator -/

/-- Every accepting input `0 ∈ U e` gives a pair in one variable that is neither derivable from the
law nor separated by a finite model. So the free algebra on one generator is not residually finite.
-/
theorem undecidableLaw_free_not_resFin (e : ℕ) (h0 : 0 ∈ U e) :
    ¬ Derives [undecidableLaw] (lawInputTerm e) lawAcceptTerm ∧ ¬ FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm :=
  ⟨undecidableLaw_always_separated e, undecidableLaw_not_finSep_of_accept h0⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Effective
