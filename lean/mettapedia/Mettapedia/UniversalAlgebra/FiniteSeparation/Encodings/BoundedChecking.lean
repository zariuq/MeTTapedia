module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryConstantFree
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.EffectiveConsequences
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Tables

/-!
# The constant-free family: checking all tables of a given size

For the 19 laws `E` of `Encodings.BinaryConstantFree` and their pairs of terms, "some model with
`n + 1` elements separates the pair of `e`" is a primitive recursive predicate of `(e, n)`
(`check_iff`, `check_primrec`). With `Magma.EffectiveConsequences` this gives
`constantFree_effective`: finite separation of the family is recursively enumerable, its complement
is not, and no computable function bounds the size of a least separating model.

The first term depends on `e` only through the numeral `suc^e(z)`: it is a fixed context with one
hole (`qCtx`, variable 1) filled by that numeral, whose value is an iteration of the successor tag
(`numVal`). The laws use the variables below 9, so assignments are lists of 9 entries (`assignsN`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BoundedChecking

open Magma.Tables Magma Encodings.BinaryConstantFree Magma.EffectiveConsequences
open Encodings.BinaryWithConstants FixedRewriteSystem

/-! ## 1. Tables and assignments -/

def assignsN (N : ℕ) : List (List ℕ) := allOver (List.range N) 9

theorem asgOf_getD {n : ℕ} {γl : List ℕ} (h : γl ∈ assignsN (n + 1)) (i : ℕ) :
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

def asgList {N : ℕ} (γ : ℕ → Fin N) : List ℕ := List.ofFn fun i : Fin 9 => (γ i).val

theorem asgList_mem {N : ℕ} (γ : ℕ → Fin N) : asgList γ ∈ assignsN N := by
  refine (mem_allOver _ _ _).mpr ⟨by simp [asgList], ?_⟩
  intro a ha
  simp only [asgList, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact List.mem_range.mpr (γ i).2

theorem asgList_getD {N : ℕ} (γ : ℕ → Fin N) (i : ℕ) (hi : i < 9) :
    (asgList γ).getD i 0 = (γ i).val := by
  simp only [asgList]
  rw [getD_ofFn _ _ _ hi]

/-! ## 2. The laws -/

theorem E_vars : ∀ r ∈ E, ∀ i, 9 ≤ i → r.1.occurs i = false ∧ r.2.occurs i = false :=
  constfree_fixed_system.2.1

theorem models_iff {n : ℕ} (op : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)) (T : List (List ℕ))
    (hT : ∀ i j : Fin (n + 1), (T.getD i []).getD j 0 = (op i j).val) :
    MModels op E ↔ (assignsN (n + 1)).all (fun γl => allPairs T γl E) = true := by
  simp only [List.all_eq_true, allPairs, beq_iff_eq]
  constructor
  · intro hM γl hγl r hr
    have key := hM r hr (asgOf n γl)
    rw [evalT_eq op T hT (asgOf n γl) γl r.1 (fun i _ => asgOf_getD hγl i),
      evalT_eq op T hT (asgOf n γl) γl r.2 (fun i _ => asgOf_getD hγl i), key]
  · intro h r hr γ
    have key := h (asgList γ) (asgList_mem γ) r hr
    have hocc : ∀ t : MagmaTerm, (∀ i, 9 ≤ i → t.occurs i = false) →
        ∀ i, t.occurs i = true → (asgList γ).getD i 0 = (γ i).val := by
      intro t ht i hi
      apply asgList_getD
      by_contra hc
      rw [ht i (by omega)] at hi
      exact Bool.false_ne_true hi
    rw [evalT_eq op T hT γ _ r.1 (hocc _ fun i hi => (E_vars r hr i hi).1),
      evalT_eq op T hT γ _ r.2 (hocc _ fun i hi => (E_vars r hr i hi).2)] at key
    exact Fin.ext key

/-! ## 3. The queries -/

/-- The numeral `suc^e(z)`, translated. -/
def numT : ℕ → MagmaTerm
  | 0 => tag .z
  | e + 1 => .ap (tag .suc) (numT e)

theorem numT_eq : ∀ e : ℕ, trG (enc (enNum e)) = numT e
  | 0 => by simp [enNum, enc, trG, numT]
  | e + 1 => by
      simp only [enNum, enc, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
      simp only [trG, numT]
      rw [← numT_eq e]
      rfl

/-- The input term with a hole (variable 1) for the numeral. -/
noncomputable def qCtx : MagmaTerm :=
  .ap (.ap (.ap (.ap (tag .N) (trG (enc (enCode cU)))) (trG (enc (enCont .halt))))
    (.ap (.ap (tag .cons) (.var 1)) (tag .nil))) (trG (enc hnilT))

theorem enc_input (C : T) (e : ℕ) : enc (inputT C e) =
    .ap (.ap (.ap (.ap (.k .N) (enc C)) (enc (enCont .halt)))
      (.ap (.ap (.k .cons) (enc (enNum e))) (.k .nil))) (enc hnilT) := by
  simp [inputT, enc, enList, List.ofFn_succ]

theorem qIn_eval {M : Type} (op : M → M → M) (γ : ℕ → M) (e : ℕ) :
    (qIn e).eval op γ =
      qCtx.eval op (fun i => if i = 1 then (numT e).eval op γ else γ i) := by
  have e1 : ∀ s, (tag s).eval op (fun i => if i = 1 then (numT e).eval op γ else γ i) =
      (tag s).eval op γ := fun s =>
    tag_eval_congr op (γ := fun i => if i = 1 then (numT e).eval op γ else γ i) (γ' := γ) rfl s
  have e2 : ∀ t, (trG t).eval op (fun i => if i = 1 then (numT e).eval op γ else γ i) =
      (trG t).eval op γ := fun t =>
    trG_eval_congr op (γ := fun i => if i = 1 then (numT e).eval op γ else γ i) (γ' := γ) rfl t
  rw [qIn, enc_input]
  simp only [trG, qCtx, MagmaTerm.eval, numT_eq, e1, e2]
  simp

theorem numT_eval {M : Type} (op : M → M → M) (γ : ℕ → M) :
    ∀ e, (numT e).eval op γ = (fun v => op ((tag .suc).eval op γ) v)^[e] ((tag .z).eval op γ)
  | 0 => rfl
  | e + 1 => by
      rw [Function.iterate_succ_apply', ← numT_eval op γ e]
      rfl

def numVal (T : List (List ℕ)) (c e : ℕ) : ℕ :=
  (fun v => (T.getD (evalT T [c] (tag .suc)) []).getD v 0)^[e] (evalT T [c] (tag .z))

noncomputable def qInVal (T : List (List ℕ)) (c e : ℕ) : ℕ := evalT T [c, numVal T c e] qCtx

theorem tag_occurs0 (s : MSym) (i : ℕ) (h : (tag s).occurs i = true) : i = 0 := by
  by_contra hi
  rw [tag_occurs s i hi] at h
  exact Bool.false_ne_true h

theorem trG_occurs0 (t : BT) (i : ℕ) (h : (trG t).occurs i = true) : i = 0 := by
  by_contra hi
  rw [trG_occurs i hi t] at h
  exact Bool.false_ne_true h

theorem qCtx_occurs (i : ℕ) (h : qCtx.occurs i = true) : i = 0 ∨ i = 1 := by
  simp only [qCtx, MagmaTerm.occurs, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((h | h) | h) | ((h | h) | h)) | h)
  · exact Or.inl (tag_occurs0 _ _ h)
  · exact Or.inl (trG_occurs0 _ _ h)
  · exact Or.inl (trG_occurs0 _ _ h)
  · exact Or.inl (tag_occurs0 _ _ h)
  · exact Or.inr h.symm
  · exact Or.inl (tag_occurs0 _ _ h)
  · exact Or.inl (trG_occurs0 _ _ h)

theorem qInVal_eq {N : ℕ} (op : Fin N → Fin N → Fin N) (T : List (List ℕ))
    (hT : ∀ i j : Fin N, (T.getD i []).getD j 0 = (op i j).val) (c : Fin N) (e : ℕ) :
    qInVal T c e = ((qIn e).eval op (fun _ => c)).val := by
  have hz : evalT T [c] (tag .z) = ((tag .z).eval op (fun _ => c)).val :=
    evalT_eq op T hT _ [c] _ (fun i hi => by rw [tag_occurs0 _ _ hi]; rfl)
  have hs : evalT T [c] (tag .suc) = ((tag .suc).eval op (fun _ => c)).val :=
    evalT_eq op T hT _ [c] _ (fun i hi => by rw [tag_occurs0 _ _ hi]; rfl)
  have hnum : ∀ k, (fun v => (T.getD (evalT T [c] (tag .suc)) []).getD v 0)^[k]
      (evalT T [c] (tag .z)) = ((numT k).eval op (fun _ => c)).val := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hs, numT_eval op _ (k + 1),
          Function.iterate_succ_apply', ← numT_eval]
        exact hT _ _
  rw [qIn_eval, qInVal, numVal, hnum]
  apply evalT_eq op T hT
  intro i hi
  rcases qCtx_occurs i hi with rfl | rfl <;> rfl

theorem qAcc_eq {N : ℕ} (op : Fin N → Fin N → Fin N) (T : List (List ℕ))
    (hT : ∀ i j : Fin N, (T.getD i []).getD j 0 = (op i j).val) (c : Fin N) :
    evalT T [c] qAcc = (qAcc.eval op (fun _ => c)).val :=
  evalT_eq op T hT _ [c] _ (fun i hi => by rw [trG_occurs0 _ _ hi]; rfl)

/-! ## 4. The check -/

noncomputable def check (p : ℕ × ℕ) : Bool :=
  (tablesN (p.2 + 1)).any fun T =>
    (assignsN (p.2 + 1)).all (fun γl => allPairs T γl E) &&
      (List.range (p.2 + 1)).any fun c => !(qInVal T c p.1 == evalT T [c] qAcc)

theorem query_dep {N : ℕ} (op : Fin N → Fin N → Fin N) (γ : ℕ → Fin N) (e : ℕ) :
    (qIn e).eval op γ = (qIn e).eval op (fun _ => γ 0) ∧ qAcc.eval op γ = qAcc.eval op (fun _ => γ 0) :=
  ⟨trG_eval_congr op (γ := γ) (γ' := fun _ => γ 0) rfl (enc (inputT (enCode cU) e)),
    trG_eval_congr op (γ := γ) (γ' := fun _ => γ 0) rfl (enc accT)⟩

/-- Soundness and completeness of the exhaustive check. -/
theorem check_iff (e n : ℕ) : check (e, n) = true ↔ FinSepWithin E (qIn e) qAcc n := by
  simp only [check, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    List.mem_range]
  constructor
  · rintro ⟨T, hT, hall, c, hc, hne⟩
    let op := opOf n T
    have hlook := opOf_lookup hT
    refine ⟨op, (models_iff op T hlook).mpr hall, fun _ => ⟨c, hc⟩, ?_⟩
    intro heq
    apply hne
    rw [qInVal_eq op T hlook ⟨c, hc⟩ e, qAcc_eq op T hlook ⟨c, hc⟩, heq]
  · rintro ⟨op, hM, γ, hne⟩
    refine ⟨tableList op, tableList_mem op, (models_iff op _ (tableList_lookup op)).mp hM,
      γ 0, (γ 0).2, ?_⟩
    intro heq
    apply hne
    rw [(query_dep op γ e).1, (query_dep op γ e).2]
    apply Fin.ext
    rw [← qInVal_eq op _ (tableList_lookup op), ← qAcc_eq op _ (tableList_lookup op)]
    exact heq

theorem check_primrec : Primrec check := by
  have hN : Primrec (fun p : ℕ × ℕ => p.2 + 1) := Primrec.succ.comp Primrec.snd
  have hrows : Primrec (fun N : ℕ => rowsN N) :=
    allOver_primrec.comp Primrec.list_range Primrec.id
  have htables : Primrec (fun p : ℕ × ℕ => tablesN (p.2 + 1)) :=
    allOver_primrec.comp (hrows.comp hN) hN
  have hassigns : Primrec (fun p : ℕ × ℕ => assignsN (p.2 + 1)) :=
    allOver_primrec.comp (Primrec.list_range.comp hN) (Primrec.const 9)
  -- the laws, as a function of (p, T)
  have hlaws : Primrec₂ (fun (p : ℕ × ℕ) (T : List (List ℕ)) =>
      (assignsN (p.2 + 1)).all (fun γl => allPairs T γl E)) :=
    Primrec.list_all (hassigns.comp Primrec.fst)
      ((allPairs_primrec E).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  -- numVal and the query value, as functions of ((p, T), c)
  have hval : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => numVal x.1.2 x.2 x.1.1.1) := by
    have hT : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hc1 : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => [x.2]) :=
      Primrec.list_cons.comp Primrec.snd (Primrec.const [])
    have hsuc : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => evalT x.1.2 [x.2] (tag .suc)) :=
      (evalT_primrec _).comp (Primrec.pair hT hc1)
    have hzer : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => evalT x.1.2 [x.2] (tag .z)) :=
      (evalT_primrec _).comp (Primrec.pair hT hc1)
    exact Primrec.nat_iterate (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hzer
      ((Primrec.list_getD 0).comp ((Primrec.list_getD []).comp (hT.comp Primrec.fst)
        (hsuc.comp Primrec.fst)) Primrec.snd)
  have hq : Primrec₂ (fun (pT : (ℕ × ℕ) × List (List ℕ)) (c : ℕ) =>
      !(qInVal pT.2 c pT.1.1 == evalT pT.2 [c] qAcc)) := by
    have hT : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hin : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => qInVal x.1.2 x.2 x.1.1.1) :=
      (evalT_primrec qCtx).comp (Primrec.pair hT
        (Primrec.list_cons.comp Primrec.snd (Primrec.list_cons.comp hval (Primrec.const []))))
    have hacc : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => evalT x.1.2 [x.2] qAcc) :=
      (evalT_primrec qAcc).comp (Primrec.pair hT (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
    exact Primrec.not.comp (Primrec.beq.comp hin hacc)
  have hinner : Primrec₂ (fun (p : ℕ × ℕ) (T : List (List ℕ)) =>
      (assignsN (p.2 + 1)).all (fun γl => allPairs T γl E) &&
        (List.range (p.2 + 1)).any fun c => !(qInVal T c p.1 == evalT T [c] qAcc)) :=
    Primrec.and.comp hlaws (Primrec.list_any (Primrec.list_range.comp (hN.comp Primrec.fst)) hq)
  exact Primrec.list_any htables hinner

/-! ## 5. Consequences -/

/-- Checking all tables on `Fin (n + 1)` is a computable predicate of `(e, n)`; see
`boundedCheckComputable`. -/
def BoundedCheckComputable : Prop :=
  ComputablePred (fun p : ℕ × ℕ => FinSepWithin E (qIn p.1) qAcc p.2)

/-- The consequences of `BoundedCheckComputable`. -/
theorem constantFree_effective_of_boundedCheck (hB : BoundedCheckComputable) :
    REPred (fun e => FinSepM E (qIn e) qAcc) ∧
    ¬ REPred (fun e => ¬ FinSepM E (qIn e) qAcc) ∧
    ¬ (∃ b : ℕ → ℕ, Computable b ∧
        ∀ e, FinSepM E (qIn e) qAcc → FinSepWithin E (qIn e) qAcc (b e)) := by
  have hiff : (fun e => FinSepM E (qIn e) qAcc) = (fun e => ∃ n, FinSepWithin E (qIn e) qAcc n) :=
    funext fun e => propext (finSepM_iff_within E _ _)
  have hnot : ¬ ComputablePred (fun e => ∃ n, FinSepWithin E (qIn e) qAcc n) := by
    rw [← hiff]; exact finSepM_not_computable
  have hB' : ComputablePred
      (fun p : ℕ × ℕ => (fun e n => FinSepWithin E (qIn e) qAcc n) p.1 p.2) := hB
  refine ⟨?_, ?_, ?_⟩
  · rw [hiff]; exact re_of_exists hB'
  · have := compl_not_re hB' hnot
    intro h
    apply this
    have heq : (fun e => ¬ FinSepM E (qIn e) qAcc) =
        (fun e => ¬ ∃ n, FinSepWithin E (qIn e) qAcc n) :=
      funext fun e => by rw [finSepM_iff_within]
    rwa [heq] at h
  · rintro ⟨b, hb, hbound⟩
    exact no_computable_bound hB' hnot
      ⟨b, hb, fun e he => hbound e ((finSepM_iff_within E _ _).mpr he)⟩

/-- The bounded check is computable. -/
theorem boundedCheckComputable : BoundedCheckComputable := by
  refine ⟨fun p => decidable_of_iff (check p = true) (check_iff p.1 p.2), ?_⟩
  refine (check_primrec.to_comp).of_eq fun p => ?_
  cases h : check p
  · symm
    apply @decide_eq_false _ (decidable_of_iff (check p = true) (check_iff p.1 p.2))
    intro hp
    have := (check_iff p.1 p.2).mpr hp
    rw [h] at this
    exact Bool.false_ne_true this
  · symm
    exact @decide_eq_true _ (decidable_of_iff (check p = true) (check_iff p.1 p.2))
      ((check_iff p.1 p.2).mp h)

/-- Finite separation of the constant-free family is recursively enumerable, its complement is not,
and no computable function bounds the size of a least separating model. -/
theorem constantFree_effective :
    REPred (fun e => FinSepM E (qIn e) qAcc) ∧
    ¬ REPred (fun e => ¬ FinSepM E (qIn e) qAcc) ∧
    ¬ (∃ b : ℕ → ℕ, Computable b ∧
        ∀ e, FinSepM E (qIn e) qAcc → FinSepWithin E (qIn e) qAcc (b e)) :=
  constantFree_effective_of_boundedCheck boundedCheckComputable

end Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BoundedChecking
