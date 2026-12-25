module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryConstantFree
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics
public import Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.DefinableRetractOneBasing

/-!
# One law with undecidable finite separation

There is one law `undecidableLaw` in one binary operation, without constants, and a sequence of
pairs `(lawInputTerm e, lawAcceptTerm)` of terms in one variable, such that finite separation of
these pairs is undecidable, although one infinite model separates all of them.

* `undecidableLaw_not_finSep_of_accept`: if the machine accepts `e`, every finite model of the law
  identifies the two terms. The law contains a map with a left inverse; in a finite model it is
  onto, so some value opens the guards of the machine's rules.
* `undecidableLaw_finSep_of_reject`: if the machine rejects `e`, a finite model separates them.
* `undecidableLaw_always_separated`: one countable model with one assignment separates the pair for
  every `e`. It is built from the eventually constant Boolean sequences with the shift, whose image
  misses the first bit. So no pair is derivably equal.
* `undecidableLaw_finSep_not_computable`: finite separation is not a computable predicate of `e`.
* `undecidableLaw_not_derives_and_finSep_not_computable`: all of this in one statement.

The law packs 60 equations with `tarskiOneLaw`: the laws of a Boolean ring, a left inverse, closure
under the constructors of the machine's data, and the 19 rules of the machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Undecidable

open FixedRewriteSystem Relation Turing.ToPartrec Encodings Encodings.BinaryWithConstants Magma
open Encodings.BinaryConstantFree SingleLaw.DefinableRetractOneBasing

/-! ## 1. One-variable tag comb, predicates, and queries -/

/-- Diagonal-avoiding 1-variable tag comb: `comb1 0 x = x ⋆ (x ⋆ x)`,
`comb1 (n + 1) x = comb1 n x ⋆ x`. -/
def comb1 : ℕ → MagmaTerm → MagmaTerm
  | 0, x => .ap x (.ap x x)
  | n + 1, x => .ap (comb1 n x) x

/-- Tag of source symbol `s` in variable `0` alone. -/
def tag1 (s : MSym) : MagmaTerm := .ap (comb1 (code s + 1) (.var 0)) (comb1 0 (.var 0))

/-- Four further tags in variable `0` alone (indices `77..80`; the tags of symbols have
`code s + 1 ≤ 76`). -/
def tagNb : MagmaTerm := comb1 77 (.var 0)
def tagVal : MagmaTerm := comb1 78 (.var 0)
def tagF : MagmaTerm := comb1 79 (.var 0)
def tagG : MagmaTerm := comb1 80 (.var 0)

/-- Region guard `G₁(x₀) = ¬r(comb1 0 x₀) ∧ ¬r(comb1 1 x₀)` (lands in `Retract op`). -/
def guardT : MagmaTerm := andT (notT (rT (comb1 0 (.var 0)))) (notT (rT (comb1 1 (.var 0))))

/-- Value-domain predicate `VAL₁(x₀, y) = r(tagVal ⋆ y)` (lands in `Retract op`). -/
def valT (y : MagmaTerm) : MagmaTerm := rT (.ap tagVal y)

/-- Non-bot observer `OBS₁(x₀, t) = r(tagNb ⋆ t)` (lands in `Retract op`). -/
def obsT (t : MagmaTerm) : MagmaTerm := rT (.ap tagNb t)

/-- Dedekind shift `σ(x₀, b) = r(tagF ⋆ b)` and left inverse `ρ(x₀, b) = r(tagG ⋆ b)`. -/
def sigmaT (b : MagmaTerm) : MagmaTerm := rT (.ap tagF b)
def rhoT (b : MagmaTerm) : MagmaTerm := rT (.ap tagG b)

/-- Curried pattern translation using `tag1` (base in `var 0`, pattern variable `n` in `var (n + 1)`). -/
def tr1 : BP → MagmaTerm
  | .var n => .var (n + 1)
  | .k s => tag1 s
  | .ap a b => .ap (tr1 a) (tr1 b)

/-- Curried ground-term translation using `tag1` (variable `0` alone). -/
def trG1 : BT → MagmaTerm
  | .k s => tag1 s
  | .ap a b => .ap (trG1 a) (trG1 b)

/-- The two terms for input `e`, in the variable `0` alone. -/
noncomputable def lawInputTerm (e : ℕ) : MagmaTerm :=
  andT guardT (obsT (trG1 (enc (inputT (enCode cU) e))))

def lawAcceptTerm : MagmaTerm :=
  andT guardT (obsT (trG1 (enc accT)))

theorem comb1_occurs (n : ℕ) (hn : n ≠ 0) : ∀ m, (comb1 m (.var 0)).occurs n = false
  | 0 => by simp [comb1, MagmaTerm.occurs, Ne.symm hn]
  | m + 1 => by simp [comb1, MagmaTerm.occurs, comb1_occurs n hn m, Ne.symm hn]

theorem tag1_occurs (s : MSym) (n : ℕ) (hn : n ≠ 0) : (tag1 s).occurs n = false := by
  simp [tag1, MagmaTerm.occurs, comb1_occurs n hn]

theorem trG1_occurs (n : ℕ) (hn : n ≠ 0) : ∀ t : BT, (trG1 t).occurs n = false
  | .k s => tag1_occurs s n hn
  | .ap a b => by simp [trG1, MagmaTerm.occurs, trG1_occurs n hn a, trG1_occurs n hn b]

theorem guardT_occurs (n : ℕ) (hn : n ≠ 0) : guardT.occurs n = false := by
  simp [guardT, occurs_andT, occurs_notT, occurs_rT, comb1_occurs n hn]

theorem obsT_occurs (t : MagmaTerm) (n : ℕ) (hn : n ≠ 0) (ht : t.occurs n = false) :
    (obsT t).occurs n = false := by
  simp [obsT, tagNb, occurs_rT, MagmaTerm.occurs, comb1_occurs n hn, ht]

/-- Both terms use only the variable `0`. -/
theorem undecidableLaw_terms_one_var (e n : ℕ) (hn : n ≠ 0) :
    (lawInputTerm e).occurs n = false ∧ lawAcceptTerm.occurs n = false := by
  exact ⟨by simp [lawInputTerm, occurs_andT, guardT_occurs n hn, obsT_occurs _ n hn (trG1_occurs n hn _)],
         by simp [lawAcceptTerm, occurs_andT, guardT_occurs n hn, obsT_occurs _ n hn (trG1_occurs n hn _)]⟩

theorem comb1_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    ∀ n, (comb1 n (.var 0)).eval op γ = (comb1 n (.var 0)).eval op γ'
  | 0 => by simp [comb1, MagmaTerm.eval, h]
  | n + 1 => by simp [comb1, MagmaTerm.eval, h, comb1_eval_congr op h n]

theorem tag1_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0)
    (s : MSym) : (tag1 s).eval op γ = (tag1 s).eval op γ' := by
  simp [tag1, MagmaTerm.eval, comb1_eval_congr op h]

theorem trG1_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    ∀ t : BT, (trG1 t).eval op γ = (trG1 t).eval op γ'
  | .k s => tag1_eval_congr op h s
  | .ap a b => by simp only [trG1, MagmaTerm.eval, trG1_eval_congr op h a, trG1_eval_congr op h b]

theorem guardT_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    guardT.eval op γ = guardT.eval op γ' := by
  simp [guardT, eval_andT, eval_notT, eval_rT, comb1_eval_congr op h]

theorem tagNb_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    tagNb.eval op γ = tagNb.eval op γ' := comb1_eval_congr op h 77

theorem tagVal_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    tagVal.eval op γ = tagVal.eval op γ' := comb1_eval_congr op h 78

theorem tagF_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    tagF.eval op γ = tagF.eval op γ' := comb1_eval_congr op h 79

theorem tagG_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    tagG.eval op γ = tagG.eval op γ' := comb1_eval_congr op h 80

theorem tr1_foldl (h : BP) (l : List BP) :
    tr1 (l.foldl BP.ap h) = (l.map tr1).foldl MagmaTerm.ap (tr1 h) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih, tr1]

theorem trG1_foldl (h : BT) (l : List BT) :
    trG1 (l.foldl BT.ap h) = (l.map trG1).foldl MagmaTerm.ap (trG1 h) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih, trG1]

/-! ## 2. The laws on the definable part, and the single law `undecidableLaw` -/

def rAssoc : MagmaTerm × MagmaTerm :=
  (andT (andT (rT (.var 0)) (rT (.var 1))) (rT (.var 2)),
   andT (rT (.var 0)) (andT (rT (.var 1)) (rT (.var 2))))
def rComm : MagmaTerm × MagmaTerm :=
  (andT (rT (.var 0)) (rT (.var 1)), andT (rT (.var 1)) (rT (.var 0)))
def rIdem : MagmaTerm × MagmaTerm :=
  (andT (rT (.var 0)) (rT (.var 0)), rT (.var 0))
def rDistrib : MagmaTerm × MagmaTerm :=
  (andT (rT (.var 0)) (xorT (rT (.var 1)) (rT (.var 2))),
   xorT (andT (rT (.var 0)) (rT (.var 1))) (andT (rT (.var 0)) (rT (.var 2))))
def rZero : MagmaTerm × MagmaTerm :=
  (andT (rT (.var 0)) (xorT (rT (.var 1)) (rT (.var 1))),
   xorT (rT (.var 1)) (rT (.var 1)))

/-- Five Boolean-ring laws on `Retract op`. -/
def ringLaws : List (MagmaTerm × MagmaTerm) := [rAssoc, rComm, rIdem, rDistrib, rZero]

/-- Guarded Dedekind left-inverse law on `B_g`. -/
def dedekindLaw : MagmaTerm × MagmaTerm :=
  (andT guardT (xorT (rhoT (andT guardT (sigmaT (rT (.var 1))))) (rT (.var 1))),
   xorT (rT (.var 0)) (rT (.var 0)))

/-- All 35 data constructors (`plainB s = true ∧ isNRB s = false`). -/
def dataSyms : List MSym :=
  ((List.finRange 20).map plainSyms).filter (fun s => plainB s && !isNRB s) ++
    (List.finRange 18).map MSym.h

theorem mem_dataSyms_of {s : MSym} (hp : plainB s = true) (hnr : isNRB s = false) :
    s ∈ dataSyms := by
  cases s with
  | h ρ =>
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨ρ, List.mem_finRange ρ, rfl⟩))
  | f _ => simp [plainB] at hp
  | g _ => simp [plainB] at hp
  | acc => simp [plainB] at hp
  | N => simp [isNRB] at hnr
  | R => simp [isNRB] at hnr
  | z => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩, rfl⟩))
  | suc => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1, List.mem_finRange 1, rfl⟩, rfl⟩))
  | nil => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨2, List.mem_finRange 2, rfl⟩, rfl⟩))
  | cons => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨3, List.mem_finRange 3, rfl⟩, rfl⟩))
  | zero' => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨4, List.mem_finRange 4, rfl⟩, rfl⟩))
  | succ => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨5, List.mem_finRange 5, rfl⟩, rfl⟩))
  | tail => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨6, List.mem_finRange 6, rfl⟩, rfl⟩))
  | ccons => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨7, List.mem_finRange 7, rfl⟩, rfl⟩))
  | ccomp => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨8, List.mem_finRange 8, rfl⟩, rfl⟩))
  | ccase => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨9, List.mem_finRange 9, rfl⟩, rfl⟩))
  | cfix => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨10, List.mem_finRange 10, rfl⟩, rfl⟩))
  | khalt => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨11, List.mem_finRange 11, rfl⟩, rfl⟩))
  | kcons1 => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨12, List.mem_finRange 12, rfl⟩, rfl⟩))
  | kcons2 => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨13, List.mem_finRange 13, rfl⟩, rfl⟩))
  | kcomp => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨14, List.mem_finRange 14, rfl⟩, rfl⟩))
  | kfix => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨15, List.mem_finRange 15, rfl⟩, rfl⟩))
  | hnil => exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨18, List.mem_finRange 18, rfl⟩, rfl⟩))

theorem dataSyms_plain {s : MSym} (hs : s ∈ dataSyms) :
    plainB s = true ∧ isNRB s = false ∧ isGuard s = false := by
  rcases List.mem_append.mp hs with h | h
  · rw [List.mem_filter] at h
    have ⟨hp, hnr⟩ : plainB s = true ∧ isNRB s = false := by simpa using h.2
    have hg : isGuard s = false := by cases s <;> simp_all [plainB, isGuard]
    exact ⟨hp, hnr, hg⟩
  · obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, rfl, rfl⟩

/-- Variables `1, ..., k` as `MagmaTerm` list. -/
def argVars (k : ℕ) : List MagmaTerm := (List.finRange k).map fun i => .var (i.val + 1)

/-- Conjunction `guardT ∧ VAL₁(v₁) ∧ ... ∧ VAL₁(v_k)`. -/
def valGuard (k : ℕ) : MagmaTerm := (argVars k).foldl (fun acc v => andT acc (valT v)) guardT

/-- Curried application `((tag1 s ⋆ v₁) ⋆ ... ⋆ v_k)`. -/
def appDataT (s : MSym) : MagmaTerm := (argVars (MSym.ar s)).foldl MagmaTerm.ap (tag1 s)

/-- Data-closure law for symbol `s`. -/
def dataLaw (s : MSym) : MagmaTerm × MagmaTerm :=
  (andT (valGuard (MSym.ar s)) (xorT (valT (appDataT s)) (oneT (rT (.var 0)))),
   xorT (rT (.var 0)) (rT (.var 0)))

def dataLaws : List (MagmaTerm × MagmaTerm) := dataSyms.map dataLaw

/-- Machine guard `G₁(v₀) ∧ σ(v₀, r(v₉)) ∧ VAL₁(v₁) ∧ ... ∧ VAL₁(v₈)`. -/
def machineGuard : MagmaTerm :=
  (argVars 8).foldl (fun acc v => andT acc (valT v)) (andT guardT (sigmaT (rT (.var 9))))

/-- Guarded machine identity for `a : Fin 19`. -/
def machineLaw (a : Fin 19) : MagmaTerm × MagmaTerm :=
  (andT machineGuard (xorT (obsT (tr1 (encP (bigP a)))) (obsT (tr1 (encP (smallP a))))),
   xorT (rT (.var 0)) (rT (.var 0)))

def machineLaws : List (MagmaTerm × MagmaTerm) := (List.finRange 19).map machineLaw

/-- The finite list of laws packed into `undecidableLaw`. -/
def baseLaws : List (MagmaTerm × MagmaTerm) :=
  ringLaws ++ [dedekindLaw] ++ dataLaws ++ machineLaws

/-- One equation in one binary operation, without constants, whose finite separation is undecidable.
-/
def undecidableLaw : MagmaTerm × MagmaTerm := tarskiOneLaw baseLaws

theorem mem_baseLaws_ring {r : MagmaTerm × MagmaTerm} (h : r ∈ ringLaws) : r ∈ baseLaws := by
  simp [baseLaws, h]
theorem mem_baseLaws_dedekind : dedekindLaw ∈ baseLaws := by simp [baseLaws]
theorem mem_baseLaws_data {s : MSym} (h : s ∈ dataSyms) : dataLaw s ∈ baseLaws := by
  simp only [baseLaws, List.mem_append]
  left; right; exact List.mem_map.mpr ⟨s, h, rfl⟩
theorem mem_baseLaws_machine (a : Fin 19) : machineLaw a ∈ baseLaws := by
  simp only [baseLaws, List.mem_append]
  right; exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩

theorem baseLaws_inRetract : ∀ r ∈ baseLaws, InRetract r.1 ∧ InRetract r.2 := by
  intro r hr
  simp only [baseLaws, List.mem_append, List.mem_singleton] at hr
  rcases hr with ((h | h) | h) | h
  · simp only [ringLaws, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨inRetract_andT _ _, inRetract_andT _ _⟩
    · exact ⟨inRetract_andT _ _, inRetract_andT _ _⟩
    · exact ⟨inRetract_andT _ _, inRetract_rT _⟩
    · exact ⟨inRetract_andT _ _, inRetract_xorT _ _⟩
    · exact ⟨inRetract_andT _ _, inRetract_xorT _ _⟩
  · subst h; exact ⟨inRetract_andT _ _, inRetract_xorT _ _⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp h
    exact ⟨inRetract_andT _ _, inRetract_xorT _ _⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
    exact ⟨inRetract_andT _ _, inRetract_xorT _ _⟩

/-! ## 3. Data and configuration preservation along `MRun` -/

/-- A ground term is a well-formed configuration: head `N` or `R`, all arguments satisfy `dataG`. -/
def cfgG : T → Bool
  | .app s args => isNRB s && (List.ofFn fun i => dataG (args i)).all id

theorem dataG_tz : dataG tz = true := by decide

theorem dataG_of_dataB_subst (θ : ℕ → T) :
    ∀ p : PT, dataB p = true → dataG (p.subst θ) = true →
      ∀ x, p.occ x ≠ 0 → dataG (θ x) = true
  | .var y, _, h, x, hx => by
      have : y = x := occ_var_ne hx
      subst this; exact h
  | .app s ps, hb, hg, x, hx => by
      obtain ⟨i, hi⟩ := occ_app_exists hx
      simp only [dataB, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hb
      simp only [Pat.subst, dataG, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hg
      exact dataG_of_dataB_subst θ (ps i) (hb.2 i) (hg.2 i) x hi

theorem dataG_subst_of_dataB (θ : ℕ → T) (hθ : ∀ x, dataG (θ x) = true) :
    ∀ p : PT, dataB p = true → dataG (p.subst θ) = true
  | .var y, _ => hθ y
  | .app s ps, hb => by
      simp only [dataB, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hb
      simp only [Pat.subst, dataG, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq]
      exact ⟨hb.1, fun i => dataG_subst_of_dataB θ hθ (ps i) (hb.2 i)⟩

theorem dataG_of_cfgB_subst (θ : ℕ → T) :
    ∀ p : PT, cfgB p = true → cfgG (p.subst θ) = true →
      ∀ x, p.occ x ≠ 0 → dataG (θ x) = true
  | .var _, hb, _, _, _ => by simp [cfgB] at hb
  | .app s ps, hb, hg, x, hx => by
      obtain ⟨i, hi⟩ := occ_app_exists hx
      simp only [cfgB, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hb
      simp only [Pat.subst, cfgG, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hg
      exact dataG_of_dataB_subst θ (ps i) (hb.2 i) (hg.2 i) x hi

theorem cfgG_subst_of_cfgB (θ : ℕ → T) (hθ : ∀ x, dataG (θ x) = true) :
    ∀ p : PT, cfgB p = true → cfgG (p.subst θ) = true
  | .var _, hb => by simp [cfgB] at hb
  | .app s ps, hb => by
      simp only [cfgB, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hb
      simp only [Pat.subst, cfgG, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq]
      exact ⟨hb.1, fun i => dataG_subst_of_dataB θ hθ (ps i) (hb.2 i)⟩

theorem subst_congr_occ {θ θ' : ℕ → T} :
    ∀ p : PT, (∀ x, p.occ x ≠ 0 → θ x = θ' x) → p.subst θ = p.subst θ'
  | .var y, h => h y (by simp [Pat.occ])
  | .app s ps, h => by
      simp only [Pat.subst]
      congr 1; funext i
      exact subst_congr_occ (ps i) (fun x hx => h x (occ_app_ne i hx))

theorem cfgG_inputT (e : ℕ) : cfgG (inputT (enCode cU) e) = true := by
  simp only [inputT, cfgG, isNRB, Bool.true_and, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, id_eq]
  intro i
  fin_cases i
  · exact dataG_enCode cU
  · exact dataG_enCont .halt
  · exact dataG_enList [e]
  · exact dataG_hnilT

theorem dataG_of_cfgG_cR (H : T) (h : cfgG (cR .halt [0] H) = true) : dataG H = true := by
  simp only [cR, cfgG, isNRB, Bool.true_and, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, id_eq] at h
  exact h ⟨2, by decide⟩

/-! ## 4. Accepting runs: every finite model of the law identifies the two terms -/

section Accepting

variable {M : Type} (op : M → M → M)

private theorem eval_valGuard_fold (acc : MagmaTerm) (vs : List MagmaTerm) (γ : ℕ → M) :
    (vs.foldl (fun a v => andT a (valT v)) acc).eval op γ =
      vs.foldl (fun a v => andEval op a ((valT v).eval op γ)) (acc.eval op γ) := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v vs ih => simp only [List.foldl_cons, ih, eval_andT]

private theorem foldl_and_eq_g (g : M) (hassoc : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ c ∈ Retract op,
    andEval op (andEval op a b) c = andEval op a (andEval op b c))
    (hg : g ∈ Retract op) :
    ∀ (xs : List M), (∀ x ∈ xs, andEval op g x = g) →
      xs.foldl (andEval op) g = g
  | [], _ => rfl
  | x :: xs, hx => by
      simp only [List.foldl_cons, hx x (List.mem_cons_self ..)]
      exact foldl_and_eq_g g hassoc hg xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))

private theorem eval_tr1_subst (a₀ : M) (θ : ℕ → T) :
    ∀ p : PT,
      (tr1 (encP p)).eval op (fun n => match n with | 0 => a₀ | k + 1 => (trG1 (enc (θ k))).eval op (fun _ => a₀)) =
      (trG1 (enc (p.subst θ))).eval op (fun _ => a₀)
  | .var k => rfl
  | .app s ps => by
      rw [Pat.subst, encP, enc, tr1_foldl, trG1_foldl, eval_foldl, eval_foldl]
      simp only [tr1, trG1, List.map_ofFn]
      rw [tag1_eval_congr op (γ' := fun _ => a₀) rfl]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact eval_tr1_subst a₀ θ (ps i)

/-- If `0 ∈ U e`, no finite model of the law separates `lawInputTerm e` from `lawAcceptTerm`. -/
theorem undecidableLaw_not_finSep_of_accept {e : ℕ} (hacc : 0 ∈ U e) :
    ¬ FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm := by
  rintro ⟨M, hfin, op, hlaw, γ, hne⟩
  have _ : Finite M := hfin
  obtain ⟨heps, hone, _, hBase⟩ := models_of_tarskiOneLaw op baseLaws baseLaws_inRetract hlaw
  have hB : ∀ x ∈ Retract op, ∀ y ∈ Retract op, xorEval op x y ∈ Retract op :=
    fun _ _ _ _ => xorEval_mem op _ _
  have hassoc : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ c ∈ Retract op,
      andEval op (andEval op a b) c = andEval op a (andEval op b c) := by
    rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xc, rfl⟩
    have h := hBase rAssoc (mem_baseLaws_ring (by simp [ringLaws]))
      (fun n => match n with | 0 => xa | 1 => xb | _ => xc)
    simpa [rAssoc, eval_andT, eval_rT, MagmaTerm.eval] using h
  have hidem : ∀ a ∈ Retract op, andEval op a a = a := by
    rintro _ ⟨xa, rfl⟩
    have h := hBase rIdem (mem_baseLaws_ring (by simp [ringLaws])) (fun _ => xa)
    simpa [rIdem, eval_andT, eval_rT, MagmaTerm.eval] using h
  have hdistrib : ∀ a ∈ Retract op, ∀ b ∈ Retract op, ∀ c ∈ Retract op,
      andEval op a (xorEval op b c) = xorEval op (andEval op a b) (andEval op a c) := by
    rintro _ ⟨xa, rfl⟩ _ ⟨xb, rfl⟩ _ ⟨xc, rfl⟩
    have h := hBase rDistrib (mem_baseLaws_ring (by simp [ringLaws]))
      (fun n => match n with | 0 => xa | 1 => xb | _ => xc)
    simpa [rDistrib, eval_andT, eval_xorT, eval_rT, MagmaTerm.eval] using h
  have and_eq_of_xor_zero : ∀ {c p q z : M}, c ∈ Retract op → p ∈ Retract op → q ∈ Retract op →
      z ∈ Retract op → andEval op c (xorEval op p q) = xorEval op z z →
      andEval op c p = andEval op c q := by
    intro c p q z hc hp hq hz h
    rw [hdistrib c hc p hp q hq] at h
    exact subset_eps_eq_of_diff_eq_zero (Retract op) (xorEval op) hB heps
      (andEval_mem op c p) (andEval_mem op c q) hz h
  let a₀ : M := γ 0
  let γ0 : ℕ → M := fun _ => a₀
  let g : M := guardT.eval op γ0
  have hg : g ∈ Retract op := andEval_mem op _ _
  let Bg := { b : M // b ∈ Retract op ∧ andEval op g b = b }
  have _ : Finite Bg := inferInstance
  let sigmaA : M → M := fun b => rEval op (op ((tagF).eval op γ0) b)
  let rhoA : M → M := fun b => rEval op (op ((tagG).eval op γ0) b)
  let Φ : Bg → Bg := fun x =>
    ⟨andEval op g (sigmaA x.1), andEval_mem op _ _, by
      rw [← hassoc g hg g hg (sigmaA x.1) (rEval_mem op _), hidem g hg]⟩
  let Ψ : Bg → Bg := fun x =>
    ⟨andEval op g (rhoA x.1), andEval_mem op _ _, by
      rw [← hassoc g hg g hg (rhoA x.1) (rEval_mem op _), hidem g hg]⟩
  have hΨΦ : ∀ x : Bg, Ψ (Φ x) = x := by
    intro x
    obtain ⟨w, hw⟩ := x.2.1
    apply Subtype.ext
    have hded := hBase dedekindLaw mem_baseLaws_dedekind (fun n => if n = 0 then a₀ else w)
    simp only [dedekindLaw, eval_andT, eval_xorT, rhoT, sigmaT, eval_rT, MagmaTerm.eval] at hded
    have hg' : guardT.eval op (fun n => if n = 0 then a₀ else w) = g :=
      guardT_eval_congr op (γ' := γ0) rfl
    have hf' : tagF.eval op (fun n => if n = 0 then a₀ else w) = tagF.eval op γ0 :=
      tagF_eval_congr op (γ' := γ0) rfl
    have hgg' : tagG.eval op (fun n => if n = 0 then a₀ else w) = tagG.eval op γ0 :=
      tagG_eval_congr op (γ' := γ0) rfl
    simp only [hg', hf', hgg', hw, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hded
    have heq := and_eq_of_xor_zero hg (rEval_mem op _) x.2.1 (rEval_mem op _) hded
    exact heq.trans x.2.2
  have hΦinj : Function.Injective Φ := fun x y hxy => by rw [← hΨΦ x, ← hΨΦ y, hxy]
  have hΦsurj : Function.Surjective Φ := Finite.injective_iff_surjective.mp hΦinj
  obtain ⟨x₀, hx₀⟩ := hΦsurj ⟨g, hg, hidem g hg⟩
  obtain ⟨w₀, hw₀⟩ := x₀.2.1
  have hsig_w₀ : andEval op g (sigmaA (rEval op w₀)) = g := by
    have := congrArg Subtype.val hx₀
    simpa [Φ, hw₀] using this
  let valA : M → M := fun y => rEval op (op (tagVal.eval op γ0) y)
  let obsA : M → M := fun y => rEval op (op (tagNb.eval op γ0) y)
  have hdata : ∀ u : T, dataG u = true →
      andEval op g (valA ((trG1 (enc u)).eval op γ0)) = g := by
    intro u hu
    induction u with
    | app s args ih =>
        simp only [dataG, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_ofFn,
          forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hu
        obtain ⟨⟨hp, hnr⟩, hargs⟩ := hu
        have hs_mem : s ∈ dataSyms := mem_dataSyms_of hp hnr
        let δ : ℕ → M := fun n =>
          match n with
          | 0 => a₀
          | k + 1 => if hk : k < MSym.ar s then (trG1 (enc (args ⟨k, hk⟩))).eval op γ0 else a₀
        have hdl := hBase (dataLaw s) (mem_baseLaws_data hs_mem) δ
        simp only [dataLaw, eval_andT, eval_xorT, eval_oneT, eval_rT, MagmaTerm.eval] at hdl
        have hguardδ : guardT.eval op δ = g := guardT_eval_congr op (γ' := γ0) rfl
        have htvδ : tagVal.eval op δ = tagVal.eval op γ0 := tagVal_eval_congr op (γ' := γ0) rfl
        have hvg : (valGuard (MSym.ar s)).eval op δ = g := by
          rw [valGuard, eval_valGuard_fold, hguardδ]
          have hfold_map : ∀ (l : List MagmaTerm) (init : M),
              l.foldl (fun a v => andEval op a ((valT v).eval op δ)) init =
              (l.map fun v => (valT v).eval op δ).foldl (andEval op) init := by
            intro l init; induction l generalizing init with
            | nil => rfl
            | cons x xs ihl => simp [ihl]
          rw [hfold_map]
          apply foldl_and_eq_g op g hassoc hg
          intro x hx
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
          have hv_eq : (valT (.var (i.val + 1))).eval op δ =
              valA ((trG1 (enc (args i))).eval op γ0) := by
            simp only [valT, eval_rT, MagmaTerm.eval, htvδ, valA]
            simp [δ, i.isLt]
          rw [hv_eq]
          exact ih i (hargs i)
        have happ : (appDataT s).eval op δ = (trG1 (enc (.app s args))).eval op γ0 := by
          rw [appDataT, enc, trG1_foldl, eval_foldl, eval_foldl]
          rw [tag1_eval_congr op (γ := δ) (γ' := γ0) rfl]
          congr 1
          simp only [argVars, List.map_map, List.map_ofFn]
          rw [List.ofFn_eq_map]
          apply List.map_congr_left
          intro i _
          simp [δ, i.isLt, MagmaTerm.eval]
        have hvt_eq : (valT (appDataT s)).eval op δ = valA ((trG1 (enc (.app s args))).eval op γ0) := by
          simp only [valT, eval_rT, MagmaTerm.eval, valA, happ, htvδ]
        rw [hvg, hvt_eq] at hdl
        have heq := and_eq_of_xor_zero hg (rEval_mem op _) (oneEval_mem op _) (rEval_mem op _) hdl
        exact heq.trans (hone g hg _ (rEval_mem op _))
  have hmach_inst : ∀ (a : Fin 19) (θ : ℕ → T), (∀ k < 8, dataG (θ k) = true) →
      andEval op g (obsA ((trG1 (enc ((bigP a).subst θ))).eval op γ0)) =
      andEval op g (obsA ((trG1 (enc ((smallP a).subst θ))).eval op γ0)) := by
    intro a θ hθ
    let δ : ℕ → M := fun n =>
      if n = 0 then a₀
      else if n = 9 then w₀
      else (trG1 (enc (θ (n - 1)))).eval op γ0
    have hml := hBase (machineLaw a) (mem_baseLaws_machine a) δ
    simp only [machineLaw, eval_andT, eval_xorT, eval_rT, MagmaTerm.eval] at hml
    have hδ0 : δ 0 = a₀ := rfl
    have htfδ : tagF.eval op δ = tagF.eval op γ0 := tagF_eval_congr op hδ0
    have htvδ : tagVal.eval op δ = tagVal.eval op γ0 := tagVal_eval_congr op hδ0
    have htnbδ : tagNb.eval op δ = tagNb.eval op γ0 := tagNb_eval_congr op hδ0
    have hmg : machineGuard.eval op δ = g := by
      rw [machineGuard, eval_valGuard_fold]
      have hinit : (andT guardT (sigmaT (rT (.var 9)))).eval op δ = g := by
        simp only [eval_andT, sigmaT, eval_rT, MagmaTerm.eval]
        rw [guardT_eval_congr op (γ := δ) (γ' := γ0) hδ0, htfδ]
        simpa [δ] using hsig_w₀
      rw [hinit]
      have hfold_map : ∀ (l : List MagmaTerm) (init : M),
          l.foldl (fun a v => andEval op a ((valT v).eval op δ)) init =
          (l.map fun v => (valT v).eval op δ).foldl (andEval op) init := by
        intro l init; induction l generalizing init with
        | nil => rfl
        | cons x xs ihl => simp [ihl]
      rw [hfold_map]
      apply foldl_and_eq_g op g hassoc hg
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      have hi9 : i.val + 1 ≠ 9 := by have := i.isLt; omega
      have hv_eq : (valT (.var (i.val + 1))).eval op δ =
          valA ((trG1 (enc (θ i.val))).eval op γ0) := by
        simp only [valT, eval_rT, MagmaTerm.eval, htvδ, valA]
        simp [δ, hi9]
      rw [hv_eq]
      exact hdata (θ i.val) (hθ i.val i.isLt)
    have heval_p : ∀ p : BP, pVarsLt 8 p = true →
        (tr1 p).eval op δ = (tr1 p).eval op (fun n => match n with | 0 => a₀ | k + 1 => (trG1 (enc (θ k))).eval op γ0) := by
      intro p hp
      induction p with
      | var k =>
          simp only [pVarsLt, decide_eq_true_eq] at hp
          have hk9 : k + 1 ≠ 9 := by omega
          simp [tr1, MagmaTerm.eval, δ, hk9]
      | k s => exact tag1_eval_congr op (γ := δ) (γ' := fun n => match n with | 0 => a₀ | k + 1 => (trG1 (enc (θ k))).eval op γ0) rfl s
      | ap u v ihu ihv =>
          simp only [pVarsLt, Bool.and_eq_true] at hp
          simp only [tr1, MagmaTerm.eval, ihu hp.1, ihv hp.2]
    obtain ⟨-, -, -, -, -, -, hlb, hls, -, -⟩ := check_shapes a
    have hbig : (obsT (tr1 (encP (bigP a)))).eval op δ =
        obsA ((trG1 (enc ((bigP a).subst θ))).eval op γ0) := by
      simp only [obsT, eval_rT, MagmaTerm.eval, obsA, htnbδ]
      rw [heval_p _ hlb, eval_tr1_subst op a₀ θ (bigP a)]
    have hsmall : (obsT (tr1 (encP (smallP a)))).eval op δ =
        obsA ((trG1 (enc ((smallP a).subst θ))).eval op γ0) := by
      simp only [obsT, eval_rT, MagmaTerm.eval, obsA, htnbδ]
      rw [heval_p _ hls, eval_tr1_subst op a₀ θ (smallP a)]
    rw [hmg, hbig, hsmall] at hml
    exact and_eq_of_xor_zero hg (rEval_mem op _) (rEval_mem op _) (rEval_mem op _) hml
  obtain ⟨H, hrun⟩ := halt_sim cU [e] [0] hnilT (halts_of_U cU_spec hacc)
  have hstep : ∀ {c c' : T}, MStep c c' → cfgG c = true →
      cfgG c' = true ∧
      andEval op g (obsA ((trG1 (enc c)).eval op γ0)) =
      andEval op g (obsA ((trG1 (enc c')).eval op γ0)) := by
    intro c c' hst hc
    obtain ⟨b, θ, rfl, rfl⟩ := hst
    obtain ⟨hcfgL, hcfgR⟩ := check_m_cfg b
    let θ' : ℕ → T := fun x => if (mL b).occ x ≠ 0 then θ x else tz
    have hθ'_data : ∀ x, dataG (θ' x) = true := by
      intro x
      by_cases hx : (mL b).occ x ≠ 0
      · simp only [θ', ite_eq_left hx]
        exact dataG_of_cfgB_subst θ (mL b) hcfgL hc x hx
      · simp only [θ', ite_eq_right hx]
        exact dataG_tz
    have hL_eq : (mL b).subst θ = (mL b).subst θ' :=
      subst_congr_occ (mL b) (fun x hx => by simp [θ', hx])
    have hR_eq : (mR b).subst θ = (mR b).subst θ' :=
      subst_congr_occ (mR b) (fun x hx => by
        have hx' : (mL b).occ x ≠ 0 := (mvars b x).mpr hx
        simp [θ', hx'])
    rw [hL_eq, hR_eq]
    refine ⟨cfgG_subst_of_cfgB θ' hθ'_data (mR b) hcfgR, ?_⟩
    have hm := hmach_inst ⟨b.val, by omega⟩ θ' (fun k _ => hθ'_data k)
    simp only [bigP, smallP, show (⟨b.val, by omega⟩ : Fin 19).val < 18 from b.isLt, dite_eq_left] at hm
    exact hm.symm
  have hmrun : ∀ {c c' : T}, MRun c c' → cfgG c = true →
      cfgG c' = true ∧
      andEval op g (obsA ((trG1 (enc c)).eval op γ0)) =
      andEval op g (obsA ((trG1 (enc c')).eval op γ0)) := by
    intro c c' hr hc
    induction hr with
    | refl => exact ⟨hc, rfl⟩
    | tail _ hs ih =>
        obtain ⟨hc1, he1⟩ := ih
        obtain ⟨hc2, he2⟩ := hstep hs hc1
        exact ⟨hc2, he1.trans he2⟩
  obtain ⟨hcfg_end, heq_run⟩ := hmrun hrun (cfgG_inputT e)
  have hH_data : dataG H = true := dataG_of_cfgG_cR H hcfg_end
  let θ18 := sub8 tz tz tz tz tz tz tz H
  have hθ18 : ∀ k < 8, dataG (θ18 k) = true := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [θ18, sub8, dataG_tz, hH_data]
  have h18 := hmach_inst 18 θ18 hθ18
  have e1 : cR .halt [0] H = (bigP 18).subst θ18 := by
    simp [bigP, pR, pkhalt, pcons, pz, pnil, V, Pat.subst, θ18, sub8, cR, enCont, enList, enNum]
  have e2 : accT = (smallP 18).subst θ18 := by
    simp [smallP, pacc, Pat.subst, accT]
  rw [← e1, ← e2] at h18
  have hfinal : andEval op g (obsA ((trG1 (enc (inputT (enCode cU) e))).eval op γ0)) =
      andEval op g (obsA ((trG1 (enc accT)).eval op γ0)) := heq_run.trans h18
  apply hne
  show (lawInputTerm e).eval op γ = lawAcceptTerm.eval op γ
  simp only [lawInputTerm, lawAcceptTerm, eval_andT, obsT, eval_rT, MagmaTerm.eval]
  rw [guardT_eval_congr op (γ := γ) (γ' := γ0) rfl,
      tagNb_eval_congr op (γ := γ) (γ' := γ0) rfl,
      trG1_eval_congr op (γ := γ) (γ' := γ0) rfl,
      trG1_eval_congr op (γ := γ) (γ' := γ0) rfl]
  exact hfinal

end Accepting

/-! ## 5. A family of models that covers the rejecting runs and the infinite model -/

/-- A Boolean algebra with a shift `(sigmaB, rhoB)` and an element `omegaB`. -/
structure BoolParam (B : Type) where
  shef : B → B → B
  zeroB : B
  oneB : B
  omegaB : B
  sigmaB : B → B
  rhoB : B → B
  not_not : ∀ x, shef (shef x x) (shef x x) = x
  shef_zero_one : shef oneB oneB = zeroB
  shef_one_zero : shef zeroB zeroB = oneB
  shef_self_not : ∀ x, shef x (shef x x) = oneB
  eps_xor : ∀ x y z w,
    y = shef (shef (shef (shef (shef (shef z (shef z z)) (shef z (shef z z)))
          (shef (shef (shef z (shef z z)) (shef z (shef z z)))
            (shef (shef x (shef x y)) (shef y (shef x y)))))
        (shef (shef (shef x (shef x y)) (shef y (shef x y)))
          (shef (shef (shef z (shef z z)) (shef z (shef z z)))
            (shef (shef x (shef x y)) (shef y (shef x y))))))
        (shef (shef (shef (shef (shef z (shef z z)) (shef z (shef z z)))
          (shef (shef (shef z (shef z z)) (shef z (shef z z)))
            (shef (shef x (shef x y)) (shef y (shef x y)))))
        (shef (shef (shef x (shef x y)) (shef y (shef x y)))
          (shef (shef (shef z (shef z z)) (shef z (shef z z)))
            (shef (shef x (shef x y)) (shef y (shef x y))))))
          (shef (shef (shef (shef w (shef w w)) (shef w (shef w w)))
            (shef (shef (shef w (shef w w)) (shef w (shef w w))) x))
            (shef x (shef (shef (shef w (shef w w)) (shef w (shef w w))) x)))))
      (shef (shef (shef (shef (shef w (shef w w)) (shef w (shef w w)))
            (shef (shef (shef w (shef w w)) (shef w (shef w w))) x))
            (shef x (shef (shef (shef w (shef w w)) (shef w (shef w w))) x)))
        (shef (shef (shef (shef (shef z (shef z z)) (shef z (shef z z)))
          (shef (shef (shef z (shef z z)) (shef z (shef z z)))
            (shef (shef x (shef x y)) (shef y (shef x y)))))
        (shef (shef (shef x (shef x y)) (shef y (shef x y)))
          (shef (shef (shef z (shef z z)) (shef z (shef z z)))
            (shef (shef x (shef x y)) (shef y (shef x y))))))
          (shef (shef (shef (shef w (shef w w)) (shef w (shef w w)))
            (shef (shef (shef w (shef w w)) (shef w (shef w w))) x))
            (shef x (shef (shef (shef w (shef w w)) (shef w (shef w w))) x)))))
  and_one : ∀ a u, shef (shef a (shef u (shef u u))) (shef a (shef u (shef u u))) = a
  and_zero_const : ∀ a b w,
    shef (shef a (shef (shef w (shef w w)) (shef w (shef w w))))
         (shef a (shef (shef w (shef w w)) (shef w (shef w w)))) =
    shef (shef b (shef (shef w (shef w w)) (shef w (shef w w))))
         (shef b (shef (shef w (shef w w)) (shef w (shef w w))))
  and_assoc : ∀ a b c,
    shef (shef (shef (shef a b) (shef a b)) c) (shef (shef (shef a b) (shef a b)) c) =
    shef (shef a (shef (shef b c) (shef b c))) (shef a (shef (shef b c) (shef b c)))
  and_comm : ∀ a b, shef (shef a b) (shef a b) = shef (shef b a) (shef b a)
  and_idem : ∀ a, shef (shef a a) (shef a a) = a
  and_distrib : ∀ a b c,
    shef (shef a (shef (shef b (shef b c)) (shef c (shef b c))))
         (shef a (shef (shef b (shef b c)) (shef c (shef b c)))) =
    shef (shef (shef (shef a b) (shef a b))
               (shef (shef (shef a b) (shef a b)) (shef (shef a c) (shef a c))))
         (shef (shef (shef a c) (shef a c))
               (shef (shef (shef a b) (shef a b)) (shef (shef a c) (shef a c))))
  and_zero_right : ∀ a w,
    shef (shef a (shef (shef w (shef w w)) (shef w (shef w w))))
         (shef a (shef (shef w (shef w w)) (shef w (shef w w)))) =
    shef (shef w (shef w w)) (shef w (shef w w))
  and_zero_left : ∀ a, shef (shef zeroB a) (shef zeroB a) = zeroB
  and_one_left : ∀ a, shef (shef oneB a) (shef oneB a) = a
  xor_self : ∀ a, shef (shef a (shef a a)) (shef a (shef a a)) = zeroB
  rho_sigma : ∀ b, rhoB (sigmaB b) = b
  omega_ne_zero : omegaB ≠ zeroB

/-- The extended non-Boolean zone `ME1 D`. -/
inductive ME1 (D : Type) : Type
  | cg (x : CG D) : ME1 D
  | c : ME1 D
  | sig (n : Fin 82) : ME1 D
  | valOut : ME1 D
  | nbOut : ME1 D
  | junk0 : ME1 D
  | junk1 : ME1 D

section ParametricModel

variable {B D : Type} (P : BoolParam B) (A : Alg msig D) (bot : D)

omit A bot in
def rVal1 : ME1 D → B
  | .junk1 => P.oneB
  | .valOut => P.oneB
  | .nbOut => P.omegaB
  | .sig n => if n.val = 78 then P.oneB else P.zeroB
  | _ => P.zeroB

omit P A bot in
def me1Code : ME1 D → Option (CG D) × Fin 87
  | .cg x => (some x, 0)
  | .c => (none, 0)
  | .valOut => (none, 1)
  | .nbOut => (none, 2)
  | .junk0 => (none, 3)
  | .junk1 => (none, 4)
  | .sig n => (none, ⟨n.val + 5, by omega⟩)

omit P A bot in
theorem me1Code_injective : Function.Injective (me1Code (D := D)) := by
  intro x y h
  cases x with
  | cg x => cases y <;> simp [me1Code] at h; exact congrArg ME1.cg h
  | c => cases y <;> simp [me1Code] at h; rfl
  | valOut => cases y <;> simp [me1Code] at h; rfl
  | nbOut =>
      cases y with
      | nbOut => rfl
      | sig m => simp only [me1Code, Prod.mk.injEq, Fin.ext_iff] at h; have := h.2; simp at this
      | _ => simp [me1Code] at h
  | junk0 =>
      cases y with
      | junk0 => rfl
      | sig m => simp only [me1Code, Prod.mk.injEq, Fin.ext_iff] at h; have := h.2; simp at this
      | _ => simp [me1Code] at h
  | junk1 =>
      cases y with
      | junk1 => rfl
      | sig m => simp only [me1Code, Prod.mk.injEq, Fin.ext_iff] at h; have := h.2; simp at this
      | _ => simp [me1Code] at h
  | sig n =>
      cases y with
      | sig m =>
          simp only [me1Code, Prod.mk.injEq, Fin.ext_iff] at h
          exact congrArg ME1.sig (Fin.ext (by have := h.2; simp at this; omega))
      | nbOut => simp only [me1Code, Prod.mk.injEq, Fin.ext_iff] at h; have := h.2; simp at this
      | junk0 => simp only [me1Code, Prod.mk.injEq, Fin.ext_iff] at h; have := h.2; simp at this
      | junk1 => simp only [me1Code, Prod.mk.injEq, Fin.ext_iff] at h; have := h.2; simp at this
      | _ => simp [me1Code] at h

omit P A bot in
instance [Finite D] : Finite (ME1 D) := Finite.of_injective _ me1Code_injective

open Classical in
/-- The binary operation on `B ⊕ ME1 D`. -/
noncomputable def me1Op : (B ⊕ ME1 D) → (B ⊕ ME1 D) → (B ⊕ ME1 D)
  | .inl b1, .inl b2 => .inl (P.shef b1 b2)
  | .inl _, .inr _ => .inr .junk1
  | .inr e, .inl b =>
      match e with
      | .c => .inr (.sig 0)
      | .sig n =>
          if n.val = 79 then .inl (P.sigmaB b)
          else if n.val = 80 then .inl (P.rhoB b)
          else if n.val = 78 then .inr .junk0
          else .inr .junk1
      | _ => .inr .junk1
  | .inr e1, .inr e2 =>
      if e1 = e2 then .inl (P.shef (rVal1 P e1) (rVal1 P e1))
      else
        match e1 with
        | .sig n =>
            match e2 with
            | .c => if h : n.val + 1 < 82 then .inr (.sig ⟨n.val + 1, h⟩) else .inr .junk0
            | .sig m =>
                if m.val = 0 ∧ 1 ≤ n.val ∧ n.val ≤ 76 then
                  match decode (n.val - 1) with
                  | some s => .inr (.cg ((curAlg A bot).cst s))
                  | none => .inr .junk0
                else .inr .junk0
            | .cg y =>
                if n.val = 78 then
                  if y.1.isVal then .inr .valOut else .inr .junk0
                else if n.val = 77 then
                  match y.1 with
                  | .val d => if d = bot then .inr .junk0 else .inr .nbOut
                  | .pap _ _ => .inr .junk0
                else .inr .junk0
            | _ => .inr .junk0
        | .junk0 => .inr .junk1
        | .cg x =>
            match e2 with
            | .cg y => .inr (.cg (if isGuardPap x.1 then vbot bot else (curAlg A bot).op x y))
            | _ => .inr .junk0
        | _ => .inr .junk0

private theorem rEval_me1_inl (b : B) : rEval (me1Op P A bot) (.inl b) = .inl b := by
  simp [rEval, me1Op, P.not_not]

private theorem rEval_me1_inr (e : ME1 D) : rEval (me1Op P A bot) (.inr e) = .inl (rVal1 P e) := by
  simp [rEval, me1Op, P.not_not]

private theorem retract_me1_iff (x : B ⊕ ME1 D) :
    x ∈ Retract (me1Op P A bot) ↔ ∃ b : B, x = .inl b := by
  constructor
  · rintro ⟨y, rfl⟩
    cases y with
    | inl b => exact ⟨b, rEval_me1_inl P A bot b⟩
    | inr e => exact ⟨rVal1 P e, rEval_me1_inr P A bot e⟩
  · rintro ⟨b, rfl⟩
    exact ⟨.inl b, rEval_me1_inl P A bot b⟩

private theorem shEval_me1_inl (b1 b2 : B) :
    shEval (me1Op P A bot) (.inl b1) (.inl b2) = .inl (P.shef b1 b2) := by
  simp [shEval, me1Op, rEval_me1_inl]

private theorem notEval_me1_inl (b : B) :
    notEval (me1Op P A bot) (.inl b) = .inl (P.shef b b) := shEval_me1_inl P A bot b b

private theorem andEval_me1_inl (b1 b2 : B) :
    andEval (me1Op P A bot) (.inl b1) (.inl b2) = .inl (P.shef (P.shef b1 b2) (P.shef b1 b2)) := by
  simp [andEval, notEval_me1_inl, shEval_me1_inl]

private theorem xorEval_me1_inl (b1 b2 : B) :
    xorEval (me1Op P A bot) (.inl b1) (.inl b2) =
      .inl (P.shef (P.shef b1 (P.shef b1 b2)) (P.shef b2 (P.shef b1 b2))) := by
  simp [xorEval, xorInnerEval, shEval_me1_inl, me1Op, rEval_me1_inl]

private theorem oneEval_me1_inl (u : B) :
    oneEval (me1Op P A bot) (.inl u) = .inl (P.shef u (P.shef u u)) := by
  simp [oneEval, oneInnerEval, notEval_me1_inl, me1Op, rEval_me1_inl]

open Classical in
/-- `guardT` has the value `oneB` at `.inr .c` and `zeroB` at every other element. -/
private theorem guardT_me1_eval (x : B ⊕ ME1 D) :
    guardT.eval (me1Op P A bot) (fun _ => x) =
      if x = .inr .c then (.inl P.oneB : B ⊕ ME1 D) else .inl P.zeroB := by
  simp only [guardT, comb1, eval_andT, eval_notT, eval_rT, MagmaTerm.eval]
  cases x with
  | inl b =>
      have h0 : me1Op P A bot (.inl b) (me1Op P A bot (.inl b) (.inl b)) = .inl P.oneB := by
        simp [me1Op, P.shef_self_not]
      have h1 : me1Op P A bot (.inl P.oneB) (.inl b) = .inl (P.shef P.oneB b) := rfl
      simp only [h0, h1, rEval_me1_inl, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one,
        P.and_zero_left, ite_eq_right (show (Sum.inl b : B ⊕ ME1 D) ≠ .inr .c by simp)]
  | inr e =>
      cases e with
      | c =>
          have hcc : me1Op P A bot (.inr .c) (.inr .c) = .inl (P.shef P.zeroB P.zeroB) := by
            simp [me1Op, rVal1]
          have h0 : me1Op P A bot (.inr .c) (me1Op P A bot (.inr .c) (.inr .c)) = .inr (.sig 0) := by
            rw [hcc]; simp [me1Op]
          have h1 : me1Op P A bot (.inr (.sig 0)) (.inr .c) = .inr (.sig 1) := by
            simp [me1Op]
          have hr0 : rVal1 P (.sig 0 : ME1 D) = P.zeroB := by simp [rVal1]
          have hr1 : rVal1 P (.sig 1 : ME1 D) = P.zeroB := by simp [rVal1]
          simp only [h0, h1, rEval_me1_inr, hr0, hr1, notEval_me1_inl, andEval_me1_inl,
            P.shef_one_zero, P.and_one_left, ↓reduceIte]
      | sig n =>
          have hne : (Sum.inr (ME1.sig n) : B ⊕ ME1 D) ≠ .inr .c := by simp
          simp only [ite_eq_right hne]
          by_cases h79 : n.val = 79
          · have h0 : me1Op P A bot (.inr (.sig n)) (me1Op P A bot (.inr (.sig n)) (.inr (.sig n))) =
                .inl (P.sigmaB (P.shef (rVal1 (D := D) P (.sig n)) (rVal1 (D := D) P (.sig n)))) := by
              simp [me1Op, h79]
            have h1 : me1Op P A bot (.inl (P.sigmaB (P.shef (rVal1 (D := D) P (.sig n)) (rVal1 (D := D) P (.sig n)))))
                (.inr (.sig n)) = .inr .junk1 := rfl
            rw [h0, h1, rEval_me1_inl, rEval_me1_inr]
            simp only [rVal1, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one]
            rw [P.and_comm, P.and_zero_left]
          · by_cases h80 : n.val = 80
            · have h0 : me1Op P A bot (.inr (.sig n)) (me1Op P A bot (.inr (.sig n)) (.inr (.sig n))) =
                  .inl (P.rhoB (P.shef (rVal1 (D := D) P (.sig n)) (rVal1 (D := D) P (.sig n)))) := by
                simp [me1Op, h80]
              have h1 : me1Op P A bot (.inl (P.rhoB (P.shef (rVal1 (D := D) P (.sig n)) (rVal1 (D := D) P (.sig n)))))
                  (.inr (.sig n)) = .inr .junk1 := rfl
              rw [h0, h1, rEval_me1_inl, rEval_me1_inr]
              simp only [rVal1, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one]
              rw [P.and_comm, P.and_zero_left]
            · by_cases h78 : n.val = 78
              · have h0 : me1Op P A bot (.inr (.sig n)) (me1Op P A bot (.inr (.sig n)) (.inr (.sig n))) =
                    .inr .junk0 := by simp [me1Op, h78]
                have h1 : me1Op P A bot (.inr .junk0) (.inr (.sig n)) = .inr .junk1 := by
                  simp [me1Op]
                rw [h0, h1, rEval_me1_inr, rEval_me1_inr]
                simp only [rVal1, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one]
                rw [P.and_comm, P.and_zero_left]
              · have h0 : me1Op P A bot (.inr (.sig n)) (me1Op P A bot (.inr (.sig n)) (.inr (.sig n))) =
                    .inr .junk1 := by simp [me1Op, h79, h80, h78]
                rw [h0, rEval_me1_inr]
                simp only [rVal1, notEval_me1_inl]
                have h1 : ∃ b, rEval (me1Op P A bot) (me1Op P A bot (.inr .junk1) (.inr (.sig n))) = .inl b :=
                  (retract_me1_iff P A bot _).mp (rEval_mem _ _)
                obtain ⟨b, hb⟩ := h1
                rw [hb, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one, P.and_zero_left]
      | cg x =>
          have h0 : me1Op P A bot (.inr (.cg x)) (me1Op P A bot (.inr (.cg x)) (.inr (.cg x))) = .inr .junk1 := by
            simp [me1Op]
          rw [h0, rEval_me1_inr]
          have h1 : ∃ b, rEval (me1Op P A bot) (me1Op P A bot (.inr .junk1) (.inr (.cg x))) = .inl b :=
            (retract_me1_iff P A bot _).mp (rEval_mem _ _)
          obtain ⟨b, hb⟩ := h1
          simp only [hb, rVal1, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one, P.and_zero_left,
            ite_eq_right (show (Sum.inr (ME1.cg x) : B ⊕ ME1 D) ≠ .inr .c by simp)]
      | valOut =>
          have h0 : me1Op P A bot (.inr .valOut) (me1Op P A bot (.inr .valOut) (.inr .valOut)) = .inr .junk1 := by
            simp [me1Op]
          rw [h0, rEval_me1_inr]
          have h1 : ∃ b, rEval (me1Op P A bot) (me1Op P A bot (.inr .junk1) (.inr .valOut)) = .inl b :=
            (retract_me1_iff P A bot _).mp (rEval_mem _ _)
          obtain ⟨b, hb⟩ := h1
          simp only [hb, rVal1, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one, P.and_zero_left,
            ite_eq_right (show (Sum.inr ME1.valOut : B ⊕ ME1 D) ≠ .inr .c by simp)]
      | nbOut =>
          have h0 : me1Op P A bot (.inr .nbOut) (me1Op P A bot (.inr .nbOut) (.inr .nbOut)) = .inr .junk1 := by
            simp [me1Op]
          rw [h0, rEval_me1_inr]
          have h1 : ∃ b, rEval (me1Op P A bot) (me1Op P A bot (.inr .junk1) (.inr .nbOut)) = .inl b :=
            (retract_me1_iff P A bot _).mp (rEval_mem _ _)
          obtain ⟨b, hb⟩ := h1
          simp only [hb, rVal1, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one, P.and_zero_left,
            ite_eq_right (show (Sum.inr ME1.nbOut : B ⊕ ME1 D) ≠ .inr .c by simp)]
      | junk0 =>
          have h0 : me1Op P A bot (.inr .junk0) (me1Op P A bot (.inr .junk0) (.inr .junk0)) = .inr .junk1 := by
            simp [me1Op]
          rw [h0, rEval_me1_inr]
          have h1 : ∃ b, rEval (me1Op P A bot) (me1Op P A bot (.inr .junk1) (.inr .junk0)) = .inl b :=
            (retract_me1_iff P A bot _).mp (rEval_mem _ _)
          obtain ⟨b, hb⟩ := h1
          simp only [hb, rVal1, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one, P.and_zero_left,
            ite_eq_right (show (Sum.inr ME1.junk0 : B ⊕ ME1 D) ≠ .inr .c by simp)]
      | junk1 =>
          have h0 : me1Op P A bot (.inr .junk1) (me1Op P A bot (.inr .junk1) (.inr .junk1)) = .inr .junk1 := by
            simp [me1Op]
          rw [h0, rEval_me1_inr]
          have h1 : ∃ b, rEval (me1Op P A bot) (me1Op P A bot (.inr .junk1) (.inr .junk1)) = .inl b :=
            (retract_me1_iff P A bot _).mp (rEval_mem _ _)
          obtain ⟨b, hb⟩ := h1
          simp only [hb, rVal1, notEval_me1_inl, andEval_me1_inl, P.shef_zero_one, P.and_zero_left,
            ite_eq_right (show (Sum.inr ME1.junk1 : B ⊕ ME1 D) ≠ .inr .c by simp)]

private theorem comb1_me1_at_c (γ : ℕ → B ⊕ ME1 D) (hc : γ 0 = .inr .c) :
    ∀ n (hn : n < 82), (comb1 n (.var 0)).eval (me1Op P A bot) γ = .inr (.sig ⟨n, hn⟩)
  | 0, _ => by
      simp only [comb1, MagmaTerm.eval, hc]
      have hcc : me1Op P A bot (.inr .c) (.inr .c) = .inl (P.shef P.zeroB P.zeroB) := by
        simp [me1Op, rVal1]
      rw [hcc]; simp [me1Op]
  | n + 1, hn => by
      simp only [comb1, MagmaTerm.eval]
      rw [comb1_me1_at_c γ hc n (by omega), hc]
      simp [me1Op, hn]

private theorem tag1_me1_at_c (γ : ℕ → B ⊕ ME1 D) (hc : γ 0 = .inr .c) (s : MSym) :
    (tag1 s).eval (me1Op P A bot) γ = .inr (.cg ((curAlg A bot).cst s)) := by
  have hs := code_lt s
  simp only [tag1, MagmaTerm.eval]
  rw [comb1_me1_at_c P A bot γ hc (code s + 1) (by omega),
      comb1_me1_at_c P A bot γ hc 0 (by omega)]
  simp [me1Op, show code s + 1 ≤ 76 by omega, decode_code]

open Classical in
/-- At `γ 0 = .inr .c` the term `valT y` has the value `oneB` if `y = .inr (.cg ⟨.val d,
_⟩)`, and `zeroB` otherwise. -/
private theorem valT_me1_at_c (γ : ℕ → B ⊕ ME1 D) (hc : γ 0 = .inr .c) (y : B ⊕ ME1 D) :
    rEval (me1Op P A bot) (me1Op P A bot (tagVal.eval (me1Op P A bot) γ) y) =
      if (∃ d : D, y = .inr (.cg ⟨.val d, trivial⟩)) then (.inl P.oneB : B ⊕ ME1 D) else .inl P.zeroB := by
  rw [tagVal, comb1_me1_at_c P A bot γ hc 78 (by omega)]
  cases y with
  | inl b =>
      simp [me1Op, rEval_me1_inr, rVal1]
  | inr e =>
      cases e with
      | cg x =>
          obtain ⟨x, hx⟩ := x
          cases x with
          | val d =>
              rw [ite_eq_left (⟨d, rfl⟩ : ∃ d' : D, (Sum.inr (ME1.cg ⟨.val d, hx⟩) : B ⊕ ME1 D) = .inr (.cg ⟨.val d', trivial⟩))]
              simp [me1Op, Cur.isVal, rEval_me1_inr, rVal1]
          | pap s l =>
              have hnv : ¬ ∃ d' : D, (Sum.inr (ME1.cg ⟨.pap s l, hx⟩) : B ⊕ ME1 D) = .inr (.cg ⟨.val d', trivial⟩) := by
                rintro ⟨d', hd'⟩; cases hd'
              rw [ite_eq_right hnv]
              simp [me1Op, Cur.isVal, rEval_me1_inr, rVal1]
      | sig m =>
          by_cases hm : m = ⟨78, by omega⟩
          · subst hm
            simp [me1Op, rVal1, P.shef_zero_one, rEval_me1_inl]
          · have hne : (ME1.sig ⟨78, by omega⟩ : ME1 D) ≠ .sig m := fun h => by
              cases h; exact hm rfl
            have hstep : me1Op P A bot (.inr (.sig ⟨78, by omega⟩)) (.inr (.sig m)) = .inr .junk0 := by
              simp only [me1Op, ite_eq_right hne]
              simp
            rw [hstep, rEval_me1_inr]
            simp [rVal1]
      | c => simp [me1Op, rEval_me1_inr, rVal1]
      | valOut => simp [me1Op, rEval_me1_inr, rVal1]
      | nbOut => simp [me1Op, rEval_me1_inr, rVal1]
      | junk0 => simp [me1Op, rEval_me1_inr, rVal1]
      | junk1 => simp [me1Op, rEval_me1_inr, rVal1]

/-- Applying a symbol `s` that is not a guard to values `d : Fin (MSym.ar s) →
D` never meets the diagonal `x = y`, and gives `.inr (.cg ⟨.val (A.fn s d), _⟩)`. -/
private theorem fold_me1_pap (s : MSym) (hs : isGuard s = false) :
    ∀ (rest : List D) (l : List D) (_h1 : l.length + rest.length = MSym.ar s) (h2 : l.length < MSym.ar s),
      (rest.map fun d => (Sum.inr (.cg ⟨.val d, trivial⟩) : B ⊕ ME1 D)).foldl (me1Op P A bot)
        (.inr (.cg ⟨.pap s l, h2⟩)) =
      .inr (.cg ⟨.val (A.fn s fun i => (l ++ rest).getD i bot), trivial⟩)
  | [], l, h1, h2 => by simp at h1; omega
  | d :: rest, l, h1, h2 => by
      simp only [List.map_cons, List.foldl_cons]
      have hne : (ME1.cg ⟨.pap s l, h2⟩ : ME1 D) ≠ .cg ⟨.val d, trivial⟩ := fun h => by
        cases h
      have hstep : me1Op P A bot (.inr (.cg ⟨.pap s l, h2⟩)) (.inr (.cg ⟨.val d, trivial⟩)) =
          .inr (.cg ((curAlg A bot).op ⟨.pap s l, h2⟩ ⟨.val d, trivial⟩)) := by
        simp [me1Op, hne, isGuardPap, hs]
      rw [hstep]
      by_cases hr : rest = []
      · subst hr
        simp only [List.length_nil, List.length_cons] at h1
        have hnot : ¬ (l.length + 1 < MSym.ar s) := by omega
        simp [curAlg, curOp, hnot]
      · simp only [List.length_cons] at h1
        have hlt : l.length + 1 < MSym.ar s := by
          have : 0 < rest.length := List.length_pos_of_ne_nil hr
          omega
        have hcur : (curAlg A bot).op ⟨.pap s l, h2⟩ ⟨.val d, trivial⟩ =
            ⟨.pap s (l ++ [d]), by simpa [Cur.ok] using hlt⟩ := by
          apply Subtype.ext; simp [curAlg, curOp, hlt]
        rw [hcur]
        have ih := fold_me1_pap s hs rest (l ++ [d]) (by simp; omega) (by simpa using hlt)
        simpa [List.append_assoc] using ih

private theorem app_me1_values (s : MSym) (hs : isGuard s = false) (d : Fin (MSym.ar s) → D) :
    ((List.ofFn d).map fun v => (Sum.inr (.cg ⟨.val v, trivial⟩) : B ⊕ ME1 D)).foldl
      (me1Op P A bot) (.inr (.cg ((curAlg A bot).cst s))) =
      .inr (.cg ⟨.val (A.fn s d), trivial⟩) := by
  by_cases har : MSym.ar s = 0
  · have hnil : List.ofFn d = [] := by rw [List.ofFn_eq_nil_iff]; exact har
    rw [hnil, List.map_nil, List.foldl_nil]
    congr 1; congr 1; apply Subtype.ext
    simp only [curAlg, curCst, har, ↓reduceIte]
    congr 1; apply congrArg (A.fn s); funext i; exact absurd i.2 (by omega)
  · have hpos : 0 < MSym.ar s := by omega
    have hcst : (curAlg A bot).cst s = ⟨.pap s [], by simpa [Cur.ok] using hpos⟩ := by
      apply Subtype.ext; simp [curAlg, curCst, har]
    rw [hcst]
    have hf := fold_me1_pap P A bot s hs (List.ofFn d) [] (by simp) hpos
    rw [hf]
    congr 1; congr 1; apply Subtype.ext
    simp only [List.nil_append]
    congr 1; apply congrArg (A.fn s); funext i; exact getD_ofFn bot d i

private theorem eval_tr1_values (γ : ℕ → B ⊕ ME1 D) (hc : γ 0 = .inr .c) (β : ℕ → D)
    (hβ : ∀ n, n < 8 → γ (n + 1) = .inr (.cg ⟨.val (β n), trivial⟩)) :
    ∀ p : PT, p.hasGuardB = false → p.varsLtB 8 = true →
      (tr1 (encP p)).eval (me1Op P A bot) γ = .inr (.cg ⟨.val (A.evalP β p), trivial⟩)
  | .var n, _, hv => by
      simp only [Pat.varsLtB, decide_eq_true_eq] at hv
      simpa [encP, tr1, MagmaTerm.eval, Alg.evalP] using hβ n hv
  | .app s ps, hg, hv => by
      simp only [Pat.hasGuardB, Bool.or_eq_false_iff, List.any_eq_false, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq, Bool.not_eq_true] at hg
      simp only [Pat.varsLtB, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at hv
      rw [encP, tr1_foldl, eval_foldl, List.map_map, List.map_ofFn]
      simp only [tr1]
      rw [tag1_me1_at_c P A bot γ hc s]
      have hmap : List.ofFn ((MagmaTerm.eval (me1Op P A bot) γ ∘ tr1) ∘ fun i => encP (ps i)) =
          (List.ofFn fun i => A.evalP β (ps i)).map (fun v => (Sum.inr (.cg ⟨.val v, trivial⟩) : B ⊕ ME1 D)) := by
        rw [List.map_ofFn]
        apply congrArg List.ofFn
        funext i
        exact eval_tr1_values γ hc β hβ (ps i) (hg.2 i) (hv i)
      rw [hmap]
      exact app_me1_values P A bot s hg.1 _

private theorem eval_trG1_values (γ : ℕ → B ⊕ ME1 D) (hc : γ 0 = .inr .c) :
    ∀ t : T, ¬ t.hasGuard →
      (trG1 (enc t)).eval (me1Op P A bot) γ = .inr (.cg ⟨.val (A.evalG t), trivial⟩)
  | .app s args, hg => by
      simp only [GT.hasGuard, not_or, not_exists] at hg
      have hs : isGuard s = false := by simpa using hg.1
      rw [enc, trG1_foldl, eval_foldl, List.map_map, List.map_ofFn]
      simp only [trG1]
      rw [tag1_me1_at_c P A bot γ hc s]
      have hmap : List.ofFn ((MagmaTerm.eval (me1Op P A bot) γ ∘ trG1) ∘ fun i => enc (args i)) =
          (List.ofFn fun i => A.evalG (args i)).map (fun v => (Sum.inr (.cg ⟨.val v, trivial⟩) : B ⊕ ME1 D)) := by
        rw [List.map_ofFn]
        apply congrArg List.ofFn
        funext i
        exact eval_trG1_values γ hc (args i) (hg.2 i)
      rw [hmap]
      exact app_me1_values P A bot s hs _

open Classical in
private theorem obsT_me1_at_c (γ : ℕ → B ⊕ ME1 D) (hc : γ 0 = .inr .c) (d : D) :
    rEval (me1Op P A bot) (me1Op P A bot (tagNb.eval (me1Op P A bot) γ) (.inr (.cg ⟨.val d, trivial⟩))) =
      if d = bot then (.inl P.zeroB : B ⊕ ME1 D) else .inl P.omegaB := by
  rw [tagNb, comb1_me1_at_c P A bot γ hc 77 (by omega)]
  by_cases hd : d = bot
  · subst hd; simp [me1Op, rEval_me1_inr, rVal1]
  · simp [me1Op, hd, rEval_me1_inr, rVal1]

private theorem check_varsLt8 : ∀ a : Fin 19,
    (bigP a).varsLtB 8 = true ∧ (smallP a).varsLtB 8 = true := by decide

/-- `B ⊕ ME1 D` is a model of the law if each of the 19 machine rules holds in the source algebra
`A` (used for rejecting runs) or is cancelled by `sigmaB b ∧ omegaB = zeroB` (used for the infinite
model). -/
theorem me1_models_undecidableLaw
    (hMach : ∀ (a : Fin 19) (β : ℕ → D) (b : B),
      A.evalP β (bigP a) = A.evalP β (smallP a) ∨
      P.shef (P.shef (P.sigmaB b) P.omegaB) (P.shef (P.sigmaB b) P.omegaB) = P.zeroB) :
    MModels (me1Op P A bot) [undecidableLaw] := by
  apply models_tarskiOneLaw_of (me1Op P A bot) baseLaws
  · -- `(ε)` on `Retract`
    intro x hx y hy z hz w hw
    obtain ⟨bx, rfl⟩ := (retract_me1_iff P A bot x).mp hx
    obtain ⟨by_, rfl⟩ := (retract_me1_iff P A bot y).mp hy
    obtain ⟨bz, rfl⟩ := (retract_me1_iff P A bot z).mp hz
    obtain ⟨bw, rfl⟩ := (retract_me1_iff P A bot w).mp hw
    simp only [xorEval_me1_inl]
    exact congrArg Sum.inl (P.eps_xor bx by_ bz bw)
  · -- `a ∧ 1 = a`
    intro a ha u hu
    obtain ⟨ba, rfl⟩ := (retract_me1_iff P A bot a).mp ha
    obtain ⟨bu, rfl⟩ := (retract_me1_iff P A bot u).mp hu
    simp only [oneEval_me1_inl, andEval_me1_inl]
    exact congrArg Sum.inl (P.and_one ba bu)
  · -- `a ∧ (w ⊕ w) = b ∧ (w ⊕ w)`
    intro a ha b hb w hw
    obtain ⟨ba, rfl⟩ := (retract_me1_iff P A bot a).mp ha
    obtain ⟨bb, rfl⟩ := (retract_me1_iff P A bot b).mp hb
    obtain ⟨bw, rfl⟩ := (retract_me1_iff P A bot w).mp hw
    simp only [xorEval_me1_inl, andEval_me1_inl]
    exact congrArg Sum.inl (P.and_zero_const ba bb bw)
  · exact baseLaws_inRetract
  · -- Check all equations in `baseLaws`
    intro r hr γ
    simp only [baseLaws, List.mem_append, List.mem_singleton] at hr
    rcases hr with ((h | h) | h) | h
    · -- 5 ring laws
      simp only [ringLaws, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨b0, hb0⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) (γ 0))
      obtain ⟨b1, hb1⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) (γ 1))
      obtain ⟨b2, hb2⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) (γ 2))
      rcases h with rfl | rfl | rfl | rfl | rfl
      · simp only [rAssoc, eval_andT, eval_rT, MagmaTerm.eval, hb0, hb1, hb2, andEval_me1_inl]
        exact congrArg Sum.inl (P.and_assoc b0 b1 b2)
      · simp only [rComm, eval_andT, eval_rT, MagmaTerm.eval, hb0, hb1, andEval_me1_inl]
        exact congrArg Sum.inl (P.and_comm b0 b1)
      · simp only [rIdem, eval_andT, eval_rT, MagmaTerm.eval, hb0, andEval_me1_inl]
        exact congrArg Sum.inl (P.and_idem b0)
      · simp only [rDistrib, eval_andT, eval_xorT, eval_rT, MagmaTerm.eval, hb0, hb1, hb2, andEval_me1_inl, xorEval_me1_inl]
        exact congrArg Sum.inl (P.and_distrib b0 b1 b2)
      · simp only [rZero, eval_andT, eval_xorT, eval_rT, MagmaTerm.eval, hb0, hb1, andEval_me1_inl, xorEval_me1_inl]
        exact congrArg Sum.inl (P.and_zero_right b0 b1)
    · -- Dedekind law
      subst h
      simp only [dedekindLaw, eval_andT, eval_xorT, rhoT, sigmaT, eval_rT, MagmaTerm.eval]
      obtain ⟨b0, hb0⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) (γ 0))
      obtain ⟨b1, hb1⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) (γ 1))
      rw [hb0, hb1, xorEval_me1_inl, P.xor_self]
      rw [guardT_eval_congr (me1Op P A bot) (γ := γ) (γ' := fun _ => γ 0) rfl, guardT_me1_eval]
      by_cases hc : γ 0 = .inr .c
      · simp only [hc, ↓reduceIte]
        rw [tagF, comb1_me1_at_c P A bot γ hc 79 (by omega),
            tagG, comb1_me1_at_c P A bot γ hc 80 (by omega)]
        have hsig : me1Op P A bot (.inr (.sig ⟨79, by omega⟩)) (.inl b1) = .inl (P.sigmaB b1) := by
          simp [me1Op]
        rw [hsig, rEval_me1_inl, andEval_me1_inl, P.and_one_left]
        have hrho : me1Op P A bot (.inr (.sig ⟨80, by omega⟩)) (.inl (P.sigmaB b1)) = .inl (P.rhoB (P.sigmaB b1)) := by
          simp [me1Op]
        rw [hrho, rEval_me1_inl, P.rho_sigma, xorEval_me1_inl, P.xor_self, andEval_me1_inl, P.and_one_left]
      · simp only [hc, ↓reduceIte]
        obtain ⟨bx, hbx⟩ := (retract_me1_iff P A bot _).mp (xorEval_mem (me1Op P A bot) _ _)
        rw [hbx, andEval_me1_inl, P.and_zero_left]
    · -- Data closure laws
      obtain ⟨s, hs_mem, rfl⟩ := List.mem_map.mp h
      obtain ⟨-, -, hsg⟩ := dataSyms_plain hs_mem
      simp only [dataLaw, eval_andT, eval_xorT, eval_oneT, eval_rT, MagmaTerm.eval]
      obtain ⟨b0, hb0⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) (γ 0))
      rw [hb0, xorEval_me1_inl, P.xor_self]
      -- Check whether `valGuard (MSym.ar s)` evaluates to `zeroB` or `oneB`
      have hfold_zero : ∀ (l : List MagmaTerm),
          l.foldl (fun a v => andEval (me1Op P A bot) a ((valT v).eval (me1Op P A bot) γ)) (.inl P.zeroB) =
            .inl P.zeroB := by
        intro l; induction l with
        | nil => rfl
        | cons v vs ih =>
            simp only [List.foldl_cons]
            obtain ⟨bv, hbv⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) _)
            rw [valT, eval_rT, hbv, andEval_me1_inl, P.and_zero_left, ih]
      by_cases hc : γ 0 = .inr .c
      · by_cases hall : ∀ i : Fin (MSym.ar s), ∃ d : D, γ (i.val + 1) = .inr (.cg ⟨.val d, trivial⟩)
        · choose d hd using hall
          have hvg_one : (valGuard (MSym.ar s)).eval (me1Op P A bot) γ = .inl P.oneB := by
            rw [valGuard, eval_valGuard_fold,
                guardT_eval_congr (me1Op P A bot) (γ := γ) (γ' := fun _ => γ 0) rfl,
                guardT_me1_eval, ite_eq_left hc]
            have hstep : ∀ (l : List MagmaTerm), (∀ v ∈ l, (valT v).eval (me1Op P A bot) γ = .inl P.oneB) →
                l.foldl (fun a v => andEval (me1Op P A bot) a ((valT v).eval (me1Op P A bot) γ)) (.inl P.oneB) =
                  .inl P.oneB := by
              intro l hl; induction l with
              | nil => rfl
              | cons v vs ih =>
                  simp only [List.foldl_cons, hl v (List.mem_cons_self ..), andEval_me1_inl, P.and_one_left]
                  exact ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
            apply hstep
            intro v hv
            obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
            simp only [valT, eval_rT, MagmaTerm.eval]
            rw [valT_me1_at_c P A bot γ hc (γ (i.val + 1)), ite_eq_left ⟨d i, hd i⟩]
          have happ : (appDataT s).eval (me1Op P A bot) γ = .inr (.cg ⟨.val (A.fn s d), trivial⟩) := by
            rw [appDataT, eval_foldl, tag1_me1_at_c P A bot γ hc s]
            have hmap : (argVars (MSym.ar s)).map (MagmaTerm.eval (me1Op P A bot) γ) =
                (List.ofFn d).map (fun v => (Sum.inr (.cg ⟨.val v, trivial⟩) : B ⊕ ME1 D)) := by
              simp only [argVars, List.map_map, List.map_ofFn]
              rw [List.ofFn_eq_map]
              apply List.map_congr_left
              intro i _
              exact hd i
            rw [hmap]
            exact app_me1_values P A bot s hsg d
          rw [hvg_one, valT, eval_rT, MagmaTerm.eval, happ, valT_me1_at_c P A bot γ hc,
              ite_eq_left ⟨A.fn s d, rfl⟩, oneEval_me1_inl, P.shef_self_not,
              xorEval_me1_inl, P.xor_self, andEval_me1_inl, P.and_one_left]
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hvg_zero : (valGuard (MSym.ar s)).eval (me1Op P A bot) γ = .inl P.zeroB := by
            rw [valGuard, eval_valGuard_fold]
            have hkill : ∀ (l : List MagmaTerm) (init : B ⊕ ME1 D), init ∈ Retract (me1Op P A bot) →
                (∃ v ∈ l, (valT v).eval (me1Op P A bot) γ = .inl P.zeroB) →
                l.foldl (fun a v => andEval (me1Op P A bot) a ((valT v).eval (me1Op P A bot) γ)) init =
                  .inl P.zeroB := by
              intro l init hinit ⟨v0, hv0, hv0z⟩
              induction l generalizing init with
              | nil => exact absurd hv0 List.not_mem_nil
              | cons v vs ih =>
                  simp only [List.foldl_cons]
                  rcases List.mem_cons.mp hv0 with rfl | hv'
                  · obtain ⟨bi, rfl⟩ := (retract_me1_iff P A bot init).mp hinit
                    rw [hv0z, andEval_me1_inl, P.and_comm, P.and_zero_left]
                    exact hfold_zero vs
                  · exact ih _ (andEval_mem _ _ _) hv'
            apply hkill _ _ (andEval_mem _ _ _)
            refine ⟨.var (i₀.val + 1), List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩, ?_⟩
            simp only [valT, eval_rT, MagmaTerm.eval]
            rw [valT_me1_at_c P A bot γ hc (γ (i₀.val + 1)), ite_eq_right (by push Not; exact hi₀)]
          rw [hvg_zero]
          obtain ⟨bx, hbx⟩ := (retract_me1_iff P A bot _).mp (xorEval_mem (me1Op P A bot) _ _)
          rw [hbx, andEval_me1_inl, P.and_zero_left]
      · have hvg_zero : (valGuard (MSym.ar s)).eval (me1Op P A bot) γ = .inl P.zeroB := by
          rw [valGuard, eval_valGuard_fold,
              guardT_eval_congr (me1Op P A bot) (γ := γ) (γ' := fun _ => γ 0) rfl,
              guardT_me1_eval, ite_eq_right hc]
          exact hfold_zero _
        rw [hvg_zero]
        obtain ⟨bx, hbx⟩ := (retract_me1_iff P A bot _).mp (xorEval_mem (me1Op P A bot) _ _)
        rw [hbx, andEval_me1_inl, P.and_zero_left]
    · -- 19 guarded machine laws
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
      obtain ⟨-, -, -, -, -, -, -, -, hgb, hgs⟩ := check_shapes a
      obtain ⟨hvb, hvs⟩ := check_varsLt8 a
      simp only [machineLaw, eval_andT, eval_xorT, eval_rT, MagmaTerm.eval]
      obtain ⟨b0, hb0⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) (γ 0))
      rw [hb0, xorEval_me1_inl, P.xor_self]
      have hfold_zero : ∀ (l : List MagmaTerm),
          l.foldl (fun acc v => andEval (me1Op P A bot) acc ((valT v).eval (me1Op P A bot) γ)) (.inl P.zeroB) =
            .inl P.zeroB := by
        intro l; induction l with
        | nil => rfl
        | cons v vs ih =>
            simp only [List.foldl_cons]
            obtain ⟨bv, hbv⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) _)
            rw [valT, eval_rT, hbv, andEval_me1_inl, P.and_zero_left, ih]
      by_cases hc : γ 0 = .inr .c
      · by_cases hall : ∀ i : Fin 8, ∃ d : D, γ (i.val + 1) = .inr (.cg ⟨.val d, trivial⟩)
        · choose d hd using hall
          let β : ℕ → D := fun n => if hn : n < 8 then d ⟨n, hn⟩ else bot
          have hβ : ∀ n, n < 8 → γ (n + 1) = .inr (.cg ⟨.val (β n), trivial⟩) := fun n hn => by
            simpa [β, hn] using hd ⟨n, hn⟩
          obtain ⟨b9, hb9⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) (γ 9))
          have hmg : machineGuard.eval (me1Op P A bot) γ = .inl (P.sigmaB b9) := by
            rw [machineGuard, eval_valGuard_fold]
            have hinit : (andT guardT (sigmaT (rT (.var 9)))).eval (me1Op P A bot) γ = .inl (P.sigmaB b9) := by
              simp only [eval_andT, sigmaT, eval_rT, MagmaTerm.eval, hb9]
              rw [guardT_eval_congr (me1Op P A bot) (γ := γ) (γ' := fun _ => γ 0) rfl,
                  guardT_me1_eval, ite_eq_left hc, tagF, comb1_me1_at_c P A bot γ hc 79 (by omega)]
              have hsig : me1Op P A bot (.inr (.sig ⟨79, by omega⟩)) (.inl b9) = .inl (P.sigmaB b9) := by
                simp [me1Op]
              rw [hsig, rEval_me1_inl, andEval_me1_inl, P.and_one_left]
            rw [hinit]
            have hstep : ∀ (l : List MagmaTerm) (b : B),
                (∀ v ∈ l, (valT v).eval (me1Op P A bot) γ = .inl P.oneB) →
                l.foldl (fun acc v => andEval (me1Op P A bot) acc ((valT v).eval (me1Op P A bot) γ)) (.inl b) =
                  .inl b := by
              intro l b hl; induction l with
              | nil => rfl
              | cons v vs ih =>
                  simp only [List.foldl_cons, hl v (List.mem_cons_self ..), andEval_me1_inl]
                  rw [P.and_comm, P.and_one_left]
                  exact ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
            apply hstep
            intro v hv
            obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
            simp only [valT, eval_rT, MagmaTerm.eval]
            rw [valT_me1_at_c P A bot γ hc (γ (i.val + 1)), ite_eq_left ⟨d i, hd i⟩]
          rw [hmg]
          have hbig := eval_tr1_values P A bot γ hc β hβ (bigP a) hgb hvb
          have hsmall := eval_tr1_values P A bot γ hc β hβ (smallP a) hgs hvs
          simp only [obsT, eval_rT, MagmaTerm.eval]
          rw [hbig, hsmall, obsT_me1_at_c P A bot γ hc, obsT_me1_at_c P A bot γ hc]
          rcases hMach a β b9 with heq | hkill
          · rw [heq]
            split_ifs <;> simp only [xorEval_me1_inl, P.xor_self, andEval_me1_inl] <;>
              (rw [P.and_comm, P.and_zero_left])
          · split_ifs with h1 h2
            · simp only [xorEval_me1_inl, P.xor_self, andEval_me1_inl]
              rw [P.and_comm, P.and_zero_left]
            · simp only [xorEval_me1_inl, andEval_me1_inl]
              rw [P.and_distrib, hkill, P.and_comm, P.and_zero_left, P.xor_self]
            · simp only [xorEval_me1_inl, andEval_me1_inl]
              rw [P.and_distrib, hkill, P.and_comm, P.and_zero_left, P.xor_self]
            · simp only [xorEval_me1_inl, P.xor_self, andEval_me1_inl]
              rw [P.and_comm, P.and_zero_left]
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hmg_zero : machineGuard.eval (me1Op P A bot) γ = .inl P.zeroB := by
            rw [machineGuard, eval_valGuard_fold]
            have hkill : ∀ (l : List MagmaTerm) (init : B ⊕ ME1 D), init ∈ Retract (me1Op P A bot) →
                (∃ v ∈ l, (valT v).eval (me1Op P A bot) γ = .inl P.zeroB) →
                l.foldl (fun acc v => andEval (me1Op P A bot) acc ((valT v).eval (me1Op P A bot) γ)) init =
                  .inl P.zeroB := by
              intro l init hinit ⟨v0, hv0, hv0z⟩
              induction l generalizing init with
              | nil => exact absurd hv0 List.not_mem_nil
              | cons v vs ih =>
                  simp only [List.foldl_cons]
                  rcases List.mem_cons.mp hv0 with rfl | hv'
                  · obtain ⟨bi, rfl⟩ := (retract_me1_iff P A bot init).mp hinit
                    rw [hv0z, andEval_me1_inl, P.and_comm, P.and_zero_left]
                    exact hfold_zero vs
                  · exact ih _ (andEval_mem _ _ _) hv'
            apply hkill _ _ (andEval_mem _ _ _)
            refine ⟨.var (i₀.val + 1), List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩, ?_⟩
            simp only [valT, eval_rT, MagmaTerm.eval]
            rw [valT_me1_at_c P A bot γ hc (γ (i₀.val + 1)), ite_eq_right (by push Not; exact hi₀)]
          rw [hmg_zero]
          obtain ⟨bx, hbx⟩ := (retract_me1_iff P A bot _).mp (xorEval_mem (me1Op P A bot) _ _)
          rw [hbx, andEval_me1_inl, P.and_zero_left]
      · have hmg_zero : machineGuard.eval (me1Op P A bot) γ = .inl P.zeroB := by
          rw [machineGuard, eval_valGuard_fold]
          have hinit : (andT guardT (sigmaT (rT (.var 9)))).eval (me1Op P A bot) γ = .inl P.zeroB := by
            simp only [eval_andT]
            rw [guardT_eval_congr (me1Op P A bot) (γ := γ) (γ' := fun _ => γ 0) rfl,
                guardT_me1_eval, ite_eq_right hc]
            obtain ⟨bs, hbs⟩ := (retract_me1_iff P A bot _).mp (rEval_mem (me1Op P A bot) _)
            rw [sigmaT, eval_rT, hbs, andEval_me1_inl, P.and_zero_left]
          rw [hinit]; exact hfold_zero _
        rw [hmg_zero]
        obtain ⟨bx, hbx⟩ := (retract_me1_iff P A bot _).mp (xorEval_mem (me1Op P A bot) _ _)
        rw [hbx, andEval_me1_inl, P.and_zero_left]

/-- At the assignment `fun _ => .inr .c` the two terms have the values `.inl P.omegaB` and
`.inl P.zeroB`. So they differ if `A.evalG (inputT (enCode cU) e) ≠ bot` and `A.evalG accT = bot`.
-/
theorem me1_separates (e : ℕ)
    (hin : A.evalG (inputT (enCode cU) e) ≠ bot) (hacc : A.evalG accT = bot) :
    (lawInputTerm e).eval (me1Op P A bot) (fun _ => .inr .c) ≠
      lawAcceptTerm.eval (me1Op P A bot) (fun _ => .inr .c) := by
  simp only [lawInputTerm, lawAcceptTerm, eval_andT, obsT, eval_rT, MagmaTerm.eval]
  rw [guardT_me1_eval, ite_eq_left rfl,
      eval_trG1_values P A bot _ rfl _ (inputT_noGuard _ (dataG_enCode cU) e),
      eval_trG1_values P A bot _ rfl _ (by simp [accT, GT.hasGuard, isGuard]),
      obsT_me1_at_c P A bot _ rfl, obsT_me1_at_c P A bot _ rfl,
      ite_eq_right hin, ite_eq_left hacc,
      andEval_me1_inl, andEval_me1_inl, P.and_one_left, P.and_one_left]
  exact fun h => P.omega_ne_zero (Sum.inl.inj h)

end ParametricModel

/-! ## 6. Finite models for rejecting runs (`B = Bool`) -/

def boolParam : BoolParam Bool where
  shef a b := !(a && b)
  zeroB := false
  oneB := true
  omegaB := true
  sigmaB := id
  rhoB := id
  not_not := by decide
  shef_zero_one := by decide
  shef_one_zero := by decide
  shef_self_not := by decide
  eps_xor := by decide
  and_one := by decide
  and_zero_const := by decide
  and_assoc := by decide
  and_comm := by decide
  and_idem := by decide
  and_distrib := by decide
  and_zero_right := by decide
  and_zero_left := by decide
  and_one_left := by decide
  xor_self := by decide
  rho_sigma := by decide
  omega_ne_zero := by decide

/-- If `1 ∈ U e`, a finite model of the law separates `lawInputTerm e` from `lawAcceptTerm`. -/
theorem undecidableLaw_finSep_of_reject {e : ℕ} (h : 1 ∈ U e) :
    FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm := by
  obtain ⟨D, hD, A, bot, hS, hfg, hne⟩ := strict_finite_of_reject h
  have _ : Finite D := hD
  have hfinSum : Finite (Bool ⊕ ME1 D) :=
    Finite.of_injective (f := fun x : Bool ⊕ ME1 D => match x with
      | .inl b => (b, none)
      | .inr e => (false, some e)) (by
      intro x y hxy; cases x <;> cases y <;> simp at hxy <;> simp [hxy])
  refine ⟨Bool ⊕ ME1 D, hfinSum, me1Op boolParam A bot, ?_, fun _ => .inr .c, ?_⟩
  · apply me1_models_undecidableLaw
    intro a β _
    left
    have hm := hS.models (gRule a) (mem_gRule a) β
    rwa [show (gRule a).lhs = guardP a (bigP a) from rfl,
         show (gRule a).rhs = guardP a (smallP a) from rfl,
         evalP_guardP A (fun ρ args => (hfg ρ args).1) a β,
         evalP_guardP A (fun ρ args => (hfg ρ args).1) a β] at hm
  · have hacc_bot : A.evalG accT = bot := by
      rw [← hS.acc]
      simp only [Alg.evalG, accT]
      congr 1; funext i; exact absurd i.2 (by simp [MSym.ar])
    have hin_ne : A.evalG (inputT (enCode cU) e) ≠ bot := by
      rwa [← hacc_bot]
    exact me1_separates boolParam A bot e hin_ne hacc_bot

/-! ## 7. One countable model for all inputs (`B = EvConst`, `D = Bool`) -/

/-- Countable Boolean algebra of eventually constant Boolean sequences (finite and cofinite
subsets of `ℕ`). -/
abbrev EvConst := { f : ℕ → Bool // ∃ N : ℕ, ∀ n ≥ N, f n = f N }

def evShef (a b : EvConst) : EvConst :=
  ⟨fun n => !(a.1 n && b.1 n), by
    obtain ⟨Na, ha⟩ := a.2
    obtain ⟨Nb, hb⟩ := b.2
    refine ⟨max Na Nb, fun n hn => ?_⟩
    dsimp only
    rw [ha n (le_trans (le_max_left _ _) hn), hb n (le_trans (le_max_right _ _) hn),
        ha (max Na Nb) (le_max_left _ _), hb (max Na Nb) (le_max_right _ _)]⟩

def evZero : EvConst := ⟨fun _ => false, ⟨0, fun _ _ => rfl⟩⟩
def evOne : EvConst := ⟨fun _ => true, ⟨0, fun _ _ => rfl⟩⟩
def evOmega : EvConst := ⟨fun n => n == 0, ⟨1, fun n hn => by
  have : n ≠ 0 := by omega
  simp [this]⟩⟩

def evSigma (a : EvConst) : EvConst :=
  ⟨fun n => match n with | 0 => false | k + 1 => a.1 k, by
    obtain ⟨N, hN⟩ := a.2
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact hN k (by omega)⟩

def evRho (a : EvConst) : EvConst :=
  ⟨fun n => a.1 (n + 1), by
    obtain ⟨N, hN⟩ := a.2
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [hN (n + 1) (by omega), hN (N + 1) (by omega)]⟩

/-- `EvConst` is countable (injects into `ℕ × List Bool` by recording `(N, [f 0, ..., f N])`). -/
theorem countable_EvConst : Countable EvConst := by
  classical
  let enc : EvConst → ℕ × List Bool := fun a =>
    let N := Classical.choose a.2
    (N, List.ofFn fun i : Fin (N + 1) => a.1 i.val)
  apply Function.Injective.countable (f := enc)
  intro a b hab
  simp only [enc, Prod.mk.injEq] at hab
  obtain ⟨hN, hL⟩ := hab
  apply Subtype.ext; funext n
  have ha := Classical.choose_spec a.2
  have hb := Classical.choose_spec b.2
  set Na := Classical.choose a.2
  set Nb := Classical.choose b.2
  have hget : ∀ k (hk : k < Na + 1), a.1 k = b.1 k := by
    intro k hk
    have h1 := congrArg (fun l => l[k]?) hL
    simp only [List.getElem?_ofFn, hk, ↓reduceDIte, show k < Nb + 1 by omega] at h1
    exact Option.some.inj h1
  by_cases hn : n ≤ Na
  · exact hget n (by omega)
  · rw [ha n (by omega), hb n (by omega), ← hN]
    exact hget Na (by omega)

def evConstParam : BoolParam EvConst where
  shef := evShef
  zeroB := evZero
  oneB := evOne
  omegaB := evOmega
  sigmaB := evSigma
  rhoB := evRho
  not_not := fun x => Subtype.ext (funext fun n => by simp [evShef])
  shef_zero_one := Subtype.ext (funext fun _ => rfl)
  shef_one_zero := Subtype.ext (funext fun _ => rfl)
  shef_self_not := fun x => Subtype.ext (funext fun n => by simp [evShef, evOne])
  eps_xor := fun x y z w => Subtype.ext (funext fun n => by
    simp only [evShef]
    cases x.1 n <;> cases y.1 n <;> cases z.1 n <;> cases w.1 n <;> rfl)
  and_one := fun a u => Subtype.ext (funext fun n => by
    simp only [evShef]
    cases a.1 n <;> cases u.1 n <;> rfl)
  and_zero_const := fun a b w => Subtype.ext (funext fun n => by
    simp only [evShef]
    cases a.1 n <;> cases b.1 n <;> cases w.1 n <;> rfl)
  and_assoc := fun a b c => Subtype.ext (funext fun n => by
    simp only [evShef]
    cases a.1 n <;> cases b.1 n <;> cases c.1 n <;> rfl)
  and_comm := fun a b => Subtype.ext (funext fun n => by
    simp only [evShef]
    cases a.1 n <;> cases b.1 n <;> rfl)
  and_idem := fun a => Subtype.ext (funext fun n => by
    simp only [evShef]
    cases a.1 n <;> rfl)
  and_distrib := fun a b c => Subtype.ext (funext fun n => by
    simp only [evShef]
    cases a.1 n <;> cases b.1 n <;> cases c.1 n <;> rfl)
  and_zero_right := fun a w => Subtype.ext (funext fun n => by
    simp only [evShef]
    cases a.1 n <;> cases w.1 n <;> rfl)
  and_zero_left := fun a => Subtype.ext (funext fun n => by
    simp only [evShef, evZero]
    cases a.1 n <;> rfl)
  and_one_left := fun a => Subtype.ext (funext fun n => by
    simp only [evShef, evOne]
    cases a.1 n <;> rfl)
  xor_self := fun a => Subtype.ext (funext fun n => by
    simp only [evShef, evZero]
    cases a.1 n <;> rfl)
  rho_sigma := fun b => Subtype.ext (funext fun _ => rfl)
  omega_ne_zero := fun h => by
    have h0 := congrArg (fun a : EvConst => a.1 0) h
    simp [evOmega, evZero] at h0

/-- Minimal 2-element source algebra separating `N(...)` (`true`) from `acc` (`false`). -/
def infSrcAlg : Alg msig Bool where
  fn s _ := match s with | .acc => false | _ => true

/-- The carrier of a countable model that separates `lawInputTerm e` from
`lawAcceptTerm` for every `e`. -/
abbrev InfCarrier := EvConst ⊕ ME1 Bool

noncomputable def infOp : InfCarrier → InfCarrier → InfCarrier :=
  me1Op evConstParam infSrcAlg false

theorem countable_InfCarrier : Countable InfCarrier := by
  have _ : Countable EvConst := countable_EvConst
  have _ : Countable (ME1 Bool) := inferInstance
  obtain ⟨f1, hf1⟩ := exists_injective_nat EvConst
  obtain ⟨f2, hf2⟩ := exists_injective_nat (ME1 Bool)
  apply Function.Injective.countable (f := fun x : InfCarrier => match x with
    | .inl b => 2 * f1 b
    | .inr e => 2 * f2 e + 1)
  intro x y hxy
  cases x <;> cases y <;> simp at hxy
  · exact congrArg Sum.inl (hf1 (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (hf2 (by omega))

/-- One countable model of the law separates `lawInputTerm e` from
`lawAcceptTerm` at one assignment, for every `e`. -/
theorem undecidableLaw_fixed_infinite_separator :
    Countable InfCarrier ∧
    MModels infOp [undecidableLaw] ∧
    ∀ e : ℕ, (lawInputTerm e).eval infOp (fun _ => .inr .c) ≠ lawAcceptTerm.eval infOp (fun _ => .inr .c) := by
  refine ⟨countable_InfCarrier, ?_, ?_⟩
  · apply me1_models_undecidableLaw
    intro _ _ b
    right
    apply Subtype.ext; funext n
    cases n <;> simp [evConstParam, evShef, evSigma, evOmega, evZero]
  · intro e
    exact me1_separates evConstParam infSrcAlg false e (by simp [inputT, Alg.evalG, infSrcAlg]) rfl

/-- The 1-generated submagma of `(InfCarrier, infOp)` generated by the sole base point `.inr .c`. -/
def GenInf : Type :=
  { x : InfCarrier // ∃ t : MagmaTerm, (∀ n, n ≠ 0 → t.occurs n = false) ∧
      t.eval infOp (fun _ => .inr .c) = x }

def generator : GenInf :=
  ⟨.inr .c, .var 0, fun n hn => by simp [MagmaTerm.occurs, Ne.symm hn], rfl⟩

noncomputable def genOp (x y : GenInf) : GenInf :=
  ⟨infOp x.1 y.1, by
    obtain ⟨tx, htx, heqx⟩ := x.2
    obtain ⟨ty, hty, heqy⟩ := y.2
    refine ⟨.ap tx ty, fun n hn => ?_, ?_⟩
    · simp [MagmaTerm.occurs, htx n hn, hty n hn]
    · simp only [MagmaTerm.eval, heqx, heqy]⟩

theorem genOp_eval_val (γ : ℕ → GenInf) :
    ∀ t : MagmaTerm, (t.eval genOp γ).1 = t.eval infOp (fun n => (γ n).1)
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.eval, genOp, genOp_eval_val γ a, genOp_eval_val γ b]

/-- The same with a model generated by one element, at its generator `generator`. -/
theorem undecidableLaw_fixed_one_generated_separator :
    Countable GenInf ∧
    (∀ x : GenInf, ∃ t : MagmaTerm, (∀ n, n ≠ 0 → t.occurs n = false) ∧ t.eval genOp (fun _ => generator) = x) ∧
    MModels genOp [undecidableLaw] ∧
    ∀ e : ℕ, (lawInputTerm e).eval genOp (fun _ => generator) ≠ lawAcceptTerm.eval genOp (fun _ => generator) := by
  have hInf := undecidableLaw_fixed_infinite_separator
  have _ : Countable InfCarrier := hInf.1
  have hCount : Countable GenInf := Function.Injective.countable Subtype.val_injective
  refine ⟨hCount, ?_, ?_, ?_⟩
  · rintro ⟨x, t, ht, rfl⟩
    refine ⟨t, ht, Subtype.ext ?_⟩
    rw [genOp_eval_val]
    rfl
  · intro r hr γ
    apply Subtype.ext
    rw [genOp_eval_val, genOp_eval_val]
    exact hInf.2.1 r hr (fun n => (γ n).1)
  · intro e heq
    have hval := congrArg Subtype.val heq
    rw [genOp_eval_val, genOp_eval_val] at hval
    exact hInf.2.2 e hval

/-- `lawInputTerm e ≈ lawAcceptTerm` is not a consequence of the law, for any `e`. -/
theorem undecidableLaw_always_separated (e : ℕ) : ¬ Derives [undecidableLaw] (lawInputTerm e) lawAcceptTerm := by
  intro hd
  obtain ⟨_, hmod, hsep⟩ := undecidableLaw_fixed_infinite_separator
  exact hsep e (sound hd infOp hmod (fun _ => .inr .c))

/-! ## 8. Undecidability -/

/-- Finite separation for the law `undecidableLaw` is not computable. -/
theorem undecidableLaw_finSep_not_computable :
    ¬ ComputablePred (fun e => FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm) := by
  intro hc
  exact U_inseparable ⟨fun e => ¬ FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm, hc.not,
    fun _ h => undecidableLaw_not_finSep_of_accept h, fun _ h hn => hn (undecidableLaw_finSep_of_reject h)⟩

/-- One law in one binary operation, without constants, and a sequence of pairs of terms in one
variable: no pair is derivably equal, and finite separation of the pairs is not computable. -/
theorem undecidableLaw_not_derives_and_finSep_not_computable :
    (∀ e n, n ≠ 0 → (lawInputTerm e).occurs n = false ∧ lawAcceptTerm.occurs n = false) ∧
    (∀ e, ¬ Derives [undecidableLaw] (lawInputTerm e) lawAcceptTerm) ∧
    ¬ ComputablePred (fun e => FinSepM [undecidableLaw] (lawInputTerm e) lawAcceptTerm) :=
  ⟨undecidableLaw_terms_one_var, undecidableLaw_always_separated, undecidableLaw_finSep_not_computable⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Undecidable
