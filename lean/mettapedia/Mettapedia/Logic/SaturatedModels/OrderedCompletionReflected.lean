module

public import Mettapedia.Logic.SaturatedModels.OrderedCompletionCert
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-!
# Zero-Trust Reflected Ordered-Completion & Under-Approximation DTA Checker

Provides a **computable, structurally recursive, kernel-verified reflected verifier** connecting
concrete ordered-completion and pumping-ray / 2-state under-approximation DTA certificates
directly to the mathematical theorems in `OrderedTRSModel`, `TermOrders`, and
`OrderedCompletionCert`:

1. **Computable Structurally Recursive Ground & Open Order Checkers** (`kboGroundGtBool`,
   `lpoGroundGtBool`, `kboGtBool`, `lpoGtBool`) proved exact/sound wrt `TermOrders.kboGroundGt`,
   `lpoGroundGt`, `kboGt`, `lpoGt` (using list-based sums and nested structural recursion so
   Lean's kernel evaluates them directly without `Finset` or well-founded recursion overhead).
2. **Computable Pattern Matcher & Ground Normal-Form Checker** (`matchGroundAux`, `isNormalBool`)
   with **strict extra-variable safety**: equations whose RHS introduces variables not in the LHS
   conservatively fail `notRootReducibleBy` rather than risking unsound ground-instance skipping.
3. **Computable Reflected `GJ` & Ground-Reduction Checker** (`checkEqCert`, `checkKBOCert`,
   `checkLPOCert`, `checkGJ`, `checkGroundSteps`) + **Kernel-Fast Extended Critical-Pair Coverage**
   (`extendedCriticalPairsStruct` via `unifyTotalStructural`, proved equal to
   `extendedCriticalPairs`), unified into `verifyOrderedModelCert_sound`.
4. **Computable Reflected 2-State Under-Approximation DTA / Pumping-Ray Infinitude Checker**
   (`checkPumpingRay`) directly bound to `symEqsList E`, proved sound via
   `ordered_infinite_termModel_of_pumping_ray`.
5. **Original-Signature Subalgebra Preservation & Exact Separation Control**:
   - `origSubalgebra_infinite_of_no_finite_model`: for purely equational clause sets `P`,
     if `P` has no finite model, then the `Σ₀`-generated subalgebra of EVERY model `M ⊨ P`
     is necessarily infinite.
   - `ExtendedFiniteSubalgebraControl`: explicit counterexample (`m(x,y)=x, a≠b` extended with
     fresh unary `s(x)=x+1` on `ℕ`) where the extended model is infinite while the `Σ₀`-generated
     subalgebra has exact cardinality 2.
6. **Kernel-Checked Authentic Positive & Negative Controls** (pure kernel `decide`, zero
   `native_decide`, zero `sorry`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.OrderedReflected

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.OrderedCompletion
open _root_.Relation (ReflTransGen)

/-! ## Section 1: Computable Ground Equality, Matching, Weights, and Variable Operations -/

section ReflectedOps

variable {σ : LPSignature}

/-- Structural helper: sum a `Nat`-valued function over `Fin n` via `List.finRange`. -/
def finSum {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

private theorem list_foldl_add {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

theorem finSum_eq_finsetSum {n : ℕ} (f : Fin n → ℕ) :
    finSum f = ∑ i : Fin n, f i := by
  unfold finSum
  rw [list_foldl_add, Nat.zero_add]
  have h1 : (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := by
    change (Finset.univ : Finset (Fin n)).sum f = _
    have huniv : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := by
      simp [Finset.univ, Fintype.elems]
    rw [Finset.sum, huniv, Multiset.map_coe, Multiset.sum_coe]
  exact h1.symm

/-- Decidable structural equality on `GroundTerm σ`. -/
def gtermEq [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    GroundTerm σ → GroundTerm σ → Bool
  | .const c₁, .const c₂ => decide (c₁ = c₂)
  | .app f₁ as₁, .app f₂ as₂ =>
      if h : f₁ = f₂ then
        (List.finRange _).all fun i => gtermEq (as₁ i) (as₂ (h ▸ i))
      else false
  | _, _ => false

theorem gtermEq_iff [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    ∀ {s t : GroundTerm σ}, gtermEq s t = true ↔ s = t
  | .const c₁, .const c₂ => by simp [gtermEq]
  | .app f₁ as₁, .app f₂ as₂ => by
      constructor
      · intro h
        unfold gtermEq at h
        split at h
        next hf =>
          subst hf
          simp only [List.all_eq_true] at h
          congr 1; funext i
          exact (gtermEq_iff (s := as₁ i) (t := as₂ i)).mp (h i (List.mem_finRange i))
        next => cases h
      · intro h
        cases h
        simp only [gtermEq, ↓reduceDIte, List.all_eq_true]
        intro i _
        exact (gtermEq_iff (s := as₁ i) (t := as₁ i)).mpr rfl
  | .const _, .app _ _ | .app _ _, .const _ => by simp [gtermEq]

/-- Decidable structural equality on `Term σ`. -/
def termEq [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    Term σ → Term σ → Bool
  | .var x, .var y => decide (x = y)
  | .const c₁, .const c₂ => decide (c₁ = c₂)
  | .app f₁ ts₁, .app f₂ ts₂ =>
      if h : f₁ = f₂ then
        (List.finRange _).all fun i => termEq (ts₁ i) (ts₂ (h ▸ i))
      else false
  | _, _ => false

theorem termEq_iff [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    ∀ {s t : Term σ}, termEq s t = true ↔ s = t
  | .var x, .var y => by simp [termEq]
  | .const c₁, .const c₂ => by simp [termEq]
  | .app f₁ ts₁, .app f₂ ts₂ => by
      constructor
      · intro h
        unfold termEq at h
        split at h
        next hf =>
          subst hf
          simp only [List.all_eq_true] at h
          congr 1; funext i
          exact (termEq_iff (s := ts₁ i) (t := ts₂ i)).mp (h i (List.mem_finRange i))
        next => cases h
      · intro h
        cases h
        simp only [termEq, ↓reduceDIte, List.all_eq_true]
        intro i _
        exact (termEq_iff (s := ts₁ i) (t := ts₁ i)).mpr rfl
  | .var _, .const _ | .var _, .app _ _ | .const _, .var _ | .const _, .app _ _
  | .app _ _, .var _ | .app _ _, .const _ => by simp [termEq]

/-- Check if variable `x` occurs in `t`. -/
def varInTerm [DecidableEq σ.vars] (x : σ.vars) : Term σ → Bool
  | .var y => decide (y = x)
  | .const _ => false
  | .app _ ts => (List.finRange _).any fun i => varInTerm x (ts i)

theorem varInTerm_iff [DecidableEq σ.vars] {x : σ.vars} :
    ∀ {t : Term σ}, varInTerm x t = true ↔ varOccurs x t
  | .var y => by simp [varInTerm, varOccurs, eq_comm]
  | .const _ => by simp [varInTerm, varOccurs]
  | .app _ ts => by
      simp only [varInTerm, varOccurs, List.any_eq_true, List.mem_finRange, true_and]
      exact exists_congr fun i => varInTerm_iff

/-- List of all variables occurring in `t` (possibly with duplicates). -/
def termVarsList : Term σ → List σ.vars
  | .var x => [x]
  | .const _ => []
  | .app _ ts => (List.finRange _).flatMap fun i => termVarsList (ts i)

theorem mem_termVarsList_iff {x : σ.vars} : ∀ {t : Term σ}, x ∈ termVarsList t ↔ varOccurs x t
  | .var y => by simp [termVarsList, varOccurs, eq_comm]
  | .const _ => by simp [termVarsList, varOccurs]
  | .app _ ts => by
      simp only [termVarsList, varOccurs, List.mem_flatMap, List.mem_finRange, true_and]
      exact exists_congr fun i => mem_termVarsList_iff

/-- Kernel-fast `varCount` using `finSum`. -/
def varCountFast [DecidableEq σ.vars] (x : σ.vars) : Term σ → ℕ
  | .var y => if y = x then 1 else 0
  | .const _ => 0
  | .app _ ts => finSum fun i => varCountFast x (ts i)

theorem varCountFast_eq [DecidableEq σ.vars] (x : σ.vars) :
    ∀ t : Term σ, varCountFast x t = varCount x t
  | .var y => by simp [varCountFast, varCount, eq_comm]
  | .const _ => rfl
  | .app f ts => by
      simp only [varCountFast, varCount, finSum_eq_finsetSum]
      exact Finset.sum_congr rfl fun i _ => varCountFast_eq x (ts i)

/-- Kernel-fast `KBOSpec.groundWeight` using `finSum`. -/
def groundWeightFast (spec : KBOSpec σ) : GroundTerm σ → ℕ
  | .const c => spec.symWeight (.inl c)
  | .app f as => spec.symWeight (.inr f) + finSum fun i => groundWeightFast spec (as i)

theorem groundWeightFast_eq (spec : KBOSpec σ) :
    ∀ t : GroundTerm σ, groundWeightFast spec t = spec.groundWeight t
  | .const _ => rfl
  | .app f as => by
      simp only [groundWeightFast, KBOSpec.groundWeight, finSum_eq_finsetSum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => groundWeightFast_eq spec (as i)

/-- Kernel-fast `KBOSpec.termWeight` using `finSum`. -/
def termWeightFast (spec : KBOSpec σ) : Term σ → ℕ
  | .var _ => spec.w0
  | .const c => spec.symWeight (.inl c)
  | .app f ts => spec.symWeight (.inr f) + finSum fun i => termWeightFast spec (ts i)

theorem termWeightFast_eq (spec : KBOSpec σ) :
    ∀ t : Term σ, termWeightFast spec t = spec.termWeight t
  | .var _ => rfl
  | .const _ => rfl
  | .app f ts => by
      simp only [termWeightFast, KBOSpec.termWeight, finSum_eq_finsetSum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => termWeightFast_eq spec (ts i)

/-- Check whether every variable of `rhs` occurs in `lhs` (standard no-extra-variable condition). -/
def varsSubset [DecidableEq σ.vars] (rhs lhs : Term σ) : Bool :=
  match rhs with
  | .var x => varInTerm x lhs
  | .const _ => true
  | .app _ ts => (List.finRange _).all fun i => varsSubset (ts i) lhs

theorem varsSubset_spec [DecidableEq σ.vars] {rhs lhs : Term σ} (h : varsSubset rhs lhs = true) :
    ∀ x, varInTerm x rhs = true → varInTerm x lhs = true := by
  induction rhs with
  | var y =>
      intro x hx
      simp only [varInTerm, decide_eq_true_eq] at hx
      subst hx; exact h
  | const _ => intro _ hx; simp [varInTerm] at hx
  | app _ ts ih =>
      intro x hx
      simp only [varInTerm, List.any_eq_true] at hx
      simp only [varsSubset, List.all_eq_true] at h
      obtain ⟨i, _, hxi⟩ := hx
      exact ih i (h i (List.mem_finRange i)) x hxi

/-- Check `∀ x, varCount x t ≤ varCount x s` by checking only `x ∈ termVarsList t`. -/
def varCountLeAll [DecidableEq σ.vars] (t s : Term σ) : Bool :=
  (termVarsList t).all fun x => decide (varCountFast x t ≤ varCountFast x s)

theorem varCountLeAll_sound [DecidableEq σ.vars] {t s : Term σ} (h : varCountLeAll t s = true) :
    ∀ x : σ.vars, varCount x t ≤ varCount x s := by
  intro x
  by_cases hocc : varOccurs x t
  · have hmem : x ∈ termVarsList t := mem_termVarsList_iff.mpr hocc
    have hle := List.all_eq_true.mp h x hmem
    simp only [decide_eq_true_eq, varCountFast_eq] at hle
    exact hle
  · have hz : varCount x t = 0 := by
      by_contra hne
      exact hocc ((varCount_pos_iff_varOccurs x t).mp (Nat.pos_of_ne_zero hne))
    rw [hz]; exact Nat.zero_le _

/-- Check `∀ x, varCount x s = varCount x t`. -/
def varCountEqAll [DecidableEq σ.vars] (s t : Term σ) : Bool :=
  varCountLeAll s t && varCountLeAll t s

theorem varCountEqAll_sound [DecidableEq σ.vars] {s t : Term σ} (h : varCountEqAll s t = true) :
    ∀ x : σ.vars, varCount x s = varCount x t := by
  simp only [varCountEqAll, Bool.and_eq_true] at h
  intro x
  exact Nat.le_antisymm (varCountLeAll_sound h.1 x) (varCountLeAll_sound h.2 x)

/-- Lookup variable `x` in a ground binding list. -/
def envLookup [DecidableEq σ.vars] (env : List (σ.vars × GroundTerm σ)) (x : σ.vars) :
    Option (GroundTerm σ) :=
  match env with
  | [] => none
  | (y, g) :: rest => if y = x then some g else envLookup rest x

/-- Ground matching of open pattern `pat` against ground term `tgt`, threading binding list `env`. -/
def matchGroundAux [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    Term σ → GroundTerm σ → List (σ.vars × GroundTerm σ) → Option (List (σ.vars × GroundTerm σ))
  | .var x, g, env =>
      match envLookup env x with
      | none => some ((x, g) :: env)
      | some g' => if gtermEq g' g then some env else none
  | .const c₁, .const c₂, env => if c₁ = c₂ then some env else none
  | .app f₁ ps, .app f₂ gs, env =>
      if h : f₁ = f₂ then
        (List.finRange _).foldlM (fun acc i => matchGroundAux (ps i) (gs (h ▸ i)) acc) env
      else none
  | _, _, _ => none

/-- Check whether an existing grounding `γ` agrees with all bindings in `env`. -/
def EnvAgrees [DecidableEq σ.vars] (γ : Grounding σ) (env : List (σ.vars × GroundTerm σ)) : Prop :=
  ∀ x g, envLookup env x = some g → γ x = g

theorem envAgrees_cons [DecidableEq σ.vars] {γ : Grounding σ}
    {env : List (σ.vars × GroundTerm σ)} {x : σ.vars} {g : GroundTerm σ}
    (h1 : γ x = g) (h2 : EnvAgrees γ env) : EnvAgrees γ ((x, g) :: env) := by
  intro y gy hy
  simp only [envLookup] at hy
  split_ifs at hy with hxy
  · cases hy; exact hxy ▸ h1
  · exact h2 y gy hy

/-- **Completeness of `matchGroundAux`**: if `γ.groundTerm pat = tgt` and `EnvAgrees γ env`,
    then `matchGroundAux pat tgt env` MUST succeed (and preserve `EnvAgrees γ`)! -/
theorem matchGroundAux_complete
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {γ : Grounding σ} :
    ∀ (pat : Term σ) (tgt : GroundTerm σ) (env : List (σ.vars × GroundTerm σ)),
      γ.groundTerm pat = tgt → EnvAgrees γ env →
      ∃ env', matchGroundAux pat tgt env = some env' ∧ EnvAgrees γ env' ∧
        (∀ x, (envLookup env x).isSome = true → envLookup env' x = envLookup env x) ∧
        (∀ x, varInTerm x pat = true → (envLookup env' x).isSome = true)
  | .var x, g, env, heq, hagr => by
      simp only [Grounding.groundTerm] at heq
      cases hlk : envLookup env x with
      | none =>
          refine ⟨(x, g) :: env, by simp [matchGroundAux, hlk], envAgrees_cons heq hagr, ?_, ?_⟩
          · intro y hy
            simp only [envLookup]
            split_ifs with hxy
            · subst hxy; rw [hlk] at hy; cases hy
            · rfl
          · intro y hy
            simp only [varInTerm, decide_eq_true_eq] at hy
            subst hy; simp [envLookup]
      | some g' =>
          have hg' : g' = g := (hagr x g' hlk).symm.trans heq
          subst hg'
          refine ⟨env, by simp [matchGroundAux, hlk, (gtermEq_iff (s := g') (t := g')).mpr rfl],
            hagr, fun _ _ => rfl, ?_⟩
          intro y hy
          simp only [varInTerm, decide_eq_true_eq] at hy
          subst hy; simp [hlk]
  | .const c₁, .const c₂, env, heq, hagr => by
      simp only [Grounding.groundTerm, GroundTerm.const.injEq] at heq
      subst heq
      exact ⟨env, by simp [matchGroundAux], hagr, fun _ _ => rfl, fun _ h => by simp [varInTerm] at h⟩
  | .const _, .app _ _, _, heq, _ => by cases heq
  | .app _ _, .const _, _, heq, _ => by cases heq
  | .app f₁ ps, .app f₂ gs, env, heq, hagr => by
      simp only [Grounding.groundTerm, GroundTerm.app.injEq] at heq
      obtain ⟨rfl, hargs⟩ := heq
      have hargs' : ∀ i, γ.groundTerm (ps i) = gs i := fun i => congrFun (eq_of_heq hargs) i
      have hfold : ∀ (idxs : List (Fin (σ.functionArity f₁))) (e0 : List (σ.vars × GroundTerm σ)),
          EnvAgrees γ e0 →
          ∃ e1, idxs.foldlM (fun acc i => matchGroundAux (ps i) (gs i) acc) e0 = some e1 ∧
            EnvAgrees γ e1 ∧
            (∀ x, (envLookup e0 x).isSome = true → envLookup e1 x = envLookup e0 x) ∧
            (∀ i ∈ idxs, ∀ x, varInTerm x (ps i) = true → (envLookup e1 x).isSome = true) := by
        intro idxs
        induction idxs with
        | nil =>
            intro e0 he0
            exact ⟨e0, rfl, he0, fun _ _ => rfl, fun _ h => by cases h⟩
        | cons hd tl ihtl =>
            intro e0 he0
            obtain ⟨em, hm, hagrm, hpresm, hvarhd⟩ := matchGroundAux_complete (ps hd) (gs hd) e0 (hargs' hd) he0
            obtain ⟨e1, h1, hagr1, hpres1, hvartl⟩ := ihtl em hagrm
            refine ⟨e1, ?_, hagr1, ?_, ?_⟩
            · simp only [List.foldlM_cons, hm]; exact h1
            · intro x hx
              have hx1 := hpresm x hx
              have hx1_some : (envLookup em x).isSome = true := by rw [hx1]; exact hx
              exact (hpres1 x hx1_some).trans hx1
            · intro i hi x hx
              rcases List.mem_cons.mp hi with rfl | htl
              · have hsome := hvarhd x hx
                rw [hpres1 x hsome]; exact hsome
              · exact hvartl i htl x hx
      obtain ⟨env', hfold_eq, hagr', hpres', hvars'⟩ := hfold (List.finRange _) env hagr
      refine ⟨env', ?_, hagr', hpres', ?_⟩
      · simp only [matchGroundAux, ↓reduceDIte, hfold_eq]
      · intro x hx
        simp only [varInTerm, List.any_eq_true] at hx
        obtain ⟨i, hi, hxi⟩ := hx
        exact hvars' i hi x hxi

/-- Instantiate `t` using ground environment `env` (returns `none` if an unbound var occurs). -/
def applyGroundEnv [DecidableEq σ.vars] (env : List (σ.vars × GroundTerm σ)) :
    Term σ → Option (GroundTerm σ)
  | .var x => envLookup env x
  | .const c => some (.const c)
  | .app f ts =>
      match (List.finRange _).mapM (fun i => applyGroundEnv env (ts i)) with
      | none => none
      | some gs =>
          if h : gs.length = σ.functionArity f then
            some (.app f fun i => gs[i.val]'(by omega))
          else none

theorem applyGroundEnv_eq [DecidableEq σ.vars] {γ : Grounding σ}
    {env : List (σ.vars × GroundTerm σ)} (hagr : EnvAgrees γ env) :
    ∀ (t : Term σ), (∀ x, varInTerm x t = true → (envLookup env x).isSome = true) →
      applyGroundEnv env t = some (γ.groundTerm t)
  | .var x, h => by
      have hsome := h x (by simp [varInTerm])
      cases hlk : envLookup env x with
      | none => rw [hlk] at hsome; cases hsome
      | some g =>
          have := hagr x g hlk
          simp [applyGroundEnv, hlk, Grounding.groundTerm, this]
  | .const c, _ => rfl
  | .app f ts, h => by
      have hsub : ∀ i : Fin (σ.functionArity f), applyGroundEnv env (ts i) = some (γ.groundTerm (ts i)) := by
        intro i
        exact applyGroundEnv_eq hagr (ts i) fun x hx =>
          h x (by simp only [varInTerm, List.any_eq_true]; exact ⟨i, List.mem_finRange i, hx⟩)
      have hmap : (List.finRange (σ.functionArity f)).mapM (fun i => applyGroundEnv env (ts i)) =
          some ((List.finRange (σ.functionArity f)).map (fun i => γ.groundTerm (ts i))) := by
        have : ∀ (l : List (Fin (σ.functionArity f))),
            l.mapM (fun i => applyGroundEnv env (ts i)) = some (l.map fun i => γ.groundTerm (ts i)) := by
          intro l
          induction l with
          | nil => rfl
          | cons hd tl ih =>
              simp only [List.mapM_cons, hsub hd, ih, List.map_cons]
              rfl
        exact this (List.finRange _)
      simp only [applyGroundEnv, hmap, List.length_map, List.length_finRange, ↓reduceDIte,
        Grounding.groundTerm, Option.some.injEq]
      congr 1; funext i
      simp [List.getElem_map, List.getElem_finRange]

theorem applyGroundEnv_sound [DecidableEq σ.vars] {env : List (σ.vars × GroundTerm σ)}
    (d₀ : GroundTerm σ) :
    ∀ {t : Term σ} {g : GroundTerm σ},
      applyGroundEnv env t = some g →
      Grounding.groundTerm (fun x => (envLookup env x).getD d₀) t = g
  | .var x, g, h => by
      simp only [applyGroundEnv] at h
      simp [Grounding.groundTerm, h]
  | .const c, g, h => by
      simp only [applyGroundEnv, Option.some.injEq] at h
      subst h; rfl
  | .app f ts, g, h => by
      simp only [applyGroundEnv] at h
      cases hmap : (List.finRange _).mapM (fun i => applyGroundEnv env (ts i)) with
      | none => rw [hmap] at h; cases h
      | some gs =>
          rw [hmap] at h
          dsimp only at h
          split_ifs at h with hlen
          cases h
          simp only [Grounding.groundTerm, GroundTerm.app.injEq, heq_eq_eq, true_and]
          funext i
          have hmem : ∀ (l : List (Fin (σ.functionArity f))) (ys : List (GroundTerm σ)),
              l.mapM (fun j => applyGroundEnv env (ts j)) = some ys →
              ∀ (k : ℕ) (hk1 : k < l.length) (hk2 : k < ys.length),
                applyGroundEnv env (ts l[k]) = some ys[k] := by
            intro l
            induction l with
            | nil => intro _ _ k hk1; cases hk1
            | cons hd tl ih =>
                intro ys hm k hk1 hk2
                simp only [List.mapM_cons] at hm
                cases h1 : applyGroundEnv env (ts hd) with
                | none => rw [h1] at hm; cases hm
                | some y0 =>
                    rw [h1] at hm
                    cases h2 : tl.mapM (fun j => applyGroundEnv env (ts j)) with
                    | none => rw [h2] at hm; cases hm
                    | some ytl =>
                        rw [h2] at hm
                        cases hm
                        cases k with
                        | zero => exact h1
                        | succ k' => exact ih ytl h2 k' (by simpa using hk1) (by simpa using hk2)
          have hstep := hmem (List.finRange _) gs hmap i.val
            (by simp [i.isLt]) (by omega)
          simp only [List.getElem_finRange] at hstep
          exact applyGroundEnv_sound d₀ hstep

/-! ## Section 2: Computable Structurally Recursive Ground & Open Order Checkers (KBO and LPO) -/

/-- Index-based lexicographic comparison on `Fin n` (keeps recursive calls structurally guarded!). -/
def finLexIdxBool {n : ℕ} (eqAt gtAt : Fin n → Bool) : Bool :=
  let rec go : (k : ℕ) → k ≤ n → Bool
    | 0, _ => false
    | k + 1, hk =>
        let idx : Fin n := ⟨n - (k + 1), by omega⟩
        if eqAt idx then go k (by omega)
        else gtAt idx
  go n le_rfl

/-- Forward soundness of `finLexIdxBool` requires NO irreflexivity or disjointness! -/
theorem finLexIdxBool_sound {n : ℕ} {eqAt gtAt : Fin n → Bool} {EqP GtP : Fin n → Prop}
    (heq : ∀ i, eqAt i = true → EqP i)
    (hgt : ∀ i, gtAt i = true → GtP i)
    (h : finLexIdxBool eqAt gtAt = true) :
    ∃ i : Fin n, (∀ j : Fin n, j < i → EqP j) ∧ GtP i := by
  suffices hgo : ∀ (k : ℕ) (hk : k ≤ n),
      finLexIdxBool.go eqAt gtAt k hk = true →
        ∃ i : Fin n, n - k ≤ i.val ∧ (∀ j : Fin n, n - k ≤ j.val → j < i → EqP j) ∧ GtP i by
    obtain ⟨i, _, hpre, hi⟩ := hgo n le_rfl h
    exact ⟨i, fun j hj => hpre j (by omega) hj, hi⟩
  intro k
  induction k with
  | zero => intro _ h0; simp [finLexIdxBool.go] at h0
  | succ m ih =>
      intro hk hm
      let idx : Fin n := ⟨n - (m + 1), by omega⟩
      unfold finLexIdxBool.go at hm
      dsimp only at hm
      split_ifs at hm with heq_idx
      · obtain ⟨i, hi_ge, hi_pre, hi_gt⟩ := ih (by omega) hm
        refine ⟨i, by omega, fun j hj1 hj2 => ?_, hi_gt⟩
        by_cases hjm : j.val = n - (m + 1)
        · have hji : j = idx := Fin.ext hjm
          rw [hji]; exact heq idx heq_idx
        · exact hi_pre j (by omega) hj2
      · exact ⟨idx, by dsimp [idx]; omega,
          fun j hj1 hj2 => by
            have hlt : j.val < n - (m + 1) := hj2
            omega, hgt idx hm⟩

theorem finLexIdxBool_iff {n : ℕ} {eqAt gtAt : Fin n → Bool} {EqP GtP : Fin n → Prop}
    (heq : ∀ i, eqAt i = true ↔ EqP i)
    (hgt : ∀ i, gtAt i = true ↔ GtP i)
    (hdisj : ∀ i, EqP i → ¬ GtP i) :
    finLexIdxBool eqAt gtAt = true ↔
      ∃ i : Fin n, (∀ j : Fin n, j < i → EqP j) ∧ GtP i := by
  constructor
  · exact finLexIdxBool_sound (fun i => (heq i).mp) (fun i => (hgt i).mp)
  · suffices hgo : ∀ (k : ℕ) (hk : k ≤ n),
        (∃ i : Fin n, n - k ≤ i.val ∧ (∀ j : Fin n, n - k ≤ j.val → j < i → EqP j) ∧ GtP i) →
        finLexIdxBool.go eqAt gtAt k hk = true by
      rintro ⟨i, hpre, hgi⟩
      exact hgo n le_rfl ⟨i, by omega, fun j _ hj => hpre j hj, hgi⟩
    intro k
    induction k with
    | zero => rintro _ ⟨i, hi, _, _⟩; omega
    | succ m ih =>
        rintro hk ⟨i, hi_ge, hi_pre, hi_gt⟩
        let idx : Fin n := ⟨n - (m + 1), by omega⟩
        unfold finLexIdxBool.go
        dsimp only
        split_ifs with heq_idx
        · have hae : EqP idx := (heq idx).mp heq_idx
          have hne : i.val ≠ n - (m + 1) := by
            intro hEq
            have hii : i = idx := Fin.ext hEq
            rw [hii] at hi_gt
            exact hdisj idx hae hi_gt
          exact ih (by omega) ⟨i, by omega, fun j hj1 hj2 => hi_pre j (by omega) hj2, hi_gt⟩
        · have hne : ¬ EqP idx := fun h => heq_idx ((heq idx).mpr h)
          by_cases hEq : i.val = n - (m + 1)
          · have hii : i = idx := Fin.ext hEq
            rw [hii] at hi_gt
            exact (hgt idx).mpr hi_gt
          · exact absurd
              (hi_pre idx (by dsimp [idx]; omega) (by show idx.val < i.val; dsimp [idx]; omega)) hne

/-- Computable ground KBO comparison `kboGroundGtBool spec s t` (pure structural recursion on `s`!). -/
def kboGroundGtBool [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : KBOSpec σ) : GroundTerm σ → GroundTerm σ → Bool
  | .const c₁, .const c₂ =>
      let w1 := spec.symWeight (.inl c₁)
      let w2 := spec.symWeight (.inl c₂)
      decide (w2 < w1) || (decide (w2 = w1) && decide (spec.prec (.inl c₂) < spec.prec (.inl c₁)))
  | .const c₁, .app f₂ as₂ =>
      let w1 := spec.symWeight (.inl c₁)
      let w2 := groundWeightFast spec (.app f₂ as₂)
      decide (w2 < w1) || (decide (w2 = w1) && decide (spec.prec (.inr f₂) < spec.prec (.inl c₁)))
  | .app f₁ as₁, .const c₂ =>
      let w1 := groundWeightFast spec (.app f₁ as₁)
      let w2 := spec.symWeight (.inl c₂)
      decide (w2 < w1) || (decide (w2 = w1) && decide (spec.prec (.inl c₂) < spec.prec (.inr f₁)))
  | .app f₁ as₁, .app f₂ as₂ =>
      let w1 := groundWeightFast spec (.app f₁ as₁)
      let w2 := groundWeightFast spec (.app f₂ as₂)
      decide (w2 < w1) ||
      (decide (w2 = w1) &&
        (decide (spec.prec (.inr f₂) < spec.prec (.inr f₁)) ||
          if h : f₁ = f₂ then
            finLexIdxBool
              (fun i => gtermEq (as₁ i) (as₂ (h ▸ i)))
              (fun i => kboGroundGtBool spec (as₁ i) (as₂ (h ▸ i)))
          else false))

theorem kboGroundGtBool_iff [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : KBOSpec σ) :
    ∀ s t : GroundTerm σ, kboGroundGtBool spec s t = true ↔ kboGroundGt spec s t
  | .const c₁, .const c₂ => by
      simp [kboGroundGtBool, kboGroundGt, KBOSpec.groundWeight, groundHead]
  | .const c₁, .app f₂ as₂ => by
      simp [kboGroundGtBool, kboGroundGt, groundWeightFast_eq, KBOSpec.groundWeight, groundHead]
  | .app f₁ as₁, .const c₂ => by
      simp [kboGroundGtBool, kboGroundGt, groundWeightFast_eq, KBOSpec.groundWeight]
  | .app f₁ as₁, .app f₂ as₂ => by
      unfold kboGroundGtBool kboGroundGt
      simp only [groundWeightFast_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ?_))
      by_cases hf : f₁ = f₂
      · subst hf
        have hlex := finLexIdxBool_iff
          (EqP := fun i => as₁ i = as₂ i)
          (GtP := fun i => kboGroundGt spec (as₁ i) (as₂ i))
          (fun i => gtermEq_iff)
          (fun i => kboGroundGtBool_iff spec (as₁ i) (as₂ i))
          (fun i heq hgt => by rw [heq] at hgt; exact kboGroundGt_irrefl spec _ hgt)
        have hL : (if h : f₁ = f₁ then
            finLexIdxBool (fun i => gtermEq (as₁ i) (as₂ (h ▸ i)))
              (fun i => kboGroundGtBool spec (as₁ i) (as₂ (h ▸ i))) else false) =
            finLexIdxBool (fun i => gtermEq (as₁ i) (as₂ i))
              (fun i => kboGroundGtBool spec (as₁ i) (as₂ i)) := by simp
        rw [hL, hlex]
        constructor
        · rintro ⟨i, hi_eq, hi_gt⟩; exact ⟨rfl, i, hi_eq, hi_gt⟩
        · rintro ⟨_, i, hi_eq, hi_gt⟩; exact ⟨i, hi_eq, hi_gt⟩
      · have hL : (if h : f₁ = f₂ then
            finLexIdxBool (fun i => gtermEq (as₁ i) (as₂ (h ▸ i)))
              (fun i => kboGroundGtBool spec (as₁ i) (as₂ (h ▸ i))) else false) = false := by
          simp [hf]
        rw [hL]
        simp only [Bool.false_eq_true, false_iff, not_exists]
        exact fun h => absurd h hf

/-- Computable ground LPO comparison `lpoGroundGtBool spec s t` via **nested structural recursion**
    (outer on `s`, inner on `t`), so Lean's kernel reduces it natively! -/
def lpoGroundGtBool [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) : GroundTerm σ → GroundTerm σ → Bool
  | .const c =>
      let rec goConst : GroundTerm σ → Bool
        | .const d => decide (spec.prec (.inl d) < spec.prec (.inl c))
        | .app g ts =>
            decide (spec.prec (.inr g) < spec.prec (.inl c)) &&
            (List.finRange _).all fun j => goConst (ts j)
      goConst
  | .app f as =>
      let subGt : Fin (σ.functionArity f) → GroundTerm σ → Bool :=
        fun i => lpoGroundGtBool spec (as i)
      let rec goApp : GroundTerm σ → Bool
        | .const d =>
            ((List.finRange _).any fun i => gtermEq (as i) (.const d) || subGt i (.const d)) ||
            decide (spec.prec (.inl d) < spec.prec (.inr f))
        | .app g bs =>
            ((List.finRange _).any fun i => gtermEq (as i) (.app g bs) || subGt i (.app g bs)) ||
            (decide (spec.prec (.inr g) < spec.prec (.inr f)) &&
              (List.finRange _).all fun j => goApp (bs j)) ||
            (if h : f = g then
              finLexIdxBool
                (fun i => gtermEq (as i) (bs (h ▸ i)))
                (fun i => subGt i (bs (h ▸ i))) &&
              (List.finRange _).all fun j => goApp (bs j)
            else false)
      goApp

theorem lpoGroundGtBool_iff [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) (s : GroundTerm σ) :
    ∀ t : GroundTerm σ, lpoGroundGtBool spec s t = true ↔ lpoGroundGt spec s t := by
  induction s with
  | const c =>
      intro t
      induction t with
      | const d =>
          unfold lpoGroundGtBool lpoGroundGtBool.goConst lpoGroundGt
          simp
      | app g ts iht =>
          change (decide (spec.prec (.inr g) < spec.prec (.inl c)) &&
            (List.finRange _).all fun j => lpoGroundGtBool spec (.const c) (ts j)) = true ↔ _
          unfold lpoGroundGt
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
            true_implies]
          exact and_congr Iff.rfl (forall_congr' fun j => iht j)
  | app f as ihs =>
      intro t
      induction t with
      | const d =>
          change (((List.finRange _).any fun i =>
              gtermEq (as i) (.const d) || lpoGroundGtBool spec (as i) (.const d)) ||
            decide (spec.prec (.inl d) < spec.prec (.inr f))) = true ↔ _
          unfold lpoGroundGt
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
            decide_eq_true_eq, gtermEq_iff]
          refine or_congr (exists_congr fun i => or_congr Iff.rfl (ihs i (.const d))) Iff.rfl
      | app g bs iht =>
          change (((List.finRange _).any fun i =>
              gtermEq (as i) (.app g bs) || lpoGroundGtBool spec (as i) (.app g bs)) ||
            (decide (spec.prec (.inr g) < spec.prec (.inr f)) &&
              (List.finRange _).all fun j => lpoGroundGtBool spec (.app f as) (bs j)) ||
            (if h : f = g then
              finLexIdxBool
                (fun i => gtermEq (as i) (bs (h ▸ i)))
                (fun i => lpoGroundGtBool spec (as i) (bs (h ▸ i))) &&
              (List.finRange _).all fun j => lpoGroundGtBool spec (.app f as) (bs j)
            else false)) = true ↔ _
          unfold lpoGroundGt
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
            List.mem_finRange, true_and, true_implies, decide_eq_true_eq, gtermEq_iff]
          have h1 : (∃ i, as i = .app g bs ∨ lpoGroundGtBool spec (as i) (.app g bs) = true) ↔
              (∃ i, as i = .app g bs ∨ lpoGroundGt spec (as i) (.app g bs)) :=
            exists_congr fun i => or_congr Iff.rfl (ihs i (.app g bs))
          have h2 : (spec.prec (.inr g) < spec.prec (.inr f) ∧
              ∀ j, lpoGroundGtBool spec (.app f as) (bs j) = true) ↔
              (spec.prec (.inr g) < spec.prec (.inr f) ∧ ∀ j, lpoGroundGt spec (.app f as) (bs j)) :=
            and_congr Iff.rfl (forall_congr' fun j => iht j)
          have h3 : (if h : f = g then
              finLexIdxBool
                (fun i => gtermEq (as i) (bs (h ▸ i)))
                (fun i => lpoGroundGtBool spec (as i) (bs (h ▸ i))) &&
              (List.finRange _).all fun j => lpoGroundGtBool spec (.app f as) (bs j)
            else false) = true ↔
            (∃ h : f = g,
              (∃ i : Fin (σ.functionArity f),
                (∀ k : Fin (σ.functionArity f), k < i → as k = (h ▸ bs) k) ∧
                lpoGroundGt spec (as i) ((h ▸ bs) i)) ∧
              ∀ j, lpoGroundGt spec (.app f as) (bs j)) := by
            by_cases hf : f = g
            · subst hf
              have hlex := finLexIdxBool_iff
                (EqP := fun i => as i = bs i)
                (GtP := fun i => lpoGroundGt spec (as i) (bs i))
                (fun i => gtermEq_iff)
                (fun i => ihs i (bs i))
                (fun i heq hgt => by rw [heq] at hgt; exact lpoGroundGt_irrefl spec _ hgt)
              have hL : (if h : f = f then
                  finLexIdxBool (fun i => gtermEq (as i) (bs (h ▸ i)))
                    (fun i => lpoGroundGtBool spec (as i) (bs (h ▸ i))) &&
                  (List.finRange _).all fun j => lpoGroundGtBool spec (.app f as) (bs j)
                else false) =
                (finLexIdxBool (fun i => gtermEq (as i) (bs i))
                  (fun i => lpoGroundGtBool spec (as i) (bs i)) &&
                (List.finRange _).all fun j => lpoGroundGtBool spec (.app f as) (bs j)) := by simp
              rw [hL, Bool.and_eq_true, List.all_eq_true, hlex]
              constructor
              · rintro ⟨hlex', hall⟩; exact ⟨rfl, hlex', fun j => (iht j).mp (hall j (List.mem_finRange j))⟩
              · rintro ⟨_, hlex', hall⟩; exact ⟨hlex', fun j _ => (iht j).mpr (hall j)⟩
            · have hL : (if h : f = g then
                  finLexIdxBool (fun i => gtermEq (as i) (bs (h ▸ i)))
                    (fun i => lpoGroundGtBool spec (as i) (bs (h ▸ i))) &&
                  (List.finRange _).all fun j => lpoGroundGtBool spec (.app f as) (bs j)
                else false) = false := by simp [hf]
              rw [hL]
              simp only [Bool.false_eq_true, false_iff, not_exists]
              exact fun h => absurd h hf
          rw [or_assoc]
          exact or_congr h1 (or_congr h2 h3)

/-- Computable open KBO checker `kboGtBool spec s t` (pure structural recursion on `s`!). -/
def kboGtBool [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : KBOSpec σ) : Term σ → Term σ → Bool
  | .var _, _ => false
  | .const _, .var _ => false
  | .const c, .const d =>
      let wc := spec.symWeight (.inl c)
      let wd := spec.symWeight (.inl d)
      decide (wd < wc) || (decide (wd = wc) && decide (spec.prec (.inl d) < spec.prec (.inl c)))
  | .const c, .app g ts =>
      (termVarsList (.app g ts)).isEmpty &&
      let wc := spec.symWeight (.inl c)
      let wg := termWeightFast spec (.app g ts)
      (decide (wg < wc) || (decide (wg = wc) && decide (spec.prec (.inr g) < spec.prec (.inl c))))
  | .app f ss, .var y =>
      varInTerm y (.app f ss) &&
      let wf := termWeightFast spec (.app f ss)
      (decide (spec.w0 < wf) ||
        (decide (spec.w0 = wf) && decide (σ.functionArity f = 1) && decide (spec.symWeight (.inr f) = 0)))
  | .app f ss, .const d =>
      let wf := termWeightFast spec (.app f ss)
      let wd := spec.symWeight (.inl d)
      decide (wd < wf) || (decide (wd = wf) && decide (spec.prec (.inl d) < spec.prec (.inr f)))
  | .app f ss, .app g ts =>
      varCountLeAll (.app g ts) (.app f ss) &&
      let wf := termWeightFast spec (.app f ss)
      let wg := termWeightFast spec (.app g ts)
      (decide (wg < wf) ||
        (decide (wg = wf) &&
          (decide (spec.prec (.inr g) < spec.prec (.inr f)) ||
            if h : f = g then
              finLexIdxBool
                (fun i => termEq (ss i) (ts (h ▸ i)))
                (fun i => kboGtBool spec (ss i) (ts (h ▸ i)))
            else false)))

theorem kboGtBool_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : KBOSpec σ) :
    ∀ {s t : Term σ}, kboGtBool spec s t = true → kboGt spec s t
  | .var _, _, h => by cases h
  | .const _, .var _, h => by cases h
  | .const c, .const d, h => by
      unfold kboGtBool at h; unfold kboGt
      simpa [KBOSpec.termWeight] using h
  | .const c, .app g ts, h => by
      unfold kboGtBool at h; unfold kboGt
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff,
        termWeightFast_eq] at h
      refine ⟨fun x => ?_, by simpa [KBOSpec.termWeight] using h.2⟩
      by_contra hne
      have hocc : varOccurs x (.app g ts) := (varCount_pos_iff_varOccurs x _).mp (Nat.pos_of_ne_zero hne)
      have hmem : x ∈ termVarsList (.app g ts) := mem_termVarsList_iff.mpr hocc
      rw [h.1] at hmem; cases hmem
  | .app f ss, .var y, h => by
      unfold kboGtBool at h; unfold kboGt
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, varInTerm_iff,
        termWeightFast_eq] at h
      have hvc : ∀ x : σ.vars, varCount x (.var y) ≤ varCount x (.app f ss) := fun x => by
        by_cases hxy : y = x
        · subst hxy
          have hpos : 0 < varCount y (.app f ss) := (varCount_pos_iff_varOccurs y (.app f ss)).mpr h.1
          rw [show varCount y (.var y) = 1 from by simp [varCount]]
          omega
        · rw [show varCount x (.var y) = 0 from by simp [varCount, hxy]]
          exact Nat.zero_le _
      refine ⟨hvc, ?_⟩
      rcases h.2 with hlt | ⟨⟨heq, har⟩, hw0⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, har, hw0, h.1⟩
  | .app f ss, .const d, h => by
      unfold kboGtBool at h; unfold kboGt
      simpa [termWeightFast_eq, KBOSpec.termWeight] using h
  | .app f ss, .app g ts, h => by
      unfold kboGtBool at h; unfold kboGt
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, termWeightFast_eq] at h
      refine ⟨varCountLeAll_sound h.1, ?_⟩
      rcases h.2 with hlt | ⟨heq, hcase⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        rcases hcase with hprec | hlex
        · exact Or.inl hprec
        · right
          by_cases hf : f = g
          · subst hf
            simp only [↓reduceDIte] at hlex
            obtain ⟨i, hi_eq, hi_gt⟩ := finLexIdxBool_sound
              (EqP := fun i => ss i = ts i)
              (GtP := fun i => kboGt spec (ss i) (ts i))
              (fun i h => termEq_iff.mp h)
              (fun i h => kboGtBool_sound spec h)
              hlex
            exact ⟨rfl, i, hi_eq, hi_gt⟩
          · simp only [hf, ↓reduceDIte, Bool.false_eq_true] at hlex

/-- Computable open LPO checker `lpoGtBool spec s t` via **nested structural recursion**
    (outer on `s`, inner on `t`), kernel-reducible! -/
def lpoGtBool [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) : Term σ → Term σ → Bool
  | .var _ => fun _ => false
  | .const c =>
      let rec goConst : Term σ → Bool
        | .var _ => false
        | .const d => decide (spec.prec (.inl d) < spec.prec (.inl c))
        | .app g ts =>
            decide (spec.prec (.inr g) < spec.prec (.inl c)) &&
            (List.finRange _).all fun j => goConst (ts j)
      goConst
  | .app f ss =>
      let subGt : Fin (σ.functionArity f) → Term σ → Bool :=
        fun i => lpoGtBool spec (ss i)
      let rec goApp : Term σ → Bool
        | .var y =>
            (List.finRange _).any fun i => termEq (ss i) (.var y) || subGt i (.var y)
        | .const d =>
            ((List.finRange _).any fun i => termEq (ss i) (.const d) || subGt i (.const d)) ||
            decide (spec.prec (.inl d) < spec.prec (.inr f))
        | .app g ts =>
            ((List.finRange _).any fun i => termEq (ss i) (.app g ts) || subGt i (.app g ts)) ||
            (decide (spec.prec (.inr g) < spec.prec (.inr f)) &&
              (List.finRange _).all fun j => goApp (ts j)) ||
            (if h : f = g then
              finLexIdxBool
                (fun i => termEq (ss i) (ts (h ▸ i)))
                (fun i => subGt i (ts (h ▸ i))) &&
              (List.finRange _).all fun j => goApp (ts j)
            else false)
      goApp

theorem lpoGtBool_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) (s : Term σ) :
    ∀ {t : Term σ}, lpoGtBool spec s t = true → lpoGt spec s t := by
  induction s with
  | var _ => intro _ h; cases h
  | const c =>
      intro t
      induction t with
      | var _ => intro h; cases h
      | const d =>
          intro h
          unfold lpoGtBool lpoGtBool.goConst at h
          unfold lpoGt
          exact decide_eq_true_eq.mp h
      | app g ts iht =>
          intro h
          change (decide (spec.prec (.inr g) < spec.prec (.inl c)) &&
            (List.finRange _).all fun j => lpoGtBool spec (.const c) (ts j)) = true at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
            true_implies] at h
          unfold lpoGt
          exact ⟨h.1, fun j => iht j (h.2 j)⟩
  | app f ss ihs =>
      intro t
      induction t with
      | var y =>
          intro h
          change ((List.finRange _).any fun i =>
            termEq (ss i) (.var y) || lpoGtBool spec (ss i) (.var y)) = true at h
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true, termEq_iff] at h
          obtain ⟨i, hi | hgt⟩ := h
          · unfold lpoGt; exact ⟨i, Or.inl hi⟩
          · unfold lpoGt; exact ⟨i, Or.inr (ihs i hgt)⟩
      | const d =>
          intro h
          change (((List.finRange _).any fun i =>
              termEq (ss i) (.const d) || lpoGtBool spec (ss i) (.const d)) ||
            decide (spec.prec (.inl d) < spec.prec (.inr f))) = true at h
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
            decide_eq_true_eq, termEq_iff] at h
          unfold lpoGt
          rcases h with ⟨i, hi | hgt⟩ | hp
          · exact Or.inl ⟨i, Or.inl hi⟩
          · exact Or.inl ⟨i, Or.inr (ihs i hgt)⟩
          · exact Or.inr hp
      | app g ts iht =>
          intro h
          change (((List.finRange _).any fun i =>
              termEq (ss i) (.app g ts) || lpoGtBool spec (ss i) (.app g ts)) ||
            (decide (spec.prec (.inr g) < spec.prec (.inr f)) &&
              (List.finRange _).all fun j => lpoGtBool spec (.app f ss) (ts j)) ||
            (if hf : f = g then
              finLexIdxBool
                (fun i => termEq (ss i) (ts (hf ▸ i)))
                (fun i => lpoGtBool spec (ss i) (ts (hf ▸ i))) &&
              (List.finRange _).all fun j => lpoGtBool spec (.app f ss) (ts j)
            else false)) = true at h
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
            List.mem_finRange, true_and, true_implies, decide_eq_true_eq, termEq_iff] at h
          unfold lpoGt
          rcases h with (⟨i, hi | hgt⟩ | ⟨hp, hall⟩) | hlex
          · exact Or.inl ⟨i, Or.inl hi⟩
          · exact Or.inl ⟨i, Or.inr (ihs i hgt)⟩
          · exact Or.inr (Or.inl ⟨hp, fun j => iht j (hall j)⟩)
          · by_cases hf : f = g
            · subst hf
              simp only [↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
                true_implies] at hlex
              obtain ⟨i, hi_eq, hi_gt⟩ := finLexIdxBool_sound
                (EqP := fun i => ss i = ts i)
                (GtP := fun i => lpoGt spec (ss i) (ts i))
                (fun i h => termEq_iff.mp h)
                (fun i h => ihs i h)
                hlex.1
              exact Or.inr (Or.inr ⟨rfl, ⟨i, hi_eq, hi_gt⟩, fun j => iht j (hlex.2 j)⟩)
            · simp only [hf, ↓reduceDIte, Bool.false_eq_true] at hlex

/-! ## Section 3: Reflected Ground Normal-Form Checker (`isNormalBool`) & Soundness -/

/-- Check whether `u` is NOT root-reducible by equation `eq` under ground order `gtBool`.
    **Extra-variable safety**: if `eq.right` contains any variable NOT in `eq.left`, we
    conservatively require that `eq.left` does NOT match `u` at all! -/
def notRootReducibleBy [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (gtBool : GroundTerm σ → GroundTerm σ → Bool)
    (eq : Equation σ) (u : GroundTerm σ) : Bool :=
  match matchGroundAux eq.left u [] with
  | none => true
  | some env =>
      if varsSubset eq.right eq.left then
        match applyGroundEnv env eq.right with
        | some r => !gtBool u r
        | none => false
      else false

/-- Check whether ground term `t` is normal wrt ALL equations in `symEqsList E`. -/
def isNormalBool [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ)) (gtBool : GroundTerm σ → GroundTerm σ → Bool) :
    GroundTerm σ → Bool
  | .const c => (symEqsList E).all fun eq => notRootReducibleBy gtBool eq (.const c)
  | .app f as =>
      ((symEqsList E).all fun eq => notRootReducibleBy gtBool eq (.app f as)) &&
      (List.finRange _).all fun i => isNormalBool E gtBool (as i)

theorem notRootReducibleBy_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {O : TotalGroundOrder σ} {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    {eq : Equation σ} {u : GroundTerm σ}
    (hok : notRootReducibleBy gtBool eq u = true)
    (γ : Grounding σ) (hu : γ.groundTerm eq.left = u) :
    ¬ O.lt (γ.groundTerm eq.right) u := by
  obtain ⟨env, hmatch, hagr, _, hvars⟩ :=
    matchGroundAux_complete eq.left u [] hu (fun _ _ h => by cases h)
  simp only [notRootReducibleBy, hmatch] at hok
  split_ifs at hok with hsub
  · have hright : applyGroundEnv env eq.right = some (γ.groundTerm eq.right) :=
      applyGroundEnv_eq hagr eq.right fun x hx => hvars x (varsSubset_spec hsub x hx)
    rw [hright] at hok
    simp only [Bool.not_eq_true'] at hok
    intro hlt
    exact Bool.noConfusion (((hgt u (γ.groundTerm eq.right)).mpr hlt).symm.trans hok)

/-- **Soundness of `isNormalBool`**: if `isNormalBool E gtBool t = true`, then `t` is genuinely
    `IsNormal (GroundOrderedStep {e | e ∈ E} O)` (handles BOTH standard and extra-variable rules)! -/
theorem isNormalBool_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    {t : GroundTerm σ} (hnorm : isNormalBool E gtBool t = true) :
    IsNormal (GroundOrderedStep {e | e ∈ E} O) t := by
  intro v ⟨eq, heq, γ, c, hlt, ht, hv⟩
  clear hv
  have hmem : eq ∈ symEqsList E := (mem_symEqsList_iff E eq).mpr heq
  induction c generalizing t with
  | hole =>
      simp only [GroundCtx.fill_hole] at ht
      have hall : ∀ e ∈ symEqsList E, notRootReducibleBy gtBool e t = true := by
        cases t with
        | const _ => exact List.all_eq_true.mp hnorm
        | app _ _ =>
            simp only [isNormalBool, Bool.and_eq_true] at hnorm
            exact List.all_eq_true.mp hnorm.1
      exact notRootReducibleBy_sound hgt (hall eq hmem) γ ht.symm (ht ▸ hlt)
  | app f args pos inner ih =>
      simp only [GroundCtx.fill] at ht
      subst ht
      simp only [isNormalBool, Bool.and_eq_true, List.all_eq_true] at hnorm
      have hsub := hnorm.2 pos (List.mem_finRange pos)
      simp only [Function.update_self] at hsub
      exact ih hsub rfl

/-! ## Section 4: Computable Reflected 2-State Under-Approximation DTA / Pumping-Ray Checker -/

/-- Abstract pattern-avoidance test against a ground term. -/
def mayMatchGround [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (pat : Term σ) (g : GroundTerm σ) : Bool :=
  (matchGroundAux pat g []).isSome

theorem mayMatchGround_complete
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {γ : Grounding σ} {pat : Term σ} {g : GroundTerm σ}
    (h : γ.groundTerm pat = g) : mayMatchGround pat g = true := by
  obtain ⟨env, hm, _, _, _⟩ := matchGroundAux_complete pat g [] h (fun _ _ h0 => by cases h0)
  simp [mayMatchGround, hm]

/-- Over-approximating pattern match against state `q` of the 2-state ray `(c0, pf, sibs, pos)`. -/
def mayMatchRay [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (c0 : GroundTerm σ) (pf : σ.functionSymbols)
    (sibs : Fin (σ.functionArity pf) → GroundTerm σ) (pos : Fin (σ.functionArity pf)) :
    Term σ → Bool → Bool
  | .var _, _ => true
  | .const c, false => mayMatchGround (.const c) c0
  | .const _, true => false
  | .app f args, false => mayMatchGround (.app f args) c0
  | .app f args, true =>
      if h : f = pf then
        (List.finRange _).all fun i =>
          if i = h ▸ pos then
            mayMatchRay c0 pf sibs pos (args i) false || mayMatchRay c0 pf sibs pos (args i) true
          else
            mayMatchGround (args i) (sibs (h.symm ▸ i))
      else false

/-- The 1-step ground context `.app pf sibs pos .hole`. -/
def oneStepCtx (pf : σ.functionSymbols) (sibs : Fin (σ.functionArity pf) → GroundTerm σ)
    (pos : Fin (σ.functionArity pf)) : GroundCtx σ :=
  .app pf sibs pos .hole

theorem mayMatchRay_complete
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {c0 : GroundTerm σ} {pf : σ.functionSymbols}
    {sibs : Fin (σ.functionArity pf) → GroundTerm σ} {pos : Fin (σ.functionArity pf)}
    {γ : Grounding σ} :
    ∀ (pat : Term σ) (k : ℕ),
      γ.groundTerm pat = (oneStepCtx pf sibs pos).iter k c0 →
      mayMatchRay c0 pf sibs pos pat (decide (0 < k)) = true
  | .var _, _, _ => rfl
  | .const c, 0, h => by
      simp only [GroundCtx.iter] at h
      simpa [mayMatchRay] using mayMatchGround_complete h
  | .const c, k + 1, h => by
      simp only [GroundCtx.iter, oneStepCtx, GroundCtx.fill, Grounding.groundTerm] at h
      cases h
  | .app f args, 0, h => by
      simp only [GroundCtx.iter] at h
      simpa [mayMatchRay] using mayMatchGround_complete h
  | .app f args, k + 1, h => by
      simp only [GroundCtx.iter, oneStepCtx, GroundCtx.fill, Grounding.groundTerm,
        GroundTerm.app.injEq] at h
      obtain ⟨rfl, hargs⟩ := h
      have hargs' := eq_of_heq hargs
      simp only [Nat.zero_lt_succ, decide_true, mayMatchRay, ↓reduceDIte, List.all_eq_true]
      intro i _
      have hi := congrFun hargs' i
      split_ifs with hipos
      · subst hipos
        simp only [Function.update_self] at hi
        have ih := mayMatchRay_complete (c0 := c0) (pf := f) (sibs := sibs) (pos := i)
          (args i) k hi
        cases k with
        | zero => simp only [Nat.lt_irrefl, decide_false] at ih; simp [ih]
        | succ m => simp only [Nat.zero_lt_succ, decide_true] at ih; simp [ih]
      · simp only [Function.update_of_ne hipos] at hi
        exact mayMatchGround_complete hi

/-- **Reflected 2-State Under-Approximation DTA Infinitude Checker**:
    Directly bound to the active redex patterns of `E` (`symEqsList E`):
    1. `c0` and every sibling `sibs i` (`i ≠ pos`) are normal forms under `(E, O)`,
    2. Every equation `eq ∈ symEqsList E` that is NOT strictly reversed (`!openGtBool eq.right eq.left`)
       avoids matching `q1` (`mayMatchRay c0 pf sibs pos eq.left true = false`). -/
def checkPumpingRay [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ))
    (gtGroundBool : GroundTerm σ → GroundTerm σ → Bool)
    (gtOpenBool : Term σ → Term σ → Bool)
    (c0 : GroundTerm σ) (pf : σ.functionSymbols)
    (sibs : Fin (σ.functionArity pf) → GroundTerm σ) (pos : Fin (σ.functionArity pf)) : Bool :=
  isNormalBool E gtGroundBool c0 &&
  ((List.finRange _).all fun i => decide (i = pos) || isNormalBool E gtGroundBool (sibs i)) &&
  ((symEqsList E).all fun eq =>
    gtOpenBool eq.right eq.left || !mayMatchRay c0 pf sibs pos eq.left true)

/-- **Soundness of `checkPumpingRay`**:
    If `checkPumpingRay` accepts AND `GroundOrderedStep E O` is confluent, then
    **`Infinite (TermModel {e | e ∈ E})`**! -/
theorem checkPumpingRay_infinite
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : ReductionOrder σ}
    {gtGroundBool : GroundTerm σ → GroundTerm σ → Bool}
    {gtOpenBool : Term σ → Term σ → Bool}
    (hgtG : ∀ u v, gtGroundBool u v = true ↔ O.groundOrder.lt v u)
    (hgtO : ∀ s t, gtOpenBool s t = true → ∀ γ : Grounding σ, O.groundOrder.lt (γ.groundTerm t) (γ.groundTerm s))
    (hconf : Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder))
    {c0 : GroundTerm σ} {pf : σ.functionSymbols}
    {sibs : Fin (σ.functionArity pf) → GroundTerm σ} {pos : Fin (σ.functionArity pf)}
    (hok : checkPumpingRay E gtGroundBool gtOpenBool c0 pf sibs pos = true) :
    Infinite (TermModel {e | e ∈ E}) := by
  simp only [checkPumpingRay, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨hc0_norm, hsibs_norm⟩, havoid⟩ := hok
  have hray_norm : ∀ k : ℕ, IsNormal (GroundOrderedStep {e | e ∈ E} O.groundOrder)
      ((oneStepCtx pf sibs pos).iter k c0) := by
    intro k
    induction k with
    | zero => exact isNormalBool_sound hgtG hc0_norm
    | succ m ih =>
        intro v ⟨eq, heq, γ, ctx, hlt, hu, _⟩
        have hmem : eq ∈ symEqsList E := (mem_symEqsList_iff E eq).mpr heq
        cases ctx with
        | hole =>
            simp only [GroundCtx.fill_hole] at hu
            rcases havoid eq hmem with hrev | hno
            · exact O.groundOrder.irrefl _ (O.groundOrder.trans hlt (hgtO eq.right eq.left hrev γ))
            · have hm := mayMatchRay_complete (c0 := c0) (pf := pf) (sibs := sibs) (pos := pos)
                eq.left (m + 1) hu.symm
              simp only [Nat.zero_lt_succ, decide_true] at hm
              exact Bool.noConfusion (hm.symm.trans hno)
        | app f args p inner =>
            simp only [GroundCtx.iter, oneStepCtx, GroundCtx.fill, GroundTerm.app.injEq] at hu
            obtain ⟨rfl, hargs⟩ := hu
            have hargs' := eq_of_heq hargs
            have hp := congrFun hargs' p
            simp only [Function.update_self] at hp
            by_cases hpeq : p = pos
            · subst hpeq
              simp only [Function.update_self] at hp
              exact ih (inner.fill (γ.groundTerm eq.right))
                ⟨eq, heq, γ, inner, hlt, hp, rfl⟩
            · simp only [Function.update_of_ne hpeq] at hp
              have hsn : isNormalBool E gtGroundBool (sibs p) = true :=
                (hsibs_norm p (List.mem_finRange p)).resolve_left hpeq
              exact isNormalBool_sound hgtG hsn (inner.fill (γ.groundTerm eq.right))
                ⟨eq, heq, γ, inner, hlt, hp, rfl⟩
  exact ordered_infinite_termModel_of_pumping_ray hconf (oneStepCtx pf sibs pos)
    (by intro h; cases h) c0 hray_norm

/-! ## Section 5: Reflected `GJ`, Order-Closure & Ground-Reduction Certificates + Unified Verifier -/

/-- Explicit finite term-substitution association list. -/
def substLookup [DecidableEq σ.vars] (sl : List (σ.vars × Term σ)) (x : σ.vars) : Term σ :=
  match sl with
  | [] => .var x
  | (y, t) :: rest => if y = x then t else substLookup rest x

/-- Convert a finite substitution list into a `Subst σ`. -/
def substOfList [DecidableEq σ.vars] (sl : List (σ.vars × Term σ)) : Subst σ :=
  fun x => substLookup sl x

/-- Check if pair `(s, t)` appears in a list of term pairs. -/
def pairMem [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (l : List (Term σ × Term σ)) (s t : Term σ) : Bool :=
  l.any fun p => termEq p.1 s && termEq p.2 t

theorem pairMem_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {l : List (Term σ × Term σ)} {s t : Term σ} (h : pairMem l s t = true) :
    (s, t) ∈ l := by
  simp only [pairMem, List.any_eq_true, Bool.and_eq_true, termEq_iff] at h
  obtain ⟨⟨a, b⟩, hmem, rfl, rfl⟩ := h
  exact hmem

/-- Reflected proof certificate for `EqClosure eqC s t`. -/
inductive EqCert (σ : LPSignature) where
  | refl
  | base
  | symm (c : EqCert σ)
  | trans (mid : Term σ) (c1 c2 : EqCert σ)
  | app (cs : List (EqCert σ))

mutual
/-- Structurally recursive reflected checker for `EqClosure`. -/
def checkEqCert [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (eqC : List (Term σ × Term σ)) : EqCert σ → Term σ → Term σ → Bool
  | .refl, s, t => termEq s t
  | .base, s, t => pairMem eqC s t
  | .symm c, s, t => checkEqCert eqC c t s
  | .trans mid c1 c2, s, t => checkEqCert eqC c1 s mid && checkEqCert eqC c2 mid t
  | .app cs, .app f₁ ss, .app f₂ ts =>
      if h : f₁ = f₂ then checkEqCertArgs eqC cs 0 (σ.functionArity f₁) ss (h ▸ ts) else false
  | .app _, _, _ => false

/-- Check `EqCert` list across argument indices `k, k+1, ..., n-1`. -/
def checkEqCertArgs [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (eqC : List (Term σ × Term σ)) :
    List (EqCert σ) → ℕ → (n : ℕ) → (Fin n → Term σ) → (Fin n → Term σ) → Bool
  | [], k, n, _, _ => decide (k = n)
  | c :: rest, k, n, ss, ts =>
      if hk : k < n then
        checkEqCert eqC c (ss ⟨k, hk⟩) (ts ⟨k, hk⟩) && checkEqCertArgs eqC rest (k + 1) n ss ts
      else false
end

mutual
theorem checkEqCert_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {eqC : List (Term σ × Term σ)} :
    ∀ {c : EqCert σ} {s t : Term σ}, checkEqCert eqC c s t = true → EqClosure eqC s t
  | .refl, s, t, h => by
      have heq := termEq_iff.mp h; subst heq; exact .refl s
  | .base, s, t, h => .base (pairMem_sound h)
  | .symm c, s, t, h => .symm (checkEqCert_sound h)
  | .trans mid c1 c2, s, t, h => by
      simp only [checkEqCert, Bool.and_eq_true] at h
      exact .trans (checkEqCert_sound h.1) (checkEqCert_sound h.2)
  | .app cs, .app f₁ ss, .app f₂ ts, h => by
      simp only [checkEqCert] at h
      split at h
      next hf =>
        subst hf
        exact .app f₁ fun i => checkEqCertArgs_sound h i (Nat.zero_le _)
      next => cases h
  | .app _, .var _, _, h => by cases h
  | .app _, .const _, _, h => by cases h
  | .app _, .app _ _, .var _, h => by cases h
  | .app _, .app _ _, .const _, h => by cases h

theorem checkEqCertArgs_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {eqC : List (Term σ × Term σ)} :
    ∀ {cs : List (EqCert σ)} {k n : ℕ} {ss ts : Fin n → Term σ},
      checkEqCertArgs eqC cs k n ss ts = true →
      ∀ i : Fin n, k ≤ i.val → EqClosure eqC (ss i) (ts i)
  | [], k, n, _, _, h, i, hi => by
      simp only [checkEqCertArgs, decide_eq_true_eq] at h
      have := i.isLt; omega
  | c :: rest, k, n, ss, ts, h, i, hi => by
      simp only [checkEqCertArgs] at h
      split at h
      next hk =>
        simp only [Bool.and_eq_true] at h
        by_cases hik : i.val = k
        · have hfin : i = ⟨k, hk⟩ := Fin.ext hik
          rw [hfin]; exact checkEqCert_sound h.1
        · exact checkEqCertArgs_sound h.2 i (by omega)
      next => cases h
end

/-- Check `EqCert` list for all indices `j ≠ skip` (for `ctx` rule). -/
def checkEqCertSkip [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (eqC : List (Term σ × Term σ)) :
    List (EqCert σ) → ℕ → ℕ → (n : ℕ) → (Fin n → Term σ) → (Fin n → Term σ) → Bool
  | [], k, _, n, _, _ => decide (k = n)
  | c :: rest, k, skip, n, ss, ts =>
      if hk : k < n then
        (if k = skip then true else checkEqCert eqC c (ss ⟨k, hk⟩) (ts ⟨k, hk⟩)) &&
        checkEqCertSkip eqC rest (k + 1) skip n ss ts
      else false

theorem checkEqCertSkip_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {eqC : List (Term σ × Term σ)} :
    ∀ {cs : List (EqCert σ)} {k skip n : ℕ} {ss ts : Fin n → Term σ},
      checkEqCertSkip eqC cs k skip n ss ts = true →
      ∀ i : Fin n, k ≤ i.val → i.val ≠ skip → EqClosure eqC (ss i) (ts i)
  | [], k, _, n, _, _, h, i, hi, _ => by
      simp only [checkEqCertSkip, decide_eq_true_eq] at h
      have := i.isLt; omega
  | c :: rest, k, skip, n, ss, ts, h, i, hi, hne => by
      simp only [checkEqCertSkip] at h
      split at h
      next hk =>
        simp only [Bool.and_eq_true] at h
        by_cases hik : i.val = k
        · have hfin : i = ⟨k, hk⟩ := Fin.ext hik
          have hks : k ≠ skip := by omega
          have h1 := h.1
          simp only [hks, ↓reduceIte] at h1
          rw [hfin]; exact checkEqCert_sound h1
        · exact checkEqCertSkip_sound h.2 i (by omega) hne
      next => cases h

/-- Check `EqCert` list for prefix indices `0, 1, ..., limit - 1` (for `kboLex` / `lpoLex`). -/
def checkEqCertPrefix [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (eqC : List (Term σ × Term σ)) :
    List (EqCert σ) → ℕ → ℕ → (n : ℕ) → (Fin n → Term σ) → (Fin n → Term σ) → Bool
  | [], k, limit, _, _, _ => decide (limit ≤ k)
  | c :: rest, k, limit, n, ss, ts =>
      if hk : k < n then
        checkEqCert eqC c (ss ⟨k, hk⟩) (ts ⟨k, hk⟩) &&
        checkEqCertPrefix eqC rest (k + 1) limit n ss ts
      else false

theorem checkEqCertPrefix_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {eqC : List (Term σ × Term σ)} :
    ∀ {cs : List (EqCert σ)} {k limit n : ℕ} {ss ts : Fin n → Term σ},
      checkEqCertPrefix eqC cs k limit n ss ts = true →
      ∀ i : Fin n, k ≤ i.val → i.val < limit → EqClosure eqC (ss i) (ts i)
  | [], k, limit, _, _, _, h, i, hi1, hi2 => by
      simp only [checkEqCertPrefix, decide_eq_true_eq] at h
      omega
  | c :: rest, k, limit, n, ss, ts, h, i, hi1, hi2 => by
      simp only [checkEqCertPrefix] at h
      split at h
      next hk =>
        simp only [Bool.and_eq_true] at h
        by_cases hik : i.val = k
        · have hfin : i = ⟨k, hk⟩ := Fin.ext hik
          rw [hfin]; exact checkEqCert_sound h.1
        · exact checkEqCertPrefix_sound h.2 i (by omega) hi2
      next => cases h

/-- Reflected proof certificate for `KBOClosure` / `LPOClosure`. -/
inductive OrdCert (σ : LPSignature) where
  | base
  | order
  | trans (mid : Term σ) (c1 c2 : OrdCert σ)
  | eqL (s' : Term σ) (ce : EqCert σ) (co : OrdCert σ)
  | eqR (t' : Term σ) (ce : EqCert σ) (co : OrdCert σ)
  | ctx (pos : ℕ) (co : OrdCert σ) (ceOther : List (EqCert σ))
  | subtermEq (pos : ℕ) (ce : EqCert σ)
  | subtermGt (pos : ℕ) (co : OrdCert σ)
  | kboHeadApp
  | kboLex (pos : ℕ) (cePre : List (EqCert σ)) (coPos : OrdCert σ)
  | lpoPrec (cAll : List (OrdCert σ))
  | lpoLex (pos : ℕ) (cePre : List (EqCert σ)) (coPos : OrdCert σ) (cAll : List (OrdCert σ))

/-- Reflected checker for `KBOClosure spec eqC gtC s t`. -/
def checkKBOCert [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : KBOSpec σ) (eqC gtC : List (Term σ × Term σ)) :
    OrdCert σ → Term σ → Term σ → Bool
  | .base, s, t => pairMem gtC s t
  | .order, s, t => kboGtBool spec s t
  | .trans mid c1 c2, s, t =>
      checkKBOCert spec eqC gtC c1 s mid && checkKBOCert spec eqC gtC c2 mid t
  | .eqL s' ce co, s, t =>
      checkEqCert eqC ce s s' && checkKBOCert spec eqC gtC co s' t
  | .eqR t' ce co, s, t =>
      checkEqCert eqC ce t t' && checkKBOCert spec eqC gtC co s t'
  | .ctx pos co ceOther, .app f₁ ss, .app f₂ ts =>
      if h : f₁ = f₂ then
        if hp : pos < σ.functionArity f₁ then
          checkKBOCert spec eqC gtC co (ss ⟨pos, hp⟩) (ts (h ▸ ⟨pos, hp⟩)) &&
          checkEqCertSkip eqC ceOther 0 pos (σ.functionArity f₁) ss (h ▸ ts)
        else false
      else false
  | .subtermEq pos ce, .app f ss, t =>
      if hp : pos < σ.functionArity f then
        checkEqCert eqC ce (ss ⟨pos, hp⟩) t
      else false
  | .subtermGt pos co, .app f ss, t =>
      if hp : pos < σ.functionArity f then
        checkKBOCert spec eqC gtC co (ss ⟨pos, hp⟩) t
      else false
  | .kboHeadApp, .app f ss, .app g ts =>
      decide (termWeightFast spec (.app f ss) = termWeightFast spec (.app g ts)) &&
      varCountEqAll (.app f ss) (.app g ts) &&
      decide (spec.prec (.inr g) < spec.prec (.inr f))
  | .kboLex pos cePre coPos, .app f₁ ss, .app f₂ ts =>
      if h : f₁ = f₂ then
        if hp : pos < σ.functionArity f₁ then
          decide (termWeightFast spec (.app f₁ ss) = termWeightFast spec (.app f₁ (h ▸ ts))) &&
          varCountEqAll (.app f₁ ss) (.app f₁ (h ▸ ts)) &&
          checkEqCertPrefix eqC cePre 0 pos (σ.functionArity f₁) ss (h ▸ ts) &&
          checkKBOCert spec eqC gtC coPos (ss ⟨pos, hp⟩) (ts (h ▸ ⟨pos, hp⟩))
        else false
      else false
  | _, _, _ => false

theorem checkKBOCert_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : KBOSpec σ) {eqC gtC : List (Term σ × Term σ)} :
    ∀ {c : OrdCert σ} {s t : Term σ},
      checkKBOCert spec eqC gtC c s t = true → KBOClosure spec eqC gtC s t
  | .base, _, _, h => .base (pairMem_sound h)
  | .order, _, _, h => .order (kboGtBool_sound spec h)
  | .trans mid c1 c2, _, _, h => by
      simp only [checkKBOCert, Bool.and_eq_true] at h
      exact .trans (checkKBOCert_sound spec h.1) (checkKBOCert_sound spec h.2)
  | .eqL s' ce co, _, _, h => by
      simp only [checkKBOCert, Bool.and_eq_true] at h
      exact .eqL (checkEqCert_sound h.1) (checkKBOCert_sound spec h.2)
  | .eqR t' ce co, _, _, h => by
      simp only [checkKBOCert, Bool.and_eq_true] at h
      exact .eqR (checkEqCert_sound h.1) (checkKBOCert_sound spec h.2)
  | .ctx pos co ceOther, .app f₁ ss, .app f₂ ts, h => by
      simp only [checkKBOCert] at h
      split at h
      next hf =>
        subst hf
        split at h
        next hp =>
          simp only [Bool.and_eq_true] at h
          refine .ctx f₁ ss ts ⟨pos, hp⟩ (checkKBOCert_sound spec h.1) fun j hj => ?_
          exact checkEqCertSkip_sound h.2 j (Nat.zero_le _) (fun heq => hj (Fin.ext heq))
        next => cases h
      next => cases h
  | .subtermEq pos ce, .app f ss, _, h => by
      simp only [checkKBOCert] at h
      split at h
      next hp => exact .subterm_eq f ss ⟨pos, hp⟩ (checkEqCert_sound h)
      next => cases h
  | .subtermGt pos co, .app f ss, _, h => by
      simp only [checkKBOCert] at h
      split at h
      next hp => exact .subterm_gt f ss ⟨pos, hp⟩ (checkKBOCert_sound spec h)
      next => cases h
  | .kboHeadApp, .app f ss, .app g ts, h => by
      simp only [checkKBOCert, Bool.and_eq_true, decide_eq_true_eq, termWeightFast_eq] at h
      exact .kbo_head_app f g ss ts h.1.1 (varCountEqAll_sound h.1.2) h.2
  | .kboLex pos cePre coPos, .app f₁ ss, .app f₂ ts, h => by
      simp only [checkKBOCert] at h
      split at h
      next hf =>
        subst hf
        split at h
        next hp =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, termWeightFast_eq] at h
          exact .kbo_lex f₁ ss ts ⟨pos, hp⟩ h.1.1.1 (varCountEqAll_sound h.1.1.2)
            (fun k hk => checkEqCertPrefix_sound h.1.2 k (Nat.zero_le _) hk)
            (checkKBOCert_sound spec h.2)
        next => cases h
      next => cases h
  | .ctx _ _ _, .var _, _, h | .ctx _ _ _, .const _, _, h
  | .ctx _ _ _, .app _ _, .var _, h | .ctx _ _ _, .app _ _, .const _, h
  | .subtermEq _ _, .var _, _, h | .subtermEq _ _, .const _, _, h
  | .subtermGt _ _, .var _, _, h | .subtermGt _ _, .const _, _, h
  | .kboHeadApp, .var _, _, h | .kboHeadApp, .const _, _, h
  | .kboHeadApp, .app _ _, .var _, h | .kboHeadApp, .app _ _, .const _, h
  | .kboLex _ _ _, .var _, _, h | .kboLex _ _ _, .const _, _, h
  | .kboLex _ _ _, .app _ _, .var _, h | .kboLex _ _ _, .app _ _, .const _, h
  | .lpoPrec _, _, _, h | .lpoLex _ _ _ _, _, _, h => by cases h

mutual
/-- Structurally recursive reflected checker for `LPOClosure spec eqC gtC s t`. -/
def checkLPOCert [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) (eqC gtC : List (Term σ × Term σ)) :
    OrdCert σ → Term σ → Term σ → Bool
  | .base, s, t => pairMem gtC s t
  | .order, s, t => lpoGtBool spec s t
  | .trans mid c1 c2, s, t =>
      checkLPOCert spec eqC gtC c1 s mid && checkLPOCert spec eqC gtC c2 mid t
  | .eqL s' ce co, s, t =>
      checkEqCert eqC ce s s' && checkLPOCert spec eqC gtC co s' t
  | .eqR t' ce co, s, t =>
      checkEqCert eqC ce t t' && checkLPOCert spec eqC gtC co s t'
  | .ctx pos co ceOther, .app f₁ ss, .app f₂ ts =>
      if h : f₁ = f₂ then
        if hp : pos < σ.functionArity f₁ then
          checkLPOCert spec eqC gtC co (ss ⟨pos, hp⟩) (ts (h ▸ ⟨pos, hp⟩)) &&
          checkEqCertSkip eqC ceOther 0 pos (σ.functionArity f₁) ss (h ▸ ts)
        else false
      else false
  | .subtermEq pos ce, .app f ss, t =>
      if hp : pos < σ.functionArity f then
        checkEqCert eqC ce (ss ⟨pos, hp⟩) t
      else false
  | .subtermGt pos co, .app f ss, t =>
      if hp : pos < σ.functionArity f then
        checkLPOCert spec eqC gtC co (ss ⟨pos, hp⟩) t
      else false
  | .lpoPrec cAll, .app f ss, .app g ts =>
      decide (spec.prec (.inr g) < spec.prec (.inr f)) &&
      checkLPOCertAll spec eqC gtC cAll 0 (σ.functionArity g) (.app f ss) ts
  | .lpoLex pos cePre coPos cAll, .app f₁ ss, .app f₂ ts =>
      if h : f₁ = f₂ then
        if hp : pos < σ.functionArity f₁ then
          checkEqCertPrefix eqC cePre 0 pos (σ.functionArity f₁) ss (h ▸ ts) &&
          checkLPOCert spec eqC gtC coPos (ss ⟨pos, hp⟩) (ts (h ▸ ⟨pos, hp⟩)) &&
          checkLPOCertAll spec eqC gtC cAll 0 (σ.functionArity f₁) (.app f₁ ss) (h ▸ ts)
        else false
      else false
  | _, _, _ => false

/-- Check `LPOClosure` certificates across all RHS arguments `ts j` for `j ≥ k`. -/
def checkLPOCertAll [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) (eqC gtC : List (Term σ × Term σ)) :
    List (OrdCert σ) → ℕ → (n : ℕ) → Term σ → (Fin n → Term σ) → Bool
  | [], k, n, _, _ => decide (k = n)
  | c :: rest, k, n, lhs, ts =>
      if hk : k < n then
        checkLPOCert spec eqC gtC c lhs (ts ⟨k, hk⟩) &&
        checkLPOCertAll spec eqC gtC rest (k + 1) n lhs ts
      else false
end

mutual
theorem checkLPOCert_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) {eqC gtC : List (Term σ × Term σ)} :
    ∀ {c : OrdCert σ} {s t : Term σ},
      checkLPOCert spec eqC gtC c s t = true → LPOClosure spec eqC gtC s t
  | .base, _, _, h => .base (pairMem_sound h)
  | .order, _, _, h => .order (lpoGtBool_sound spec _ h)
  | .trans mid c1 c2, _, _, h => by
      simp only [checkLPOCert, Bool.and_eq_true] at h
      exact .trans (checkLPOCert_sound spec h.1) (checkLPOCert_sound spec h.2)
  | .eqL s' ce co, _, _, h => by
      simp only [checkLPOCert, Bool.and_eq_true] at h
      exact .eqL (checkEqCert_sound h.1) (checkLPOCert_sound spec h.2)
  | .eqR t' ce co, _, _, h => by
      simp only [checkLPOCert, Bool.and_eq_true] at h
      exact .eqR (checkEqCert_sound h.1) (checkLPOCert_sound spec h.2)
  | .ctx pos co ceOther, .app f₁ ss, .app f₂ ts, h => by
      simp only [checkLPOCert] at h
      split at h
      next hf =>
        subst hf
        split at h
        next hp =>
          simp only [Bool.and_eq_true] at h
          refine .ctx f₁ ss ts ⟨pos, hp⟩ (checkLPOCert_sound spec h.1) fun j hj => ?_
          exact checkEqCertSkip_sound h.2 j (Nat.zero_le _) (fun heq => hj (Fin.ext heq))
        next => cases h
      next => cases h
  | .subtermEq pos ce, .app f ss, _, h => by
      simp only [checkLPOCert] at h
      split at h
      next hp => exact .subterm_eq f ss ⟨pos, hp⟩ (checkEqCert_sound h)
      next => cases h
  | .subtermGt pos co, .app f ss, _, h => by
      simp only [checkLPOCert] at h
      split at h
      next hp => exact .subterm_gt f ss ⟨pos, hp⟩ (checkLPOCert_sound spec h)
      next => cases h
  | .lpoPrec cAll, .app f ss, .app g ts, h => by
      simp only [checkLPOCert, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .lpo_prec_app f g ss ts h.1 fun j => checkLPOCertAll_sound spec h.2 j (Nat.zero_le _)
  | .lpoLex pos cePre coPos cAll, .app f₁ ss, .app f₂ ts, h => by
      simp only [checkLPOCert] at h
      split at h
      next hf =>
        subst hf
        split at h
        next hp =>
          simp only [Bool.and_eq_true] at h
          exact .lpo_lex f₁ ss ts ⟨pos, hp⟩
            (fun k hk => checkEqCertPrefix_sound h.1.1 k (Nat.zero_le _) hk)
            (checkLPOCert_sound spec h.1.2)
            (fun j => checkLPOCertAll_sound spec h.2 j (Nat.zero_le _))
        next => cases h
      next => cases h
  | .ctx _ _ _, .var _, _, h | .ctx _ _ _, .const _, _, h
  | .ctx _ _ _, .app _ _, .var _, h | .ctx _ _ _, .app _ _, .const _, h
  | .subtermEq _ _, .var _, _, h | .subtermEq _ _, .const _, _, h
  | .subtermGt _ _, .var _, _, h | .subtermGt _ _, .const _, _, h
  | .lpoPrec _, .var _, _, h | .lpoPrec _, .const _, _, h
  | .lpoPrec _, .app _ _, .var _, h | .lpoPrec _, .app _ _, .const _, h
  | .lpoLex _ _ _ _, .var _, _, h | .lpoLex _ _ _ _, .const _, _, h
  | .lpoLex _ _ _ _, .app _ _, .var _, h | .lpoLex _ _ _ _, .app _ _, .const _, h
  | .kboHeadApp, _, _, h | .kboLex _ _ _, _, _, h => by cases h

theorem checkLPOCertAll_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (spec : LPOSpec σ) {eqC gtC : List (Term σ × Term σ)} :
    ∀ {cs : List (OrdCert σ)} {k n : ℕ} {lhs : Term σ} {ts : Fin n → Term σ},
      checkLPOCertAll spec eqC gtC cs k n lhs ts = true →
      ∀ j : Fin n, k ≤ j.val → LPOClosure spec eqC gtC lhs (ts j)
  | [], k, n, _, _, h, j, hj => by
      simp only [checkLPOCertAll, decide_eq_true_eq] at h
      have := j.isLt; omega
  | c :: rest, k, n, lhs, ts, h, j, hj => by
      simp only [checkLPOCertAll] at h
      split at h
      next hk =>
        simp only [Bool.and_eq_true] at h
        by_cases hjk : j.val = k
        · have hfin : j = ⟨k, hk⟩ := Fin.ext hjk
          rw [hfin]; exact checkLPOCert_sound spec h.1
        · exact checkLPOCertAll_sound spec h.2 j (by omega)
      next => cases h
end

/-- Reflected proof certificate for `GJ E O cls eqC gtC s t`. -/
inductive GJCert (σ : LPSignature) where
  | refl
  | eqC (ce : EqCert σ)
  | infeasible (u : Term σ) (co : OrdCert σ)
  | stepL (eqIdx : ℕ) (rev : Bool) (sl : List (σ.vars × Term σ))
      (tc : FirstOrderRewriting.Context σ) (co : OrdCert σ) (rest : GJCert σ)
  | stepR (eqIdx : ℕ) (rev : Bool) (sl : List (σ.vars × Term σ))
      (tc : FirstOrderRewriting.Context σ) (co : OrdCert σ) (rest : GJCert σ)
  | symm (c : GJCert σ)
  | cong (cs : List (GJCert σ))
  | split (u v : Term σ) (cGt cEq cLt : GJCert σ)
  | varElim (x : σ.vars) (v : Term σ) (ce : EqCert σ) (rest : GJCert σ)

/-- Lookup equation `eqIdx` in `E`, optionally flipping orientation if `rev = true`. -/
def getOrientEq (E : List (Equation σ)) (eqIdx : ℕ) (rev : Bool) : Option (Equation σ) :=
  match E[eqIdx]? with
  | none => none
  | some eq => some (if rev then ⟨eq.right, eq.left⟩ else eq)

theorem getOrientEq_mem {E : List (Equation σ)} {eqIdx : ℕ} {rev : Bool} {eq : Equation σ}
    (h : getOrientEq E eqIdx rev = some eq) : eq ∈ symEqs {e | e ∈ E} := by
  simp only [getOrientEq] at h
  cases hget : E[eqIdx]? with
  | none => rw [hget] at h; cases h
  | some e0 =>
      rw [hget] at h
      have hmem : e0 ∈ E := List.mem_of_getElem? hget
      cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      · subst h; exact Or.inl hmem
      · subst h; exact Or.inr hmem

mutual
/-- Structurally recursive reflected checker for `GJ`. Parameterized by any sound `checkOrd`. -/
def checkGJ [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ))
    (checkOrd : List (Term σ × Term σ) → List (Term σ × Term σ) → OrdCert σ → Term σ → Term σ → Bool)
    (eqC gtC : List (Term σ × Term σ)) : GJCert σ → Term σ → Term σ → Bool
  | .refl, s, t => termEq s t
  | .eqC ce, s, t => checkEqCert eqC ce s t
  | .infeasible u co, _, _ => checkOrd eqC gtC co u u
  | .stepL eqIdx rev sl tc co rest, s, t =>
      match getOrientEq E eqIdx rev with
      | none => false
      | some eq =>
          let θ := substOfList sl
          let lhsInst := θ.applyTerm eq.left
          let rhsInst := θ.applyTerm eq.right
          termEq (tc.fill lhsInst) s &&
          checkOrd eqC gtC co lhsInst rhsInst &&
          checkGJ E checkOrd eqC gtC rest (tc.fill rhsInst) t
  | .stepR eqIdx rev sl tc co rest, s, t =>
      match getOrientEq E eqIdx rev with
      | none => false
      | some eq =>
          let θ := substOfList sl
          let lhsInst := θ.applyTerm eq.left
          let rhsInst := θ.applyTerm eq.right
          termEq (tc.fill lhsInst) t &&
          checkOrd eqC gtC co lhsInst rhsInst &&
          checkGJ E checkOrd eqC gtC rest s (tc.fill rhsInst)
  | .symm c, s, t => checkGJ E checkOrd eqC gtC c t s
  | .cong cs, .app f₁ ss, .app f₂ ts =>
      if h : f₁ = f₂ then checkGJArgs E checkOrd eqC gtC cs 0 (σ.functionArity f₁) ss (h ▸ ts)
      else false
  | .cong _, _, _ => false
  | .split u v cGt cEq cLt, s, t =>
      checkGJ E checkOrd eqC ((u, v) :: gtC) cGt s t &&
      checkGJ E checkOrd ((u, v) :: eqC) gtC cEq s t &&
      checkGJ E checkOrd eqC ((v, u) :: gtC) cLt s t
  | .varElim x v ce rest, s, t =>
      checkEqCert eqC ce (.var x) v &&
      let sub := Subst.single x v
      checkGJ E checkOrd (sub.applyEqs eqC) (sub.applyEqs gtC) rest (sub.applyTerm s) (sub.applyTerm t)

/-- Check `GJCert` list across argument indices `k..n-1`. -/
def checkGJArgs [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ))
    (checkOrd : List (Term σ × Term σ) → List (Term σ × Term σ) → OrdCert σ → Term σ → Term σ → Bool)
    (eqC gtC : List (Term σ × Term σ)) :
    List (GJCert σ) → ℕ → (n : ℕ) → (Fin n → Term σ) → (Fin n → Term σ) → Bool
  | [], k, n, _, _ => decide (k = n)
  | c :: rest, k, n, ss, ts =>
      if hk : k < n then
        checkGJ E checkOrd eqC gtC c (ss ⟨k, hk⟩) (ts ⟨k, hk⟩) &&
        checkGJArgs E checkOrd eqC gtC rest (k + 1) n ss ts
      else false
end

mutual
theorem checkGJ_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : ReductionOrder σ}
    {cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop}
    {checkOrd : List (Term σ × Term σ) → List (Term σ × Term σ) → OrdCert σ → Term σ → Term σ → Bool}
    (hord : ∀ eqC gtC c s t, checkOrd eqC gtC c s t = true → cls eqC gtC s t) :
    ∀ {eqC gtC : List (Term σ × Term σ)} {c : GJCert σ} {s t : Term σ},
      checkGJ E checkOrd eqC gtC c s t = true → GJ {e | e ∈ E} O cls eqC gtC s t
  | eqC, gtC, .refl, s, t, h => by
      have heq := termEq_iff.mp h; subst heq; exact .refl eqC gtC s
  | _, _, .eqC ce, _, _, h => .eqC (checkEqCert_sound h)
  | _, _, .infeasible u co, _, _, h => .infeasible u (hord _ _ co u u h)
  | eqC, gtC, .stepL eqIdx rev sl tc co rest, s, t, h => by
      simp only [checkGJ] at h
      cases hget : getOrientEq E eqIdx rev with
      | none => rw [hget] at h; cases h
      | some eq =>
          rw [hget] at h
          simp only [Bool.and_eq_true, termEq_iff] at h
          obtain ⟨⟨hfill, hco⟩, hrest⟩ := h
          rw [← hfill]
          exact .stepL eq (getOrientEq_mem hget) (substOfList sl) tc (hord _ _ co _ _ hco)
            (checkGJ_sound hord hrest)
  | eqC, gtC, .stepR eqIdx rev sl tc co rest, s, t, h => by
      simp only [checkGJ] at h
      cases hget : getOrientEq E eqIdx rev with
      | none => rw [hget] at h; cases h
      | some eq =>
          rw [hget] at h
          simp only [Bool.and_eq_true, termEq_iff] at h
          obtain ⟨⟨hfill, hco⟩, hrest⟩ := h
          rw [← hfill]
          exact .stepR eq (getOrientEq_mem hget) (substOfList sl) tc (hord _ _ co _ _ hco)
            (checkGJ_sound hord hrest)
  | _, _, .symm c, _, _, h => .symm (checkGJ_sound hord h)
  | _, _, .cong cs, .app f₁ ss, .app f₂ ts, h => by
      simp only [checkGJ] at h
      split at h
      next hf =>
        subst hf
        exact .cong f₁ ss ts fun i => checkGJArgs_sound hord h i (Nat.zero_le _)
      next => cases h
  | _, _, .cong _, .var _, _, h | _, _, .cong _, .const _, _, h
  | _, _, .cong _, .app _ _, .var _, h | _, _, .cong _, .app _ _, .const _, h => by cases h
  | _, _, .split u v cGt cEq cLt, _, _, h => by
      simp only [checkGJ, Bool.and_eq_true] at h
      exact .split u v (checkGJ_sound hord h.1.1) (checkGJ_sound hord h.1.2) (checkGJ_sound hord h.2)
  | _, _, .varElim x v ce rest, _, _, h => by
      simp only [checkGJ, Bool.and_eq_true] at h
      exact .varElim x v (checkEqCert_sound h.1) (checkGJ_sound hord h.2)

theorem checkGJArgs_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : ReductionOrder σ}
    {cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop}
    {checkOrd : List (Term σ × Term σ) → List (Term σ × Term σ) → OrdCert σ → Term σ → Term σ → Bool}
    (hord : ∀ eqC gtC c s t, checkOrd eqC gtC c s t = true → cls eqC gtC s t) :
    ∀ {eqC gtC : List (Term σ × Term σ)} {cs : List (GJCert σ)} {k n : ℕ}
      {ss ts : Fin n → Term σ},
      checkGJArgs E checkOrd eqC gtC cs k n ss ts = true →
      ∀ i : Fin n, k ≤ i.val → GJ {e | e ∈ E} O cls eqC gtC (ss i) (ts i)
  | _, _, [], k, n, _, _, h, i, hi => by
      simp only [checkGJArgs, decide_eq_true_eq] at h
      have := i.isLt; omega
  | _, _, c :: rest, k, n, ss, ts, h, i, hi => by
      simp only [checkGJArgs] at h
      split at h
      next hk =>
        simp only [Bool.and_eq_true] at h
        by_cases hik : i.val = k
        · have hfin : i = ⟨k, hk⟩ := Fin.ext hik
          rw [hfin]; exact checkGJ_sound hord h.1
        · exact checkGJArgs_sound hord h.2 i (by omega)
      next => cases h
end

/-- Single ground ordered rewrite step certificate. -/
structure GroundStepCert (σ : LPSignature) where
  eqIdx : ℕ
  rev : Bool
  env : List (σ.vars × GroundTerm σ)
  ctx : GroundCtx σ

/-- Reflected checker for a chain of ground ordered rewrite steps `u →*_E v`. -/
def checkGroundSteps [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ)) (gtGroundBool : GroundTerm σ → GroundTerm σ → Bool) :
    List (GroundStepCert σ) → GroundTerm σ → GroundTerm σ → Bool
  | [], u, v => gtermEq u v
  | st :: rest, u, v =>
      match getOrientEq E st.eqIdx st.rev with
      | none => false
      | some eq =>
          match applyGroundEnv st.env eq.left, applyGroundEnv st.env eq.right with
          | some lG, some rG =>
              gtermEq (st.ctx.fill lG) u &&
              gtGroundBool lG rG &&
              checkGroundSteps E gtGroundBool rest (st.ctx.fill rG) v
          | _, _ => false

theorem checkGroundSteps_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {gtGroundBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtGroundBool u v = true ↔ O.lt v u) :
    ∀ {steps : List (GroundStepCert σ)} {u v : GroundTerm σ},
      checkGroundSteps E gtGroundBool steps u v = true →
      GroundOrderedSteps {e | e ∈ E} O u v
  | [], u, v, h => by
      have heq := gtermEq_iff.mp h; subst heq; exact .refl
  | st :: rest, u, v, h => by
      simp only [checkGroundSteps] at h
      cases hget : getOrientEq E st.eqIdx st.rev with
      | none => rw [hget] at h; cases h
      | some eq =>
          rw [hget] at h
          dsimp only at h
          cases hl : applyGroundEnv st.env eq.left with
          | none => rw [hl] at h; cases h
          | some lG =>
              rw [hl] at h
              cases hr : applyGroundEnv st.env eq.right with
              | none => rw [hr] at h; cases h
              | some rG =>
                  rw [hr] at h
                  simp only [Bool.and_eq_true, gtermEq_iff] at h
                  obtain ⟨⟨hfill, hltBool⟩, hrest⟩ := h
                  let γ : Grounding σ := fun x => (envLookup st.env x).getD lG
                  have hlγ : γ.groundTerm eq.left = lG := applyGroundEnv_sound lG hl
                  have hrγ : γ.groundTerm eq.right = rG := applyGroundEnv_sound lG hr
                  have hlt : O.lt (γ.groundTerm eq.right) (γ.groundTerm eq.left) := by
                    rw [hlγ, hrγ]; exact (hgt lG rG).mp hltBool
                  have hstep : GroundOrderedStep {e | e ∈ E} O u (st.ctx.fill rG) := by
                    rw [← hfill, ← hlγ, ← hrγ]
                    exact (GroundOrderedStep.root (getOrientEq_mem hget) γ hlt).ctx st.ctx
                  exact ReflTransGen.head hstep (checkGroundSteps_sound hgt hrest)

/-- Kernel-fast `extendedCriticalPairsStruct` using structurally recursive `unifyTotalStructural`,
    proved extensionally EQUAL to `extendedCriticalPairs`! -/
def extendedCriticalPairsStruct
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (DVS : DisjointVarSplit σ.vars) (E : List (Equation σ)) :
    List (ExtCP σ) :=
  let symE := symEqsList E
  symE.flatMap fun eq₁ =>
    (nonVarPositions eq₁.left).flatMap fun ⟨tc, sub⟩ =>
      symE.filterMap fun eq₂ =>
        let eq₁L := renameEq DVS.left eq₁
        let tcL := renameContext DVS.left tc
        let subL := renameTerm DVS.left sub
        let eq₂R := renameEq DVS.right eq₂
        match unifyTotalStructural [(subL, eq₂R.left)] with
        | none => none
        | some μ =>
            some {
              lhs := μ.applyTerm eq₁L.right
              rhs := μ.applyTerm (tcL.fill eq₂R.right)
              gtC := [
                (μ.applyTerm eq₁L.left, μ.applyTerm eq₁L.right),
                (μ.applyTerm eq₂R.left, μ.applyTerm eq₂R.right)
              ]
            }

theorem extendedCriticalPairsStruct_eq
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (DVS : DisjointVarSplit σ.vars) (E : List (Equation σ)) :
    extendedCriticalPairsStruct DVS E = extendedCriticalPairs DVS E := by
  unfold extendedCriticalPairsStruct extendedCriticalPairs
  simp only [unifyTotalStructural_eq_unifyTotal]
  rfl

/-- Disequality witness: normal forms `u, v` and ground ordered step chains `s →* u`, `t →* v`. -/
structure DiseqCert (σ : LPSignature) where
  nfL : GroundTerm σ
  nfR : GroundTerm σ
  stepsL : List (GroundStepCert σ)
  stepsR : List (GroundStepCert σ)

/-- Check that every item in `xs` has a matching certificate in `cs` (zip-checked in order). -/
def checkAllZip {α β : Type*} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && checkAllZip p as bs
  | _, _ => false

theorem checkAllZip_sound {α β : Type*} {p : α → β → Bool} {P : α → Prop}
    (hp : ∀ a b, p a b = true → P a) :
    ∀ {xs : List α} {cs : List β}, checkAllZip p xs cs = true → ∀ x ∈ xs, P x
  | [], [], _, _, hx => by cases hx
  | a :: as, b :: bs, h, x, hx => by
      simp only [checkAllZip, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hp x b h.1
      · exact checkAllZip_sound hp h.2 x htl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by cases h

/-- **Unified Zero-Trust Reflected Ordered-Completion & Model-Recovery Verifier**:
    Checks ALL of:
    1. Every extended critical pair of `E` (`extendedCriticalPairsStruct DVS E`) passes `checkGJ`,
    2. Every original open equation `eq ∈ E₀` (lifted via `inc`) passes `checkGJ`,
    3. Every original ground disequality `(s, t) ∈ D₀` (lifted via `inc`) reduces to distinct
       certified normal forms `(nfL, nfR)`. -/
def verifyOrderedModelCert
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {σ₀ : LPSignature}
    (inc : SigInclusion σ₀ σ) (DVS : DisjointVarSplit σ.vars)
    (E : List (Equation σ))
    (gtGroundBool : GroundTerm σ → GroundTerm σ → Bool)
    (checkOrd : List (Term σ × Term σ) → List (Term σ × Term σ) → OrdCert σ → Term σ → Term σ → Bool)
    (E₀ : List (Equation σ₀)) (D₀ : List (GroundTerm σ₀ × GroundTerm σ₀))
    (cpCerts : List (GJCert σ)) (posCerts : List (GJCert σ)) (negCerts : List (DiseqCert σ)) : Bool :=
  checkAllZip (fun cp c => checkGJ E checkOrd [] cp.gtC c cp.lhs cp.rhs)
    (extendedCriticalPairsStruct DVS E) cpCerts &&
  checkAllZip (fun eq c => checkGJ E checkOrd [] [] c (inc.liftTerm eq.left) (inc.liftTerm eq.right))
    E₀ posCerts &&
  checkAllZip (fun d c =>
      checkGroundSteps E gtGroundBool c.stepsL (inc.liftGround d.1) c.nfL &&
      checkGroundSteps E gtGroundBool c.stepsR (inc.liftGround d.2) c.nfR &&
      isNormalBool E gtGroundBool c.nfL &&
      isNormalBool E gtGroundBool c.nfR &&
      !gtermEq c.nfL c.nfR)
    D₀ negCerts

/-- **Main Reflected Soundness Theorem (`verifyOrderedModelCert_sound`)**:
    If `verifyOrderedModelCert` returns `true` (checked inside Lean's kernel by `decide`!),
    then `TermModel {e | e ∈ E}` is **ground-confluent** AND its `σ₀`-reduct is a **nonempty
    model of ALL original clauses `E₀ ++ D₀`**! -/
theorem verifyOrderedModelCert_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {σ₀ : LPSignature}
    (inc : SigInclusion σ₀ σ) (hvar_inj : Function.Injective inc.mapVar)
    (DVS : DisjointVarSplit σ.vars)
    (E : List (Equation σ)) (O : ReductionOrder σ)
    {cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop}
    (hcls : ClosureSound O cls)
    {gtGroundBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgtG : ∀ u v, gtGroundBool u v = true ↔ O.groundOrder.lt v u)
    {checkOrd : List (Term σ × Term σ) → List (Term σ × Term σ) → OrdCert σ → Term σ → Term σ → Bool}
    (hord : ∀ eqC gtC c s t, checkOrd eqC gtC c s t = true → cls eqC gtC s t)
    (E₀ : List (Equation σ₀)) (D₀ : List (GroundTerm σ₀ × GroundTerm σ₀))
    (cpCerts : List (GJCert σ)) (posCerts : List (GJCert σ)) (negCerts : List (DiseqCert σ))
    (hne : Nonempty (GroundTerm σ))
    (hok : verifyOrderedModelCert inc DVS E gtGroundBool checkOrd E₀ D₀ cpCerts posCerts negCerts = true) :
    let _ := termModelEqStructure {e | e ∈ E}
    let _ := inc.reductStructure (TermModel {e | e ∈ E})
    Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder) ∧
    Nonempty (TermModel {e | e ∈ E}) ∧
    Models (E₀.map (fun eq => [Lit.pos (.inr (eq.left, eq.right))]) ++
            D₀.map (fun d => [Lit.neg (.inr (d.1.toTerm, d.2.toTerm))]))
      (TermModel {e | e ∈ E}) := by
  simp only [verifyOrderedModelCert, Bool.and_eq_true] at hok
  obtain ⟨⟨hcpBool, hposBool⟩, hnegBool⟩ := hok
  have hcp : ∀ cp ∈ extendedCriticalPairs DVS E, GJ {e | e ∈ E} O cls [] cp.gtC cp.lhs cp.rhs := by
    rw [← extendedCriticalPairsStruct_eq DVS E]
    exact checkAllZip_sound (fun _ _ h => checkGJ_sound hord h) hcpBool
  have hpos : ∀ eq ∈ E₀, GJ {e | e ∈ E} O cls [] [] (inc.liftTerm eq.left) (inc.liftTerm eq.right) :=
    checkAllZip_sound (fun _ _ h => checkGJ_sound hord h) hposBool
  have hneg : ∀ d ∈ D₀, ∃ u v : GroundTerm σ,
      GroundOrderedSteps {e | e ∈ E} O.groundOrder (inc.liftGround d.1) u ∧
      GroundOrderedSteps {e | e ∈ E} O.groundOrder (inc.liftGround d.2) v ∧
      IsNormal (GroundOrderedStep {e | e ∈ E} O.groundOrder) u ∧
      IsNormal (GroundOrderedStep {e | e ∈ E} O.groundOrder) v ∧
      u ≠ v := by
    refine checkAllZip_sound (fun d c h => ?_) hnegBool
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨c.nfL, c.nfR, checkGroundSteps_sound hgtG h.1.1.1.1,
      checkGroundSteps_sound hgtG h.1.1.1.2,
      isNormalBool_sound hgtG h.1.1.2,
      isNormalBool_sound hgtG h.1.2, ?_⟩
    intro heq
    have ht : gtermEq c.nfL c.nfR = true := gtermEq_iff.mpr heq
    exact Bool.noConfusion (ht.symm.trans h.2)
  have hconf : Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder) :=
    orderedConfluent_of_extendedCPs_gj DVS E O hcls hcp
  have hmod := historyFree_ordered_model_reduct inc hvar_inj DVS E O hcls hcp E₀ D₀ hpos hneg hne
  exact ⟨hconf, hmod.1, hmod.2⟩

/-! ## Section 6: Original-Signature Subalgebra Preservation & Exact Counterexample -/

/-- Valuation-free evaluation of a ground term in a structure `M`. -/
def evalGroundTerm {σ₀ : LPSignature} {M : Type*} [S : (language σ₀).Structure M] :
    GroundTerm σ₀ → M
  | .const c => S.funMap (.constant c) Fin.elim0
  | .app f args => S.funMap (.function f) (fun i => evalGroundTerm (args i))

theorem evalGroundTerm_eq_realizeTerm {σ₀ : LPSignature} {M : Type*} [S : (language σ₀).Structure M]
    (ρ : σ₀.vars → M) : ∀ g : GroundTerm σ₀, evalGroundTerm g = realizeTerm ρ g.toTerm
  | .const _ => rfl
  | .app f args => by
      simp only [evalGroundTerm, GroundTerm.toTerm, realizeTerm]
      congr 1; funext i; exact evalGroundTerm_eq_realizeTerm ρ (args i)

/-- The `Σ₀`-generated subalgebra of an extended `σ'`-structure `M` along `inc : SigInclusion σ₀ σ'`:
    the set of elements denoted by ground `σ₀`-terms! -/
def OrigGeneratedCarrier {σ₀ σ' : LPSignature} (inc : SigInclusion σ₀ σ')
    (M : Type*) [S' : (language σ').Structure M] : Set M :=
  { x | ∃ g : GroundTerm σ₀, evalGroundTerm (S := S') (inc.liftGround g) = x }

/-- Structure on the `Σ₀`-generated subalgebra `↥(OrigGeneratedCarrier inc M)`. -/
@[instance_reducible]
def origSubalgebraStructure {σ₀ σ' : LPSignature} (inc : SigInclusion σ₀ σ')
    (M : Type*) [S' : (language σ').Structure M] :
    (language σ₀).Structure ↥(OrigGeneratedCarrier inc M) where
  funMap
    | .constant c, _ =>
        ⟨S'.funMap (.constant (inc.mapConst c)) Fin.elim0, ⟨.const c, rfl⟩⟩
    | .function f, vs =>
        ⟨S'.funMap (.function (inc.mapFunc f)) (fun i => (vs ((inc.mapFunc_arity f) ▸ i)).val), by
          choose gs hgs using fun i => (vs i).property
          refine ⟨.app f gs, ?_⟩
          simp only [SigInclusion.liftGround, evalGroundTerm]
          congr 1; funext i
          exact hgs ((inc.mapFunc_arity f) ▸ i)⟩
  RelMap _ _ := False

theorem realizeTerm_origSubalgebra {σ₀ σ' : LPSignature} (inc : SigInclusion σ₀ σ')
    (M : Type*) [S' : (language σ').Structure M]
    (ρ : σ₀.vars → ↥(OrigGeneratedCarrier inc M)) :
    ∀ t : Term σ₀,
      (@realizeTerm σ₀ ↥(OrigGeneratedCarrier inc M) (origSubalgebraStructure inc M) ρ t).val =
        @realizeTerm σ₀ M (inc.reductStructure M) (fun x => (ρ x).val) t
  | .var _ => rfl
  | .const _ => rfl
  | .app f ts => by
      show S'.funMap (.function (inc.mapFunc f)) _ = S'.funMap (.function (inc.mapFunc f)) _
      congr 1; funext i
      exact realizeTerm_origSubalgebra inc M ρ (ts ((inc.mapFunc_arity f) ▸ i))

/-- **Original-Signature Subalgebra Preservation Theorem**:
    For ANY purely equational clause set `P` (universal positive equations + negative equations,
    such as every STAMP problem!), if the `σ₀`-reduct of `M` models `P`, then the
    **`Σ₀`-generated subalgebra** `OrigGeneratedCarrier inc M` ALSO models `P`!
    Consequently, if `P` has **no finite model** and `σ₀` has a ground term `g₀`, then
    `OrigGeneratedCarrier inc M` is **NECESSARILY INFINITE**! -/
theorem origSubalgebra_models_equational {σ₀ σ' : LPSignature} (inc : SigInclusion σ₀ σ')
    (M : Type*) [S' : (language σ').Structure M]
    (P : Problem σ₀)
    (hEqOnly : ∀ cl ∈ P, ∀ l ∈ cl, match l with | .pos (.inr _) | .neg (.inr _) => True | _ => False)
    (hmod : @Models σ₀ P M (inc.reductStructure M)) :
    @Models σ₀ P ↥(OrigGeneratedCarrier inc M) (origSubalgebraStructure inc M) := by
  intro cl hcl ρ
  obtain ⟨l, hl, htrue⟩ := hmod cl hcl (fun x => (ρ x).val)
  refine ⟨l, hl, ?_⟩
  have heq := hEqOnly cl hcl l hl
  cases l with
  | pos t =>
      cases t with
      | inl _ => exact False.elim heq
      | inr ab =>
          apply Subtype.ext
          rw [realizeTerm_origSubalgebra, realizeTerm_origSubalgebra]
          exact htrue
  | neg t =>
      cases t with
      | inl _ => exact False.elim heq
      | inr ab =>
          intro hcontra
          apply htrue
          have := congrArg Subtype.val hcontra
          rwa [realizeTerm_origSubalgebra, realizeTerm_origSubalgebra] at this

theorem origSubalgebra_infinite_of_no_finite_model.{u} {σ₀ σ' : LPSignature} (inc : SigInclusion σ₀ σ')
    (M : Type u) [S' : (language σ').Structure M] (g₀ : GroundTerm σ₀)
    (P : Problem σ₀)
    (hEqOnly : ∀ cl ∈ P, ∀ l ∈ cl, match l with | .pos (.inr _) | .neg (.inr _) => True | _ => False)
    (hmod : @Models σ₀ P M (inc.reductStructure M))
    (hnoFin : ∀ (D : Type u) [Finite D] [Nonempty D] (s : (language σ₀).Structure D), ¬ @Models σ₀ P D s) :
    Infinite ↥(OrigGeneratedCarrier inc M) := by
  have hNE : Nonempty ↥(OrigGeneratedCarrier inc M) :=
    ⟨⟨evalGroundTerm (S := S') (inc.liftGround g₀), ⟨g₀, rfl⟩⟩⟩
  exact not_finite_iff_infinite.mp fun hFin =>
    @hnoFin ↥(OrigGeneratedCarrier inc M) hFin hNE (origSubalgebraStructure inc M)
      (origSubalgebra_models_equational inc M P hEqOnly hmod)

end ReflectedOps

/-! ## Section 7: Exact Separation Control — Infinite Extended Model with Finite `Σ₀`-Subalgebra! -/

namespace ExtendedFiniteSubalgebraControl

inductive C0 where | a | b deriving DecidableEq
inductive F0 where | m deriving DecidableEq
inductive FExt where | m | s deriving DecidableEq

abbrev sig0 : LPSignature where
  constants := C0
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := F0
  functionArity := fun _ => 2

abbrev sigExt : LPSignature where
  constants := C0
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := FExt
  functionArity
    | .m => 2
    | .s => 1

def inc0 : SigInclusion sig0 sigExt where
  mapConst := id
  mapFunc | .m => .m
  mapFunc_arity | .m => rfl
  mapVar := id

@[instance_reducible]
def natExtStruct : (language sigExt).Structure ℕ where
  funMap
    | .constant C0.a, _ => 0
    | .constant C0.b, _ => 1
    | .function FExt.m, vs => vs 0
    | .function FExt.s, vs => vs 0 + 1
  RelMap _ _ := False

theorem natExt_infinite : Infinite ℕ := inferInstance

theorem natExt_origSubalgebra_eq_two :
    @OrigGeneratedCarrier sig0 sigExt inc0 ℕ natExtStruct = ({0, 1} : Set ℕ) := by
  ext n
  constructor
  · rintro ⟨g, hg⟩
    induction g with
    | const c =>
        cases c
        · change (0 : ℕ) = n at hg; simp [← hg]
        · change (1 : ℕ) = n at hg; simp [← hg]
    | app f args ih =>
        cases f
        exact ih 0 hg
  · rintro (rfl | rfl)
    · exact ⟨.const .a, rfl⟩
    · exact ⟨.const .b, rfl⟩

theorem natExt_origSubalgebra_finite :
    Finite ↥(@OrigGeneratedCarrier sig0 sigExt inc0 ℕ natExtStruct) := by
  rw [natExt_origSubalgebra_eq_two]
  exact Set.Finite.to_subtype (Set.Finite.insert 0 (Set.finite_singleton 1))

end ExtendedFiniteSubalgebraControl

/-! ## Section 8: Kernel-Checked Positive & Negative Controls (Pure Kernel `decide`!) -/

namespace ReflectedControls

open OrderedCompletion.KernelReplays

/-- **Positive Control 1 (Full End-to-End Reflected Model + Infinitude via Pure Kernel `decide`!)**:
    Certifies `m(a, X) = m(X, a), m(a, a) ≠ a` under KBO:
    - Extended critical pairs: all 2 pairs (`cp0`, `cp1`) are syntactically identical (`GJCert.refl`),
    - Open axiom `m(a, X) = m(X, a)`: 3-way split on `(a, X)` + `kboLex` + `eqC`,
    - Disequality `m(a, a) ≠ a`: both terms certified normal forms with `m(a, a) ≠ a`,
    - Pumping ray `c0 = b`, `m(b, •)`: avoids both `m(a, X)` and `m(X, a)`, proving
      **`Infinite (TermModel {eqCommA})`**! -/
def commAtA_axiom_cert : GJCert magmaSig :=
  .split (.const .a) (.var 0)
    (.stepL 0 false [(0, .var 0)] .hole (.kboLex 0 [] .base) .refl)
    (.eqC (.app [.base, .symm .base]))
    (.stepR 0 true [(0, .var 0)] .hole (.kboLex 0 [] .base) .refl)

def commAtA_cp_certs : List (GJCert magmaSig) :=
  [.refl, .refl, .refl, .refl]

def commAtA_diseq_certs : List (DiseqCert magmaSig) :=
  [⟨mulG (.const .a) (.const .a), .const .a, [], []⟩]

theorem commAtA_reflected_check :
    verifyOrderedModelCert (idInclusion magmaSig) natDisjointVarSplit [eqCommA]
      (kboGroundGtBool magmaKBO) (checkKBOCert magmaKBO)
      [eqCommA] [(mulG (.const .a) (.const .a), .const .a)]
      commAtA_cp_certs [commAtA_axiom_cert] commAtA_diseq_certs = true := by
  decide

theorem commAtA_pumping_ray_check :
    checkPumpingRay [eqCommA] (kboGroundGtBool magmaKBO) (kboGtBool magmaKBO)
      (.const .b) MagmaFunc.m ![.const .b, .const .b] (⟨1, by decide⟩ : Fin 2) = true := by
  decide

/-- End-to-end kernel theorem combining reflected model recovery AND reflected infinitude! -/
theorem commAtA_reflected_infinite_model :
    let _ := termModelEqStructure {e | e ∈ [eqCommA]}
    let _ := (idInclusion magmaSig).reductStructure (TermModel {e | e ∈ [eqCommA]})
    Infinite (TermModel {e | e ∈ [eqCommA]}) ∧
    Models [[Lit.pos (.inr (eqCommA.left, eqCommA.right))],
            [Lit.neg (.inr ((mulG (.const .a) (.const .a)).toTerm, (GroundTerm.const MagmaConst.a).toTerm))]]
      (TermModel {e | e ∈ [eqCommA]}) := by
  have hmain := verifyOrderedModelCert_sound (idInclusion magmaSig) Function.injective_id
    natDisjointVarSplit [eqCommA] magmaKBO.toReductionOrder (kboClosureSound magmaKBO)
    (fun u v => kboGroundGtBool_iff magmaKBO u v)
    (fun _ _ _ _ _ h => checkKBOCert_sound magmaKBO h)
    [eqCommA] [(mulG (.const .a) (.const .a), .const .a)]
    commAtA_cp_certs [commAtA_axiom_cert] commAtA_diseq_certs
    ⟨.const .a⟩ commAtA_reflected_check
  have hinf : Infinite (TermModel {e | e ∈ [eqCommA]}) :=
    checkPumpingRay_infinite
      (O := magmaKBO.toReductionOrder)
      (fun u v => kboGroundGtBool_iff magmaKBO u v)
      (fun s t h γ => kboGt_ground_subst magmaKBO (kboGtBool_sound magmaKBO h) γ)
      hmain.1 commAtA_pumping_ray_check
  exact ⟨hinf, hmain.2.2⟩

/-- **Positive Control 2 (Figure-1 Duplicating LPO Rule `m(x, x) > f0(f0(x, x), x)`)**:
    Verified by pure kernel `decide` via `lpoGtBool`! -/
theorem fig1_rule16_lpoBool_ok :
    lpoGtBool fig1LPO
      (.app Fig1Func.m ![.var 0, .var 0])
      (.app Fig1Func.f0 ![.app Fig1Func.f0 ![.var 0, .var 0], .var 0]) = true := by
  decide

/-- **Negative Control 1 (Compulsory Control — 2-element projection `m(x,y) = x, a ≠ b`)**:
    `checkPumpingRay` REFUSES any `m`-pumping ray on `m(x, y) = x` (cannot certify infinity on a
    2-element quotient!). -/
def eqProjL : Equation magmaSig :=
  ⟨mulT (.var 0) (.var 1), .var 0⟩

theorem negControl_proj2_ray_refused :
    checkPumpingRay [eqProjL] (kboGroundGtBool magmaKBO) (kboGtBool magmaKBO)
      (.const .a) MagmaFunc.m ![.const .b, .const .b] (⟨1, by decide⟩ : Fin 2) = false := by
  decide

/-- **Negative Control 2 (Non-normal disequation refused)**:
    `m(a, b)` is NOT normal under `m(x, y) = x`, so `isNormalBool` returns `false`! -/
theorem negControl_proj2_nonnormal_refused :
    isNormalBool [eqProjL] (kboGroundGtBool magmaKBO) (mulG (.const .a) (.const .b)) = false := by
  decide

/-- **Negative Control 3 (Extra-variable rule safety)**:
    Under `m(x, x) = m(y, y)` (RHS has extra variable `y`), `notRootReducibleBy` refuses to
    certify `m(b, b)` normal (since `m(b, b) > m(a, a)` is a valid ground step!). -/
theorem negControl_extraVar_normal_refused :
    isNormalBool [eqConstDiag] (kboGroundGtBool magmaKBO) (mulG (.const .b) (.const .b)) = false := by
  decide

/-- **Negative Control 4 (KBO refuses duplicating rule `m(x, x) > m(m(x, x), x)`)**:
    Variable-count domination blocks KBO on duplicating rules. -/
theorem negControl_kbo_duplicating_refused :
    kboGtBool magmaKBO
      (mulT (.var 0) (.var 0))
      (mulT (mulT (.var 0) (.var 0)) (.var 0)) = false := by
  decide

end ReflectedControls

end Mettapedia.Logic.SaturatedModels.OrderedReflected
