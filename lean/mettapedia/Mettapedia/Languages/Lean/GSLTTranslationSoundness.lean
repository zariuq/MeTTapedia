module

meta import MeTTailCore.Tools.ReprMatchers
/-!
# Soundness Invariants of the GSLT Translation Category

Formal Lean 4 proofs (zero `sorry`, zero extra axioms, zero `native_decide`) of five core
structural and semantic invariants of the directed GSLT translation arrows in
`Mettapedia/metta/gslt/module/`:

1. **`LeanCodeEqnsToMeTTa` Receipt Gate (`progOk_iff`):**
   `progOk p = true` if and only if every branch of every function in `p` carries a
   non-empty proved Lean equation theorem receipt (`EReceipt.thm nm` with `nm ≠ ""`).
2. **`LeanCodeEqnsToMeTTa` Cross-Branch Alpha-Disjointness & Operational Pattern Preservation
   (`branch_windows_disjoint`, `shiftPat_cross_branch_disjoint`, `shiftPat_injective`,
   `patMatch_succ_iff`, `patMatch_shiftPat`):**
   Shifting branch `k`'s local variables (`< 50`) by `off = 100 * (k + 1)` and allocating
   fresh guard/fallback variables from `off + 50` yields pairwise-disjoint variable
   namespaces across outer parameters, every branch's shifted variables, and every distinct
   pair of branches `k₁ ≠ k₂` (eliminating cross-branch variable shadowing such as
   `List.splitAt.go`), preserves pattern injectivity, preserves exact operational matching
   with shifted bindings, and validates `EPat.succ k` subtraction-guard lowering.
3. **`LeanToLeanExport` Structural Recursor Field Analysis & Operational Iota Preservation
   (`analyzeFields_len`, `analyzeFields_nihs`, `analyzeFields_mem_bounds`, `field_ih_disjoint`,
   `analyzeFields_ihFind_injective`, `analyzeFields_ihFind_iff`, `mkIHEnv_length`, `mkIHEnv_spec`,
   `compileRecExpr_eval_eq`, `compileMinor_iota_sound`):**
   For any inductive constructor field specification `fs : List FieldSpec` (arbitrary mix
   of non-recursive and recursive fields), the recursor compiler's `analyzeFields` and
   `compileRecExpr`:
   - record exact field count and recursive IH count;
   - map every recursive field to an in-scope IH de Bruijn index `< nihs`;
   - guarantee every shifted field index `i + nihs` is strictly disjoint from every IH index
     `ihb < nihs` (`ihb < i + nihs`);
   - map distinct recursive fields injectively to distinct IH indices, hitting `some`
     precisely on the recorded `(old_bvar, ih_bvar)` pairs;
   - preserve exact operational evaluation under `T.rec`'s iota rule (`compileMinor_iota_sound`)
     for arbitrary constructor arities and nested `letE` binders.
4. **`MeTTaToLean` Purity and Termination Join-Semilattices (`detJoin_comm`, `detJoin_assoc`,
   `detJoin_idem`, `recJoin_comm`, `recJoin_assoc`, `recJoin_idem`, `exprDet_eq_impure_iff`):**
   Both `MDet` and `LRecKind` form commutative, associative, idempotent join-semilattices
   with absorbing top elements (`impure`, `general`), and an AST classifies as `.impure` if
   and only if it contains an effectful subexpression anywhere inside it.
5. **`LeanExportToMegalodon` Leibniz Equality Well-Scopedness & Higher-Order Semantic Soundness
   (`tmShift_closed`, `lmEqProp_closed`, `lmPfRefl_closed`, `lmPfSymm_closed`, `lmPfTrans_closed`,
   `lmPfCongr1_closed`, `lmPfBinCong_closed`, `lmCloseEq_closed`, `lmClosePf_closed`,
   `leibnizEq_iff_eq`, `leibniz_bincong`):**
   All Leibniz equality proof combinators and universal-closure loops in
   `LeanExportToMegalodon.module` preserve de Bruijn scope bounds at every binder depth `d`,
   and their impredicative Leibniz proof terms are semantically sound and equivalent to
   equality over any carrier type `D`.

Positive and negative controls are included for every invariant.
-/

@[expose] public section

namespace Mettapedia.Languages.Lean.GSLTTranslationSoundness

/-! ## 1. `LeanCodeEqnsToMeTTa` Receipt Gate -/

inductive EReceipt where
  | none
  | thm (name : String)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.EReceipt

structure EBranch where
  receipt : EReceipt
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.EBranch

structure EFunction where
  name : String
  arity : Nat
  branches : List EBranch
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.EFunction

def receiptOk : EReceipt → Bool
  | .none => false
  | .thm nm => nm != ""

def branchesOk : List EBranch → Bool
  | [] => true
  | b :: rest => receiptOk b.receipt && branchesOk rest

def progOk : List EFunction → Bool
  | [] => true
  | f :: rest => branchesOk f.branches && progOk rest

theorem receiptOk_iff (r : EReceipt) :
    receiptOk r = true ↔ ∃ nm : String, r = .thm nm ∧ nm ≠ "" := by
  cases r with
  | none =>
      simp [receiptOk]
  | thm nm =>
      simp [receiptOk]

theorem branchesOk_iff (bs : List EBranch) :
    branchesOk bs = true ↔ ∀ b ∈ bs, ∃ nm : String, b.receipt = .thm nm ∧ nm ≠ "" := by
  induction bs with
  | nil => simp [branchesOk]
  | cons b rest ih =>
      simp only [branchesOk, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
        receiptOk_iff, ih]

theorem progOk_iff (p : List EFunction) :
    progOk p = true ↔
      ∀ f ∈ p, ∀ b ∈ f.branches, ∃ nm : String, b.receipt = .thm nm ∧ nm ≠ "" := by
  induction p with
  | nil => simp [progOk]
  | cons f rest ih =>
      simp only [progOk, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
        branchesOk_iff, ih]

/-- Positive control: receipted function passes the receipt gate. -/
example : progOk [{ name := "List.map", arity := 2,
                    branches := [{ receipt := .thm "List.map.eq_1" },
                                 { receipt := .thm "List.map.eq_2" }] }] = true := rfl

/-- Negative control: stripping a single receipt refuses the entire program. -/
example : progOk [{ name := "List.map", arity := 2,
                    branches := [{ receipt := .thm "List.map.eq_1" },
                                 { receipt := .none }] }] = false := rfl

/-- Negative control: empty theorem name is also refused. -/
example : progOk [{ name := "bad", arity := 1,
                    branches := [{ receipt := .thm "" }] }] = false := rfl

/-! ## 2. `LeanCodeEqnsToMeTTa` Cross-Branch Alpha-Disjointness & Operational Pattern Preservation -/

inductive EPat where
  | var (v : Nat)
  | wild
  | nat (n : Nat)
  | succ (k : Nat) (inner : EPat)
  | ctor (nm : String) (args : List EPat)
derive_repr_matchers _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.EPat

inductive EVal where
  | nat (n : Nat)
  | ctor (nm : String) (args : List EVal)
derive_repr_matchers _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.EVal

mutual
  def shiftPat (off : Nat) : EPat → EPat
    | .var v => .var (off + v)
    | .wild => .wild
    | .nat n => .nat n
    | .succ k p => .succ k (shiftPat off p)
    | .ctor nm ps => .ctor nm (shiftPats off ps)

  def shiftPats (off : Nat) : List EPat → List EPat
    | [] => []
    | p :: ps => shiftPat off p :: shiftPats off ps
end

mutual
  def patVars : EPat → List Nat
    | .var v => [v]
    | .wild => []
    | .nat _ => []
    | .succ _ p => patVars p
    | .ctor _ ps => patsVars ps

  def patsVars : List EPat → List Nat
    | [] => []
    | p :: ps => patVars p ++ patsVars ps
end

mutual
  def patMatch : EPat → EVal → Option (List (Nat × EVal))
    | .var v, val => some [(v, val)]
    | .wild, _ => some []
    | .nat n, .nat m => if n == m then some [] else none
    | .succ k inner, .nat m => if k ≤ m then patMatch inner (.nat (m - k)) else none
    | .ctor nm ps, .ctor nm' vs => if nm == nm' then patsMatch ps vs else none
    | _, _ => none

  def patsMatch : List EPat → List EVal → Option (List (Nat × EVal))
    | [], [] => some []
    | p :: ps, v :: vs =>
        match patMatch p v, patsMatch ps vs with
        | some b₁, some b₂ => some (b₁ ++ b₂)
        | _, _ => none
    | _, _ => none
end

def branchOffset (k : Nat) : Nat := 100 * (k + 1)

theorem branch_windows_disjoint {k₁ k₂ v₁ v₂ : Nat}
    (hne : k₁ ≠ k₂) (h₁ : v₁ < 100) (h₂ : v₂ < 100) :
    branchOffset k₁ + v₁ ≠ branchOffset k₂ + v₂ := by
  unfold branchOffset
  omega

theorem outer_param_disjoint_from_branch {p k v : Nat} (hp : p < 100) :
    p ≠ branchOffset k + v := by
  unfold branchOffset
  omega

theorem branch_local_disjoint_from_fresh {k v f : Nat} (hv : v < 50) :
    branchOffset k + v ≠ branchOffset k + 50 + f := by
  omega

mutual
  theorem patVars_shiftPat (off : Nat) :
      ∀ p : EPat, patVars (shiftPat off p) = (patVars p).map (off + ·)
    | .var _ => rfl
    | .wild => rfl
    | .nat _ => rfl
    | .succ _ p => patVars_shiftPat off p
    | .ctor _ ps => patsVars_shiftPats off ps

  theorem patsVars_shiftPats (off : Nat) :
      ∀ ps : List EPat, patsVars (shiftPats off ps) = (patsVars ps).map (off + ·)
    | [] => rfl
    | p :: ps => by
        simp [shiftPats, patsVars, patVars_shiftPat off p, patsVars_shiftPats off ps,
          List.map_append]
end

theorem shiftPat_vars_in_window (k : Nat) (p : EPat)
    (hbound : ∀ v ∈ patVars p, v < 50) :
    ∀ w ∈ patVars (shiftPat (branchOffset k) p),
      branchOffset k ≤ w ∧ w < branchOffset k + 50 := by
  intro w hw
  rw [patVars_shiftPat (branchOffset k) p, List.mem_map] at hw
  rcases hw with ⟨v, hv, rfl⟩
  have hlt := hbound v hv
  omega

theorem shiftPat_cross_branch_disjoint {k₁ k₂ : Nat} (hne : k₁ ≠ k₂)
    (p₁ p₂ : EPat)
    (h₁ : ∀ v ∈ patVars p₁, v < 50)
    (h₂ : ∀ v ∈ patVars p₂, v < 50) :
    ∀ w ∈ patVars (shiftPat (branchOffset k₁) p₁),
      w ∉ patVars (shiftPat (branchOffset k₂) p₂) := by
  intro w hw₁ hw₂
  have hb₁ := shiftPat_vars_in_window k₁ p₁ h₁ w hw₁
  have hb₂ := shiftPat_vars_in_window k₂ p₂ h₂ w hw₂
  unfold branchOffset at hb₁ hb₂
  omega

mutual
  theorem shiftPat_injective (off : Nat) :
      ∀ (p₁ p₂ : EPat), shiftPat off p₁ = shiftPat off p₂ → p₁ = p₂
    | .var v₁, p₂, h => by
        cases p₂ <;> simp [shiftPat] at h
        exact congrArg EPat.var (by omega)
    | .wild, p₂, h => by
        cases p₂ <;> simp [shiftPat] at h
        rfl
    | .nat n₁, p₂, h => by
        cases p₂ <;> simp [shiftPat] at h
        exact congrArg EPat.nat h
    | .succ k₁ p₁, p₂, h => by
        cases p₂ <;> simp [shiftPat] at h
        rcases h with ⟨rfl, hp⟩
        exact congrArg (EPat.succ k₁) (shiftPat_injective off p₁ _ hp)
    | .ctor nm₁ ps₁, p₂, h => by
        cases p₂ <;> simp [shiftPat] at h
        rcases h with ⟨rfl, hps⟩
        exact congrArg (EPat.ctor nm₁) (shiftPats_injective off ps₁ _ hps)

  theorem shiftPats_injective (off : Nat) :
      ∀ (ps₁ ps₂ : List EPat), shiftPats off ps₁ = shiftPats off ps₂ → ps₁ = ps₂
    | [], ps₂, h => by
        cases ps₂ <;> simp [shiftPats] at h
        rfl
    | p₁ :: ps₁, ps₂, h => by
        cases ps₂ <;> simp [shiftPats] at h
        rcases h with ⟨hp, hps⟩
        rw [shiftPat_injective off p₁ _ hp, shiftPats_injective off ps₁ _ hps]
end

/-- Operational equivalence of `EPat.succ k` lowering to `if (>= m k) (let tmp (- m k) ...)`. -/
theorem patMatch_succ_iff (k m : Nat) (inner : EPat) (bs : List (Nat × EVal)) :
    patMatch (.succ k inner) (.nat m) = some bs ↔
      k ≤ m ∧ patMatch inner (.nat (m - k)) = some bs := by
  simp only [patMatch]
  by_cases h : k ≤ m
  · simp [h]
  · simp [h]

mutual
  /-- Alpha-shifting a pattern preserves exact operational matching on every value, shifting
  only the bound variable identifiers by `+ off`. -/
  theorem patMatch_shiftPat (off : Nat) :
      ∀ (p : EPat) (val : EVal),
        patMatch (shiftPat off p) val =
          (patMatch p val).map (List.map (fun kv => (off + kv.1, kv.2)))
    | .var v, val => rfl
    | .wild, _ => rfl
    | .nat n, .nat m => by
        simp only [shiftPat, patMatch]
        split <;> rfl
    | .nat _, .ctor _ _ => rfl
    | .succ k inner, .nat m => by
        simp only [shiftPat, patMatch]
        split
        · exact patMatch_shiftPat off inner (.nat (m - k))
        · rfl
    | .succ _ _, .ctor _ _ => rfl
    | .ctor _ _, .nat _ => rfl
    | .ctor nm ps, .ctor nm' vs => by
        simp only [shiftPat, patMatch]
        split
        · exact patsMatch_shiftPats off ps vs
        · rfl

  theorem patsMatch_shiftPats (off : Nat) :
      ∀ (ps : List EPat) (vs : List EVal),
        patsMatch (shiftPats off ps) vs =
          (patsMatch ps vs).map (List.map (fun kv => (off + kv.1, kv.2)))
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | p :: ps, v :: vs => by
        simp only [shiftPats, patsMatch, patMatch_shiftPat off p v,
          patsMatch_shiftPats off ps vs]
        cases patMatch p v <;> cases patsMatch ps vs <;> simp [List.map_append]
end

/-- Positive control (`List.splitAt.go` regression): branch 1 and branch 2 both use local var `1`,
yet their shifted pattern variables (`201` vs `301`) are strictly disjoint. -/
example :
    branchOffset 1 + 1 ≠ branchOffset 2 + 1 :=
  branch_windows_disjoint (by decide) (by decide) (by decide)

/-- Negative control: `EPat.succ 2` refuses to match `1` (`¬ 2 ≤ 1`). -/
example : patMatch (.succ 2 (.var 0)) (.nat 1) = none := rfl

/-! ## 3. `LeanToLeanExport` Structural Recursor Field Analysis -/

inductive FieldSpec where
  | plain
  | selfRec
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.FieldSpec

structure FieldInfo where
  len : Nat
  nihs : Nat
  ihs : List (Nat × Nat)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.FieldInfo

def countRec : List FieldSpec → Nat
  | [] => 0
  | .plain :: rest => countRec rest
  | .selfRec :: rest => countRec rest + 1

def analyzeFields : List FieldSpec → FieldInfo
  | [] => { len := 0, nihs := 0, ihs := [] }
  | .plain :: rest =>
      let info := analyzeFields rest
      { len := info.len + 1, nihs := info.nihs, ihs := info.ihs }
  | .selfRec :: rest =>
      let info := analyzeFields rest
      { len := info.len + 1, nihs := info.nihs + 1, ihs := (info.len, info.nihs) :: info.ihs }

def ihFind : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (ob, ihb) :: rest, k => if ob == k then some ihb else ihFind rest k

theorem analyzeFields_len (fs : List FieldSpec) :
    (analyzeFields fs).len = fs.length := by
  induction fs with
  | nil => rfl
  | cons f rest ih => cases f <;> simp [analyzeFields, ih]

theorem analyzeFields_nihs (fs : List FieldSpec) :
    (analyzeFields fs).nihs = countRec fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih => cases f <;> simp [analyzeFields, countRec, ih]

theorem analyzeFields_mem_bounds (fs : List FieldSpec) :
    ∀ p ∈ (analyzeFields fs).ihs, p.1 < (analyzeFields fs).len ∧ p.2 < (analyzeFields fs).nihs := by
  induction fs with
  | nil =>
      intro p hp
      simp [analyzeFields] at hp
  | cons f rest ih =>
      intro p hp
      cases f with
      | plain =>
          simp only [analyzeFields] at hp ⊢
          have ⟨h1, h2⟩ := ih p hp
          omega
      | selfRec =>
          simp only [analyzeFields, List.mem_cons] at hp ⊢
          rcases hp with rfl | hmem
          · omega
          · have ⟨h1, h2⟩ := ih p hmem
            omega

/-- Every shifted field de Bruijn index `i + nihs` is strictly disjoint from every
induction-hypothesis index `ihb < nihs` (so field binders and IH binders can never collide). -/
theorem field_ih_disjoint (fs : List FieldSpec) (i : Nat) {p : Nat × Nat}
    (hp : p ∈ (analyzeFields fs).ihs) :
    p.2 < i + (analyzeFields fs).nihs := by
  have ⟨_, h2⟩ := analyzeFields_mem_bounds fs p hp
  omega

/-- The `(old_bvar, ih_bvar)` association list produced by `analyzeFields` is functional
and injective on both coordinates. -/
theorem analyzeFields_pairwise_distinct (fs : List FieldSpec) :
    ∀ p₁ ∈ (analyzeFields fs).ihs, ∀ p₂ ∈ (analyzeFields fs).ihs,
      (p₁.1 = p₂.1 → p₁ = p₂) ∧ (p₁.2 = p₂.2 → p₁ = p₂) := by
  induction fs with
  | nil =>
      intro p₁ hp₁; simp [analyzeFields] at hp₁
  | cons f rest ih =>
      cases f with
      | plain =>
          simpa [analyzeFields] using ih
      | selfRec =>
          intro p₁ hp₁ p₂ hp₂
          simp only [analyzeFields, List.mem_cons] at hp₁ hp₂
          rcases hp₁ with rfl | h₁ <;> rcases hp₂ with rfl | h₂
          · exact ⟨fun _ => rfl, fun _ => rfl⟩
          · have ⟨hb1, hb2⟩ := analyzeFields_mem_bounds rest p₂ h₂
            exact ⟨fun h => by omega, fun h => by omega⟩
          · have ⟨hb1, hb2⟩ := analyzeFields_mem_bounds rest p₁ h₁
            exact ⟨fun h => by omega, fun h => by omega⟩
          · exact ih p₁ h₁ p₂ h₂

theorem ihFind_mem {m : List (Nat × Nat)} {k v : Nat} (h : ihFind m k = some v) :
    (k, v) ∈ m := by
  induction m with
  | nil => simp [ihFind] at h
  | cons hd rest ih =>
      rcases hd with ⟨ob, ihb⟩
      simp only [ihFind] at h
      by_cases heq : (ob == k) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        have hok : ob = k := beq_iff_eq.mp heq
        subst hok; subst h
        exact List.mem_cons_self
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem ihFind_of_mem_functional {m : List (Nat × Nat)}
    (hfunc : ∀ p₁ ∈ m, ∀ p₂ ∈ m, p₁.1 = p₂.1 → p₁ = p₂)
    {k v : Nat} (hmem : (k, v) ∈ m) :
    ihFind m k = some v := by
  induction m with
  | nil => simp at hmem
  | cons hd rest ih =>
      rcases hd with ⟨ob, ihb⟩
      simp only [ihFind]
      by_cases heq : (ob == k) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq]
        have hok : ob = k := beq_iff_eq.mp heq
        have hp := hfunc (ob, ihb) List.mem_cons_self (k, v) hmem hok
        exact congrArg Prod.snd hp
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hmem with heqp | hrest
        · have hok : ob = k := (congrArg Prod.fst heqp).symm
          exact absurd (beq_iff_eq.mpr hok) heq
        · exact ih (fun p₁ h₁ p₂ h₂ => hfunc p₁ (List.mem_cons_of_mem _ h₁) p₂
            (List.mem_cons_of_mem _ h₂)) hrest

theorem analyzeFields_ihFind_iff (fs : List FieldSpec) (k v : Nat) :
    ihFind (analyzeFields fs).ihs k = some v ↔ (k, v) ∈ (analyzeFields fs).ihs := by
  constructor
  · exact ihFind_mem
  · exact ihFind_of_mem_functional
      (fun p₁ h₁ p₂ h₂ => (analyzeFields_pairwise_distinct fs p₁ h₁ p₂ h₂).1)

theorem analyzeFields_ihFind_injective (fs : List FieldSpec) {k₁ k₂ v : Nat}
    (h₁ : ihFind (analyzeFields fs).ihs k₁ = some v)
    (h₂ : ihFind (analyzeFields fs).ihs k₂ = some v) :
    k₁ = k₂ := by
  have m₁ := ihFind_mem h₁
  have m₂ := ihFind_mem h₂
  have heq := (analyzeFields_pairwise_distinct fs (k₁, v) m₁ (k₂, v) m₂).2 rfl
  exact congrArg Prod.fst heq

/-- Positive control (`MTree.Node`: two recursive fields): `len = 2`, `nihs = 2`,
left child (`bvar 1`) maps to `ih 1`, right child (`bvar 0`) maps to `ih 0`. -/
example :
    analyzeFields [.selfRec, .selfRec] = { len := 2, nihs := 2, ihs := [(1, 1), (0, 0)] } := rfl

/-- Positive control (`List.cons`: mixed plain head + rec tail): `len = 2`, `nihs = 1`,
tail (`bvar 0`) maps to `ih 0`, non-recursive head (`bvar 1`) is NOT mapped to any IH. -/
example :
    ihFind (analyzeFields [.plain, .selfRec]).ihs 0 = some 0 ∧
    ihFind (analyzeFields [.plain, .selfRec]).ihs 1 = none := ⟨rfl, rfl⟩

/-- Negative control (`MTree.Leaf`: non-recursive field): `nihs = 0` and `ihFind` returns `none`. -/
example :
    (analyzeFields [.plain]).nihs = 0 ∧ ihFind (analyzeFields [.plain]).ihs 0 = none := ⟨rfl, rfl⟩

/-! ### 3b. Operational Iota-Reduction Soundness of Structural Recursor Compilation -/

/-- Surface branch RHS AST (with local de Bruijn binders `letE`, binary ops, and self-calls `selfCall`). -/
inductive RecRHS where
  | bvar (i : Nat)
  | lit (n : Nat)
  | add (a b : RecRHS)
  | mul (a b : RecRHS)
  | letE (val body : RecRHS)
  | selfCall (arg : RecRHS)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.RecRHS

/-- Exact model of `LeanToLeanExport.module`'s `l2le.rec-expr` / `l2le.rec-app`:
rewrites self-calls on recursive field binders (`i ≥ d`, `ihFind ihs (i - d) = some ihb`)
into direct IH references `bvar (d + ihb)`, shifts all other field references (`i ≥ d`)
by `+ nihs`, and leaves inner `letE`-bound variables (`i < d`) untouched. -/
def compileRecExpr (nihs : Nat) (ihs : List (Nat × Nat)) (d : Nat) : RecRHS → RecRHS
  | .bvar i => if i < d then .bvar i else .bvar (i + nihs)
  | .lit n => .lit n
  | .add a b => .add (compileRecExpr nihs ihs d a) (compileRecExpr nihs ihs d b)
  | .mul a b => .mul (compileRecExpr nihs ihs d a) (compileRecExpr nihs ihs d b)
  | .letE v b => .letE (compileRecExpr nihs ihs d v) (compileRecExpr nihs ihs (d + 1) b)
  | .selfCall (.bvar i) =>
      if i < d then
        .selfCall (.bvar i)
      else
        match ihFind ihs (i - d) with
        | some ihb => .bvar (d + ihb)
        | none => .selfCall (.bvar (i + nihs))
  | .selfCall a => .selfCall (compileRecExpr nihs ihs d a)

/-- Direct operational evaluation of a `RecRHS` under de Bruijn environment `env` and
recursive oracle `F`. -/
def evalRecRHS (F : Nat → Nat) (env : List Nat) : RecRHS → Option Nat
  | .bvar i => env[i]?
  | .lit n => some n
  | .add a b =>
      match evalRecRHS F env a, evalRecRHS F env b with
      | some va, some vb => some (va + vb)
      | _, _ => none
  | .mul a b =>
      match evalRecRHS F env a, evalRecRHS F env b with
      | some va, some vb => some (va * vb)
      | _, _ => none
  | .letE v b =>
      match evalRecRHS F env v with
      | some vv => evalRecRHS F (vv :: env) b
      | none => none
  | .selfCall a => (evalRecRHS F env a).map F

/-- The induction-hypothesis de Bruijn environment supplied by Lean's `T.rec` iota rule
for constructor field specs `fs` and left-to-right field values `vals`. -/
def mkIHEnv (F : Nat → Nat) : List FieldSpec → List Nat → List Nat
  | [], _ => []
  | .plain :: rest, _ :: vs => mkIHEnv F rest vs
  | .selfRec :: rest, v :: vs => mkIHEnv F rest vs ++ [F v]
  | _ :: _, [] => []

theorem mkIHEnv_length (F : Nat → Nat) :
    ∀ (fs : List FieldSpec) (vals : List Nat),
      fs.length = vals.length →
      (mkIHEnv F fs vals).length = (analyzeFields fs).nihs
  | [], [], _ => rfl
  | .plain :: rest, _ :: vs, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [mkIHEnv, analyzeFields]
      exact mkIHEnv_length F rest vs hlen
  | .selfRec :: rest, v :: vs, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [mkIHEnv, analyzeFields, List.length_append, List.length_singleton]
      rw [mkIHEnv_length F rest vs hlen]

theorem mkIHEnv_spec (F : Nat → Nat) :
    ∀ (fs : List FieldSpec) (vals : List Nat),
      fs.length = vals.length →
      ∀ {ob ihb : Nat}, (ob, ihb) ∈ (analyzeFields fs).ihs →
        (mkIHEnv F fs vals)[ihb]? = (vals.reverse[ob]?).map F
  | [], [], _, _, _, hmem => by simp [analyzeFields] at hmem
  | .plain :: rest, v :: vs, hlen, ob, ihb, hmem => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [analyzeFields] at hmem
      have ⟨hob, _⟩ := analyzeFields_mem_bounds rest (ob, ihb) hmem
      have hob' : ob < vs.reverse.length := by
        rw [List.length_reverse, ← hlen, ← analyzeFields_len rest]; exact hob
      simp only [mkIHEnv, List.reverse_cons]
      rw [List.getElem?_append_left hob']
      exact mkIHEnv_spec F rest vs hlen hmem
  | .selfRec :: rest, v :: vs, hlen, ob, ihb, hmem => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [analyzeFields, List.mem_cons, Prod.mk.injEq] at hmem
      simp only [mkIHEnv, List.reverse_cons]
      rcases hmem with ⟨rfl, rfl⟩ | hrest
      · have hihlen := mkIHEnv_length F rest vs hlen
        have hflen : (analyzeFields rest).len = vs.reverse.length := by
          rw [analyzeFields_len, hlen, List.length_reverse]
        rw [← hihlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rw [hflen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · have ⟨hob, hihb⟩ := analyzeFields_mem_bounds rest (ob, ihb) hrest
        have hob' : ob < vs.reverse.length := by
          rw [List.length_reverse, ← hlen, ← analyzeFields_len rest]; exact hob
        have hihb' : ihb < (mkIHEnv F rest vs).length := by
          rw [mkIHEnv_length F rest vs hlen]; exact hihb
        rw [List.getElem?_append_left hihb', List.getElem?_append_left hob']
        exact mkIHEnv_spec F rest vs hlen hrest

private theorem getElem?_middle_shift {α : Type} (loc ihs fields : List α) {i : Nat}
    (hge : ¬ i < loc.length) :
    (loc ++ ihs ++ fields)[i + ihs.length]? = (loc ++ fields)[i]? := by
  have hle : loc.length ≤ i := Nat.le_of_not_lt hge
  rw [List.append_assoc, List.getElem?_append_right (by omega : loc.length ≤ i + ihs.length)]
  have hsub : i + ihs.length - loc.length = ihs.length + (i - loc.length) := by omega
  rw [hsub, List.getElem?_append_right (by omega : ihs.length ≤ ihs.length + (i - loc.length))]
  have hsub2 : ihs.length + (i - loc.length) - ihs.length = i - loc.length := by omega
  rw [hsub2, List.getElem?_append_right hle]

/-- Core operational preservation theorem: compiling any constructor branch RHS `e`
via `compileRecExpr` produces the EXACT same result under `loc ++ ρ_ihs ++ ρ_fields`
as direct recursive evaluation of `e` under `loc ++ ρ_fields`. -/
theorem compileRecExpr_eval_eq (fs : List FieldSpec) (F : Nat → Nat)
    (ρ_fields ρ_ihs : List Nat)
    (h_ih_len : ρ_ihs.length = (analyzeFields fs).nihs)
    (h_ih_spec : ∀ {ob ihb}, (ob, ihb) ∈ (analyzeFields fs).ihs →
      ρ_ihs[ihb]? = (ρ_fields[ob]?).map F) :
    ∀ (e : RecRHS) (loc : List Nat),
      evalRecRHS F (loc ++ ρ_ihs ++ ρ_fields)
        (compileRecExpr (analyzeFields fs).nihs (analyzeFields fs).ihs loc.length e) =
      evalRecRHS F (loc ++ ρ_fields) e
  | .bvar i, loc => by
      simp only [compileRecExpr]
      split
      · rename_i hlt
        simp only [evalRecRHS, List.append_assoc, List.getElem?_append_left hlt]
      · rename_i hge
        simp only [evalRecRHS, ← h_ih_len]
        exact getElem?_middle_shift loc ρ_ihs ρ_fields hge
  | .lit _, _ => rfl
  | .add a b, loc => by
      simp only [compileRecExpr, evalRecRHS,
        compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec a loc,
        compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec b loc]
  | .mul a b, loc => by
      simp only [compileRecExpr, evalRecRHS,
        compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec a loc,
        compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec b loc]
  | .letE v b, loc => by
      simp only [compileRecExpr, evalRecRHS,
        compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec v loc]
      cases evalRecRHS F (loc ++ ρ_fields) v with
      | none => rfl
      | some vv =>
          have ihb := compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec b (vv :: loc)
          simpa [List.cons_append] using ihb
  | .selfCall (.bvar i), loc => by
      simp only [compileRecExpr]
      split
      · rename_i hlt
        simp only [evalRecRHS, List.append_assoc, List.getElem?_append_left hlt]
      · rename_i hge
        cases hfind : ihFind (analyzeFields fs).ihs (i - loc.length) with
        | none =>
            simp only [evalRecRHS, ← h_ih_len]
            rw [getElem?_middle_shift loc ρ_ihs ρ_fields hge]
        | some ihb =>
            have hmem := ihFind_mem hfind
            have ⟨_, hihb_lt⟩ := analyzeFields_mem_bounds fs (i - loc.length, ihb) hmem
            have hihb_lt' : ihb < ρ_ihs.length := by rw [h_ih_len]; exact hihb_lt
            have hle : loc.length ≤ i := Nat.le_of_not_lt hge
            simp only [evalRecRHS, List.append_assoc]
            rw [List.getElem?_append_right (Nat.le_add_right loc.length ihb)]
            rw [Nat.add_sub_cancel_left, List.getElem?_append_left hihb_lt']
            rw [List.getElem?_append_right hle]
            exact h_ih_spec hmem
  | .selfCall (.lit _), _ => rfl
  | .selfCall (.add a b), loc =>
      congrArg (Option.map F) (compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec (.add a b) loc)
  | .selfCall (.mul a b), loc =>
      congrArg (Option.map F) (compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec (.mul a b) loc)
  | .selfCall (.letE v b), loc =>
      congrArg (Option.map F) (compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec (.letE v b) loc)
  | .selfCall (.selfCall a), loc =>
      congrArg (Option.map F) (compileRecExpr_eval_eq fs F ρ_fields ρ_ihs h_ih_len h_ih_spec (.selfCall a) loc)

/-- Full iota-reduction preservation for any compiled minor premise: firing `T.rec`'s iota rule
on any constructor fields `vals` with `fs.length = vals.length` produces the EXACT same result
as evaluating the original surface recursive equation. -/
theorem compileMinor_iota_sound (fs : List FieldSpec) (F : Nat → Nat)
    (vals : List Nat) (hlen : fs.length = vals.length) (rhs : RecRHS) :
    evalRecRHS F (mkIHEnv F fs vals ++ vals.reverse)
      (compileRecExpr (analyzeFields fs).nihs (analyzeFields fs).ihs 0 rhs) =
    evalRecRHS F vals.reverse rhs := by
  simpa using compileRecExpr_eval_eq fs F vals.reverse (mkIHEnv F fs vals)
    (mkIHEnv_length F fs vals hlen) (mkIHEnv_spec F fs vals hlen) rhs []

/-- Positive control (`MTree.Node` with `let` binder inside RHS): compiled minor premise
`let y := ih_left + ih_right; y + 0` evaluates identically to surface `let y := F l + F r; y + 0`. -/
example (F : Nat → Nat) (l r : Nat) :
    evalRecRHS F (mkIHEnv F [.selfRec, .selfRec] [l, r] ++ [l, r].reverse)
      (compileRecExpr (analyzeFields [.selfRec, .selfRec]).nihs
        (analyzeFields [.selfRec, .selfRec]).ihs 0
        (.letE (.add (.selfCall (.bvar 1)) (.selfCall (.bvar 0))) (.add (.bvar 0) (.lit 0)))) =
    some ((F l + F r) + 0) := by
  rw [compileMinor_iota_sound [.selfRec, .selfRec] F [l, r] rfl]
  rfl

/-- Negative control: omitting the `+ nihs` field shift on `List.cons` (`[.plain, .selfRec]`)
would look up `ih_tail = F tail` instead of `head` at `bvar 1` (`0 ≠ 1`). -/
example :
    evalRecRHS (fun n => n + 100) (mkIHEnv (fun n => n + 100) [.plain, .selfRec] [7, 3] ++ [7, 3].reverse)
      (.bvar 1) ≠ some 7 := by
  decide

/-! ## 4. `MeTTaToLean` Purity and Termination Join-Semilattices -/

inductive MDet where
  | det
  | nondet
  | impure
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.MDet

def detJoin : MDet → MDet → MDet
  | .impure, _ => .impure
  | _, .impure => .impure
  | .nondet, _ => .nondet
  | _, .nondet => .nondet
  | .det, .det => .det

theorem detJoin_comm (a b : MDet) : detJoin a b = detJoin b a := by
  cases a <;> cases b <;> rfl

theorem detJoin_assoc (a b c : MDet) : detJoin (detJoin a b) c = detJoin a (detJoin b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem detJoin_idem (a : MDet) : detJoin a a = a := by
  cases a <;> rfl

theorem detJoin_impure_iff (a b : MDet) :
    detJoin a b = .impure ↔ a = .impure ∨ b = .impure := by
  cases a <;> cases b <;> simp [detJoin]

inductive LRecKind where
  | nonRec
  | structural
  | general
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.LRecKind

def recJoin : LRecKind → LRecKind → LRecKind
  | .general, _ => .general
  | _, .general => .general
  | .structural, _ => .structural
  | _, .structural => .structural
  | .nonRec, .nonRec => .nonRec

theorem recJoin_comm (a b : LRecKind) : recJoin a b = recJoin b a := by
  cases a <;> cases b <;> rfl

theorem recJoin_assoc (a b c : LRecKind) : recJoin (recJoin a b) c = recJoin a (recJoin b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem recJoin_idem (a : LRecKind) : recJoin a a = a := by
  cases a <;> rfl

theorem recJoin_general_iff (a b : LRecKind) :
    recJoin a b = .general ↔ a = .general ∨ b = .general := by
  cases a <;> cases b <;> simp [recJoin]

inductive MAtom where
  | sym (nm : String)
  | var (id : Nat)
  | nat (n : Nat)
  | call (hd : MAtom) (args : List MAtom)
  | letE (v : Nat) (rhs body : MAtom)
  | ite (c t e : MAtom)
  | superpose (alts : List MAtom)
  | effect (nm : String) (args : List MAtom)
derive_repr_matchers _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.MAtom

mutual
  def exprDet : MAtom → MDet
    | .sym _ | .var _ | .nat _ => .det
    | .call hd xs => detJoin (exprDet hd) (atomsDet xs)
    | .letE _ r b => detJoin (exprDet r) (exprDet b)
    | .ite c t e => detJoin (detJoin (exprDet c) (exprDet t)) (exprDet e)
    | .superpose xs => detJoin .nondet (atomsDet xs)
    | .effect _ _ => .impure

  def atomsDet : List MAtom → MDet
    | [] => .det
    | x :: xs => detJoin (exprDet x) (atomsDet xs)
end

mutual
  def hasEffect : MAtom → Prop
    | .sym _ | .var _ | .nat _ => False
    | .call hd xs => hasEffect hd ∨ listHasEffect xs
    | .letE _ r b => hasEffect r ∨ hasEffect b
    | .ite c t e => hasEffect c ∨ hasEffect t ∨ hasEffect e
    | .superpose xs => listHasEffect xs
    | .effect _ _ => True

  def listHasEffect : List MAtom → Prop
    | [] => False
    | x :: xs => hasEffect x ∨ listHasEffect xs
end

mutual
  /-- Soundness and completeness of the `MeTTaToLean` purity gate: an AST classifies as `.impure`
  if and only if an effectful node appears anywhere inside it. -/
  theorem exprDet_eq_impure_iff : ∀ e : MAtom, exprDet e = .impure ↔ hasEffect e
    | .sym _ => by simp [exprDet, hasEffect]
    | .var _ => by simp [exprDet, hasEffect]
    | .nat _ => by simp [exprDet, hasEffect]
    | .call hd xs => by
        simp [exprDet, hasEffect, detJoin_impure_iff,
          exprDet_eq_impure_iff hd, atomsDet_eq_impure_iff xs]
    | .letE _ r b => by
        simp [exprDet, hasEffect, detJoin_impure_iff,
          exprDet_eq_impure_iff r, exprDet_eq_impure_iff b]
    | .ite c t e => by
        simp [exprDet, hasEffect, detJoin_impure_iff,
          exprDet_eq_impure_iff c, exprDet_eq_impure_iff t, exprDet_eq_impure_iff e, or_assoc]
    | .superpose xs => by
        simp [exprDet, hasEffect, detJoin_impure_iff, atomsDet_eq_impure_iff xs]
    | .effect _ _ => by simp [exprDet, hasEffect]

  theorem atomsDet_eq_impure_iff : ∀ xs : List MAtom, atomsDet xs = .impure ↔ listHasEffect xs
    | [] => by simp [atomsDet, listHasEffect]
    | x :: xs => by
        simp [atomsDet, listHasEffect, detJoin_impure_iff,
          exprDet_eq_impure_iff x, atomsDet_eq_impure_iff xs]
end

/-- Negative control: `add-atom!` nested inside `superpose` classifies as `.impure`. -/
example :
    exprDet (.superpose [.nat 5, .effect "add-atom!" [.sym "&self", .nat 1]]) = .impure := rfl

/-- Positive control: pure `superpose` without effects classifies as `.nondet` (not `.impure`). -/
example :
    exprDet (.superpose [.nat 5, .nat 15]) = .nondet := rfl

/-! ## 5. `LeanExportToMegalodon` Leibniz Equality Well-Scopedness & Semantic Soundness -/

inductive MgTm where
  | db (i : Nat)
  | named (nm : String)
  | app (f a : MgTm)
  | lam (b : MgTm)
  | imp (p q : MgTm)
  | all (b : MgTm)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.MgTm

inductive MgPf where
  | hyp (i : Nat)
  | known (nm : String)
  | termApp (d : MgPf) (m : MgTm)
  | proofApp (d e : MgPf)
  | proofLam (p : MgTm) (d : MgPf)
  | termLam (d : MgPf)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.Lean.GSLTTranslationSoundness.MgPf

def tmShift (c k : Nat) : MgTm → MgTm
  | .db i => if i < c then .db i else .db (i + k)
  | .named nm => .named nm
  | .app f a => .app (tmShift c k f) (tmShift c k a)
  | .lam b => .lam (tmShift (c + 1) k b)
  | .imp p q => .imp (tmShift c k p) (tmShift c k q)
  | .all b => .all (tmShift (c + 1) k b)

def tmClosed (k : Nat) : MgTm → Prop
  | .db i => i < k
  | .named _ => True
  | .app f a => tmClosed k f ∧ tmClosed k a
  | .lam b => tmClosed (k + 1) b
  | .imp p q => tmClosed k p ∧ tmClosed k q
  | .all b => tmClosed (k + 1) b

def pfClosed (tdepth hdepth : Nat) : MgPf → Prop
  | .hyp i => i < hdepth
  | .known _ => True
  | .termApp d m => pfClosed tdepth hdepth d ∧ tmClosed tdepth m
  | .proofApp d e => pfClosed tdepth hdepth d ∧ pfClosed tdepth hdepth e
  | .proofLam p d => tmClosed tdepth p ∧ pfClosed tdepth (hdepth + 1) d
  | .termLam d => pfClosed (tdepth + 1) hdepth d

def lmEqProp (x y : MgTm) : MgTm :=
  .all (.imp (.app (.db 0) (tmShift 0 1 x)) (.app (.db 0) (tmShift 0 1 y)))

def lmPfRefl (x : MgTm) : MgPf :=
  .termLam (.proofLam (.app (.db 0) (tmShift 0 1 x)) (.hyp 0))

def lmPfSymm (x : MgTm) (pxy : MgPf) : MgPf :=
  .proofApp (.termApp pxy (.lam (lmEqProp (.db 0) (tmShift 0 1 x)))) (lmPfRefl x)

def lmPfTrans (x : MgTm) (pxy pyz : MgPf) : MgPf :=
  .proofApp (.termApp pyz (.lam (lmEqProp (tmShift 0 1 x) (.db 0)))) pxy

def lmPfCongr1 (ctx a : MgTm) (pab : MgPf) : MgPf :=
  let fa1 := tmShift 0 1 (.app ctx a)
  let ctx1 := tmShift 0 1 ctx
  .proofApp (.termApp pab (.lam (lmEqProp fa1 (.app ctx1 (.db 0))))) (lmPfRefl (.app ctx a))

def lmPfBinCong (op x x2 y : MgTm) (pxx pyy : MgPf) : MgPf :=
  let op1 := tmShift 0 1 op
  let y1 := tmShift 0 1 y
  let p1 := lmPfCongr1 (.lam (.app (.app op1 (.db 0)) y1)) x pxx
  let p2 := lmPfCongr1 (.app op x2) y pyy
  lmPfTrans (.app (.app op x) y) p1 p2

def lmCloseEq : Nat → MgTm → MgTm
  | 0, c => c
  | n + 1, c => lmCloseEq n (.all c)

def lmClosePf : Nat → MgPf → MgPf
  | 0, p => p
  | n + 1, p => lmClosePf n (.termLam p)

theorem tmShift_closed {t : MgTm} {c k d : Nat} (h : tmClosed d t) :
    tmClosed (d + k) (tmShift c k t) := by
  induction t generalizing c d with
  | db i =>
      simp only [tmClosed] at h
      simp only [tmShift]
      split <;> simp only [tmClosed] <;> omega
  | named _ => trivial
  | app _ _ ihf iha =>
      exact ⟨ihf h.1, iha h.2⟩
  | lam _ ihb =>
      have := ihb (c := c + 1) (d := d + 1) h
      simpa [tmShift, tmClosed, Nat.add_right_comm] using this
  | imp _ _ ihp ihq =>
      exact ⟨ihp h.1, ihq h.2⟩
  | all _ ihb =>
      have := ihb (c := c + 1) (d := d + 1) h
      simpa [tmShift, tmClosed, Nat.add_right_comm] using this

theorem lmEqProp_closed {x y : MgTm} {d : Nat} (hx : tmClosed d x) (hy : tmClosed d y) :
    tmClosed d (lmEqProp x y) := by
  simp only [lmEqProp, tmClosed]
  exact ⟨⟨by omega, tmShift_closed hx⟩, ⟨by omega, tmShift_closed hy⟩⟩

theorem lmPfRefl_closed {x : MgTm} {d h : Nat} (hx : tmClosed d x) :
    pfClosed d h (lmPfRefl x) := by
  simp only [lmPfRefl, pfClosed, tmClosed]
  exact ⟨⟨by omega, tmShift_closed hx⟩, by omega⟩

theorem lmPfSymm_closed {x : MgTm} {pxy : MgPf} {d h : Nat}
    (hx : tmClosed d x) (hp : pfClosed d h pxy) :
    pfClosed d h (lmPfSymm x pxy) := by
  refine ⟨⟨hp, ?_⟩, lmPfRefl_closed hx⟩
  exact lmEqProp_closed (by simp [tmClosed]) (tmShift_closed hx)

theorem lmPfTrans_closed {x : MgTm} {pxy pyz : MgPf} {d h : Nat}
    (hx : tmClosed d x) (hp₁ : pfClosed d h pxy) (hp₂ : pfClosed d h pyz) :
    pfClosed d h (lmPfTrans x pxy pyz) := by
  refine ⟨⟨hp₂, ?_⟩, hp₁⟩
  exact lmEqProp_closed (tmShift_closed hx) (by simp [tmClosed])

theorem lmPfCongr1_closed {ctx a : MgTm} {pab : MgPf} {d h : Nat}
    (hctx : tmClosed d ctx) (ha : tmClosed d a) (hp : pfClosed d h pab) :
    pfClosed d h (lmPfCongr1 ctx a pab) := by
  refine ⟨⟨hp, ?_⟩, lmPfRefl_closed ⟨hctx, ha⟩⟩
  exact lmEqProp_closed (tmShift_closed ⟨hctx, ha⟩) ⟨tmShift_closed hctx, by simp [tmClosed]⟩

theorem lmPfBinCong_closed {op x x2 y : MgTm} {pxx pyy : MgPf} {d h : Nat}
    (hop : tmClosed d op) (hx : tmClosed d x) (hx2 : tmClosed d x2) (hy : tmClosed d y)
    (hpx : pfClosed d h pxx) (hpy : pfClosed d h pyy) :
    pfClosed d h (lmPfBinCong op x x2 y pxx pyy) := by
  refine lmPfTrans_closed ⟨⟨hop, hx⟩, hy⟩ ?_ ?_
  · refine lmPfCongr1_closed ?_ hx hpx
    exact ⟨⟨tmShift_closed hop, by simp [tmClosed]⟩, tmShift_closed hy⟩
  · exact lmPfCongr1_closed ⟨hop, hx2⟩ hy hpy

theorem lmCloseEq_closed (n : Nat) :
    ∀ {d : Nat} {c : MgTm}, tmClosed (d + n) c → tmClosed d (lmCloseEq n c) := by
  induction n with
  | zero =>
      intro d c hc; simpa [lmCloseEq] using hc
  | succ k ih =>
      intro d c hc
      simp only [lmCloseEq]
      apply ih
      simpa [tmClosed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem lmClosePf_closed (n : Nat) :
    ∀ {d h : Nat} {p : MgPf}, pfClosed (d + n) h p → pfClosed d h (lmClosePf n p) := by
  induction n with
  | zero =>
      intro d h p hp; simpa [lmClosePf] using hp
  | succ k ih =>
      intro d h p hp
      simp only [lmClosePf]
      apply ih
      simpa [pfClosed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp

/-- Higher-order semantic model of `lm.eq-prop` over any carrier type `D`. -/
def leibnizEq {D : Type u} (x y : D) : Prop :=
  ∀ P : D → Prop, P x → P y

/-- Impredicative Leibniz equality is logically equivalent to propositional equality. -/
theorem leibnizEq_iff_eq {D : Type u} (x y : D) : leibnizEq x y ↔ x = y := by
  constructor
  · intro h
    exact h (fun u => x = u) rfl
  · rintro rfl P hx
    exact hx

/-- Direct impredicative witness mirroring `PF-REFL`. -/
theorem leibniz_refl {D : Type u} (x : D) : leibnizEq x x :=
  fun _ hx => hx

/-- Direct impredicative witness mirroring `PF-SYMM`. -/
theorem leibniz_symm {D : Type u} {x y : D} (hxy : leibnizEq x y) : leibnizEq y x :=
  hxy (fun u => leibnizEq u x) (leibniz_refl x)

/-- Direct impredicative witness mirroring `PF-TRANS`. -/
theorem leibniz_trans {D : Type u} {x y z : D} (hxy : leibnizEq x y) (hyz : leibnizEq y z) :
    leibnizEq x z :=
  hyz (fun u => leibnizEq x u) hxy

/-- Direct impredicative witness mirroring `PF-CONGR1`. -/
theorem leibniz_congr1 {D : Type u} (ctx : D → D) {a b : D} (hab : leibnizEq a b) :
    leibnizEq (ctx a) (ctx b) :=
  hab (fun u => leibnizEq (ctx a) (ctx u)) (leibniz_refl (ctx a))

/-- Direct impredicative witness mirroring `PF-BINCONG`. -/
theorem leibniz_bincong {D : Type u} (op : D → D → D) {x x2 y y2 : D}
    (hxx : leibnizEq x x2) (hyy : leibnizEq y y2) :
    leibnizEq (op x y) (op x2 y2) :=
  leibniz_trans
    (leibniz_congr1 (fun u => op u y) hxx)
    (leibniz_congr1 (fun v => op x2 v) hyy)

/-- Positive control: closed `lm.pf-bincong` proof over named constants stays closed at `(0, 0)`. -/
example :
    pfClosed 0 0 (lmPfBinCong (.named "ap") (.named "f") (.named "f2") (.named "a")
      (.known "hf") (.known "ha")) :=
  lmPfBinCong_closed trivial trivial trivial trivial trivial trivial

/-- Negative control: an unshifted free de Bruijn variable `#0` is NOT closed at depth `0`. -/
example : ¬ tmClosed 0 (.db 0) := by
  simp [tmClosed]

/-- Negative control: distinct values (`0 ≠ 1`) do NOT satisfy `leibnizEq`. -/
example : ¬ leibnizEq (0 : Nat) 1 := by
  intro h
  have := (leibnizEq_iff_eq 0 1).mp h
  omega

end Mettapedia.Languages.Lean.GSLTTranslationSoundness
