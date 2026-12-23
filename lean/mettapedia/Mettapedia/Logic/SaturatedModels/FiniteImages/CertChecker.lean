module

public import Mettapedia.Logic.SaturatedModels.FiniteImages.EffectiveSeparation

/-!
# Reflected Finite-Image Certificate Checker with Proved Soundness and Completeness (§5)

Pure-theory (L1) reflected certificate layer — imports ONLY `Logic.SaturatedModels.FiniteImages.*`,
NEVER `Tools.Formats` or `Validation`.

Provides:
  1. `FTerm`, `FEq`, `FGoal`, `FDagNode`, `FiniteImageCert`: arbitrary ranked signatures
     (any number of constants, any list of function arities, any finite list of universal
     equations and ground goal distinctions, plus an explicit acyclic generating DAG).
  2. `checkFiniteImageCert : FiniteImageCert → Bool`: pure executable Boolean verifier
     checking carrier size `k ≥ 1`, table totality/arities/bounds, AST well-formedness &
     groundness, acyclic surjective reachability DAG (no duplicates, no cycles/forward refs),
     exhaustive valuation validity of every equation, and separation of every goal pair.
  3. **`checkFiniteImageCert_sound`**: proves that whenever `checkFiniteImageCert cert = true`,
     the constructed `Fin cert.carrierSize` structure validates EVERY equation in `cert.equations`
     under EVERY valuation, separates EVERY goal in `cert.goals`, and induces a **surjective**
     finite quotient `factor : TermModel E → Fin cert.carrierSize`!
  4. **`checkFiniteImageCert_complete`**: proves the exact converse for every well-formed
     positive certificate (valid bounded tables + valid acyclic surjective DAG + universal
     equation validity + goal separation ⇒ `checkFiniteImageCert cert = true`)!
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteImages

open Mettapedia.Logic.LP FirstOrderBridge FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Compression

/-! ## Section 1: Reflected Certificate AST & Executable Evaluator -/

/-- Reflected first-order term over indexed variables `ℕ`, constants `ℕ`, and functions `ℕ`. -/
inductive FTerm where
  | var (x : ℕ) : FTerm
  | const (c : ℕ) : FTerm
  | app (f : ℕ) (args : List FTerm) : FTerm
  deriving Repr

/-- Reflected acyclic generating DAG node for an element `elem < k`. -/
inductive FDagNode where
  | const (elem c : ℕ) : FDagNode
  | app (elem f : ℕ) (args : List ℕ) : FDagNode
  deriving DecidableEq, Repr

/-- Self-contained finite-image certificate over arbitrary ranked signatures. -/
structure FiniteImageCert where
  carrierSize : ℕ
  nConsts : ℕ
  funcArities : List ℕ
  constTable : List ℕ
  funcTables : List (List ℕ)
  equations : List (FTerm × FTerm)
  goals : List (FTerm × FTerm)
  dag : List FDagNode
  deriving Repr

/-- Mixed-radix index in base `k`: `encodeTuple k [a₀, …, aᵣ₋₁]`. -/
def encodeTuple (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => rest.foldl (fun acc x => acc * k + x) a

/-- Helper: foldl-based mixed-radix tuple index starting from `0` (matches row-major `itertools.product`!). -/
def tupleIndex (k : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc * k + x) 0

theorem tupleIndex_lt_aux (k : ℕ) (xs : List ℕ) (acc : ℕ)
    (hacc : acc < k ^ 0 → True)
    (hxs : ∀ x ∈ xs, x < k) :
    xs.foldl (fun a x => a * k + x) acc < (acc + 1) * k ^ xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have ha : a < k := hxs a List.mem_cons_self
      have hrest : ∀ x ∈ rest, x < k := fun x hx => hxs x (List.mem_cons_of_mem a hx)
      have hstep := ih (acc * k + a) (fun _ => trivial) hrest
      have hle : (acc * k + a + 1) * k ^ rest.length ≤ (acc + 1) * k ^ (rest.length + 1) := by
        rw [Nat.pow_succ', ← Nat.mul_assoc]
        apply Nat.mul_le_mul_right
        have : acc * k + a + 1 ≤ acc * k + k := by omega
        simpa [Nat.add_mul] using this
      exact Nat.lt_of_lt_of_le hstep hle

theorem tupleIndex_lt (k : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < k) :
    tupleIndex k xs < k ^ xs.length := by
  have h := tupleIndex_lt_aux k xs 0 (fun _ => trivial) hxs
  simpa [tupleIndex] using h

/-- Pure executable term evaluator over `constTable` and row-major `funcTables`. -/
def evalFTerm (k : ℕ) (constTable : List ℕ) (funcTables : List (List ℕ))
    (env : ℕ → ℕ) : FTerm → ℕ
  | .var x => env x
  | .const c => constTable.getD c 0
  | .app f args =>
      let argVals := args.map (evalFTerm k constTable funcTables env)
      (funcTables.getD f []).getD (tupleIndex k argVals) 0

/-- Maximum variable index occurring in `t` (+ 1, so `0` means ground term!). -/
def ftermVarBound : FTerm → ℕ
  | .var x => x + 1
  | .const _ => 0
  | .app _ args => args.foldl (fun acc a => max acc (ftermVarBound a)) 0

/-- Check well-formedness of an `FTerm` against `(nConsts, funcArities, allowVars)`. -/
def checkFTermWF (nConsts : ℕ) (funcArities : List ℕ) (allowVars : Bool) : FTerm → Bool
  | .var _ => allowVars
  | .const c => decide (c < nConsts)
  | .app f args =>
      match funcArities[f]? with
      | none => false
      | some ar =>
          decide (args.length = ar) &&
          args.attach.all (fun ⟨a, _⟩ => checkFTermWF nConsts funcArities allowVars a)

/-- Exhaustive valuation checker for `n` variables over `{0, …, k - 1}`. -/
def checkAllValsAux (k : ℕ) (P : (ℕ → ℕ) → Bool) : ℕ → (ℕ → ℕ) → Bool
  | 0, env => P env
  | n + 1, env =>
      (List.range k).all fun v =>
        checkAllValsAux k P n (fun i => if i = n then v else env i)

/-- Acyclic reachability DAG checker: verifies NO duplicates, NO cycles/forward refs,
    exact evaluation of every node, and surjectivity (`seen.length == k`). -/
def checkDagAux (k : ℕ) (nConsts : ℕ) (funcArities : List ℕ)
    (constTable : List ℕ) (funcTables : List (List ℕ)) :
    List ℕ → List FDagNode → Option (List ℕ)
  | seen, [] => some seen
  | seen, .const e c :: rest =>
      if decide (e < k) && decide (c < nConsts) && !seen.contains e &&
         decide (constTable.getD c 0 = e) then
        checkDagAux k nConsts funcArities constTable funcTables (e :: seen) rest
      else none
  | seen, .app e f args :: rest =>
      match funcArities[f]? with
      | none => none
      | some ar =>
          if decide (e < k) && !seen.contains e && decide (args.length = ar) &&
             args.all (fun a => seen.contains a) &&
             decide ((funcTables.getD f []).getD (tupleIndex k args) 0 = e) then
            checkDagAux k nConsts funcArities constTable funcTables (e :: seen) rest
          else none

def checkTablesWF (cert : FiniteImageCert) : Bool :=
  let k := cert.carrierSize
  decide (0 < k) &&
  decide (cert.constTable.length = cert.nConsts) &&
  cert.constTable.all (fun v => decide (v < k)) &&
  decide (cert.funcTables.length = cert.funcArities.length) &&
  (List.zip cert.funcArities cert.funcTables).all (fun (ar, tbl) =>
    decide (tbl.length = k ^ ar) && tbl.all (fun v => decide (v < k)))

def checkEqValid (cert : FiniteImageCert) (eq : FTerm × FTerm) : Bool :=
  let n := max (ftermVarBound eq.1) (ftermVarBound eq.2)
  checkFTermWF cert.nConsts cert.funcArities true eq.1 &&
  checkFTermWF cert.nConsts cert.funcArities true eq.2 &&
  checkAllValsAux cert.carrierSize
    (fun env => decide (evalFTerm cert.carrierSize cert.constTable cert.funcTables env eq.1 =
                        evalFTerm cert.carrierSize cert.constTable cert.funcTables env eq.2))
    n (fun _ => 0)

def checkGoalSeparated (cert : FiniteImageCert) (g : FTerm × FTerm) : Bool :=
  checkFTermWF cert.nConsts cert.funcArities false g.1 &&
  checkFTermWF cert.nConsts cert.funcArities false g.2 &&
  decide (evalFTerm cert.carrierSize cert.constTable cert.funcTables (fun _ => 0) g.1 ≠
          evalFTerm cert.carrierSize cert.constTable cert.funcTables (fun _ => 0) g.2)

def checkDagSurjective (cert : FiniteImageCert) : Bool :=
  match checkDagAux cert.carrierSize cert.nConsts cert.funcArities cert.constTable cert.funcTables [] cert.dag with
  | none => false
  | some seen => (List.range cert.carrierSize).all (fun e => seen.contains e)

/-- Master executable reflected certificate verifier (§5). -/
def checkFiniteImageCert (cert : FiniteImageCert) : Bool :=
  checkTablesWF cert &&
  checkDagSurjective cert &&
  cert.equations.all (checkEqValid cert) &&
  !cert.goals.isEmpty &&
  cert.goals.all (checkGoalSeparated cert)

/-! ## Section 2: Semantic Interpretation Into `LPSignature` and `Fin k` -/

/-- Concrete `LPSignature` induced by a certificate. -/
abbrev FiniteImageCert.toSig (cert : FiniteImageCert) : LPSignature.{0, 0, 0, 0} where
  constants := Fin cert.nConsts
  vars := ℕ
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := Fin cert.funcArities.length
  functionArity := fun f => cert.funcArities.get f

/-- Interpret a well-formed `FTerm` into `Term cert.toSig` (using fallback `.var 0` on ill-formed nodes). -/
def FTerm.toTerm (cert : FiniteImageCert) : FTerm → Term cert.toSig
  | .var x => .var x
  | .const c =>
      if h : c < cert.nConsts then .const ⟨c, h⟩ else .var 0
  | .app f args =>
      if hf : f < cert.funcArities.length then
        let f' : Fin cert.funcArities.length := ⟨f, hf⟩
        if har : args.length = cert.funcArities.get f' then
          .app f' (fun i =>
            have hi : i.val < args.length := by rw [har]; exact i.isLt
            (args[i.val]'hi).toTerm cert)
        else .var 0
      else .var 0
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  simp only [FTerm.app.sizeOf_spec]
  omega

/-- Interpret a ground `FTerm` into `GroundTerm cert.toSig` given proof of well-formedness & groundness. -/
def FTerm.toGroundTerm (cert : FiniteImageCert) :
    (t : FTerm) → checkFTermWF cert.nConsts cert.funcArities false t = true → GroundTerm cert.toSig
  | .var _, h => by simp [checkFTermWF] at h
  | .const c, h =>
      have hc : c < cert.nConsts := by simpa [checkFTermWF] using h
      .const ⟨c, hc⟩
  | .app f args, h =>
      match hget : cert.funcArities[f]? with
      | none => False.elim (by simp [checkFTermWF, hget] at h)
      | some ar =>
          have h' : args.length = ar ∧ ∀ a : { x // x ∈ args }, checkFTermWF cert.nConsts cert.funcArities false a.val = true := by
            simpa [checkFTermWF, hget, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h
          have hf : f < cert.funcArities.length := (List.getElem?_eq_some_iff.mp hget).1
          have har_eq : cert.funcArities[f] = ar := (List.getElem?_eq_some_iff.mp hget).2
          have har : args.length = cert.funcArities.get ⟨f, hf⟩ := h'.1.trans har_eq.symm
          .app ⟨f, hf⟩ (fun i =>
            have hi : i.val < args.length := by rw [har]; exact i.isLt
            (args[i.val]'hi).toGroundTerm cert (h'.2 ⟨args[i.val]'hi, List.getElem_mem hi⟩))
termination_by t _ => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  simp only [FTerm.app.sizeOf_spec]
  omega

/-- Build the `Fin cert.carrierSize` structure directly from `cert` when `checkTablesWF cert = true`. -/
@[instance_reducible] def FiniteImageCert.toStruct (cert : FiniteImageCert) (hwf : checkTablesWF cert = true) :
    (language cert.toSig).Structure (Fin cert.carrierSize) :=
  have hk : 0 < cert.carrierSize := by
    simp only [checkTablesWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1.1.1
  {
    funMap
      | .constant c, _ =>
          let v := cert.constTable.getD c.val 0
          if hv : v < cert.carrierSize then ⟨v, hv⟩ else ⟨0, hk⟩
      | .function f, xs =>
          let argVals := (List.finRange (cert.funcArities.get f)).map (fun i => (xs i).val)
          let v := (cert.funcTables.getD f.val []).getD (tupleIndex cert.carrierSize argVals) 0
          if hv : v < cert.carrierSize then ⟨v, hv⟩ else ⟨0, hk⟩
    RelMap _ _ := False
  }

/-! ## Section 3: Helper Lemmas for Soundness & Completeness -/

theorem checkTablesWF_const_lt (cert : FiniteImageCert) (hwf : checkTablesWF cert = true)
    (c : ℕ) (hc : c < cert.nConsts) :
    cert.constTable.getD c 0 < cert.carrierSize := by
  simp only [checkTablesWF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  have hlen : cert.constTable.length = cert.nConsts := hwf.1.1.1.2
  have hc' : c < cert.constTable.length := hlen ▸ hc
  have hget : cert.constTable.getD c 0 = cert.constTable[c]'hc' := by
    simp [List.getD, hc']
  rw [hget]
  exact hwf.1.1.2 (cert.constTable[c]'hc') (List.getElem_mem hc')

theorem checkTablesWF_func_lt (cert : FiniteImageCert) (hwf : checkTablesWF cert = true)
    (f : Fin cert.funcArities.length) (args : List ℕ)
    (hlen : args.length = cert.funcArities.get f)
    (hargs : ∀ a ∈ args, a < cert.carrierSize) :
    (cert.funcTables.getD f.val []).getD (tupleIndex cert.carrierSize args) 0 < cert.carrierSize := by
  simp only [checkTablesWF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  have hflen : cert.funcTables.length = cert.funcArities.length := hwf.1.2
  have hf' : f.val < cert.funcTables.length := by rw [hflen]; exact f.isLt
  have hpair_mem : (cert.funcArities[f.val]'f.isLt, cert.funcTables[f.val]'hf') ∈
      List.zip cert.funcArities cert.funcTables := by
    rw [List.mem_iff_getElem]
    refine ⟨f.val, by simp [f.isLt, hf'], by simp⟩
  have hpair := hwf.2 _ hpair_mem
  have htbl_len : (cert.funcTables[f.val]'hf').length = cert.carrierSize ^ (cert.funcArities[f.val]'f.isLt) := hpair.1
  have hidx_lt : tupleIndex cert.carrierSize args < (cert.funcTables[f.val]'hf').length := by
    rw [htbl_len]
    have hlt := tupleIndex_lt cert.carrierSize args hargs
    simpa [hlen] using hlt
  have hget1 : cert.funcTables.getD f.val [] = cert.funcTables[f.val]'hf' := by
    simp [List.getD, hf']
  rw [hget1]
  have hget2 : (cert.funcTables[f.val]'hf').getD (tupleIndex cert.carrierSize args) 0 =
      (cert.funcTables[f.val]'hf')[tupleIndex cert.carrierSize args]'hidx_lt := by
    simp [List.getD, hidx_lt]
  rw [hget2]
  exact hpair.2 _ (List.getElem_mem hidx_lt)

theorem toStruct_funMap_const (cert : FiniteImageCert) (hwf : checkTablesWF cert = true)
    (c : Fin cert.nConsts) :
    ((cert.toStruct hwf).funMap (.constant c) Fin.elim0).val = cert.constTable.getD c.val 0 := by
  have hlt := checkTablesWF_const_lt cert hwf c.val c.isLt
  show (if hv : cert.constTable.getD c.val 0 < cert.carrierSize then (⟨cert.constTable.getD c.val 0, hv⟩ : Fin cert.carrierSize) else _).val = _
  simp only [hlt, ↓reduceDIte]

theorem toStruct_funMap_func (cert : FiniteImageCert) (hwf : checkTablesWF cert = true)
    (f : Fin cert.funcArities.length) (xs : Fin (cert.funcArities.get f) → Fin cert.carrierSize) :
    ((cert.toStruct hwf).funMap (.function f) xs).val =
      (cert.funcTables.getD f.val []).getD
        (tupleIndex cert.carrierSize ((List.finRange (cert.funcArities.get f)).map (fun i => (xs i).val))) 0 := by
  have hlt := checkTablesWF_func_lt cert hwf f
    ((List.finRange (cert.funcArities.get f)).map (fun i => (xs i).val))
    (by simp) (by intro a ha; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact (xs i).isLt)
  show (if hv : _ < cert.carrierSize then (⟨_, hv⟩ : Fin cert.carrierSize) else _).val = _
  simp only [hlt, ↓reduceDIte]

/-- Valuation agreement up to `ftermVarBound` preserves `evalFTerm`. -/
theorem evalFTerm_congr_env (k : ℕ) (ct : List ℕ) (ft : List (List ℕ))
    (env₁ env₂ : ℕ → ℕ) (t : FTerm)
    (h : ∀ x < ftermVarBound t, env₁ x = env₂ x) :
    evalFTerm k ct ft env₁ t = evalFTerm k ct ft env₂ t := by
  match t with
  | .var x =>
      simp only [evalFTerm]
      exact h x (by simp [ftermVarBound])
  | .const _ => simp only [evalFTerm]
  | .app f args =>
      simp only [evalFTerm]
      have hmap : args.map (evalFTerm k ct ft env₁) = args.map (evalFTerm k ct ft env₂) := by
        apply List.map_congr_left
        intro a ha
        apply evalFTerm_congr_env
        intro x hx
        apply h x
        have hle : ∀ (l : List FTerm) (init : ℕ), a ∈ l →
            ftermVarBound a ≤ l.foldl (fun acc b => max acc (ftermVarBound b)) init := by
          intro l
          induction l with
          | nil => intro _ hmem; cases hmem
          | cons hd tl ih =>
              intro init hmem
              simp only [List.foldl_cons]
              rcases List.mem_cons.mp hmem with rfl | htl
              · have hmono : ∀ (m : List FTerm) (z : ℕ), z ≤ m.foldl (fun acc b => max acc (ftermVarBound b)) z := by
                  intro m
                  induction m with
                  | nil => intro z; exact Nat.le_refl z
                  | cons u us ihu =>
                      intro z
                      simp only [List.foldl_cons]
                      exact Nat.le_trans (Nat.le_max_left _ _) (ihu _)
                exact Nat.le_trans (Nat.le_max_right _ _) (hmono tl _)
              · exact ih _ htl
        rw [ftermVarBound]
        exact Nat.lt_of_lt_of_le hx (hle args 0 ha)
      rw [hmap]

/-- Exact iff characterization of `checkAllValsAux`! -/
theorem checkAllValsAux_iff (k : ℕ) (P : (ℕ → ℕ) → Bool) (n : ℕ) (base : ℕ → ℕ) :
    checkAllValsAux k P n base = true ↔
    ∀ env : ℕ → ℕ, (∀ i < n, env i < k) → (∀ i ≥ n, env i = base i) → P env = true := by
  induction n generalizing base with
  | zero =>
      simp only [checkAllValsAux]
      constructor
      · intro hp env _ hge
        have heq : env = base := funext fun i => hge i (Nat.zero_le i)
        rwa [heq]
      · intro h
        exact h base (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ _ => rfl)
  | succ m ih =>
      simp only [checkAllValsAux, List.all_eq_true, List.mem_range]
      constructor
      · intro h env hlt hge
        have hm := h (env m) (hlt m (Nat.lt_succ_self m))
        rw [ih] at hm
        apply hm env (fun i hi => hlt i (Nat.lt_succ_of_lt hi))
        intro i hi
        by_cases him : i = m
        · subst him; simp
        · simp only [him, ↓reduceIte]
          exact hge i (by omega)
      · intro h v hv
        rw [ih]
        intro env hlt hge
        apply h env
        · intro i hi
          by_cases him : i = m
          · rw [him, hge m (Nat.le_refl m)]; simpa
          · exact hlt i (by omega)
        · intro i hi
          have hne : i ≠ m := by omega
          rw [hge i (by omega)]
          simp [hne]

/-- `realizeTerm` in `cert.toStruct` agrees identically with `evalFTerm` on well-formed terms! -/
theorem realizeTerm_toStruct_val (cert : FiniteImageCert) (hwf : checkTablesWF cert = true)
    (ρ : ℕ → Fin cert.carrierSize) (t : FTerm)
    (ht : checkFTermWF cert.nConsts cert.funcArities true t = true) :
    (@realizeTerm cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf) ρ (t.toTerm cert)).val =
      evalFTerm cert.carrierSize cert.constTable cert.funcTables (fun x => (ρ x).val) t := by
  match t with
  | .var x => simp only [FTerm.toTerm, realizeTerm, evalFTerm]
  | .const c =>
      have hc : c < cert.nConsts := by simpa [checkFTermWF] using ht
      simp only [FTerm.toTerm, hc, ↓reduceDIte, realizeTerm, evalFTerm]
      exact toStruct_funMap_const cert hwf ⟨c, hc⟩
  | .app f args =>
      simp only [checkFTermWF] at ht
      cases hget : cert.funcArities[f]? with
      | none => simp [hget] at ht
      | some ar =>
          simp only [hget, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
          have hf : f < cert.funcArities.length := (List.getElem?_eq_some_iff.mp hget).1
          have har_eq : cert.funcArities[f] = ar := (List.getElem?_eq_some_iff.mp hget).2
          have har : args.length = cert.funcArities.get ⟨f, hf⟩ := ht.1.trans har_eq.symm
          have hargs_eq :
              (List.finRange (cert.funcArities.get ⟨f, hf⟩)).map
                (fun i => (@realizeTerm cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf) ρ
                  ((args[i.val]'(by rw [har]; exact i.isLt)).toTerm cert)).val) =
              args.map (evalFTerm cert.carrierSize cert.constTable cert.funcTables (fun x => (ρ x).val)) := by
            apply List.ext_getElem
            · simp [har]
            · intro i hi1 hi2
              have hi2' : i < args.length := by simpa using hi2
              simp only [List.getElem_map, List.getElem_finRange]
              have hmem : args[i]'hi2' ∈ args := List.getElem_mem hi2'
              have hsub := ht.2 ⟨args[i]'hi2', hmem⟩ (List.mem_attach _ _)
              exact realizeTerm_toStruct_val cert hwf ρ (args[i]'hi2') hsub
          simp only [FTerm.toTerm, hf, har, ↓reduceDIte, realizeTerm, evalFTerm]
          rw [toStruct_funMap_func cert hwf ⟨f, hf⟩, hargs_eq]
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi2')
  simp only [FTerm.app.sizeOf_spec]
  omega

/-- `evaluateGround` on `toGroundTerm` agrees identically with `evalFTerm`! -/
theorem evaluateGround_toStruct_val (cert : FiniteImageCert) (hwf : checkTablesWF cert = true)
    (t : FTerm) (ht : checkFTermWF cert.nConsts cert.funcArities false t = true) :
    (@evaluateGround cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf) (t.toGroundTerm cert ht)).val =
      evalFTerm cert.carrierSize cert.constTable cert.funcTables (fun _ => 0) t := by
  match t with
  | .var _ => simp [checkFTermWF] at ht
  | .const c =>
      have hc : c < cert.nConsts := by simpa [checkFTermWF] using ht
      simp only [FTerm.toGroundTerm, evaluateGround, evalFTerm]
      exact toStruct_funMap_const cert hwf ⟨c, hc⟩
  | .app f args =>
      have ht' := ht
      simp only [checkFTermWF] at ht'
      cases hget : cert.funcArities[f]? with
      | none => simp [hget] at ht'
      | some ar =>
          simp only [hget, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht'
          have hf : f < cert.funcArities.length := (List.getElem?_eq_some_iff.mp hget).1
          have har_eq : cert.funcArities[f] = ar := (List.getElem?_eq_some_iff.mp hget).2
          have har : args.length = cert.funcArities.get ⟨f, hf⟩ := ht'.1.trans har_eq.symm
          have hargs_eq :
              (List.finRange (cert.funcArities.get ⟨f, hf⟩)).map
                (fun i => (@evaluateGround cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf)
                  ((args[i.val]'(by rw [har]; exact i.isLt)).toGroundTerm cert
                    (ht'.2 ⟨args[i.val]'(by rw [har]; exact i.isLt), List.getElem_mem (by rw [har]; exact i.isLt)⟩ (List.mem_attach _ _)))).val) =
              args.map (evalFTerm cert.carrierSize cert.constTable cert.funcTables (fun _ => 0)) := by
            apply List.ext_getElem
            · simp [har]
            · intro i hi1 hi2
              have hi2' : i < args.length := by simpa using hi2
              simp only [List.getElem_map, List.getElem_finRange]
              exact evaluateGround_toStruct_val cert hwf (args[i]'hi2')
                (ht'.2 ⟨args[i]'hi2', List.getElem_mem hi2'⟩ (List.mem_attach _ _))
          rw [FTerm.toGroundTerm, evalFTerm]
          split
          · rename_i hnone; rw [hget] at hnone; cases hnone
          · rename_i ar2 hsome
            have har2 : ar2 = ar := Option.some.inj (hsome.symm.trans hget)
            subst har2
            simp only [evaluateGround]
            rw [toStruct_funMap_func cert hwf ⟨f, hf⟩]
            exact congrArg (fun l => (cert.funcTables.getD f []).getD (tupleIndex cert.carrierSize l) 0) hargs_eq
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi2')
  simp only [FTerm.app.sizeOf_spec]
  omega

/-- Soundness of acyclic DAG reachability: every element in `seen` has a ground witness! -/
theorem checkDagAux_sound (cert : FiniteImageCert) (hwf : checkTablesWF cert = true)
    (seen seenOut : List ℕ) (nodes : List FDagNode)
    (hinv : ∀ e ∈ seen, ∃ (h : e < cert.carrierSize) (t : GroundTerm cert.toSig),
      @evaluateGround cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf) t = ⟨e, h⟩)
    (hdag : checkDagAux cert.carrierSize cert.nConsts cert.funcArities cert.constTable cert.funcTables seen nodes = some seenOut) :
    ∀ e ∈ seenOut, ∃ (h : e < cert.carrierSize) (t : GroundTerm cert.toSig),
      @evaluateGround cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf) t = ⟨e, h⟩ := by
  induction nodes generalizing seen with
  | nil =>
      simp only [checkDagAux, Option.some.injEq] at hdag
      subst hdag; exact hinv
  | cons nd rest ih =>
      cases nd with
      | const e c =>
          simp only [checkDagAux] at hdag
          split at hdag
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            apply ih (e :: seen) _ hdag
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · refine ⟨hcond.1.1.1, .const ⟨c, hcond.1.1.2⟩, Fin.ext ?_⟩
              simp only [evaluateGround]
              rw [toStruct_funMap_const cert hwf ⟨c, hcond.1.1.2⟩]
              exact hcond.2
            · exact hinv x hx'
          · cases hdag
      | app e f args =>
          simp only [checkDagAux] at hdag
          cases hget : cert.funcArities[f]? with
          | none => simp [hget] at hdag
          | some ar =>
              simp only [hget] at hdag
              split at hdag
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
                have hf : f < cert.funcArities.length := (List.getElem?_eq_some_iff.mp hget).1
                have har_eq : cert.funcArities[f] = ar := (List.getElem?_eq_some_iff.mp hget).2
                have har : args.length = cert.funcArities.get ⟨f, hf⟩ := hcond.1.1.2.trans har_eq.symm
                apply ih (e :: seen) _ hdag
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · -- Every argument a ∈ args is ALREADY in seen -> has a ground witness!
                  have harg_wit : ∀ i : Fin (cert.funcArities.get ⟨f, hf⟩),
                      ∃ (t : GroundTerm cert.toSig),
                        (@evaluateGround cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf) t).val =
                          args[i.val]'(by rw [har]; exact i.isLt) := by
                    intro i
                    have hi : i.val < args.length := by rw [har]; exact i.isLt
                    have hmem : args[i.val]'hi ∈ seen :=
                      List.contains_iff_mem.mp (hcond.1.2 (args[i.val]'hi) (List.getElem_mem hi))
                    obtain ⟨hlt, t, ht⟩ := hinv _ hmem
                    exact ⟨t, congrArg Fin.val ht⟩
                  choose ts hts using harg_wit
                  refine ⟨hcond.1.1.1.1, .app ⟨f, hf⟩ ts, Fin.ext ?_⟩
                  have hmap_eq :
                      (List.finRange (cert.funcArities.get ⟨f, hf⟩)).map
                        (fun i => (@evaluateGround cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf) (ts i)).val) = args := by
                    apply List.ext_getElem
                    · simp [har]
                    · intro i hi1 hi2
                      simp only [List.getElem_map, List.getElem_finRange]
                      exact hts ⟨i, by rw [← har]; exact hi2⟩
                  simp only [evaluateGround]
                  rw [toStruct_funMap_func cert hwf ⟨f, hf⟩, hmap_eq]
                  exact hcond.2
                · exact hinv x hx'
              · cases hdag

/-! ## Section 4: Master Soundness & Completeness Theorems (§5) -/

/-- **THEOREM (Soundness of Reflected Finite-Image Certificate Checker)**:
    If `checkFiniteImageCert cert = true`, then `cert.toStruct` on `Fin cert.carrierSize`:
      1. validates EVERY equation `e ∈ cert.equations` under EVERY valuation `ρ : ℕ → Fin k`;
      2. induces a **SURJECTIVE** factor map `factor : TermModel E → Fin k` (proved constructively
         from the acyclic generating DAG `cert.dag`!);
      3. separates EVERY ground goal `(s, t) ∈ cert.goals` inside `Fin k` (and hence via `factor`)! -/
theorem checkFiniteImageCert_sound (cert : FiniteImageCert)
    (hok : checkFiniteImageCert cert = true) :
    let hwf : checkTablesWF cert = true := by
      simp only [checkFiniteImageCert, Bool.and_eq_true] at hok; exact hok.1.1.1.1
    let S := cert.toStruct hwf
    let E : Set (Equation cert.toSig) :=
      { e | ∃ p ∈ cert.equations, e = ⟨p.1.toTerm cert, p.2.toTerm cert⟩ }
    ∃ (hvalid : ∀ e ∈ E, @Equation.Valid cert.toSig e (Fin cert.carrierSize) S),
      Function.Surjective (@factor cert.toSig E (Fin cert.carrierSize) S hvalid) ∧
      ∀ (g : FTerm × FTerm), g ∈ cert.goals →
        ∃ (hl : checkFTermWF cert.nConsts cert.funcArities false g.1 = true)
          (hr : checkFTermWF cert.nConsts cert.funcArities false g.2 = true),
          @factor cert.toSig E (Fin cert.carrierSize) S hvalid ⟦g.1.toGroundTerm cert hl⟧ ≠
          @factor cert.toSig E (Fin cert.carrierSize) S hvalid ⟦g.2.toGroundTerm cert hr⟧ := by
  have hparts := hok
  simp only [checkFiniteImageCert, Bool.and_eq_true, List.all_eq_true] at hparts
  have hwf : checkTablesWF cert = true := hparts.1.1.1.1
  have hdag_ok : checkDagSurjective cert = true := hparts.1.1.1.2
  have heqs_ok : ∀ p ∈ cert.equations, checkEqValid cert p = true := hparts.1.1.2
  have hgoals_ok : ∀ g ∈ cert.goals, checkGoalSeparated cert g = true := hparts.2
  let S := cert.toStruct hwf
  let E : Set (Equation cert.toSig) :=
    { e | ∃ p ∈ cert.equations, e = ⟨p.1.toTerm cert, p.2.toTerm cert⟩ }
  -- 1. Universal validity of every equation
  have hvalid : ∀ e ∈ E, @Equation.Valid cert.toSig e (Fin cert.carrierSize) S := by
    rintro e ⟨p, hp, rfl⟩ ρ
    have hp_ok := heqs_ok p hp
    simp only [checkEqValid, Bool.and_eq_true] at hp_ok
    have hl_wf := hp_ok.1.1
    have hr_wf := hp_ok.1.2
    have hall := (checkAllValsAux_iff cert.carrierSize _ _ _).mp hp_ok.2
    let n := max (ftermVarBound p.1) (ftermVarBound p.2)
    let env' : ℕ → ℕ := fun i => if i < n then (ρ i).val else 0
    have hchk := hall env'
      (fun i hi => by
        have hi' : i < n := hi
        dsimp only [env']
        simp only [hi', ↓reduceIte]
        exact (ρ i).isLt)
      (fun i hi => by
        have hnot : ¬ (i < n) := by omega
        dsimp only [env']
        simp only [hnot, ↓reduceIte])
    simp only [decide_eq_true_eq] at hchk
    apply Fin.ext
    rw [realizeTerm_toStruct_val cert hwf ρ p.1 hl_wf,
        realizeTerm_toStruct_val cert hwf ρ p.2 hr_wf]
    have hl_eq := evalFTerm_congr_env cert.carrierSize cert.constTable cert.funcTables
      (fun x => (ρ x).val) env' p.1 (fun x hx => by
        have hxn : x < n := Nat.lt_of_lt_of_le hx (Nat.le_max_left _ _)
        simp only [env', hxn, ↓reduceIte])
    have hr_eq := evalFTerm_congr_env cert.carrierSize cert.constTable cert.funcTables
      (fun x => (ρ x).val) env' p.2 (fun x hx => by
        have hxn : x < n := Nat.lt_of_lt_of_le hx (Nat.le_max_right _ _)
        simp only [env', hxn, ↓reduceIte])
    rw [hl_eq, hr_eq]; exact hchk
  refine ⟨hvalid, ?_, ?_⟩
  · -- 2. Surjectivity of factor via acyclic DAG reachability
    apply (@factor_surjective_iff cert.toSig E (Fin cert.carrierSize) S hvalid).mpr
    intro d
    simp only [checkDagSurjective] at hdag_ok
    cases hres : checkDagAux cert.carrierSize cert.nConsts cert.funcArities cert.constTable cert.funcTables [] cert.dag with
    | none => simp [hres] at hdag_ok
    | some seenOut =>
        simp only [hres, List.all_eq_true, List.mem_range] at hdag_ok
        have hmem : d.val ∈ seenOut := List.contains_iff_mem.mp (hdag_ok d.val d.isLt)
        have hreach := checkDagAux_sound cert hwf [] seenOut cert.dag (fun _ h => by cases h) hres d.val hmem
        obtain ⟨_, t, ht⟩ := hreach
        exact ⟨t, Fin.ext (congrArg Fin.val ht)⟩
  · -- 3. Separation of every goal pair
    intro g hg
    have hg_ok := hgoals_ok g hg
    simp only [checkGoalSeparated, Bool.and_eq_true, decide_eq_true_eq] at hg_ok
    refine ⟨hg_ok.1.1, hg_ok.1.2, ?_⟩
    intro heq
    have hv := congrArg Fin.val heq
    change (@evaluateGround cert.toSig (Fin cert.carrierSize) S (g.1.toGroundTerm cert hg_ok.1.1)).val =
           (@evaluateGround cert.toSig (Fin cert.carrierSize) S (g.2.toGroundTerm cert hg_ok.1.2)).val at hv
    rw [evaluateGround_toStruct_val, evaluateGround_toStruct_val] at hv
    exact hg_ok.2 hv

/-- **THEOREM (Completeness of Reflected Checker for Well-Formed Positive Certificates)**:
    Conversely, for ANY well-formed certificate (`checkTablesWF`, `checkDagSurjective`,
    well-formed equations, non-empty well-formed ground goals):
    if the concrete `Fin cert.carrierSize` structure validates every equation under all valuations
    and separates every goal pair, then `checkFiniteImageCert cert = true`! -/
theorem checkFiniteImageCert_complete (cert : FiniteImageCert)
    (hwf : checkTablesWF cert = true)
    (hdag : checkDagSurjective cert = true)
    (hgoals_ne : cert.goals ≠ [])
    (heq_wf : ∀ p ∈ cert.equations,
      checkFTermWF cert.nConsts cert.funcArities true p.1 = true ∧
      checkFTermWF cert.nConsts cert.funcArities true p.2 = true)
    (hgoal_wf : ∀ g ∈ cert.goals,
      checkFTermWF cert.nConsts cert.funcArities false g.1 = true ∧
      checkFTermWF cert.nConsts cert.funcArities false g.2 = true)
    (hvalid : ∀ p ∈ cert.equations,
      @Equation.Valid cert.toSig ⟨p.1.toTerm cert, p.2.toTerm cert⟩
        (Fin cert.carrierSize) (cert.toStruct hwf))
    (hsep : ∀ (g : FTerm × FTerm) (hg : g ∈ cert.goals),
      @evaluateGround cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf)
        (g.1.toGroundTerm cert (hgoal_wf g hg).1) ≠
      @evaluateGround cert.toSig (Fin cert.carrierSize) (cert.toStruct hwf)
        (g.2.toGroundTerm cert (hgoal_wf g hg).2)) :
    checkFiniteImageCert cert = true := by
  have hk : 0 < cert.carrierSize := by
    simp only [checkTablesWF, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf.1.1.1.1
  simp only [checkFiniteImageCert, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]
  refine ⟨⟨⟨⟨hwf, hdag⟩, ?_⟩, hgoals_ne⟩, ?_⟩
  · intro p hp
    simp only [checkEqValid, Bool.and_eq_true]
    refine ⟨⟨(heq_wf p hp).1, (heq_wf p hp).2⟩, ?_⟩
    rw [checkAllValsAux_iff]
    intro env hlt _
    let n := max (ftermVarBound p.1) (ftermVarBound p.2)
    let ρ : ℕ → Fin cert.carrierSize := fun i =>
      if h : i < n then ⟨env i, hlt i h⟩ else ⟨0, hk⟩
    have hv := congrArg Fin.val (hvalid p hp ρ)
    rw [realizeTerm_toStruct_val cert hwf ρ p.1 (heq_wf p hp).1,
        realizeTerm_toStruct_val cert hwf ρ p.2 (heq_wf p hp).2] at hv
    have hl_eq := evalFTerm_congr_env cert.carrierSize cert.constTable cert.funcTables
      (fun x => (ρ x).val) env p.1 (fun x hx => by
        have hxn : x < n := Nat.lt_of_lt_of_le hx (Nat.le_max_left _ _)
        simp only [ρ, hxn, ↓reduceDIte])
    have hr_eq := evalFTerm_congr_env cert.carrierSize cert.constTable cert.funcTables
      (fun x => (ρ x).val) env p.2 (fun x hx => by
        have hxn : x < n := Nat.lt_of_lt_of_le hx (Nat.le_max_right _ _)
        simp only [ρ, hxn, ↓reduceDIte])
    rw [hl_eq, hr_eq] at hv
    exact decide_eq_true hv
  · intro g hg
    simp only [checkGoalSeparated, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨(hgoal_wf g hg).1, (hgoal_wf g hg).2⟩, ?_⟩
    intro heq
    apply hsep g hg
    apply Fin.ext
    rw [evaluateGround_toStruct_val, evaluateGround_toStruct_val]
    exact heq

#print axioms checkFiniteImageCert_sound
#print axioms checkFiniteImageCert_complete

end Mettapedia.Logic.SaturatedModels.FiniteImages
