module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Terms

/-!
# Lean's terms as expressions of the core page

A term is written on the page once expressions are chosen for its indices (`encode`). Below a binder index `0` is the
new variable and the others are weakened (`Choice.bound`). Levels and names have no variables. The numbers and texts in
them are names of the frame.

Writing commutes with what the logic does to terms: a lifted term is the term written with other choices
(`encode_liftN`), and an instance of lean4lean is an instance on the page (`encode_inst`). Only the choices for the
indices that occur matter (`encode_congr`), so a closed term is written in the same way everywhere.

Reading undoes writing (`term_encode`), if the expressions for the variables are read as these variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core

open Lean4Lean (VExpr VLevel)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding

variable {V : Type} {Γ Δ : List (Ty H V)}

/-- A text as an expression of the page. -/
def textOf (s : String) : T (names (V := V)) Γ text := .op (.inr (.mk (Sum.inl s : String ⊕ Int))) .nil

/-- A number as an expression of the page. -/
def numberOf (k : Nat) : T (names (V := V)) Γ index := .op (.inr (.mk (Sum.inr (k : Int) : String ⊕ Int))) .nil

/-- A level as an expression of the page. -/
def encodeLevel : VLevel → T (names (V := V)) Γ level
  | .zero => levelZero
  | .succ l => levelSucc (encodeLevel l)
  | .max l m => levelMax (encodeLevel l) (encodeLevel m)
  | .imax l m => levelIMax (encodeLevel l) (encodeLevel m)
  | .param i => levelParam (numberOf i)

/-- A name as an expression of the page. -/
def encodeName : Lean.Name → T (names (V := V)) Γ name
  | .anonymous => nameAnonymous
  | .str p s => nameStr (encodeName p) (textOf s)
  | .num p k => nameNum (encodeName p) (numberOf k)

/-- The levels of a constant as an expression of the page. -/
def encodeLevels (ls : List VLevel) : T (names (V := V)) Γ levels := levelList encodeLevel ls

/-- An expression for each index. -/
abbrev Choice (Γ : List (Ty H V)) := Nat → T (names (V := V)) Γ expr

/-- Below a binder: the new variable, and the earlier expressions weakened. -/
def Choice.bound (κ : Choice Γ) : Choice (expr :: Γ)
  | 0 => .var .zero
  | i + 1 => weaken (S := ParametricSource.ParameterTerms Terms names) (κ i)

/-- A term as an expression of the page. -/
def encode : {Γ : List (Ty H V)} → Choice Γ → VExpr → T (names (V := V)) Γ expr
  | _, κ, .bvar i => κ i
  | _, _, .sort l => sort (encodeLevel l)
  | _, _, .const c ls => const (encodeName c) (encodeLevels ls)
  | _, κ, .app f a => app (encode κ f) (encode κ a)
  | _, κ, .lam A b => lam (encode κ A) (encode κ.bound b)
  | _, κ, .forallE A B => pi (encode κ A) (encode κ.bound B)

/-! ### Substituting in the expressions chosen -/

section
variable (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ)

theorem bind_encodeLevel : (l : VLevel) → bind σ (encodeLevel l) = encodeLevel l
  | .zero => rfl
  | .succ l => congrArg levelSucc (bind_encodeLevel l)
  | .max l m => congrArg₂ levelMax (bind_encodeLevel l) (bind_encodeLevel m)
  | .imax l m => congrArg₂ levelIMax (bind_encodeLevel l) (bind_encodeLevel m)
  | .param _ => rfl

theorem bind_encodeName : (c : Lean.Name) → bind σ (encodeName c) = encodeName c
  | .anonymous => rfl
  | .str p s => congrArg (nameStr · (textOf s)) (bind_encodeName p)
  | .num p k => congrArg (nameNum · (numberOf k)) (bind_encodeName p)

theorem bind_members : (ls : List VLevel) → bindArgs σ (members encodeLevel ls) = members encodeLevel ls
  | [] => rfl
  | l :: ls => congrArg₂ (Args.cons (bs := [])) (bind_encodeLevel σ l) (bind_members ls)

theorem bind_encodeLevels (ls : List VLevel) : bind σ (encodeLevels ls) = encodeLevels ls :=
  congrArg (Term.op _) (bind_members σ ls)
end

theorem weaken_bind (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) (c : Ty H V) {s : Ty H V}
    (t : T names Γ s) :
    weaken (S := ParametricSource.ParameterTerms Terms names) (t := c) (bind σ t) =
      bind (liftSub σ [c]) (weaken (S := ParametricSource.ParameterTerms Terms names) t) := by
  let lifted : Sub (ParametricSource.ParameterTerms Terms names) (c :: Γ) (c :: Δ) := liftSub σ [c]
  have h : bind lifted (weaken (S := ParametricSource.ParameterTerms Terms names) t) =
      bind (fun s x => lifted s (.succ x)) t := bind_rename _ lifted t
  exact (rename_bind σ (fun _ x => .succ x) t).trans h.symm

theorem bound_bind (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) (κ : Choice Γ) :
    (fun i => bind (liftSub σ [expr]) (κ.bound i)) = Choice.bound fun i => bind σ (κ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (weaken_bind σ expr (κ i)).symm

theorem bind_encode : (e : VExpr) → {Γ Δ : List (Ty H V)} →
    (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) → (κ : Choice Γ) →
      bind σ (encode κ e) = encode (fun i => bind σ (κ i)) e
  | .bvar _, _, _, _, _ => rfl
  | .sort l, _, _, σ, _ => congrArg sort (bind_encodeLevel σ l)
  | .const c ls, _, _, σ, _ => congrArg₂ const (bind_encodeName σ c) (bind_encodeLevels σ ls)
  | .app f a, _, _, σ, κ => congrArg₂ app (bind_encode f σ κ) (bind_encode a σ κ)
  | .lam A b, _, _, σ, κ => congrArg₂ lam (bind_encode A σ κ)
      ((bind_encode b (liftSub σ [expr]) κ.bound).trans (congrArg (encode · b) (bound_bind σ κ)))
  | .forallE A B, _, _, σ, κ => congrArg₂ pi (bind_encode A σ κ)
      ((bind_encode B (liftSub σ [expr]) κ.bound).trans (congrArg (encode · B) (bound_bind σ κ)))

/-- **Renaming the variables of a written term** renames them in the expressions chosen. -/
theorem rename_encode (r : Ren (ParametricSource.ParameterTerms Terms names) Γ Δ) (κ : Choice Γ) (e : VExpr) :
    rename r (encode κ e) = encode (fun i => rename r (κ i)) e :=
  (bind_var_eq_rename r _).symm.trans ((bind_encode e _ κ).trans
    (congrArg (encode · e) (funext fun i => bind_var_eq_rename r (κ i))))

theorem rename_encodeLevel (r : Ren (ParametricSource.ParameterTerms Terms names) Γ Δ) (l : VLevel) :
    rename r (encodeLevel l) = encodeLevel l :=
  (bind_var_eq_rename r _).symm.trans (bind_encodeLevel _ l)

theorem weaken_encode (κ : Choice Γ) (e : VExpr) (c : Ty H V) :
    weaken (S := ParametricSource.ParameterTerms Terms names) (t := c) (encode κ e) =
      encode (fun i => weaken (S := ParametricSource.ParameterTerms Terms names) (κ i)) e :=
  rename_encode _ κ e

theorem weaken_encodeLevel (l : VLevel) (c : Ty H V) :
    weaken (S := ParametricSource.ParameterTerms Terms (names (V := V))) (t := c) (encodeLevel (Γ := Γ) l) =
      encodeLevel l :=
  rename_encodeLevel _ l

/-! ### Lifting and instances -/

theorem encode_liftN (n : Nat) : (e : VExpr) → (k : Nat) → {Γ : List (Ty H V)} → (κ : Choice Γ) →
    encode κ (e.liftN n k) = encode (fun i => if i < k then κ i else κ (n + i)) e
  | .bvar i, k, _, κ => apply_ite κ (i < k) i (n + i)
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, k, _, κ => congrArg₂ app (encode_liftN n f k κ) (encode_liftN n a k κ)
  | .lam A b, k, _, κ => congrArg₂ lam (encode_liftN n A k κ)
      ((encode_liftN n b (k + 1) κ.bound).trans (congrArg (encode · b) (below k κ)))
  | .forallE A B, k, _, κ => congrArg₂ pi (encode_liftN n A k κ)
      ((encode_liftN n B (k + 1) κ.bound).trans (congrArg (encode · B) (below k κ)))
where
  below (k : Nat) {Γ : List (Ty H V)} (κ : Choice Γ) :
      (fun i => if i < k + 1 then κ.bound i else κ.bound (n + i)) =
        Choice.bound fun i => if i < k then κ i else κ (n + i) := by
    funext i
    cases i with
    | zero => exact ite_eq_left (Nat.succ_pos k)
    | succ i =>
      rw [← Nat.add_assoc]
      by_cases h : i < k
      · simp only [h, Nat.succ_lt_succ h, ite_true, Choice.bound]
      · simp only [h, show ¬ i + 1 < k + 1 by omega, ite_false, Choice.bound]

/-- Below a binder a lifted term is written as the term outside, weakened. -/
theorem encode_lift (κ : Choice Γ) (e : VExpr) :
    encode κ.bound e.lift = weaken (S := ParametricSource.ParameterTerms Terms names) (encode κ e) :=
  (encode_liftN 1 e 0 κ.bound).trans ((congrArg (encode · e) (funext fun i =>
    (ite_eq_right (Nat.not_lt_zero i)).trans (congrArg κ.bound (Nat.add_comm 1 i)))).trans
      (weaken_encode κ e expr).symm)

theorem encode_instN : (e : VExpr) → (a : VExpr) → (k : Nat) → {Γ : List (Ty H V)} → (κ : Choice Γ) →
    encode κ (e.inst a k) =
      encode (fun i => if i < k then κ i else if i = k then encode (fun j => κ (k + j)) a else κ (i - 1)) e
  | .bvar i, a, k, _, κ => by
    simp only [VExpr.inst, VExpr.instVar, encode]
    split
    · rfl
    · split
      · exact (encode_liftN k a 0 κ).trans
          (congrArg (encode · a) (funext fun j => ite_eq_right (Nat.not_lt_zero j)))
      · rfl
  | .sort _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _ => rfl
  | .app f b, a, k, _, κ => congrArg₂ app (encode_instN f a k κ) (encode_instN b a k κ)
  | .lam A b, a, k, _, κ => congrArg₂ lam (encode_instN A a k κ)
      ((encode_instN b a (k + 1) κ.bound).trans (congrArg (encode · b) (below a k κ)))
  | .forallE A B, a, k, _, κ => congrArg₂ pi (encode_instN A a k κ)
      ((encode_instN B a (k + 1) κ.bound).trans (congrArg (encode · B) (below a k κ)))
where
  below (a : VExpr) (k : Nat) {Γ : List (Ty H V)} (κ : Choice Γ) :
      (fun i => if i < k + 1 then κ.bound i else
        if i = k + 1 then encode (fun j => κ.bound (k + 1 + j)) a else κ.bound (i - 1)) =
      Choice.bound fun i =>
        if i < k then κ i else if i = k then encode (fun j => κ (k + j)) a else κ (i - 1) := by
    funext i
    cases i with
    | zero => exact ite_eq_left (Nat.succ_pos k)
    | succ i =>
      by_cases h : i < k
      · simp only [h, Nat.succ_lt_succ h, ite_true, Choice.bound]
      · by_cases same : i = k
        · subst same
          simp only [Nat.lt_irrefl, ite_true, ite_false, Choice.bound]
          refine .trans (congrArg (encode · a) (funext fun j => ?_)) (weaken_encode _ a expr).symm
          rw [Nat.add_right_comm]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [h, same, show ¬ j + 1 + 1 < k + 1 by omega, show ¬ j + 1 + 1 = k + 1 by omega, ite_false,
            Nat.add_sub_cancel, Choice.bound]

/-- **An instance of lean4lean is an instance on the page.** -/
theorem encode_inst (κ : Choice Γ) (e a : VExpr) :
    encode κ (e.inst a) =
      inst (S := ParametricSource.ParameterTerms Terms names) (encode κ.bound e) (encode κ a) := by
  refine (encode_instN e a 0 κ).trans (.trans (congrArg (encode · e) ?_) (bind_encode e _ κ.bound).symm)
  funext i
  cases i with
  | zero => exact congrArg (encode · a) (funext fun j => congrArg κ (Nat.zero_add j))
  | succ i => exact (inst_weaken (κ i) (encode κ a)).symm

/-- Only the expressions for the indices that occur matter. -/
theorem encode_congr : (e : VExpr) → {d : Nat} → e.ClosedN d → {Γ : List (Ty H V)} → {κ κ' : Choice Γ} →
    (∀ i < d, κ i = κ' i) → encode κ e = encode κ' e
  | .bvar i, _, inScope, _, _, _, same => same i inScope
  | .sort _, _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _, _ => rfl
  | .app f a, _, inScope, _, _, _, same =>
      congrArg₂ app (encode_congr f inScope.1 same) (encode_congr a inScope.2 same)
  | .lam A b, _, inScope, _, _, _, same =>
      congrArg₂ lam (encode_congr A inScope.1 same) (encode_congr b inScope.2 (below same))
  | .forallE A B, _, inScope, _, _, _, same =>
      congrArg₂ pi (encode_congr A inScope.1 same) (encode_congr B inScope.2 (below same))
where
  below {d : Nat} {Γ : List (Ty H V)} {κ κ' : Choice Γ} (same : ∀ i < d, κ i = κ' i) :
      ∀ i < d + 1, κ.bound i = κ'.bound i
    | 0, _ => rfl
    | i + 1, h => congrArg weaken (same i (Nat.lt_of_succ_lt_succ h))

/-! ### Reading what was written -/

section
variable (ν : Env Γ)

theorem levelOf_encode : (l : VLevel) → levelOf ν (encodeLevel l) = l
  | .zero => rfl
  | .succ l => congrArg VLevel.succ (levelOf_encode l)
  | .max l m => congrArg₂ VLevel.max (levelOf_encode l) (levelOf_encode m)
  | .imax l m => congrArg₂ VLevel.imax (levelOf_encode l) (levelOf_encode m)
  | .param _ => rfl

theorem nameOf_encode : (c : Lean.Name) → nameOf ν (encodeName c) = c
  | .anonymous => rfl
  | .str p s => congrArg (Lean.Name.str · s) (nameOf_encode p)
  | .num p k => congrArg (Lean.Name.num · k) (nameOf_encode p)

theorem levelsOf_encode (ls : List VLevel) : levelsOf ν (encodeLevels ls) = ls :=
  (levelsOf_list ν encodeLevel ls).trans
    ((List.map_congr_left fun l _ => levelOf_encode ν l).trans (List.map_id' ls))
end

/-- Below a binder the expressions chosen are still read as the variables. -/
theorem term_bound {d : Nat} {κ : Choice Γ} {ν : Env Γ} (same : ∀ i < d, term ν (κ i) = .bvar i) :
    ∀ i < d + 1, term (ν.push [expr]) (κ.bound i) = .bvar i
  | 0, _ => rfl
  | i + 1, h => (term_weaken ν (κ i)).trans ((congrArg VExpr.lift (same i (Nat.lt_of_succ_lt_succ h))).trans
      (congrArg VExpr.bvar Lean4Lean.liftVar_base'))

/-- **A term is read back from what is written**, if the expressions for its variables are read as these variables. -/
theorem term_encode : (e : VExpr) → {d : Nat} → e.ClosedN d → {Γ : List (Ty H V)} → {κ : Choice Γ} → {ν : Env Γ} →
    (∀ i < d, term ν (κ i) = .bvar i) → term ν (encode κ e) = e
  | .bvar i, _, inScope, _, _, _, same => same i inScope
  | .sort l, _, _, _, _, ν, _ => (term_sort ν _).trans (congrArg VExpr.sort (levelOf_encode ν l))
  | .const c ls, _, _, _, _, ν, _ => (term_const ν _ _).trans
      (congrArg₂ VExpr.const (nameOf_encode ν c) (levelsOf_encode ν ls))
  | .app f a, _, inScope, _, _, ν, same => (term_app ν _ _).trans
      (congrArg₂ VExpr.app (term_encode f inScope.1 same) (term_encode a inScope.2 same))
  | .lam A b, _, inScope, _, _, ν, same => (term_lam ν _ _).trans
      (congrArg₂ VExpr.lam (term_encode A inScope.1 same) (term_encode b inScope.2 (term_bound same)))
  | .forallE A B, _, inScope, _, _, ν, same => (term_pi ν _ _).trans
      (congrArg₂ VExpr.forallE (term_encode A inScope.1 same) (term_encode B inScope.2 (term_bound same)))

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core
