module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsMeaning
public import Lean4Lean.Theory.Typing.Basic

/-!
# Lean's logic in hypothetical form: the `LeanLogic` rows over lean4lean's terms

The `Judgments` and `Inferences` rows of the `.module` theory `LeanLogic.Lean` mean a telescope
signature (`ModuleSource.Judgments.Meaning.signature`) once their patterns are read as terms. Here
they are read as lean4lean's terms (`VExpr`, `VLevel`), and the theory's environment supplies the
rules no row can write.

* **Renaming lean4lean's terms** (`rename`): a renaming of de Bruijn variables, lifted under each
  binder. lean4lean's lifting is a renaming (`liftN_eq`), renaming commutes with instantiation
  (`rename_inst`) and fixes closed terms (`rename_closed`).
* **The model** (`model`): values are terms and levels (`LVal`). A pattern is read at its sort:
  a name in scope is its variable, a formal its value weakened past the scope, and the
  constructors `"lean:sort"`, `"lean:app"`, `"lean:lam"`, `"lean:pi"`, `"lean:zero"`,
  `"lean:succ"`, `"lean:max"` and `"lean:imax"` are lean4lean's; `^x.p` binds `x` as de Bruijn
  index `0`, and `?b[t]` instantiates the formal `b`, a term over one bound variable, at `t`
  (`readExpr`, `readLevel`). Reading commutes with renaming (`readExpr_ren`). The theory declares
  no equations and no steps (conversion is the judgment `eq`), so the model's relation is empty.
* **The rows** (`leanDecls`, `leanRows`): the module's `Judgments` block (`eq`, `lookup`,
  `level`) and its eleven inferences `Var`, `Symm`, `Trans`, `SortEq`, `App`, `Lam`, `Pi`, `Conv`,
  `Beta`, `Eta`, `ProofIrrel`, written as Lean values as the module writes them. That the module's
  decoder produces these values is not proved here.
* **The environment's rules** (`envSignature`): one schema per constant and level count, whose
  level premises are `level(lᵢ, l'ᵢ)`; one per definitional equation of the environment, with
  premises `level(lᵢ, lᵢ)`; and the level axioms `level(l, l')` for well-formed equivalent levels.
  The rows cannot write these: a constant's name is a string and a level parameter a number, and a
  row's pattern writes no carrier literal. The level axioms are the decision `LeanPres` makes by
  lean4lean's level decision procedure.
* **Lean's hypothetical signature** (`leanSignature`): the rows' signature beside the
  environment's.

Controls (`Controls`): positive, `"lean:lam"(A, ^x.?b[x])` reads as the identity `λ (x : Sort 1).
x`; negative, a formal of the wrong arity and a constructor no row writes are not read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical

open Lean4Lean
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.ParametricJudgment
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning

/-! ## Renaming lean4lean's terms -/

/-- A renaming of de Bruijn variables, lifted under each binder. -/
def rename (f : ℕ → ℕ) : VExpr → VExpr
  | .bvar i => .bvar (f i)
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app g a => .app (rename f g) (rename f a)
  | .lam A b => .lam (rename f A) (rename (liftK 1 f) b)
  | .forallE A b => .forallE (rename f A) (rename (liftK 1 f) b)

theorem rename_id : ∀ e : VExpr, rename (fun i => i) e = e
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app g a => by rw [rename, rename_id g, rename_id a]
  | .lam A b => by rw [rename, liftK_id, rename_id A, rename_id b]
  | .forallE A b => by rw [rename, liftK_id, rename_id A, rename_id b]

theorem rename_comp : ∀ (f g : ℕ → ℕ) (e : VExpr),
    rename (fun i => g (f i)) e = rename g (rename f e)
  | _, _, .bvar _ => rfl
  | _, _, .sort _ => rfl
  | _, _, .const _ _ => rfl
  | f, g, .app x a => by simp only [rename, rename_comp f g x, rename_comp f g a]
  | f, g, .lam A b => by
      simp only [rename, liftK_comp, rename_comp f g A, rename_comp (liftK 1 f) (liftK 1 g) b]
  | f, g, .forallE A b => by
      simp only [rename, liftK_comp, rename_comp f g A, rename_comp (liftK 1 f) (liftK 1 g) b]

theorem rename_add_zero (e : VExpr) : rename (· + 0) e = e := rename_id e

/-- lean4lean's lifting is a renaming. -/
theorem liftN_eq (n : ℕ) : ∀ (e : VExpr) (k : ℕ), e.liftN n k = rename (liftK k (· + n)) e
  | .bvar i, k => by
      show VExpr.bvar (liftVar n i k) = VExpr.bvar (liftK k (· + n) i)
      unfold liftVar liftK
      by_cases h : i < k
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
        show VExpr.bvar (n + i) = VExpr.bvar (i - k + n + k)
        congr 1
        omega
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app g a, k => by simp only [VExpr.liftN, rename, liftN_eq n g k, liftN_eq n a k]
  | .lam A b, k => by
      simp only [VExpr.liftN, rename, liftN_eq n A k, liftN_eq n b (k + 1), liftK_liftK,
        Nat.add_comm 1 k]
  | .forallE A b, k => by
      simp only [VExpr.liftN, rename, liftN_eq n A k, liftN_eq n b (k + 1), liftK_liftK,
        Nat.add_comm 1 k]

theorem lift_eq (e : VExpr) : e.lift = rename (· + 1) e := by
  rw [VExpr.lift, liftN_eq, liftK_zero]

theorem rename_liftN (f : ℕ → ℕ) (k : ℕ) (a : VExpr) :
    rename (liftK k f) (a.liftN k) = (rename f a).liftN k := by
  rw [liftN_eq, liftN_eq, liftK_zero, ← rename_comp, ← rename_comp]
  congr 1
  funext j
  exact liftK_add k f j

/-- **Renaming commutes with instantiation**, the renaming lifted past the instantiated variable.
-/
theorem rename_inst (f : ℕ → ℕ) : ∀ (e a : VExpr) (k : ℕ),
    rename (liftK k f) (e.inst a k) = (rename (liftK (k + 1) f) e).inst (rename f a) k
  | .bvar i, a, k => by
      show rename (liftK k f) (VExpr.instVar i a k) =
        VExpr.instVar (liftK (k + 1) f i) (rename f a) k
      unfold VExpr.instVar
      by_cases h : i < k
      · rw [ite_eq_left h, liftK_lt (show i < k + 1 by omega), ite_eq_left h]
        simp only [rename, liftK_lt h]
      · rw [ite_eq_right h]
        by_cases h' : i = k
        · subst h'
          rw [ite_eq_left rfl, liftK_lt (show i < i + 1 by omega), ite_eq_right h,
            ite_eq_left rfl]
          exact rename_liftN f i a
        · have hi : liftK (k + 1) f i = f (i - (k + 1)) + (k + 1) := by
            unfold liftK
            rw [ite_eq_right (by omega)]
          rw [ite_eq_right h', hi, ite_eq_right (by omega), ite_eq_right (by omega)]
          show VExpr.bvar (liftK k f (i - 1)) = _
          unfold liftK
          rw [ite_eq_right (by omega), show i - 1 - k = i - (k + 1) by omega]
          congr 1
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app g x, a, k => by
      simp only [VExpr.inst, rename, rename_inst f g a k, rename_inst f x a k]
  | .lam A b, a, k => by
      simp only [VExpr.inst, rename, rename_inst f A a k, liftK_liftK]
      rw [Nat.add_comm 1 k, rename_inst f b a (k + 1), Nat.add_comm 1 (k + 1)]
  | .forallE A b, a, k => by
      simp only [VExpr.inst, rename, rename_inst f A a k, liftK_liftK]
      rw [Nat.add_comm 1 k, rename_inst f b a (k + 1), Nat.add_comm 1 (k + 1)]

theorem rename_inst0 (f : ℕ → ℕ) (e a : VExpr) :
    rename f (e.inst a) = (rename (liftK 1 f) e).inst (rename f a) := by
  have := rename_inst f e a 0
  rwa [liftK_zero] at this

/-- A term closed below `k` is fixed by every renaming lifted under `k`. -/
theorem rename_closed (f : ℕ → ℕ) :
    ∀ (e : VExpr) (k : ℕ), e.ClosedN k → rename (liftK k f) e = e
  | .bvar i, k, h => by simp only [rename, liftK_lt (show i < k from h)]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app g a, k, h => by rw [rename, rename_closed f g k h.1, rename_closed f a k h.2]
  | .lam A b, k, h => by
      rw [rename, rename_closed f A k h.1, liftK_liftK, Nat.add_comm,
        rename_closed f b (k + 1) h.2]
  | .forallE A b, k, h => by
      rw [rename, rename_closed f A k h.1, liftK_liftK, Nat.add_comm,
        rename_closed f b (k + 1) h.2]

/-- A closed term is fixed by every renaming. -/
theorem rename_closed0 (f : ℕ → ℕ) {e : VExpr} (h : e.ClosedN) : rename f e = e := by
  have := rename_closed f e 0 h
  rwa [liftK_zero] at this

/-- Opening a body weakened under its binder at the bound variable gives the body back. -/
theorem open_bvar (b : VExpr) : (rename (liftK 1 (· + 1)) b).inst (.bvar 0) = b := by
  rw [← liftN_eq]
  exact VExpr.inst_liftN_bvar b 0

/-! ## The model -/

/-- The values the rows write: terms and levels. -/
inductive LVal where
  | expr (e : VExpr)
  | level (l : VLevel)

/-- A renaming moves a term's variables; a level has none. -/
def LVal.ren (f : ℕ → ℕ) : LVal → LVal
  | .expr e => .expr (rename f e)
  | .level l => .level l

theorem LVal.ren_id : ∀ v : LVal, v.ren (fun i => i) = v
  | .expr e => by rw [LVal.ren, rename_id]
  | .level _ => rfl

theorem LVal.ren_comp (f g : ℕ → ℕ) : ∀ v : LVal, v.ren (fun i => g (f i)) = (v.ren f).ren g
  | .expr e => by rw [LVal.ren, rename_comp]; rfl
  | .level _ => rfl

/-- The constructors the rows write. -/
inductive Con where
  | sort | succ | zero | max | imax | app | lam | pi | eval
  deriving DecidableEq

/-- The constructor a label names. -/
def con (label : String) : Option Con :=
  if label = "lean:sort" then some .sort else if label = "lean:succ" then some .succ
  else if label = "lean:zero" then some .zero else if label = "lean:max" then some .max
  else if label = "lean:imax" then some .imax else if label = "lean:app" then some .app
  else if label = "lean:lam" then some .lam else if label = "lean:pi" then some .pi
  else if label = Pattern.evalHead then some .eval else none

/-- A formal term over no bound variable. -/
def formalE (a : Assign LVal) (x : String) : Option VExpr :=
  match a x with
  | some (0, .expr e) => some e
  | _ => none

/-- A formal term over one bound variable. -/
def formal1 (a : Assign LVal) (x : String) : Option VExpr :=
  match a x with
  | some (1, .expr e) => some e
  | _ => none

/-- A formal level. -/
def formalL (a : Assign LVal) (x : String) : Option VLevel :=
  match a x with
  | some (0, .level l) => some l
  | _ => none

theorem formalE_eq_some {a : Assign LVal} {x : String} {e : VExpr} :
    formalE a x = some e ↔ a x = some (0, .expr e) := by
  unfold formalE
  split <;> simp_all

theorem formal1_eq_some {a : Assign LVal} {x : String} {e : VExpr} :
    formal1 a x = some e ↔ a x = some (1, .expr e) := by
  unfold formal1
  split <;> simp_all

theorem formalL_eq_some {a : Assign LVal} {x : String} {l : VLevel} :
    formalL a x = some l ↔ a x = some (0, .level l) := by
  unfold formalL
  split <;> simp_all

theorem formalE_ren (a : Assign LVal) (f : ℕ → ℕ) (x : String) :
    formalE (a.ren LVal.ren f) x = (formalE a x).map (rename f) := by
  unfold formalE Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
      obtain ⟨k, v⟩ := kv
      cases v <;> rcases k with _ | _ | k <;> simp [LVal.ren, liftK_zero]

theorem formal1_ren (a : Assign LVal) (f : ℕ → ℕ) (x : String) :
    formal1 (a.ren LVal.ren f) x = (formal1 a x).map (rename (liftK 1 f)) := by
  unfold formal1 Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
      obtain ⟨k, v⟩ := kv
      cases v <;> rcases k with _ | _ | k <;> simp [LVal.ren]

theorem formalL_ren (a : Assign LVal) (f : ℕ → ℕ) (x : String) :
    formalL (a.ren LVal.ren f) x = formalL a x := by
  unfold formalL Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
      obtain ⟨k, v⟩ := kv
      cases v <;> rcases k with _ | _ | k <;> rfl

/-- The level a pattern writes. -/
def readLevel (a : Assign LVal) : Pattern → Option VLevel
  | .fvar x => formalL a x
  | .apply label args => match con label, args with
    | some .zero, [] => some .zero
    | some .succ, [l] => (readLevel a l).map .succ
    | some .max, [l, m] => (readLevel a l).bind fun l' => (readLevel a m).map (.max l')
    | some .imax, [l, m] => (readLevel a l).bind fun l' => (readLevel a m).map (.imax l')
    | _, _ => none
  | _ => none

/-- The term a pattern writes, with the fresh names in scope (innermost first). -/
def readExpr (a : Assign LVal) (scope : List String) : Pattern → Option VExpr
  | .fvar x => match scope.idxOf? x with
    | some i => some (.bvar i)
    | none => (formalE a x).map (rename (· + scope.length))
  | .apply label args => match con label, args with
    | some .sort, [l] => (readLevel a l).map .sort
    | some .app, [f, x] =>
        (readExpr a scope f).bind fun f' => (readExpr a scope x).map (.app f')
    | some .lam, [A, .lambda (some x) b] =>
        (readExpr a scope A).bind fun A' => (readExpr a (x :: scope) b).map (.lam A')
    | some .pi, [A, .lambda (some x) b] =>
        (readExpr a scope A).bind fun A' => (readExpr a (x :: scope) b).map (.forallE A')
    | some .eval, [.fvar b, t] => (formal1 a b).bind fun body =>
        (readExpr a scope t).map fun t' => (rename (liftK 1 (· + scope.length)) body).inst t'
    | _, _ => none
  | _ => none

theorem idxOf?_lt {x : String} {l : List String} {i : ℕ} (h : l.idxOf? x = some i) :
    i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons y l ih =>
      rw [List.idxOf?_cons] at h
      split at h
      · cases h
        simp
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        simpa using ih hj

theorem readLevel_ren (a : Assign LVal) (f : ℕ → ℕ) (p : Pattern) :
    readLevel (a.ren LVal.ren f) p = readLevel a p := by
  fun_induction readLevel a p with
  | case1 x => simp only [readLevel, formalL_ren]
  | case2 label h => simp [readLevel, h]
  | case3 label l h ih => simp [readLevel, h, ih]
  | case4 label l m h ih1 ih2 => simp [readLevel, h, ih1, ih2]
  | case5 label l m h ih1 ih2 => simp [readLevel, h, ih1, ih2]
  | case6 label args h1 h2 h3 h4 => rw [readLevel] <;> assumption
  | case7 t h1 h2 => cases t <;> simp_all [readLevel]

/-- The instantiation step of `?b[t]` commutes with renaming. -/
theorem rename_open (f : ℕ → ℕ) (d : ℕ) (body t : VExpr) :
    (rename (liftK 1 (· + d)) (rename (liftK 1 f) body)).inst (rename (liftK d f) t) =
      rename (liftK d f) ((rename (liftK 1 (· + d)) body).inst t) := by
  rw [rename_inst0, ← rename_comp, ← rename_comp, ← liftK_comp, ← liftK_comp]
  congr 3
  funext j
  exact (liftK_add d f j).symm

/-- **Reading commutes with renaming.** -/
theorem readExpr_ren (a : Assign LVal) (f : ℕ → ℕ) (scope : List String) (p : Pattern) :
    readExpr (a.ren LVal.ren f) scope p =
      (readExpr a scope p).map (rename (liftK scope.length f)) := by
  fun_induction readExpr a scope p with
  | case1 scope x i h => simp [readExpr, h, rename, liftK_lt (idxOf?_lt h)]
  | case2 scope x h =>
      simp only [readExpr, h, formalE_ren, Option.map_map]
      congr 1
      funext e
      simp only [Function.comp_apply, ← rename_comp]
      congr 1
      funext i
      exact (liftK_add _ f i).symm
  | case3 scope label l h =>
      simp [readExpr, h, readLevel_ren, Option.map_map, Function.comp_def, rename]
  | case4 scope label g x h ih1 ih2 =>
      simp only [readExpr, h, ih1, ih2]
      cases readExpr a scope g <;> cases readExpr a scope x <;> simp [rename]
  | case5 scope label A x b h ih1 ih2 =>
      simp only [readExpr, h, ih1, ih2, List.length_cons]
      cases readExpr a scope A <;> cases readExpr a (x :: scope) b <;>
        simp [rename, liftK_liftK, Nat.add_comm]
  | case6 scope label A x b h ih1 ih2 =>
      simp only [readExpr, h, ih1, ih2, List.length_cons]
      cases readExpr a scope A <;> cases readExpr a (x :: scope) b <;>
        simp [rename, liftK_liftK, Nat.add_comm]
  | case7 scope label b t h ih =>
      simp only [readExpr, h, ih, formal1_ren]
      cases formal1 a b <;> cases readExpr a scope t <;> simp [rename_open]
  | case8 scope label args h1 h2 h3 h4 h5 => rw [readExpr] <;> first | rfl | assumption
  | case9 scope t h1 h2 => cases t <;> simp_all [readExpr]

/-- The value a pattern writes at a sort: a term at `Expr`, a level at `Level`. -/
def read (A : TypeExpr) (scope : List String) (a : Assign LVal) (p : Pattern) : Option LVal :=
  if A = .base "Expr" then (readExpr a scope p).map .expr
  else if A = .base "Level" then (readLevel a p).map .level
  else none

theorem read_ren (A : TypeExpr) (scope : List String) (a : Assign LVal) (p : Pattern)
    (f : ℕ → ℕ) :
    read A scope (a.ren LVal.ren f) p =
      (read A scope a p).map (LVal.ren (liftK scope.length f)) := by
  unfold read
  split
  · rw [readExpr_ren]
    cases readExpr a scope p <;> rfl
  · split
    · rw [readLevel_ren]
      cases readLevel a p <;> rfl
    · rfl

/-- **The model of Lean's terms.** The theory declares no equations and no steps, so its relation
is empty. -/
def model : Model where
  Val := LVal
  ren := LVal.ren
  ren_id := LVal.ren_id
  ren_comp := LVal.ren_comp
  read := read
  read_ren := read_ren
  holds _ _ _ _ _ := False
  holds_ren _ _ _ _ _ _ h := h

/-! ## The rows -/

/-- The sort `Expr`. -/
def E : TypeExpr := .base "Expr"

/-- The sort `Level`. -/
def L : TypeExpr := .base "Level"

/-- The sort `Expr -> Expr`. -/
def EE : TypeExpr := .arrow E E

/-- A variable occurrence. -/
def fv (x : String) : Pattern := .fvar x

/-- A constructor application. -/
def ap (c : String) (ps : List Pattern) : Pattern := .apply c ps

/-- `^x.p`. -/
def bind (x : String) (p : Pattern) : Pattern := .lambda (some x) p

/-- `?b[t]`. -/
def inst (b : String) (t : Pattern) : Pattern := .apply Pattern.evalHead [.fvar b, t]

/-- `eq(a, b, T)`. -/
def eqC (a b T : Pattern) : Call := ⟨"eq", [a, b, T]⟩

/-- `lookup(x, T)`. -/
def lookupC (x T : Pattern) : Call := ⟨"lookup", [x, T]⟩

/-- `level(l, m)`. -/
def levelC (l m : Pattern) : Call := ⟨"level", [l, m]⟩

/-- `"lean:sort"(l)`. -/
def sortP (l : Pattern) : Pattern := ap "lean:sort" [l]

/-- `"lean:pi"(A, ^x.?B[x])`. -/
def piP (A : Pattern) (B : String) : Pattern := ap "lean:pi" [A, bind "x" (inst B (fv "x"))]

/-- `"lean:lam"(A, ^x.?b[x])`. -/
def lamP (A : Pattern) (b : String) : Pattern := ap "lean:lam" [A, bind "x" (inst b (fv "x"))]

/-- `fresh x:Expr in {with lookup(x, A) in {P}}`. -/
def binder (A : Pattern) (P : Call) :
    Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Premise :=
  .fresh "x" E [.assuming (lookupC (fv "x") A) [.call P]]

/-- `eq(Expr, Expr, Expr); lookup(Expr, Expr); level(Level, Level);` -/
def leanDecls : List Declaration :=
  [⟨"eq", [E, E, E], [], .ordinary⟩, ⟨"lookup", [E, E], [], .ordinary⟩,
    ⟨"level", [L, L], [], .ordinary⟩]

/-- `Var . x:Expr, T:Expr | lookup(x, T) |- eq(x, x, T);` -/
def varRow : Inference :=
  ⟨"Var", [("x", E), ("T", E)], [.call (lookupC (fv "x") (fv "T"))], eqC (fv "x") (fv "x") (fv "T")⟩

/-- `Symm . a:Expr, b:Expr, T:Expr | eq(a, b, T) |- eq(b, a, T);` -/
def symmRow : Inference :=
  ⟨"Symm", [("a", E), ("b", E), ("T", E)], [.call (eqC (fv "a") (fv "b") (fv "T"))],
    eqC (fv "b") (fv "a") (fv "T")⟩

/-- `Trans . a:Expr, b:Expr, c:Expr, T:Expr | eq(a, b, T), eq(b, c, T) |- eq(a, c, T);` -/
def transRow : Inference :=
  ⟨"Trans", [("a", E), ("b", E), ("c", E), ("T", E)],
    [.call (eqC (fv "a") (fv "b") (fv "T")), .call (eqC (fv "b") (fv "c") (fv "T"))],
    eqC (fv "a") (fv "c") (fv "T")⟩

/-- `SortEq . l:Level, m:Level | level(l, m) |- eq("lean:sort"(l), "lean:sort"(m),
"lean:sort"("lean:succ"(l)));` -/
def sortEqRow : Inference :=
  ⟨"SortEq", [("l", L), ("m", L)], [.call (levelC (fv "l") (fv "m"))],
    eqC (sortP (fv "l")) (sortP (fv "m")) (sortP (ap "lean:succ" [fv "l"]))⟩

/-- `App . f, g, a, c, A:Expr, B:Expr -> Expr | eq(f, g, "lean:pi"(A, ^x.?B[x])), eq(a, c, A)
|- eq("lean:app"(f, a), "lean:app"(g, c), ?B[a]);` -/
def appRow : Inference :=
  ⟨"App", [("f", E), ("g", E), ("a", E), ("c", E), ("A", E), ("B", EE)],
    [.call (eqC (fv "f") (fv "g") (piP (fv "A") "B")), .call (eqC (fv "a") (fv "c") (fv "A"))],
    eqC (ap "lean:app" [fv "f", fv "a"]) (ap "lean:app" [fv "g", fv "c"]) (inst "B" (fv "a"))⟩

/-- `Lam . A, C:Expr, u:Level, b, d, B:Expr -> Expr | eq(A, C, "lean:sort"(u)),
fresh x:Expr in {with lookup(x, A) in {eq(?b[x], ?d[x], ?B[x])}}
|- eq("lean:lam"(A, ^x.?b[x]), "lean:lam"(C, ^x.?d[x]), "lean:pi"(A, ^x.?B[x]));` -/
def lamRow : Inference :=
  ⟨"Lam", [("A", E), ("C", E), ("u", L), ("b", EE), ("d", EE), ("B", EE)],
    [.call (eqC (fv "A") (fv "C") (sortP (fv "u"))),
      binder (fv "A") (eqC (inst "b" (fv "x")) (inst "d" (fv "x")) (inst "B" (fv "x")))],
    eqC (lamP (fv "A") "b") (lamP (fv "C") "d") (piP (fv "A") "B")⟩

/-- `Pi . A, C:Expr, u, v:Level, b, d:Expr -> Expr | eq(A, C, "lean:sort"(u)),
fresh x:Expr in {with lookup(x, A) in {eq(?b[x], ?d[x], "lean:sort"(v))}}
|- eq("lean:pi"(A, ^x.?b[x]), "lean:pi"(C, ^x.?d[x]), "lean:sort"("lean:imax"(u, v)));` -/
def piRow : Inference :=
  ⟨"Pi", [("A", E), ("C", E), ("u", L), ("v", L), ("b", EE), ("d", EE)],
    [.call (eqC (fv "A") (fv "C") (sortP (fv "u"))),
      binder (fv "A") (eqC (inst "b" (fv "x")) (inst "d" (fv "x")) (sortP (fv "v")))],
    eqC (piP (fv "A") "b") (piP (fv "C") "d") (sortP (ap "lean:imax" [fv "u", fv "v"]))⟩

/-- `Conv . A, B:Expr, u:Level, e, f:Expr | eq(A, B, "lean:sort"(u)), eq(e, f, A)
|- eq(e, f, B);` -/
def convRow : Inference :=
  ⟨"Conv", [("A", E), ("B", E), ("u", L), ("e", E), ("f", E)],
    [.call (eqC (fv "A") (fv "B") (sortP (fv "u"))), .call (eqC (fv "e") (fv "f") (fv "A"))],
    eqC (fv "e") (fv "f") (fv "B")⟩

/-- `Beta . A:Expr, e, B:Expr -> Expr, a:Expr |
fresh x:Expr in {with lookup(x, A) in {eq(?e[x], ?e[x], ?B[x])}}, eq(a, a, A)
|- eq("lean:app"("lean:lam"(A, ^x.?e[x]), a), ?e[a], ?B[a]);` -/
def betaRow : Inference :=
  ⟨"Beta", [("A", E), ("e", EE), ("B", EE), ("a", E)],
    [binder (fv "A") (eqC (inst "e" (fv "x")) (inst "e" (fv "x")) (inst "B" (fv "x"))),
      .call (eqC (fv "a") (fv "a") (fv "A"))],
    eqC (ap "lean:app" [lamP (fv "A") "e", fv "a"]) (inst "e" (fv "a")) (inst "B" (fv "a"))⟩

/-- `Eta . e, A:Expr, B:Expr -> Expr | eq(e, e, "lean:pi"(A, ^x.?B[x]))
|- eq("lean:lam"(A, ^x."lean:app"(e, x)), e, "lean:pi"(A, ^x.?B[x]));` -/
def etaRow : Inference :=
  ⟨"Eta", [("e", E), ("A", E), ("B", EE)], [.call (eqC (fv "e") (fv "e") (piP (fv "A") "B"))],
    eqC (ap "lean:lam" [fv "A", bind "x" (ap "lean:app" [fv "e", fv "x"])]) (fv "e")
      (piP (fv "A") "B")⟩

/-- `ProofIrrel . p, h, k:Expr | eq(p, p, "lean:sort"("lean:zero")), eq(h, h, p), eq(k, k, p)
|- eq(h, k, p);` -/
def proofIrrelRow : Inference :=
  ⟨"ProofIrrel", [("p", E), ("h", E), ("k", E)],
    [.call (eqC (fv "p") (fv "p") (sortP (ap "lean:zero" []))),
      .call (eqC (fv "h") (fv "h") (fv "p")), .call (eqC (fv "k") (fv "k") (fv "p"))],
    eqC (fv "h") (fv "k") (fv "p")⟩

/-- **The `Inferences` block of `LeanLogic.Lean`.** -/
def leanRows : List Inference :=
  [varRow, symmRow, transRow, sortEqRow, appRow, lamRow, piRow, convRow, betaRow, etaRow,
    proofIrrelRow]

/-! ## Judgments -/

/-- The judgments of the rows. -/
abbrev LJ := Judgment model leanDecls

/-- `eq(e, e', A)`: `e ≡ e' : A`. -/
def eqJ (e e' A : VExpr) : LJ := (⟨0, by decide⟩, [.expr e, .expr e', .expr A])

/-- `lookup(x, A)`: the variable `x` has type `A`. -/
def lookupJ (x A : VExpr) : LJ := (⟨1, by decide⟩, [.expr x, .expr A])

/-- `level(l, l')`: equivalent well-formed levels. -/
def levelJ (l l' : VLevel) : LJ := (⟨2, by decide⟩, [.level l, .level l'])

theorem act_eqJ (f : ℕ → ℕ) (e e' A : VExpr) :
    actJ model leanDecls f (eqJ e e' A) = eqJ (rename f e) (rename f e') (rename f A) := rfl

theorem act_lookupJ (f : ℕ → ℕ) (x A : VExpr) :
    actJ model leanDecls f (lookupJ x A) = lookupJ (rename f x) (rename f A) := rfl

theorem act_levelJ (f : ℕ → ℕ) (l l' : VLevel) :
    actJ model leanDecls f (levelJ l l') = levelJ l l' := rfl

/-! ## The environment's rules -/

variable (env : VEnv) (U : ℕ)

/-- The schemas the environment supplies. -/
inductive EnvOp where
  /-- A constant applied to `k` levels. -/
  | const (c : Name) (k : ℕ)
  /-- A definitional equation over `k` levels. -/
  | defeq (k : ℕ)
  /-- The level axioms. -/
  | level

/-- The premises of an environment schema: one level premise per level argument. -/
@[reducible] def EnvOp.Slot : EnvOp → Type
  | .const _ k => Fin k
  | .defeq k => Fin k
  | .level => Empty

/-- What an instance of an environment schema chooses: the constant and its two level lists, the
equation and its levels, or the two levels. -/
@[reducible] def EnvOp.Data : EnvOp → Type
  | .const _ _ => VConstant × List VLevel × List VLevel
  | .defeq _ => VDefEq × List VLevel
  | .level => VLevel × VLevel

/-- When a choice is an instance at a judgment. Constants' types and equations are closed, as
`LeanPres`'s `EnvClosed` asks, so that every renaming fixes them. -/
def EnvOp.Valid : (o : EnvOp) → o.Data → LJ → Prop
  | .const c k, x, j => env.constants c = some x.1 ∧ x.1.type.ClosedN ∧ x.1.uvars = k ∧
      x.2.1.length = k ∧ x.2.2.length = k ∧
      j = eqJ (.const c x.2.1) (.const c x.2.2) (x.1.type.instL x.2.1)
  | .defeq k, x, j => env.defeqs x.1 ∧ x.1.lhs.ClosedN ∧ x.1.rhs.ClosedN ∧ x.1.type.ClosedN ∧
      x.1.uvars = k ∧ x.2.length = k ∧
      j = eqJ (x.1.lhs.instL x.2) (x.1.rhs.instL x.2) (x.1.type.instL x.2)
  | .level, x, j => x.1.WF U ∧ x.2.WF U ∧ x.1 ≈ x.2 ∧ j = levelJ x.1 x.2

/-- The premise of an environment schema at a slot: `level(lᵢ, l'ᵢ)`. -/
def EnvOp.premise : (o : EnvOp) → o.Data → o.Slot → LJ
  | .const _ k, x, s => levelJ (x.2.1.getD (s : Fin k) .zero) (x.2.2.getD (s : Fin k) .zero)
  | .defeq k, x, s => levelJ (x.2.getD (s : Fin k) .zero) (x.2.getD (s : Fin k) .zero)
  | .level, _, s => nomatch s

/-- An instance moves along every renaming: its conclusion is closed or a level judgment. -/
theorem EnvOp.valid_act (f : ℕ → ℕ) : ∀ (o : EnvOp) (x : o.Data) (j : LJ),
    o.Valid env U x j → o.Valid env U x (actJ model leanDecls f j)
  | .const _ _, _, _, ⟨hc, cl, uv, l1, l2, hj⟩ => ⟨hc, cl, uv, l1, l2, by
      rw [hj, act_eqJ, rename_closed0 f cl.instL]; rfl⟩
  | .defeq _, _, _, ⟨hd, c1, c2, c3, uv, l, hj⟩ => ⟨hd, c1, c2, c3, uv, l, by
      rw [hj, act_eqJ, rename_closed0 f c1.instL, rename_closed0 f c2.instL,
        rename_closed0 f c3.instL]⟩
  | .level, _, _, ⟨w1, w2, eqv, hj⟩ => ⟨w1, w2, eqv, by rw [hj, act_levelJ]⟩

theorem subtype_heq {α β : Type} {P : α → β → Prop} {j j' : β} (h : j = j')
    {x : {a // P a j}} {y : {a // P a j'}} (hv : x.1 = y.1) : HEq x y := by
  subst h
  exact heq_of_eq (Subtype.ext hv)

/-- **The environment's rules**: constants, definitional equations and level axioms. -/
def envSignature : TSignature contexts (judgments model leanDecls) where
  Op := EnvOp
  Slot o := o.Slot
  binds _ _ := []
  Inst o _ j := { x : o.Data // o.Valid env U x j }
  premise {o} {_} {_} i s := o.premise i.1 s
  instAct {o} {_} {_} f {j} i := ⟨i.1, o.valid_act env U f i.1 j i.2⟩
  premise_act {o} {_} {_} f {_} i s := by
    cases o with
    | const c k => rfl
    | defeq k => rfl
    | level => exact nomatch s
  instAct_id i := subtype_heq (actJ_id model leanDecls _) rfl
  instAct_comp f g _ i := subtype_heq (actJ_comp model leanDecls f g _) rfl
  assumes _ _ := []
  assumes_act _ _ _ := by intros; rfl

/-- **Lean's hypothetical signature**: the `LeanLogic` rows beside the environment's rules. -/
def leanSignature : TSignature contexts (judgments model leanDecls) :=
  sum (signature model leanDecls leanRows) (envSignature env U)

/-! ## Controls -/

namespace Controls

/-- The assignment `A := Sort 1`, `b := bvar 0` (a term over one bound variable). -/
def idAssign : Assign LVal := fun y =>
  if y = "A" then some (0, .expr (.sort (.succ .zero)))
  else if y = "b" then some (1, .expr (.bvar 0)) else none

/-- Positive: `"lean:lam"(A, ^x.?b[x])` reads as `λ (x : Sort 1). x`. -/
theorem read_identity :
    readExpr idAssign [] (lamP (fv "A") "b") = some (.lam (.sort (.succ .zero)) (.bvar 0)) :=
  rfl

/-- Negative: `?A[x]` is not read when `A` is a term over no bound variable. -/
theorem arity_refused : readExpr idAssign ["x"] (inst "A" (fv "x")) = none := rfl

/-- Negative: a constant's name is no row's to write; `"lean:const"` is not read. -/
theorem const_refused : readExpr idAssign [] (ap "lean:const" [fv "A", .collection .vec [] none])
    = none := rfl

end Controls

end Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
