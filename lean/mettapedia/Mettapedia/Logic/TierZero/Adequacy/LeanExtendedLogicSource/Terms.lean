module

public import Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical

/-!
# The patterns of Lean's page read as terms of any kind

`LeanHypothetical` reads the patterns of the page as lean4lean's terms (`VExpr`), which have no `let`, no literals and
no projections. Here a **kind of terms** (`Terms`) is a type with the constructors that the patterns write, a renaming
of its variables and an instantiation of the innermost one; `let` is a constructor that a kind may lack. The reading of
patterns (`readTerm`, `readLevel`), its stability under renaming (`readTerm_ren`) and the model of the page's judgments
(`model`) are given once for all kinds.

* `Terms VExpr`: lean4lean's terms, by the lemmas of `LeanHypothetical`.
* The judgments that both theories of the page have: `a ≡ b : A` (`eqJ`), `x ∈ A` (`lookupJ`) and `l ≈ m` (`levelJ`),
  whatever judgments a theory declares after them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean4Lean (VLevel VExpr)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open LeanHypothetical (leanDecls idxOf?_lt)

/-! ## Kinds of terms -/

/-- **A kind of terms** over de Bruijn variables: the constructors that the patterns of the page write, the renaming of
variables and the instantiation of variable `0`. -/
class Terms (T : Type) where
  bvar : ℕ → T
  sort : VLevel → T
  app : T → T → T
  lam : T → T → T
  pi : T → T → T
  /-- `let x : A := v; b`, given `v`, `A` and `b`, when the kind has it. -/
  letE : Option (T → T → T → T)
  rename : (ℕ → ℕ) → T → T
  inst : T → T → T
  rename_id : ∀ t, rename (fun i => i) t = t
  rename_comp : ∀ (f g : ℕ → ℕ) t, rename (fun i => g (f i)) t = rename g (rename f t)
  rename_bvar : ∀ f i, rename f (bvar i) = bvar (f i)
  rename_sort : ∀ f l, rename f (sort l) = sort l
  rename_app : ∀ f g a, rename f (app g a) = app (rename f g) (rename f a)
  rename_lam : ∀ f A b, rename f (lam A b) = lam (rename f A) (rename (liftK 1 f) b)
  rename_pi : ∀ f A b, rename f (pi A b) = pi (rename f A) (rename (liftK 1 f) b)
  rename_letE : ∀ make ∈ letE, ∀ f v A b,
    rename f (make v A b) = make (rename f v) (rename f A) (rename (liftK 1 f) b)
  /-- Renaming commutes with instantiation. -/
  rename_inst : ∀ f b t, rename f (inst b t) = inst (rename (liftK 1 f) b) (rename f t)
  /-- A body moved past a new variable, at this variable. -/
  inst_open : ∀ b, inst (rename (liftK 1 (· + 1)) b) (bvar 0) = b

/-- lean4lean's terms. They have no `let`. -/
instance : Terms VExpr where
  bvar := .bvar
  sort := .sort
  app := .app
  lam := .lam
  pi := .forallE
  letE := none
  rename := LeanHypothetical.rename
  inst b t := b.inst t
  rename_id := LeanHypothetical.rename_id
  rename_comp := LeanHypothetical.rename_comp
  rename_bvar _ _ := rfl
  rename_sort _ _ := rfl
  rename_app _ _ _ := rfl
  rename_lam _ _ _ := rfl
  rename_pi _ _ _ := rfl
  rename_letE _ h := nomatch h
  rename_inst := LeanHypothetical.rename_inst0
  inst_open := LeanHypothetical.open_bvar

variable {T : Type} [Terms T]

open Terms

theorem liftK_shift_zero : liftK 1 (· + 0) = fun i => i := liftK_id 1

@[simp] theorem rename_zero (t : T) : rename (· + 0) t = t := rename_id t

@[simp] theorem rename_under_zero (t : T) : rename (liftK 1 (· + 0)) t = t := by
  rw [liftK_shift_zero, rename_id]

/-! ## Values and constructors -/

/-- The values that the patterns write: terms and levels. -/
inductive Val (T : Type) where
  | term (t : T)
  | level (l : VLevel)

/-- A renaming moves the variables of a term. A level has none. -/
def Val.ren (f : ℕ → ℕ) : Val T → Val T
  | .term t => .term (rename f t)
  | .level l => .level l

theorem Val.ren_id : ∀ v : Val T, v.ren (fun i => i) = v
  | .term t => by rw [Val.ren, rename_id]
  | .level _ => rfl

theorem Val.ren_comp (f g : ℕ → ℕ) : ∀ v : Val T, v.ren (fun i => g (f i)) = (v.ren f).ren g
  | .term t => by rw [Val.ren, rename_comp]; rfl
  | .level _ => rfl

/-- The constructors that the patterns write, and the application `?b[t]` of a formal. -/
inductive Con where
  | sort | succ | zero | max | imax | app | lam | pi | letE | eval
  deriving DecidableEq

/-- The constructor that a label names. -/
def con (label : String) : Option Con :=
  if label = "lean:sort" then some .sort else if label = "lean:succ" then some .succ
  else if label = "lean:zero" then some .zero else if label = "lean:max" then some .max
  else if label = "lean:imax" then some .imax else if label = "lean:app" then some .app
  else if label = "lean:lam" then some .lam else if label = "lean:pi" then some .pi
  else if label = "lean:let" then some .letE else if label = Pattern.evalHead then some .eval else none

/-- The value of a formal at a sort: a term, a term over one more variable, or a level. -/
def formalTerm (a : Assign (Val T)) (x : String) : Option T :=
  match a x with
  | some (0, .term t) => some t
  | _ => none

def formalBody (a : Assign (Val T)) (x : String) : Option T :=
  match a x with
  | some (1, .term t) => some t
  | _ => none

def formalLevel (a : Assign (Val T)) (x : String) : Option VLevel :=
  match a x with
  | some (0, .level l) => some l
  | _ => none

section Formals

variable (a : Assign (Val T)) (f : ℕ → ℕ) (x : String)

theorem formalTerm_ren : formalTerm (a.ren Val.ren f) x = (formalTerm a x).map (rename f) := by
  unfold formalTerm Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
    obtain ⟨k, v⟩ := kv
    cases v <;> rcases k with _ | _ | k <;> simp [Val.ren, liftK_zero]

theorem formalBody_ren : formalBody (a.ren Val.ren f) x = (formalBody a x).map (rename (liftK 1 f)) := by
  unfold formalBody Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
    obtain ⟨k, v⟩ := kv
    cases v <;> rcases k with _ | _ | k <;> simp [Val.ren]

theorem formalLevel_ren : formalLevel (a.ren Val.ren f) x = formalLevel a x := by
  unfold formalLevel Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
    obtain ⟨k, v⟩ := kv
    cases v <;> rcases k with _ | _ | k <;> rfl

end Formals

/-! ## Reading patterns -/

/-- The level that a pattern writes. -/
def readLevel (a : Assign (Val T)) : Pattern → Option VLevel
  | .fvar x => formalLevel a x
  | .apply label args => match con label, args with
    | some .zero, [] => some .zero
    | some .succ, [l] => (readLevel a l).map .succ
    | some .max, [l, m] => (readLevel a l).bind fun l' => (readLevel a m).map (.max l')
    | some .imax, [l, m] => (readLevel a l).bind fun l' => (readLevel a m).map (.imax l')
    | _, _ => none
  | _ => none

/-- **The term that a pattern writes**, with the fresh names in scope, innermost first. A name in scope is its variable,
and a formal is its value moved past the names in scope. `?b[t]` is the body `b` at `t`. -/
def readTerm (a : Assign (Val T)) (scope : List String) : Pattern → Option T
  | .fvar x => match scope.idxOf? x with
    | some i => some (bvar i)
    | none => (formalTerm a x).map (rename (· + scope.length))
  | .apply label args => match con label, args with
    | some .sort, [l] => (readLevel a l).map sort
    | some .app, [f, x] => (readTerm a scope f).bind fun f' => (readTerm a scope x).map (app f')
    | some .lam, [A, .lambda (some x) b] =>
      (readTerm a scope A).bind fun A' => (readTerm a (x :: scope) b).map (lam A')
    | some .pi, [A, .lambda (some x) b] =>
      (readTerm a scope A).bind fun A' => (readTerm a (x :: scope) b).map (pi A')
    | some .letE, [v, A, .lambda (some x) b] =>
      (letE (T := T)).bind fun make => (readTerm a scope v).bind fun v' =>
        (readTerm a scope A).bind fun A' => (readTerm a (x :: scope) b).map (make v' A')
    | some .eval, [.fvar b, t] => (formalBody a b).bind fun body =>
      (readTerm a scope t).map (inst (rename (liftK 1 (· + scope.length)) body))
    | _, _ => none
  | _ => none

theorem readLevel_ren (a : Assign (Val T)) (f : ℕ → ℕ) (p : Pattern) :
    readLevel (a.ren Val.ren f) p = readLevel a p := by
  fun_induction readLevel a p with
  | case1 x => simp only [readLevel, formalLevel_ren]
  | case2 label h => simp [readLevel, h]
  | case3 label l h ih => simp [readLevel, h, ih]
  | case4 label l m h ih1 ih2 => simp [readLevel, h, ih1, ih2]
  | case5 label l m h ih1 ih2 => simp [readLevel, h, ih1, ih2]
  | case6 label args h1 h2 h3 h4 => rw [readLevel] <;> assumption
  | case7 t h1 h2 => cases t <;> simp_all [readLevel]

/-- A body at a term, moved along a renaming under the names in scope. -/
theorem rename_open (f : ℕ → ℕ) (d : ℕ) (body t : T) :
    inst (rename (liftK 1 (· + d)) (rename (liftK 1 f) body)) (rename (liftK d f) t) =
      rename (liftK d f) (inst (rename (liftK 1 (· + d)) body) t) := by
  rw [rename_inst, ← rename_comp, ← rename_comp, ← liftK_comp, ← liftK_comp]
  congr 3
  funext j
  exact (liftK_add d f j).symm

/-- **Reading commutes with renaming.** -/
theorem readTerm_ren (a : Assign (Val T)) (f : ℕ → ℕ) (scope : List String) (p : Pattern) :
    readTerm (a.ren Val.ren f) scope p = (readTerm a scope p).map (rename (liftK scope.length f)) := by
  fun_induction readTerm a scope p with
  | case1 scope x i h => simp [readTerm, h, rename_bvar, liftK_lt (idxOf?_lt h)]
  | case2 scope x h =>
    simp only [readTerm, h, formalTerm_ren, Option.map_map]
    congr 1
    funext t
    simp only [Function.comp_apply, ← rename_comp]
    congr 1
    funext i
    exact (liftK_add _ f i).symm
  | case3 scope label l h => simp [readTerm, h, readLevel_ren, Option.map_map, Function.comp_def, rename_sort]
  | case4 scope label g x h ih1 ih2 =>
    simp only [readTerm, h, ih1, ih2]
    cases readTerm a scope g <;> cases readTerm a scope x <;> simp [rename_app]
  | case5 scope label A x b h ih1 ih2 =>
    simp only [readTerm, h, ih1, ih2, List.length_cons]
    cases readTerm a scope A <;> cases readTerm a (x :: scope) b <;>
      simp [rename_lam, liftK_liftK, Nat.add_comm]
  | case6 scope label A x b h ih1 ih2 =>
    simp only [readTerm, h, ih1, ih2, List.length_cons]
    cases readTerm a scope A <;> cases readTerm a (x :: scope) b <;>
      simp [rename_pi, liftK_liftK, Nat.add_comm]
  | case7 scope label v A x b h ih1 ih2 ih3 =>
    simp only [readTerm, h, ih1, ih2, ih3, List.length_cons]
    cases found : letE (T := T) with
    | none => rfl
    | some make =>
      cases readTerm a scope v <;> cases readTerm a scope A <;> cases readTerm a (x :: scope) b <;>
        simp [rename_letE make found, liftK_liftK, Nat.add_comm]
  | case8 scope label b t h ih =>
    simp only [readTerm, h, ih, formalBody_ren]
    cases formalBody a b <;> cases readTerm a scope t <;> simp [rename_open]
  | case9 scope label args h1 h2 h3 h4 h5 h6 => rw [readTerm] <;> first | rfl | assumption
  | case10 scope t h1 h2 => cases t <;> simp_all [readTerm]

/-- The value that a pattern writes at a sort: a term at `Expr`, a level at `Level`. -/
def read (A : TypeExpr) (scope : List String) (a : Assign (Val T)) (p : Pattern) : Option (Val T) :=
  if A = .base "Expr" then (readTerm a scope p).map .term
  else if A = .base "Level" then (readLevel a p).map .level
  else none

theorem read_ren (A : TypeExpr) (scope : List String) (a : Assign (Val T)) (p : Pattern) (f : ℕ → ℕ) :
    read A scope (a.ren Val.ren f) p = (read A scope a p).map (Val.ren (liftK scope.length f)) := by
  unfold read
  split
  · rw [readTerm_ren]
    cases readTerm a scope p <;> rfl
  · split
    · rw [readLevel_ren]
      cases readLevel a p <;> rfl
    · rfl

/-- **The model of the page's judgments over a kind of terms.** The page declares no equations and no steps between
terms, since conversion is a judgment. -/
def model (T : Type) [Terms T] : Model where
  Val := Val T
  ren := Val.ren
  ren_id := Val.ren_id
  ren_comp := Val.ren_comp
  read := read
  read_ren := read_ren
  holds _ _ _ _ _ := False
  holds_ren _ _ _ _ _ _ h := h

/-! ## The judgments of the core -/

variable {more : List Declaration}

/-- `a ≡ b : A`. -/
def eqJ (a b A : T) : Judgment (model T) (leanDecls ++ more) := (⟨0, by simp [leanDecls]⟩, [.term a, .term b, .term A])

/-- `x ∈ A`: the variable `x` has the type `A`. -/
def lookupJ (x A : T) : Judgment (model T) (leanDecls ++ more) := (⟨1, by simp [leanDecls]⟩, [.term x, .term A])

/-- `l ≈ m`: equal levels. -/
def levelJ (l m : VLevel) : Judgment (model T) (leanDecls ++ more) := (⟨2, by simp [leanDecls]⟩, [.level l, .level m])

section Act

variable (f : ℕ → ℕ)

@[simp] theorem act_eqJ (a b A : T) : actJ (model T) (leanDecls ++ more) f (eqJ a b A) =
    eqJ (rename f a) (rename f b) (rename f A) := rfl

@[simp] theorem act_lookupJ (x A : T) : actJ (model T) (leanDecls ++ more) f (lookupJ x A) =
    lookupJ (rename f x) (rename f A) := rfl

@[simp] theorem act_levelJ (l m : VLevel) :
    actJ (model T) (leanDecls ++ more) f (levelJ (T := T) l m) = levelJ l m := rfl

end Act

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
