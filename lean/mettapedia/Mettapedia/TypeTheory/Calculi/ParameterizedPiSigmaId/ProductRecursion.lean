module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedSubstitution
import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TelescopeAbstraction

/-!
# Scalar functions by primitive recursion on products

A small pure fragment of the dependent term syntax. A fold may
retain several results at once. Its step sees both the predecessor
and the preceding result. Application of a local abstraction extends
the environment by a single value of its argument's sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion

inductive SortKey where
  | number
  | pair (left right : SortKey)
  deriving DecidableEq

def SortKey.Value : SortKey → Type
  | .number => Nat
  | .pair a b => a.Value × b.Value

abbrev Scope (n : Nat) := Fin n → SortKey

variable {n m : Nat} {Γ : Scope n} {a b : SortKey}

def push (Γ : Scope n) (a : SortKey) : Scope (n+1) :=
  fun i => Fin.cases a Γ i

abbrev Env (Γ : Scope n) := ∀ i, (Γ i).Value

def extend (e : Env Γ) {a : SortKey} (x : a.Value) : Env (push Γ a) :=
  fun i => Fin.cases (motive := fun i => (push Γ a i).Value) x (fun j => e j) i

inductive Expr : {n : Nat} → Scope n → SortKey → Type where
  | var {n : Nat} {Γ : Scope n} (i : Fin n) : Expr Γ (Γ i)
  | zero {n : Nat} {Γ : Scope n} : Expr Γ .number
  | succ {n : Nat} {Γ : Scope n} (x : Expr Γ .number) : Expr Γ .number
  | pair {n : Nat} {Γ : Scope n} {a b : SortKey} (x : Expr Γ a) (y : Expr Γ b) : Expr Γ (.pair a b)
  | left {n : Nat} {Γ : Scope n} {a b : SortKey} (x : Expr Γ (.pair a b)) : Expr Γ a
  | right {n : Nat} {Γ : Scope n} {a b : SortKey} (x : Expr Γ (.pair a b)) : Expr Γ b
  | bind {n : Nat} {Γ : Scope n} {a b : SortKey} (x : Expr Γ a) (body : Expr (push Γ a) b) : Expr Γ b
  | fold {n : Nat} {Γ : Scope n} {a : SortKey} (init : Expr Γ a)
      (step : Expr (push (push Γ .number) a) a) (size : Expr Γ .number) : Expr Γ a

def Expr.eval : {n : Nat} → {Γ : Scope n} → {a : SortKey} → Expr Γ a → Env Γ → a.Value
  | _,Γ,.(Γ i),.var i,e => e i
  | _,_,_,.zero,_ => (0 : Nat)
  | _,_,_,.succ x,e => (x.eval e).succ
  | _,_,_,.pair x y,e => (x.eval e,y.eval e)
  | _,_,_,.left x,e => (x.eval e).1
  | _,_,_,.right x,e => (x.eval e).2
  | _,_,_,.bind x body,e => body.eval (extend e (x.eval e))
  | _,_,a,.fold z step size,e =>
    Nat.rec (motive := fun _ => a.Value) (z.eval e)
      (fun i r => step.eval (extend (extend (a := .number) e i) r)) (size.eval e)

def SortKey.typeAt : SortKey → (n : Nat) → Tm Nat n
  | .number,_ => .const `Nat
  | .pair a b,n => .sigma (a.typeAt n) (b.typeAt (n+1))

def Expr.raw : {n : Nat} → {Γ : Scope n} → {a : SortKey} → Expr Γ a → Tm Nat n
  | _,Γ,.(Γ i),.var i => .var i
  | _,_,_,.zero => .const `zero
  | _,_,_,.succ x => .app (.const `succ) x.raw
  | _,_,_,.pair x y => .pair x.raw y.raw
  | _,_,_,.left x => .fst x.raw
  | _,_,_,.right x => .snd x.raw
  | _,_,_,.bind x body => .app (.lam body.raw) x.raw
  | n,_,a,.fold z step size => .app (.app (.app (.app (.const `IndG)
     (.lam (a.typeAt (n+1)))) z.raw) (.lam (.lam step.raw))) size.raw

abbrev SomeExpr (Γ : Scope n) := Σ a : SortKey, Expr Γ a

def expect (a : SortKey) (t : SomeExpr Γ) : Option (Expr Γ a) :=
  if e : t.1 = a then some (e ▸ t.2) else none

def parse : {n : Nat} → (Γ : Scope n) → Tm Nat n → Option (SomeExpr Γ)
  | _,_,.var i => some ⟨_,.var i⟩
  | _,_,.const `zero => some ⟨_,.zero⟩
  | _,Γ,.pair x y => do
    let l ← parse Γ x
    let r ← parse Γ y
    return ⟨_,.pair l.2 r.2⟩
  | _,Γ,.fst x => do
    let ⟨.pair _ _,v⟩ ← parse Γ x | none
    return ⟨_,.left v⟩
  | _,Γ,.snd x => do
    let ⟨.pair _ _,v⟩ ← parse Γ x | none
    return ⟨_,.right v⟩
  | _,Γ,.app (.const `succ) x => do
    return ⟨_,.succ (← expect .number (← parse Γ x))⟩
  | _,Γ,.app (.lam body) x => do
    let a ← parse Γ x
    let result ← parse (push Γ a.1) body
    return ⟨_,.bind a.2 result.2⟩
  | n,Γ,.app (.app (.app (.app (.const `IndG) (.lam mot)) z) (.lam (.lam step))) size => do
    let start ← parse Γ z
    if mot != start.1.typeAt (n+1) then none else
    let change ← parse (push (push Γ .number) start.1) step
    return ⟨_,.fold start.2 (← expect start.1 change) (← expect .number (← parse Γ size))⟩
  | _,_,_ => none

theorem parse_raw (v : Expr Γ a) : parse Γ v.raw = some ⟨a,v⟩ := by
  induction v with
  | var | zero => rfl
  | pair _ _ l r => simp only [Expr.raw,parse,l,r]; rfl
  | left _ h | right _ h | succ _ h => simp only [Expr.raw,parse,h]; rfl
  | bind _ _ x y => simp [Expr.raw,parse,x,y]
  | fold _ _ _ l k r => simp [Expr.raw,parse,l,k,r,expect]

/-- A call embedded under other binders must still name a closed
function. Substitution below constructs a candidate inverse to lifting.
The equality check excludes every hidden dependency on the caller. -/
abbrev Unary := Expr (fun _ : Fin 1 => .number) .number

def functionAt (e : Unary) (n : Nat) : Tm Nat n :=
  liftClosed (.lam e.raw)

def read (t : Tm Nat n) : Option Unary := do
  let .lam b := (subst (fun _ => .const `zero) t : Tm Nat 0) | none
  let e ← expect .number (← parse (fun _ : Fin 1 => .number) b)
  if functionAt e n = t then some e else none

theorem read_iff {t : Tm Nat n} {e : Unary} : read t = some e ↔ functionAt e n = t := by
  constructor
  · intro h
    unfold read at h
    split at h
    · simp only [bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,u,_,h⟩ := h
      split at h
      · cases h; assumption
      · contradiction
    · contradiction
  · rintro rfl
    simp [read,functionAt,TelescopeAbstraction.liftClosed_zero,parse_raw,expect]

def apply (e : Unary) (x : Nat) : Nat := e.eval (fun _ => x)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion
