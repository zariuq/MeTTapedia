module

public import Mettapedia.Logic.LP.ClauseSupport
public import Mettapedia.Logic.LP.ClauseReplay

/-!
# A shared first-order article for refutations and finite interpretations

A clause binds its own slots, not those of the next clause. The checker
reserves no finite pool of names for derivations. In a finite model
only variables occurring together in a clause are enumerated together.
Nullary operations have a distinct sort from proper functions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ClauseArticle

open Mettapedia.Logic.LP ClauseModels Addressed

abbrev Decls := List (String × ℕ)

structure Alphabet where
  ops : Decls
  tests : Decls

def Alphabet.constants (d : Alphabet) : Decls := d.ops.filter fun p => p.2 == 0
def Alphabet.functions (d : Alphabet) : Decls := d.ops.filter fun p => p.2 != 0

abbrev sig (d : Alphabet) : LPSignature where
  constants := Fin d.constants.length
  vars := ℕ
  relationSymbols := Fin d.tests.length
  relationArity i := (d.tests.get i).2
  functionSymbols := Fin d.functions.length
  functionArity i := (d.functions.get i).2

def wellFormed (d : Alphabet) : Bool :=
  [d.ops,d.tests].all fun xs =>
    let names := xs.map Prod.fst
    decide names.Nodup && !names.contains "eq"

inductive Expr where
  | slot (i : ℕ)
  | node (name : String) (args : List Expr)

abbrev Inputs := List (ℕ × List (Bool × Expr))

def vector {α : Type} (k : ℕ) (xs : List α) : Option (Fin k → α) :=
  if h : k = xs.length then some (fun i => xs.get (Fin.cast h i)) else none

-- Structural descent through the argument telescope also supports
-- kernel replay. The child list and the expression decrease together.
mutual
def term (d : Alphabet) (width : ℕ) : Expr → Option (Term (sig d))
  | .slot i => if i < width then some (.var i) else none
  | .node f [] => do
    let i ← d.constants.findFinIdx? fun p => p.1 == f
    return .const i
  | .node f args => do
    let i ← d.functions.findFinIdx? fun p => p.1 == f
    let ts ← terms d width args
    return .app i (← vector _ ts)

def terms (d : Alphabet) (width : ℕ) : List Expr → Option (List (Term (sig d)))
  | [] => some []
  | x :: xs => do return (← term d width x) :: (← terms d width xs)
end

def test (d : Alphabet) (width : ℕ) : Expr → Option (Test (sig d))
  | .slot _ => none
  | .node "eq" [s,t] => do return .inr (← term d width s, ← term d width t)
  | .node p args => do
    let i ← d.tests.findFinIdx? fun q => q.1 == p
    let ts ← args.mapM (term d width)
    return .inl ⟨i,← vector _ ts⟩

def decode (d : Alphabet) (cs : Inputs) : Option (Problem (sig d)) := do
  guard (wellFormed d)
  cs.mapM fun (width,c) => c.mapM fun (sign,l) => do
    return signed sign (← test d width l)

def fresh (d : Alphabet) (right : Bool) : Subst (sig d) :=
  fun i => .var (2 * i + right.toNat)

theorem apart (d : Alphabet) (x y : ℕ) :
    fresh d false x ≠ fresh d true y := by
  intro h
  have e : 2 * x + 0 = 2 * y + 1 := Term.var.inj h
  omega

def refutes (d : Alphabet) (cs : Inputs) (instructions : List Instruction) : Bool :=
  match decode d cs with
  | none => false
  | some problem => verify problem (fresh d false) (fresh d true) instructions

theorem refutes_sound (d : Alphabet) (cs : Inputs) (instructions : List Instruction)
    (accepted : refutes d cs instructions = true) :
    ∃ problem, decode d cs = some problem ∧
      ∀ (M : Type*) [s : (FirstOrderBridge.language (sig d)).Structure M] [Nonempty M],
        ¬ @Models _ problem M s := by
  unfold refutes at accepted
  split at accepted
  · contradiction
  next p h =>
    refine ⟨p,h,?_⟩
    intro M s ne
    exact verify_refutes accepted

structure Diagram where
  size : ℕ
  operations : List (String × List ℕ)
  tests : List (String × List Bool)

def columns {α : Type} (n : ℕ) :
    (decls : Decls) → List (String × List α) →
      Option ((i : Fin decls.length) → Fin (n ^ (decls.get i).2) → α)
  | [], [] => some (fun i => Fin.elim0 i)
  | (f,k) :: decls, (label,vs) :: rest => do
    guard (f == label && (n ≤ 1 || k ≤ vs.length))
    let first ← vector (n ^ k) vs
    let tail ← columns n decls rest
    return Fin.cons first tail
  | _, _ => none

/-- Leftmost arguments are the most significant digits. -/
def offset {n k : ℕ} (args : Fin k → Fin n) : Fin (n ^ k) :=
  finFunctionFinEquiv (args ∘ Fin.rev)

def tables (d : Alphabet) (u : Diagram) : Option (Tables (sig d) u.size) := do
  let size ← if h : 0 < u.size then some (⟨h⟩ : PLift (0 < u.size)) else none
  guard (wellFormed d)
  guard (u.operations.map Prod.fst == d.ops.map Prod.fst)
  let ops ← u.operations.mapM fun (f,vs) => do
    let values ← vs.mapM fun x =>
      if h : x < u.size then some (⟨x,h⟩ : Fin u.size) else none
    return (f,values)
  let zero := fun p : String × List (Fin u.size) =>
    d.constants.any fun entry => entry.1 == p.1
  let c ← columns u.size d.constants (ops.filter zero)
  let f ← columns u.size d.functions (ops.filter fun x => !zero x)
  let r ← columns u.size d.tests u.tests
  return {
    constant := fun i => c i ⟨0,Nat.pow_pos size.down⟩
    func := fun i args => f i (offset args)
    pred := fun i args => r i (offset args) }

def satisfies (d : Alphabet) (cs : Inputs) (u : Diagram) : Bool :=
  match decode d cs, tables d u with
  | some problem, some tab => localCheck tab problem
  | _, _ => false

theorem satisfies_sound (d : Alphabet) (cs : Inputs) (u : Diagram)
    (accepted : satisfies d cs u = true) :
    ∃ problem T, decode d cs = some problem ∧ tables d u = some T ∧
      0 < u.size ∧ @Models _ problem (Fin u.size) T.structureOf := by
  unfold satisfies at accepted
  split at accepted
  next p t hp ht => exact ⟨p,t,hp,ht,(localCheck_iff t p).mp accepted⟩
  next => contradiction

theorem incompatible (d : Alphabet) (cs : Inputs) (steps : List Instruction) (u : Diagram)
    (proof : refutes d cs steps = true) : satisfies d cs u = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,hp,noModel⟩ := refutes_sound d cs steps proof
  obtain ⟨q,t,hq,_,pos,model⟩ := satisfies_sound d cs u h
  have eq := Option.some.inj (hp.symm.trans hq)
  subst q
  exact @noModel (Fin u.size) t.structureOf ⟨⟨0,pos⟩⟩ model

end Mettapedia.Languages.MeTTa.Relay.ClauseArticle
