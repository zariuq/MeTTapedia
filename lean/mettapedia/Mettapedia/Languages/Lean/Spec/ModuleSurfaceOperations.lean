module

public import Mettapedia.Languages.Lean.Spec.ModuleSurface
public import Mettapedia.Languages.Lean.Spec.Versions.LiteralAuthorizations
public import Mettapedia.Languages.Lean.Spec.Versions.IterationPermission

/-!
# Closed operations across a module boundary

A private declaration can supply an operation on numerals without
publishing its defining term. A client sees a monomorphic binary
signature. The table is indexed by the implementation's identity,
after transporting names, and admits only rules proved for that
identity. A neutral argument does not license a step even in a
position that the implementation would discard.

The conclusion lives in the provider's theory. It does not equip
the client's bare statement with an unfolding rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Operations

open _root_.Lean (Name DefinitionSafety)
open Revision (Theory Derives)
open NatLitArith (litE natE binTy app2)
open Revision.LiteralFunctions (Basis)
open Revision.IterationPermission (Function call_at)

abbrev Binary := Nat → Nat → Nat
abbrev Ledger := Name → Option Binary

/-- Only records with the required interface can use a provider's rule. -/
def project (client : Env) (origin : Name → Name) (rules : Ledger) (n : Name) : Option Binary :=
  match client.lookup n with
  | some (.axiomInfo _ 0 ty false) =>
    if ty.eqB (binTy natE) then rules (origin n) else none
  | _ => none

def Licensed (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (rules : Ledger) : Prop :=
  ∀ ⦃n f⦄, rules n = some f → Function t U s Γ (.const n []) f

/-- Read exactly the supported literal calls in an expression. -/
def compute (table : Ledger) : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.const c []) x) y => do
    let f ← table c
    let a ← compute table x
    let b ← compute table y
    return f a b
  | _ => none

variable {client : Env} {origin : Name → Name} {rules : Ledger}
    {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {c : Name} {f : Binary} {k : Nat} {a b x : Expr}

theorem projection_iff :
    project client origin rules c = some f ↔
      (∃ n, client.lookup c = some (.axiomInfo n 0 (binTy natE) false)) ∧
        rules (origin c) = some f := by
  unfold project
  split
  next n ty hit =>
    rw [hit]
    simp [Expr.eqB_iff]
  next other =>
    constructor
    · intro h; cases h
    · rintro ⟨⟨n,h⟩,_⟩
      exact (other n (binTy natE) h).elim

theorem call_iff :
    compute (project client origin rules) (app2 c a b) = some k ↔
      (∃ n, client.lookup c = some (.axiomInfo n 0 (binTy natE) false)) ∧
      ∃ op m n, rules (origin c) = some op ∧
        compute (project client origin rules) a = some m ∧
        compute (project client origin rules) b = some n ∧ op m n = k := by
  simp only [app2, compute, bind, Option.bind_eq_some_iff, projection_iff,
    pure, Option.some.injEq]
  constructor
  · rintro ⟨op,⟨shown,ok⟩,m,h,n,l,r⟩
    exact ⟨shown,op,m,n,ok,h,l,r⟩
  · rintro ⟨shown,op,m,n,ok,h,l,r⟩
    exact ⟨op,⟨shown,ok⟩,m,h,n,l,r⟩

/-- Every intervening application can have its own implementation.
The public term is sent back through the same map at every depth. -/
theorem valid (basis : Basis t U s Γ) (certified : Licensed t U s Γ rules)
    (ok : compute (project client origin rules) x = some k) :
    Derives t U s Γ (x.rename origin) (litE k) natE := by
  induction x using compute.induct generalizing k with
  | case1 n =>
    simp only [compute, Option.some.injEq] at ok
    subst k
    exact basis.numeral n
  | case2 n l r ihl ihr =>
    obtain ⟨_,op,a,b,h,left,right,rfl⟩ := call_iff.mp ok
    exact call_at (certified h) (ihl left) (ihr right)
  | case3 => simp_all [compute]

theorem left_open (i : Nat) (y : Expr) :
    compute rules (app2 c (.bvar i) y) = none := by
  simp [app2, compute]

theorem right_open (i : Nat) (y : Expr) :
    compute rules (app2 c y (.bvar i)) = none := by
  simp [app2, compute]

theorem no_authority (absent : rules (origin c) = none) :
    compute (project client origin rules) (app2 c a b) = none := by
  cases h : compute (project client origin rules) (app2 c a b) with
  | none => rfl
  | some k =>
    obtain ⟨_,_,_,_,entry,_⟩ := call_iff.mp h
    rw [absent] at entry
    contradiction

open Revision.LiteralAuthorizations CheckControls

def exported := Env.empty.extend (.axiomInfo `plus 0 (binTy natE) false)
def link (n : Name) := if nameEqB n `plus then `Nat.add else n

/-- Same name and signature for both implementations. Replay of the
open equations distinguishes them, before any numeral is supplied. -/
def selected (d : ConstInfo) : Ledger :=
  fun n => if nameEqB n `Nat.add && permitsPlus d then some Nat.add else none

theorem addition : Licensed (state addInfo) 0 .safe [] (selected addInfo) := by
  intro n op hit
  simp only [selected, separates.1, Bool.and_true, nameEqB_iff] at hit
  split at hit
  next eq =>
    subst n
    cases hit
    exact ⟨available.2.2.binary, fun i j => revised_add i j⟩
  next => contradiction

theorem applied (m n : Nat) :
    compute (project exported link (selected addInfo)) (app2 `plus (litE m) (litE n)) =
      some (m + n) := by
  refine call_iff.mpr ⟨⟨`plus,Env.lookup_extend_self _ _⟩, Nat.add,m,n,?_,?_,?_,rfl⟩
  · have key : link `plus = `Nat.add := by simp [link, nameEqB_iff]
    simp [selected, key, separates.1, nameEqB_iff]
  · simp [compute,litE]
  · simp [compute,litE]

theorem nested (m n k : Nat) :
    Derives (state addInfo) 0 .safe []
      ((app2 `plus (app2 `plus (litE m) (litE n)) (litE k)).rename link)
      (litE (m+n+k)) natE := by
  apply valid (client := exported) available.2.1 addition
  have one := applied (m+n) k
  obtain ⟨shown, f, u, v, found, hu, hv, result⟩ := call_iff.mp one
  simp only [litE,compute,Option.some.injEq] at hu
  subst u
  exact call_iff.mpr ⟨shown, f, m+n, v, found, applied m n, hv, result⟩

theorem different_body (x y : Expr) :
    compute (project exported link (selected badAddInfo)) (app2 `plus x y) = none := by
  apply no_authority
  simp [selected, separates.2]

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Operations
