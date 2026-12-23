module

public import Mettapedia.Languages.Lean.Spec.Versions.ApplicationImages

/-!
# Suspended product types in application evidence

A checked node stores the residual body, together with the terms of
its checked premises in argument order. Its type at observation is
the simultaneous substitution image. A parent consumes a child only
at a syntactic product, after comparing the child's type with that
domain. Other consumers can materialize the ordinary typing.

The comparison budget bounds speculation. A separate arity limit
bounds the evidence node. Neither may change a completed typing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Suspended

open Expr Check Demand
open _root_.Lean (DefinitionSafety)
open Mettapedia.Machines.ImageAgreement

structure Image where
  body : Expr
  arguments : Array Expr

def Image.value (x : Image) := instantiate x.body x.arguments

def Image.view (x : Image) := Binders.start x.body x.arguments

def Image.consistent (x y : Image) (budget : Nat) :=
  Images.machine.compareWith Expr.eqB budget x.view y.view

theorem Image.agreement (x y : Image) (budget : Nat) :
    x.consistent y budget = true ↔ x.value = y.value :=
  Images.decision _ _ _ _ _

abbrev Premises := List (Expr × Image)

def observed (xs : Premises) : Inputs := xs.map fun p => (p.1,p.2.value)

def advance (budget : Nat) : Expr → Array Expr → Premises → Option Image
  | T,σ,[] => some ⟨T,σ⟩
  | .forallE A B,σ,(x,type)::more =>
    if type.consistent ⟨A,σ⟩ budget then advance budget B (σ.push x) more else none
  | _,_,_ => none

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {f x T R A B a : Expr} {xs : Premises} {σ : Array Expr}
    {arity budget : Nat} {type : Image}

theorem advance_read (T : Expr) (σ : Array Expr) (xs : Premises) :
    (advance budget T σ xs).map Image.value = replay T σ (observed xs) := by
  induction xs generalizing T σ with
  | nil => simp [advance,observed,replay,Image.value]
  | cons p more ih =>
    obtain ⟨x,type⟩ := p
    cases T with
    | forallE A B =>
      simp only [observed,List.map_cons,advance,replay,Image.agreement,eqB_iff]
      rw [show (Image.mk A σ).value = instantiate A σ from rfl]
      by_cases eq : type.value = instantiate A σ
      · rw [ite_eq_left eq,ite_eq_left eq]
        exact ih _ _
      · rw [ite_eq_right eq,ite_eq_right eq]
        rfl
    | _ => rfl

theorem arguments (accepted : advance budget T σ xs = some type) :
    type.arguments.toList = σ.toList ++ xs.map Prod.fst := by
  induction xs generalizing T σ with
  | nil => rw [advance] at accepted; cases accepted; simp
  | cons p more ih =>
    obtain ⟨x,dom⟩ := p
    cases T <;> try contradiction
    rw [advance] at accepted
    split at accepted
    · simpa using ih accepted
    · contradiction

/-- Only the checked arguments can accompany a residual product. -/
def issue (arity budget : Nat) (f T : Expr) (xs : Premises) (x raw : Expr) : Option Image :=
  if 0 < xs.length && xs.length ≤ arity && x.eqB (f.appN (xs.map Prod.fst)) then
    (advance budget T #[] xs).filter fun pending => pending.body.eqB raw
  else none

theorem checked (accepted : issue arity budget f T xs x R = some type) :
    0 < xs.length ∧ xs.length ≤ arity ∧ x = f.appN (xs.map Prod.fst) ∧
    type.body = R ∧ type.arguments.toList = xs.map Prod.fst ∧
    advance budget T #[] xs = some type := by
  rw [issue] at accepted
  split at accepted
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,eqB_iff] at h
    obtain ⟨hit,body⟩ := Option.filter_eq_some_iff.mp accepted
    exact ⟨h.1.1,h.1.2,h.2,eqB_iff.mp body,by simpa using arguments hit,hit⟩
  · contradiction

/-- Completeness and agreement with a node whose result type is recorded
in full, without imposing a lower bound on the comparison budget. -/
theorem observation (arity budget : Nat) (f T : Expr) (xs : Premises) (x expected : Expr) :
    (∃ type, issue arity budget f T xs x type.body = some type ∧ type.value = expected) ↔
      Products.issue arity f T (observed xs) x expected = true := by
  have shape : (observed xs).map Prod.fst = xs.map Prod.fst := by
    simp [observed,Function.comp_def]
  have size : (observed xs).length = xs.length := by simp [observed]
  rw [Products.issue,size,shape,← advance_read (budget := budget)]
  simp only [Bool.and_eq_true,decide_eq_true_eq,eqB_iff,Option.any_eq_true,
    Option.map_eq_some_iff,exists_eq_right]
  constructor
  · rintro ⟨type,pass,rfl⟩
    obtain ⟨pos,bound,eq,_,_,ready⟩ := checked pass
    exact ⟨⟨⟨pos,bound⟩,eq⟩,_,ready,rfl⟩
  · rintro ⟨⟨⟨pos,bound⟩,eq⟩,type,ready,rfl⟩
    refine ⟨type,?_,rfl⟩
    simp [issue,ready,pos,bound,eq,eqB_iff,Option.filter_eq_some_iff]

local notation "J" => TypedDefEq ext pg E eqs U safety Γ

theorem typed (fn : J f f T) (args : ∀ p ∈ xs, J p.1 p.1 p.2.value)
    (accepted : issue arity budget f T xs x R = some type) : J x x type.value := by
  have material : ∀ p ∈ observed xs, J p.1 p.1 p.2 := by
    intro p mem
    obtain ⟨pair,member,rfl⟩ := List.mem_map.mp mem
    exact args pair member
  obtain ⟨_,_,_,rfl,_⟩ := checked accepted
  exact Products.issue_sound fn material ((observation _ _ _ _ _ _ _).mp ⟨type,accepted,rfl⟩)

theorem consume (parent : J a a (instantiate (.forallE A B) σ))
    (child : J x x type.value)
    (domain : type.consistent ⟨A,σ⟩ budget = true) :
    J (.app a x) (.app a x) (instantiate B (σ.push x)) := by
  rw [product] at parent
  rw [(Image.agreement _ _ _).mp domain] at child
  rw [push]
  exact .appDF parent child

theorem pending_child (parent : J a a (instantiate (.forallE A B) σ))
    (fn : J f f T) (args : ∀ p ∈ xs, J p.1 p.1 p.2.value)
    (accepted : issue arity budget f T xs x R = some type)
    {limit : Nat} (quick : Images.machine.agrees limit type.view (Binders.start A σ) = true) :
    J (.app a x) (.app a x) (instantiate B (σ.push x)) :=
  consume (budget := limit) parent (typed fn args accepted)
    ((Image.agreement _ _ _).mpr (Images.images quick))

end Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Suspended
