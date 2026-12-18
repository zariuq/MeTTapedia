module

public import Mettapedia.OSLF.MeTTaIL.Syntax.Surface

/-!
# Sort expressions with parameters

A sort parameter ranges over *sorts*. It has a scope independent of the term
variables. An application of a sort constructor retains its head and its
ordered arguments. In particular `Pair(A,B)` and `Pair(B,A)` remain distinct
over two parameters, even though a substitution may identify them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Sort syntax over a context of variables `V`. A named base sort is a
constructor with no arguments. -/
inductive SortExpr (V : Type) where
  | param (x : V)
  | con (name : String) (args : List (SortExpr V))
  | arrow (domain codomain : SortExpr V)
  | multiBinder (body : SortExpr V)
  | collection (kind : CollType) (element : SortExpr V)
  deriving Repr

namespace SortExpr
variable {V W U : Type}

/-- Structural induction over a sort and all the arguments of each
declared family, independent of any algorithm on the syntax. -/
theorem structuralCases (motive : SortExpr V → Prop)
    (variableCase : ∀ x, motive (.param x))
    (constructorCase : ∀ c xs, (∀ t ∈ xs, motive t) → motive (.con c xs))
    (arrowCase : ∀ a b, motive a → motive b → motive (.arrow a b))
    (binderCase : ∀ a, motive a → motive (.multiBinder a))
    (collectionCase : ∀ k a, motive a → motive (.collection k a))
    (t : SortExpr V) : motive t := by
  refine SortExpr.rec (motive_1 := motive) (motive_2 := fun xs => ∀ x ∈ xs, motive x)
    variableCase constructorCase arrowCase binderCase collectionCase (by simp) ?_ t
  intro x xs head tail y member
  rcases List.mem_cons.mp member with rfl | rest
  · exact head
  · exact tail _ rest

mutual
/-- Simultaneous substitution changes only sort parameters. -/
def subst (σ : V → SortExpr W) : SortExpr V → SortExpr W
  | .param x => σ x
  | .con c args => .con c (substArgs σ args)
  | .arrow a b => .arrow (subst σ a) (subst σ b)
  | .multiBinder a => .multiBinder (subst σ a)
  | .collection k a => .collection k (subst σ a)
termination_by structural a => a

def substArgs (σ : V → SortExpr W) : List (SortExpr V) → List (SortExpr W)
  | [] => []
  | t :: ts => subst σ t :: substArgs σ ts
termination_by structural ts => ts
end

@[simp] theorem substArgs_map (σ : V → SortExpr W) (ts : List (SortExpr V)) :
    substArgs σ ts = ts.map (subst σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [substArgs,ih,List.map_cons]

mutual
  def decEqExpr [DecidableEq V] (a b : SortExpr V) : Decidable (a = b) := by
    cases a <;> cases b
    case param.param x y => exact decidable_of_iff (x = y) ⟨congrArg param,param.inj⟩
    case con.con c xs d ys =>
      letI := decEqList xs ys
      exact decidable_of_iff (c = d ∧ xs = ys) ⟨fun h => congrArg₂ con h.1 h.2,con.inj⟩
    case arrow.arrow a b c d =>
      letI := decEqExpr a c
      letI := decEqExpr b d
      exact decidable_of_iff (a = c ∧ b = d) ⟨fun h => congrArg₂ arrow h.1 h.2,arrow.inj⟩
    case multiBinder.multiBinder a b =>
      letI := decEqExpr a b
      exact decidable_of_iff (a = b) ⟨congrArg multiBinder,multiBinder.inj⟩
    case collection.collection k a l b =>
      letI := decEqExpr a b
      exact decidable_of_iff (k = l ∧ a = b) ⟨fun h => congrArg₂ collection h.1 h.2,collection.inj⟩
    all_goals exact isFalse (by intro h; cases h)
  termination_by structural a

  def decEqList [DecidableEq V] (as bs : List (SortExpr V)) : Decidable (as = bs) := by
    cases as <;> cases bs
    case nil.nil => exact isTrue rfl
    case cons.cons a as b bs =>
      letI := decEqExpr a b
      letI := decEqList as bs
      exact decidable_of_iff (a = b ∧ as = bs) ⟨fun h => congrArg₂ List.cons h.1 h.2,List.cons.inj⟩
    all_goals exact isFalse (by intro h; cases h)
  termination_by structural as
end

instance [DecidableEq V] : DecidableEq (SortExpr V) := decEqExpr

@[simp] theorem subst_param (s : SortExpr V) : s.subst param = s := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [subst, substArgs_map, con.injEq, true_and]
    exact List.map_congr_left (g := id) ih |>.trans (List.map_id _)
  | _ => simp_all [subst]

/-- Sort parameters may themselves receive open sorts. -/
theorem subst_comp (σ : V → SortExpr W) (τ : W → SortExpr U) (s : SortExpr V) :
    (s.subst σ).subst τ = s.subst fun x => (σ x).subst τ := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [subst, substArgs_map, List.map_map, con.injEq, true_and]
    exact List.map_congr_left ih
  | _ => simp_all [subst]

mutual
/-- A constructor is used at its declared arity. The variable context and
constructor declarations are independent. -/
def formed (heads : String → Option Nat) (vars : V → Bool) : SortExpr V → Bool
  | .param x => vars x
  | .con c args => heads c == some args.length && formedArgs heads vars args
  | .arrow a b => formed heads vars a && formed heads vars b
  | .multiBinder a | .collection _ a => formed heads vars a
termination_by structural t => t

def formedArgs (heads : String → Option Nat) (vars : V → Bool) : List (SortExpr V) → Bool
  | [] => true
  | t :: ts => formed heads vars t && formedArgs heads vars ts
termination_by structural ts => ts
end

@[simp] theorem formedArgs_all (heads : String → Option Nat) (vars : V → Bool)
    (xs : List (SortExpr V)) :
    formedArgs heads vars xs = xs.all (formed heads vars) := by
  induction xs with
  | nil => rfl
  | cons t ts ih => rw [formedArgs,List.all_cons,ih]

theorem formed_subst {heads : String → Option Nat} {xs : V → Bool} {ys : W → Bool}
    (σ : V → SortExpr W) (hσ : ∀ x, xs x → (σ x).formed heads ys)
    {s : SortExpr V} (hs : s.formed heads xs) : (s.subst σ).formed heads ys := by
  induction s using structuralCases with
  | constructorCase c args ih =>
    simp only [formed, formedArgs_all, Bool.and_eq_true, List.all_eq_true] at hs
    simp only [subst, substArgs_map, formed, formedArgs_all, List.length_map, hs.1, Bool.true_and, List.all_eq_true,
      List.forall_mem_map]
    exact fun a h => ih a h (hs.2 a h)
  | _ => simp_all [subst, formed]

/-- The parameter-free fragment uses the existing MeTTaIL sorts. -/
def ofTypeExpr : TypeExpr → SortExpr V
  | .base c => .con c []
  | .arrow a b => .arrow (ofTypeExpr a) (ofTypeExpr b)
  | .multiBinder a => .multiBinder (ofTypeExpr a)
  | .collection k a => .collection k (ofTypeExpr a)

def toTypeExpr? : SortExpr V → Option TypeExpr
  | .param _ | .con _ (_ :: _) => none
  | .con c [] => some (.base c)
  | .arrow a b => return .arrow (← a.toTypeExpr?) (← b.toTypeExpr?)
  | .multiBinder a => return .multiBinder (← a.toTypeExpr?)
  | .collection k a => return .collection k (← a.toTypeExpr?)

@[simp] theorem subst_ofTypeExpr (σ : V → SortExpr W) (s : TypeExpr) :
    (ofTypeExpr s).subst σ = ofTypeExpr s := by
  induction s <;> simp_all [ofTypeExpr, subst]

/-- The ordinary fragment is embedded faithfully, including all binder and
collection forms. A genuine application has no ordinary reading. -/
theorem toTypeExpr?_iff (s : SortExpr V) (t : TypeExpr) :
    s.toTypeExpr? = some t ↔ s = ofTypeExpr t := by
  induction s using structuralCases generalizing t with
  | constructorCase c args => cases args <;> cases t <;> simp [toTypeExpr?, ofTypeExpr]
  | _ => cases t <;> simp_all [toTypeExpr?, ofTypeExpr, Option.bind_eq_some_iff, and_comm]
end SortExpr

end Mettapedia.GSLT.LanguageDef.Parametric
