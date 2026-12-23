module

public import Mettapedia.Machines.DelayedBindingTrees
public import Mettapedia.Languages.ProcessCalculi.MORK.Space

/-!
# PeTTa operands as abstractions over a local environment

The variables of a PeTTa expression are named. The first occurrence of a
name in the binding environment is the one read, even if an earlier call
supplied another value under the same name. An abstraction over the names
is independent of the values. Its arguments can themselves be open atoms.

Terms are Transform binding trees. A name missing from the environment is
a free name, so applying the abstraction does not replace names in the
supplied data a second time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundOperands

open OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

inductive Head where
  | free (name : String)
  | symbol (name : String)
  | grounded (val : GroundedValue)
  | expression
  | bind (name : String)
  | call

abbrev SyntaxTree := Term Head

def locate (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (locate x ys).map Nat.succ

def reference (scope : List String) (x : String) : SyntaxTree :=
  match locate x scope with
  | none => .node (.free x) .nil
  | some i => .idx i

mutual
  def abstractOver (scope : List String) : Atom → SyntaxTree
    | .var name => reference scope name
    | .symbol name => .node (.symbol name) .nil
    | .grounded value => .node (.grounded value) .nil
    | .expression es => .node .expression (abstractFields scope es)

  def abstractFields (scope : List String) : List Atom → Fields Head
    | [] => .nil
    | x :: xs => .cons 0 (abstractOver scope x) (abstractFields scope xs)
end

def datum := abstractOver []

mutual
  def read : SyntaxTree → Option Atom
    | .node (.free name) .nil => some (.var name)
    | .node (.symbol name) .nil => some (.symbol name)
    | .node (.grounded v) .nil => some (.grounded v)
    | .node .expression fs => (readFields fs).map Atom.expression
    | _ => none

  def readFields : Fields Head → Option (List Atom)
    | .nil => some []
    | .cons 0 t ts => do return (← read t) :: (← readFields ts)
    | .cons (_+1) _ _ => none
end

mutual
  theorem read_datum : ∀ a : Atom, read (datum a) = some a
    | .var _ => by simp [datum,abstractOver,reference,locate,read]
    | .symbol _ => by simp [datum,abstractOver,read]
    | .grounded _ => by simp [datum,abstractOver,read]
    | .expression xs => by simp [datum,abstractOver,read,read_fields xs]

  theorem read_fields : ∀ xs : List Atom, readFields (abstractFields [] xs) = some xs
    | [] => by simp [abstractFields,readFields]
    | a :: xs => by
      rw [abstractFields,readFields,show read (abstractOver [] a) = some a from read_datum a,
        read_fields xs]
      rfl
end

theorem datum_injective : Function.Injective datum := by
  intro a b eq
  exact Option.some.inj ((read_datum a).symm.trans ((congrArg read eq).trans (read_datum b)))

theorem in_range {x : String} {i : Nat} {scope : List String}
    (found : locate x scope = some i) : i < scope.length := by
  induction scope generalizing i with
  | nil => contradiction
  | cons y ys ih =>
    rw [locate] at found
    split at found
    · cases found; simp
    · obtain ⟨j,ok,rfl⟩ := Option.map_eq_some_iff.mp found
      exact Nat.succ_lt_succ (ih ok)

mutual
  theorem supported (scope : List String) : ∀ a : Atom,
      Term.supportedAt scope.length (abstractOver scope a) = true
    | .var x => by
      rw [abstractOver,reference]
      cases test : locate x scope with
      | none => simp [Term.supportedAt,Term.Fields.supportedAt]
      | some i => simp [Term.supportedAt,in_range test]
    | .symbol _ | .grounded _ => by simp [abstractOver,Term.supportedAt,Term.Fields.supportedAt]
    | .expression xs => by simp [abstractOver,Term.supportedAt,supported_fields scope xs]

  theorem supported_fields (scope : List String) : ∀ xs : List Atom,
      Term.Fields.supportedAt scope.length (abstractFields scope xs) = true
    | [] => by simp [abstractFields,Term.Fields.supportedAt]
    | a :: xs => by simp [abstractFields,Term.Fields.supportedAt,supported scope a,supported_fields scope xs]
end

def names (σ : Subst) := σ.map Prod.fst

def values (σ : Subst) := σ.map fun b => datum b.2

theorem lookup (σ : Subst) (x : String) :
    (locate x (names σ)).bind (fun i => (values σ)[i]?) = (σ.lookup x).map datum := by
  induction σ with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨k,v⟩ := y
    by_cases h : x = k
    · subst k; simp [names,values,locate,Subst.lookup]
    · cases pos : locate x (names ys) <;>
        simp [names,values,locate,Subst.lookup,h,Ne.symm h] at pos ih ⊢ <;>
        simpa [pos] using ih

theorem placed (σ : Subst) (x : String) :
    Term.substituteMany (slots (values σ)) (reference (names σ) x) =
      datum (applySubst σ (.var x)) := by
  have bind := lookup σ x
  rw [reference,applySubst]
  cases pos : locate x (names σ) with
  | none =>
    have absent : σ.lookup x = none := by
      cases key : σ.lookup x <;> simp_all
    simp [absent,datum,abstractOver,reference,locate,substitute_node,substitute_fields_nil]
  | some i =>
    have less : i < (values σ).length := by simpa [names,values] using in_range pos
    have ok := List.getElem?_eq_getElem less
    rw [pos,Option.bind_some,ok] at bind
    obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp bind.symm
    rw [Term.substituteMany_idx]
    simp [slots,ok,hv,eq]

mutual
  theorem applied (σ : Subst) : ∀ a : Atom,
      Term.substituteMany (slots (values σ)) (abstractOver (names σ) a) =
        datum (applySubst σ a)
    | .var x => placed σ x
    | .grounded _ | .symbol _ => by
      simp only [abstractOver,datum,applySubst,substitute_node,substitute_fields_nil]
    | .expression xs => by
      simp only [abstractOver,datum,applySubst,substitute_node,applied_fields σ xs]

  theorem applied_fields (σ : Subst) : ∀ xs : List Atom,
      substituteFields (slots (values σ)) (abstractFields (names σ) xs) =
        abstractFields [] (applySubst.applySubstList σ xs)
    | [] => substitute_fields_nil _
    | a :: xs => by
      rw [abstractFields,substitute_fields_cons,underBinders_zero,applied σ a,applied_fields σ xs]
      rfl
end

end Mettapedia.Languages.MeTTa.PeTTa.BoundOperands
