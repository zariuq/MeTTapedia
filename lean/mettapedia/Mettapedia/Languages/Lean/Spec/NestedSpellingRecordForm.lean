module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordPrefix

/-!
# Source domains for public recursor generation

The common telescope and each constructor's domains are read at their
own positions. In a recursive field the domains for hypotheses are
those exposed by opening its function type. Their local annotations
are consumed separately. An explicit compatibility check compares only
these inputs with the computational declaration. It examines neither a
proposed recursor nor any of its equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

open _root_.Lean (Name)
open Lean4Lean (VLevel)
open InductDecl

structure Sites where
  parameters : List Term
  indices : Nat → List Term
  fields : Nat → Name → List Term
  result : Nat → Name → List Term
  hypotheses : Nat → Name → Nat → List Term
  targets : Nat → Name → Nat → List Term

def domains (xs : List Term) : List Term := xs.map Term.consume

def Sites.compareAs (v : Revision) (a : Sites) : Sites :=
  let change := List.map (Term.compareAs v)
  ⟨change a.parameters,fun j => change (a.indices j),
    fun j c => change (a.fields j c),fun j c => change (a.result j c),
    fun j c i => change (a.hypotheses j c i),fun j c i => change (a.targets j c i)⟩

def Stated (a : Sites) (j : Nat) (c : Constructor) :=
  (a.fields j c.name).map Term.erase = c.fields.map Field.dom ∧
  (domains (a.fields j c.name)).map Term.erase = c.fields.map Field.type ∧
  (a.result j c.name).map Term.erase = c.ret ∧
  ∀ r ∈ recFields c.fields,
    (domains (a.hypotheses j c.name r.1)).map Term.erase = r.2.1 ∧
    (a.targets j c.name r.1).map Term.erase = r.2.2.2

structure Aligned (d : InductDecl) (a : Sites) : Prop where
  parameters : (domains a.parameters).map Term.erase = d.params
  indices : ∀ j < d.ntypes, (domains (a.indices j)).map Term.erase = d.indicesOf j
  constructors : ∀ j c, (j,c) ∈ d.ctors → Stated a j c

def checkSites (d : InductDecl) (a : Sites) :=
  decide ((domains a.parameters).map Term.erase = d.params) &&
  (List.range d.ntypes).all (fun j =>
    decide ((domains (a.indices j)).map Term.erase = d.indicesOf j)) &&
  d.ctors.all fun (j,c) =>
    decide ((a.fields j c.name).map Term.erase = c.fields.map Field.dom) &&
    decide ((domains (a.fields j c.name)).map Term.erase = c.fields.map Field.type) &&
    decide ((a.result j c.name).map Term.erase = c.ret) &&
    (recFields c.fields).all fun r =>
      decide ((domains (a.hypotheses j c.name r.1)).map Term.erase = r.2.1) &&
      decide ((a.targets j c.name r.1).map Term.erase = r.2.2.2)

variable {a : Sites} {d : InductDecl} {v : Revision}

theorem checkSites_iff : checkSites d a ↔ Aligned d a := by
  simp only [checkSites,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    and_assoc]
  constructor
  · rintro ⟨p,i,c⟩
    exact ⟨p,i,fun j x => c (j,x)⟩
  · rintro ⟨p,i,c⟩
    exact ⟨p,i,fun (j,x) => c j x⟩

theorem compare_domains (v : Revision) (xs : List Term) :
    (domains xs).map (Term.compareAs v) = domains (xs.map (Term.compareAs v)) := by
  simp only [domains,List.map_map,Function.comp_def,Term.compare_consume]

theorem same_sites (d : InductDecl) (v : Revision) (a : Sites) :
    checkSites d (a.compareAs v) = checkSites d a := by
  simp only [checkSites,Sites.compareAs,← compare_domains,List.map_map,Function.comp_def,
    Term.compare_erase]

local instance : DecidableEq Name := fun _ _ => decidable_of_iff _ nameEqB_iff

/-- The non-expression components of a recursor record. -/
structure Header where
  name : Name
  arity : Nat
  all : List Name
  parameters : Nat
  indices : Nat
  motives : Nat
  minors : Nat
  k : Bool
  unsafeFlag : Bool
  deriving DecidableEq

structure Clause (α : Type) where
  ctor : Name
  fields : Nat
  rhs : α
  deriving DecidableEq

structure Public (α : Type) where
  header : Header
  signature : α
  rules : List (Clause α)
  deriving DecidableEq

def Header.publish (h : Header) (signature : Expr) (rules : List RecRule) : ConstInfo :=
  .recInfo h.name h.arity signature h.all h.parameters h.indices h.motives h.minors
    rules h.k h.unsafeFlag

def Clause.map {α β : Type} (f : α → β) (c : Clause α) : Clause β :=
  ⟨c.ctor,c.fields,f c.rhs⟩

def Public.map {α β : Type} (f : α → β) (r : Public α) : Public β :=
  ⟨r.header,f r.signature,r.rules.map (Clause.map f)⟩

def Clause.erase (c : Clause Term) : RecRule :=
  ⟨c.ctor,c.fields,c.rhs.erase⟩

def Public.erase (r : Public Term) : ConstInfo :=
  r.header.publish r.signature.erase (r.rules.map Clause.erase)

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
