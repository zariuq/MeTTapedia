module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordForm
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionEquations

/-!
# Public signatures, rules and equations with the saved prefixes

The motive consumes the restored family. A constructor in a minor
retains that same specialization. The domains of recursive arguments
are abstracted twice, as products for the induction hypothesis and
as lambdas for the recursive call. In both places they are local
domains. The prefix of a copied constructor stays intact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

open Lean4Lean (VLevel)
open InductDecl
open Term (bvarsFrom indepTel liftTel forallTel lamTel)

structure Law (α : Type) where
  arity : Nat
  lhs : α
  rhs : α
  type : α
  risk : Bool

def Law.map {α β : Type} (f : α → β) (e : Law α) : Law β :=
  ⟨e.arity,f e.lhs,f e.rhs,f e.type,e.risk⟩

def Law.erase (e : Law Term) : Equation :=
  {uvars := e.arity, lhs := e.lhs.erase, rhs := e.rhs.erase,
   type := e.type.erase, isUnsafe := e.risk}

structure Plan where
  block : InductDecl
  policy : Recursors.Policy
  stored : Nat → List Term
  sites : Sites

namespace Plan

def nested (p : Expansion) (b : Book) (q : Recursors.Policy) (a : Sites) : Plan :=
  ⟨restore p,q,b.arguments p.originals,a⟩

def compareAs (v : Revision) (p : Plan) : Plan :=
  ⟨p.block,p.policy,fun j => (p.stored j).map (Term.compareAs v),p.sites.compareAs v⟩

theorem nested_compare (v : Revision) (p : Expansion) (b : Book) (q : Recursors.Policy) (a : Sites) :
    (nested p b q a).compareAs v = nested p (b.compareAs v) q (a.compareAs v) := by
  simp only [nested,compareAs]
  rw [show (b.compareAs v).arguments p.originals =
    (fun j => (b.arguments p.originals j).map (Term.compareAs v)) from
    funext (Book.compare_arguments b v p.originals)]

variable (p : Plan)

def level (t : Term) := t.instL (p.policy.levels p.block)

def localTypes (xs : List Term) := (domains xs).map p.level

def motive (j : Nat) :=
  let is := p.localTypes (p.sites.indices j)
  let type := applied p.block p.stored j is.length none (bvarsFrom 0 is.length)
  let target := if p.policy.large then Term.sort (.param 0) else .sort .zero
  forallTel is (.forallE none (p.level type) target)

def head (j shift : Nat) :=
  let d := p.block
  let recursor := Term.const (d.recNameOf j) (VLevel.params (p.policy.arity d))
  recursor.appN (bvarsFrom (shift + d.nminors + d.ntypes) d.nparams ++
    bvarsFrom (shift + d.nminors) d.ntypes ++ bvarsFrom shift d.nminors)

def recursive (j : Nat) (c : Constructor) (call : Bool) (r : RecursiveField) :=
  let d := p.block
  let nf := c.fields.length
  let width := if call then d.ntypes + d.nminors else d.ntypes
  let tel := p.localTypes (p.sites.hypotheses j c.name r.1)
  let nx := tel.length
  let binders := liftTel (nf - r.1) 0 (liftTel width r.1 tel)
  let indices := ((p.sites.targets j c.name r.1).map p.level).map fun e =>
    (e.liftN width (nx + r.1)).liftN (nf - r.1) nx
  let lhs := if call then p.head r.2.2.1 (nx + nf) else .bvar (nx + nf + (d.ntypes - 1 - r.2.2.1))
  let arg := Term.appN (.bvar (nx + (nf - 1 - r.1))) (bvarsFrom 0 nx)
  let body := Term.app (lhs.appN indices) arg
  if call then lamTel binders body else forallTel binders body

def minor (j : Nat) (c : Constructor) :=
  let d := p.block
  let nf := c.fields.length
  let fields := liftTel d.ntypes 0 (p.localTypes (p.sites.fields j c.name))
  let rows := recFields c.fields
  let n := rows.length
  let ihs := indepTel 0 (rows.map (p.recursive j c false))
  let indices := ((p.sites.result j c.name).map p.level).map fun e => (e.liftN d.ntypes nf).liftN n
  let obj := applied d p.stored j (n + nf + d.ntypes) (some c.name) (bvarsFrom n nf)
  let family := Term.appN (.bvar (n + nf + (d.ntypes - 1 - j))) indices
  forallTel (fields ++ ihs) (.app family (p.level obj))

def front :=
  p.localTypes p.sites.parameters ++ indepTel 0 ((List.range p.block.ntypes).map p.motive) ++
    indepTel 0 (p.block.ctors.map fun (j,c) => p.minor j c)

def signature (j : Nat) :=
  let d := p.block
  let is := p.localTypes (p.sites.indices j)
  let ni := is.length
  let obj := applied d p.stored j (ni + d.nminors + d.ntypes) none (bvarsFrom 0 ni)
  let family := Term.bvar (1 + ni + d.nminors + (d.ntypes - 1 - j))
  forallTel (p.front ++ liftTel (d.ntypes + d.nminors) 0 is)
    (.forallE none (p.level obj) (.app (family.appN (bvarsFrom 1 ni)) (.bvar 0)))

def binders (j : Nat) (c : Constructor) :=
  p.front ++ liftTel (p.block.ntypes + p.block.nminors) 0 (p.localTypes (p.sites.fields j c.name))

def rhs (m j : Nat) (c : Constructor) :=
  let nf := c.fields.length
  let ihs := (recFields c.fields).map (p.recursive j c true)
  lamTel (p.binders j c)
    (Term.appN (.bvar (nf + (p.block.nminors - 1 - m))) (bvarsFrom 0 nf ++ ihs))

def rules (j : Nat) : List (Clause Term) :=
  if p.policy.computes then
    (p.block.ctors.zipIdx.filter fun x => decide (x.1.1 = j)).map fun x =>
      ⟨x.1.2.name,x.1.2.fields.length,p.rhs x.2 x.1.1 x.1.2⟩
  else []

def publicAt (risk : Bool) (j : Nat) : Public Term :=
  let d := p.block
  ⟨⟨d.recNameOf j,p.policy.arity d,d.typeNames,d.nparams,(d.indicesOf j).length,
    d.ntypes,d.nminors,p.policy.k,risk⟩,p.signature j,p.rules j⟩

def equation (risk : Bool) (m j : Nat) (c : Constructor) : Law Term :=
  let d := p.block
  let nf := c.fields.length
  let obj := p.level (applied d p.stored j (nf + d.nminors + d.ntypes) (some c.name)
    (bvarsFrom 0 nf))
  let indices := (p.sites.result j c.name).map fun e => (p.level e).liftN (d.ntypes + d.nminors) nf
  let family := Term.bvar (nf + d.nminors + (d.ntypes - 1 - j))
  ⟨p.policy.arity d,lamTel (p.binders j c) (.app ((p.head j nf).appN indices) obj),
    p.rhs m j c,forallTel (p.binders j c) (.app (family.appN indices) obj),risk⟩

def equations (risk : Bool) : List (Law Term) :=
  if p.policy.computes then
    p.block.ctors.zipIdx.map fun ((j,c),m) => p.equation risk m j c
  else []

def records (risk : Bool) := (List.range p.block.ntypes).map (p.publicAt risk)

theorem backed {risk : Bool} {e : Law Term} (mem : e ∈ p.equations risk) :
    ∃ (j m : Nat) (c : Constructor), ((j,c),m) ∈ p.block.ctors.zipIdx ∧
      e = p.equation risk m j c ∧
      ⟨c.name,c.fields.length,e.rhs⟩ ∈ (p.publicAt risk j).rules := by
  unfold equations at mem
  split at mem
  · rename_i computes
    obtain ⟨⟨⟨j,c⟩,m⟩,whereAt,rfl⟩ := List.mem_map.mp mem
    refine ⟨j,m,c,whereAt,rfl,?_⟩
    change _ ∈ p.rules j
    rw [rules,ite_eq_left computes]
    exact List.mem_map.mpr ⟨((j,c),m),List.mem_filter.mpr ⟨whereAt,by simp⟩,rfl⟩
  · contradiction

end Plan
end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
