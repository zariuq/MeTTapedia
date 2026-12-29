module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FinalPublication

/-!
# Indexed mutual families over a finite directed graph

There is a family at each vertex, parametrized by a sort and indexed
by one of its elements. A leaf returns its label. A branch also takes
one function per outgoing edge. Applying the function to a label
returns a tree of the target family at that label. Both repeated
targets and cycles are allowed.

The supplied field levels are arbitrary. They play no role in the
written comparisons, and need not be correct in the raw request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision.Layout (Request data)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace MutualBranches

structure Graph where
  key : Nat
  size : Nat
  edges : Nat → List Nat
  positive : 0 < size
  bounded : ∀ i, i < size → ∀ j ∈ edges i, j < size

abbrev Levels := Nat → Nat → VLevel
abbrev u : VLevel := .param 0
abbrev v : VLevel := .succ u
abbrev parameters : List Expr := [.sort u]
abbrev indices : List Expr := [.bvar 0]
abbrev arity : Expr := .forallE (.sort u) (.forallE (.bvar 0) (.sort v))

def vertex (key i : Nat) := Name.num (.num `BranchFamily key) i
def leafName (key i : Nat) := Name.str (vertex key i) "leaf"
def branchName (key i : Nat) := Name.str (vertex key i) "branch"

def label (levels : Levels) (i : Nat) : Spec.Field :=
  ⟨.bvar 0,.bvar 0,levels i 0,.nonrecursive⟩

def domain (key k j : Nat) : Expr :=
  .forallE (.bvar k) (.app (.app (.const (vertex key j) [u]) (.bvar (k+1))) (.bvar 0))

def child (key : Nat) (levels : Levels) (i k j : Nat) : Spec.Field :=
  ⟨domain key k j,domain key k j,levels i k,.recursive [.bvar k] j [.bvar 0]⟩

def children (key : Nat) (levels : Levels) (i : Nat) : Nat → List Nat → List Spec.Field
  | _,[] => []
  | k,j :: js => child key levels i k j :: children key levels i (k+1) js

def leaf (key : Nat) (levels : Levels) (i : Nat) : Constructor :=
  ⟨leafName key i,parameters,[label levels i],[.bvar 0]⟩

def branch (g : Graph) (levels : Levels) (i : Nat) : Constructor :=
  ⟨branchName g.key i,parameters,label levels i :: children g.key levels i 1 (g.edges i),[.bvar (g.edges i).length]⟩

def family (g : Graph) (levels : Levels) (i : Nat) : InductiveType :=
  ⟨vertex g.key i,arity,indices,v,[leaf g.key levels i,branch g levels i],none⟩

def group (g : Graph) (levels : Levels) : InductDecl :=
  ⟨1,parameters,(List.range g.size).map (family g levels)⟩

def options : Features := ⟨false,true,false,false,false⟩

def request (g : Graph) (levels : Levels) : Request where
  d := group g levels
  isUnsafe := false
  explicit := some (List.replicate g.size options)
  base := data (group g levels) false
  recs := (List.range (group g levels).ntypes).map
    ((Recursors.declared options).record (group g levels) false)

variable {g : Graph} {levels : Levels} {i j : Nat} {c : Constructor} {ty : InductiveType}

theorem count (g : Graph) (levels : Levels) : (group g levels).ntypes = g.size := by
  simp [InductDecl.ntypes,group]

theorem public_only (g : Graph) (levels : Levels) :
    (group g levels).norig = (group g levels).ntypes := by
  have all (is : List Nat) :
      (is.map (family g levels)).takeWhile (·.container.isNone) = is.map (family g levels) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.map_cons,List.takeWhile_cons]
      exact congrArg (List.cons _) ih
  exact congrArg List.length (all _)

theorem member (atType : ty ∈ (group g levels).types) :
    ∃ i, i < g.size ∧ ty = family g levels i := by
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp atType
  exact ⟨i,List.mem_range.mp inside,rfl⟩

theorem at_type (levels : Levels) (inside : i < g.size) :
    (group g levels).types[i]? = some (family g levels i) := by
  simp [group,inside]

theorem formers (levels : Levels) (inside : i < g.size) :
    (group g levels).typeName i = vertex g.key i ∧
    (group g levels).containerOf i = none ∧ (group g levels).indicesOf i = indices := by
  rw [InductDecl.typeName,InductDecl.containerOf,InductDecl.indicesOf,at_type levels inside]
  exact ⟨rfl,rfl,rfl⟩

theorem result_level (g : Graph) (levels : Levels) : (group g levels).resultLevel = v := by
  have first := at_type levels g.positive
  unfold InductDecl.resultLevel
  cases shape : (group g levels).types with
  | nil => rw [shape] at first; cases first
  | cons ty rest => rw [shape] at first; cases first; rfl

theorem row_iff :
    (i,c) ∈ (group g levels).ctors ↔ i < g.size ∧ (c = leaf g.key levels i ∨ c = branch g levels i) := by
  rw [InductDecl.mem_ctors]
  constructor
  · rintro ⟨ty,slot,here⟩
    have inside : i < g.size := (List.getElem?_eq_some_iff.mp slot).1.trans_eq (count g levels)
    cases Option.some.inj (slot.symm.trans (at_type levels inside))
    exact ⟨inside,List.mem_cons.mp here |>.imp_right List.mem_singleton.mp⟩
  · rintro ⟨inside,here⟩
    exact ⟨_,at_type levels inside,List.mem_cons.mpr (here.imp_right List.mem_singleton.mpr)⟩

theorem child_count (key : Nat) (levels : Levels) (i k : Nat) (js : List Nat) :
    (children key levels i k js).length = js.length := by
  induction js generalizing k with
  | nil => rfl
  | cons _ _ ih => rw [children,List.length_cons,List.length_cons,ih]

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
