module

public import Mettapedia.Languages.Lean.Spec.NestedVisits
import Mettapedia.OSLF.MeTTaIL.DecimalNames
import all Init.Meta.Defs

/-!
# A finite obstruction to the generated name search

The environment contains a one-parameter family without
constructors. The first n suffixes that the generator would
try for this family are already occupied by definitions.
This intermediate lookup table omits the recursor.
NestedNameHistory adds that record and proves the full
declaration history.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.NameControl

open Mettapedia.OSLF.MeTTaIL.DecimalNames (prefixed_injective)
open _root_.Lean (Name)

def type0 := Expr.sort (.succ .zero)
def held (n : Nat) := (List.range n).map fun i => candidate `Empty (i+1)
def family := ConstInfo.inductInfo `Empty 0 (.forallE type0 type0) 1 0 0 [`Empty] [] false false false

def crowded (n : Nat) : Env where
  lookup name := if nameEqB name `Empty then some family else
    if (held n).any (nameEqB name) then some (.defnInfo name 0 type0 (.sort .zero) .safe) else none
  quotInit := false

theorem label (i : Nat) :
    candidate `Empty i = .str `_nested (("Empty" ++ "_") ++ toString i) := by
  with_unfolding_all rfl

theorem same {i j : Nat} (eq : candidate `Empty i = candidate `Empty j) : i = j := by
  rw [label,label] at eq
  exact prefixed_injective ("Empty" ++ "_") (Name.str.inj eq).2

theorem occupied (i n : Nat) : candidate `Empty (i+1) ∈ held n ↔ i < n := by
  rw [held,List.mem_map]
  constructor
  · rintro ⟨j,mem,eq⟩
    cases Nat.succ.inj (same eq)
    exact List.mem_range.mp mem
  · exact fun lt => ⟨i,List.mem_range.mpr lt,rfl⟩

theorem query (i n : Nat) :
    (crowded n).lookup (candidate `Empty (i+1)) =
      if i < n then some (.defnInfo (candidate `Empty (i+1)) 0 type0 (.sort .zero) .safe) else none := by
  have other : candidate `Empty (i+1) ≠ `Empty := by
    rw [label]
    intro bad
    cases (Name.str.inj bad).1
  simp [crowded,other,occupied,List.any_eq_true,nameEqB_iff]

theorem search (i k n : Nat) (count : i + k = n) :
    nextName (crowded n) `Empty k (i+1) = .error .exhausted ∧
    nextName (crowded n) `Empty (k+1) (i+1) = .ok (candidate `Empty (n+1),n+2) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero] at count
    subst i
    rw [nextName,nextName,query,ite_eq_right (Nat.lt_irrefl n)]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    have next := ih (i+1) (by omega)
    constructor
    · rw [nextName,query,ite_eq_left (by omega)]
      exact next.1
    · rw [nextName,query,ite_eq_left (by omega)]
      exact next.2

theorem boundary (n : Nat) :
    nextName (crowded n) `Empty n 1 = .error .exhausted ∧
    nextName (crowded n) `Empty (n+1) 1 = .ok (candidate `Empty (n+1),n+2) :=
  search 0 n n (Nat.zero_add _)

def nested := Expr.app (.const `Empty []) (.const `Tree [])
def key : Container := ⟨`Empty,[],[.const `Tree []]⟩
def tree : InductDecl :=
  ⟨0,[],[⟨`Tree,type0,[],.succ .zero,[
      ⟨`Tree.node,[],[⟨nested,nested,.succ .zero,.nonrecursive⟩],[]⟩],none⟩]⟩

theorem source_shape : SourceOK tree := by decide +kernel

end Mettapedia.Languages.Lean.Spec.Nested.NameControl
