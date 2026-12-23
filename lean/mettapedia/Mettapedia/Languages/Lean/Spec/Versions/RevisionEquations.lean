module

public import Mettapedia.Languages.Lean.Spec.Versions.Recursors

/-!
# Computation of a revised recursor

Build the type and the two sides of each equation from the same
elimination policy as the exported recursor. Its right side is the
stored constructor rule. No equation is generated for a revised
recursor with only small elimination. The native structure eta rule
is independent of these equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

namespace Recursors

variable (d : InductDecl)

def Policy.equation (q : Policy) (m j : Nat) (c : Constructor) : Equation :=
  let nf := c.fields.length
  let fs := liftTel (d.ntypes + d.nminors) 0 (c.fields.map fun f => q.liftLevels d f.type)
  let binders := q.prefixTel d ++ fs
  let target := q.liftLevels d (d.ctorApp j c (nf + d.nminors + d.ntypes) (bvarsFrom 0 nf))
  let indexes := c.ret.map fun e => (q.liftLevels d e).liftN (d.ntypes + d.nminors) nf
  let motive := Expr.bvar (nf + d.nminors + (d.ntypes - 1 - j))
  { uvars := q.arity d
    lhs := lamTel binders (.app ((q.head d j nf).appN indexes) target)
    rhs := q.rhs d m c
    type := forallTel binders (.app (motive.appN indexes) target) }

def Policy.equations (q : Policy) (u : Bool) : List Equation :=
  if q.computes then
    d.ctors.zipIdx.map fun ((j,c),m) => { q.equation d m j c with isUnsafe := u }
  else []

theorem legacy_equation (m j : Nat) (c : Constructor) :
    (inferred d).equation d m j c = d.iotaRule m j c := by
  simp only [Policy.equation,prefix_eq,rhs_eq d _ j,InductDecl.iotaRule,
    InductDecl.ruleBinders,InductDecl.recHead,Nat.zero_add]
  rfl

theorem legacy_equations (u : Bool) :
    (inferred d).equations d u = d.iotaRules.map fun df => { df with isUnsafe := u } := by
  have compute : (inferred d).computes = true := rfl
  simp only [Policy.equations,compute,ite_true,InductDecl.iotaRules,List.mapIdx_eq_zipIdx_map,
    List.map_map,Function.comp_def,legacy_equation]

theorem same_large {a : Features} (previous : d.largeElim = true) (next : a.large = true)
    (u : Bool) :
    (declared a).equations d u = d.iotaRules.map fun df => { df with isUnsafe := u } := by
  rw [← legacy_equations]
  unfold declared inferred
  rw [previous,next]
  rfl

theorem small_empty {a : Features} (small : a.large = false) (u : Bool) :
    (declared a).equations d u = [] := by simp [Policy.equations,declared,small]

/-- Every equation refers to a constructor rule of the selected
recursor, with exactly its right side and field count. -/
theorem backed_by_rule {q : Policy} {u : Bool} {df : Equation}
    (mem : df ∈ q.equations d u) :
    ∃ (j m : Nat) (c : Constructor),
      ((j,c),m) ∈ d.ctors.zipIdx ∧
      df = { q.equation d m j c with isUnsafe := u } ∧
      ⟨c.name,c.fields.length,df.rhs⟩ ∈ q.rules d j := by
  unfold Policy.equations at mem
  split at mem
  · rename_i computes
    obtain ⟨⟨⟨j,c⟩,m⟩,whereAt,rfl⟩ := List.mem_map.mp mem
    refine ⟨j,m,c,whereAt,rfl,?_⟩
    rw [Policy.rules,ite_eq_left computes]
    exact List.mem_map.mpr ⟨((j,c),m),List.mem_filter.mpr ⟨whereAt,by simp⟩,rfl⟩
  · contradiction

end Recursors

end Mettapedia.Languages.Lean.Spec
