module

public import Mettapedia.Languages.Lean.Spec.SafeFragment
public import Mettapedia.Languages.Lean.Spec.BlockClaims

/-!
# Why nested applications need a later environment

The ordinary block check asks the base judgment for each container
application. In an admitted safe environment every constant at a term
position of its arguments must therefore already be declared. In
particular a fresh family, even applied to all its parameters, cannot
be the element argument of a list in that check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Block

variable {E : Env} {eqs : Equation → Prop} {ext : Bool} {pg : ProjGuardPolicy}
  {old : InductDecl → Prop} {next : Judgment} {d : InductDecl}
  {t : InductiveType} {C : Container}

theorem argument_in_base (closed : SafeClosed E eqs)
    (wf : WF (typedJ ext pg E eqs .safe) old next d)
    (member : t ∈ d.types) (copy : t.container = some C) :
    ∀ a ∈ C.args, a.TermConsts E.SafeConst := by
  have required := (wf.2.2.2.1 t member).2.2.2
  rw [copy] at required
  obtain ⟨_,typed,_⟩ := required
  have seen := (termConsts_of_typedDefEq closed.terms typed (by
    intro x h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact trivial)).1
  exact (Expr.termConsts_appN.mp seen).2

theorem fresh_argument {policy : AxiomPolicy}
    (built : TypedEnvExt ext pg policy (Env.empty,fun _ => False) (E,eqs))
    (member : t ∈ d.types) (copy : t.container = some C)
    {n : Lean.Name} {us : List VLevel} {xs : List Expr}
    (used : Expr.appN (.const n us) xs ∈ C.args) (fresh : E.lookup n = none) :
    ¬WF (typedJ ext pg E eqs .safe) old next d := by
  intro wf
  have tracked := argument_in_base built.safeClosed_of_empty wf member copy _ used
  obtain ⟨_,present,_⟩ := (Expr.termConsts_appN.mp tracked).1
  rw [fresh] at present
  contradiction

theorem ordinary_claims_refuse (nested : d.norig < d.ntypes) (soE : SortOracle) (soT : FieldOracle) :
    blockClaims soE soT d = .no := by
  rw [blockClaims,ite_eq_right (fun h => (Nat.ne_of_lt nested) h.2)]

#print axioms fresh_argument
#print axioms ordinary_claims_refuse

end Mettapedia.Languages.Lean.Spec.Nested
