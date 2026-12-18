module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq

/-!
# Outer contexts for typed equality

The nearest declaration is at the head of a telescope. Appending a
telescope at the far end preserves every lookup used by a given derivation.
No index crosses a new declaration, even under a lambda or a local definition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

/-- An outer context preserves the type and the value of every local definition. -/
theorem LocalValLookup.append {Γ : List LocalDecl} {i : Nat} {v A : Expr}
    (h : LocalValLookup Γ i v A) (Δ : List LocalDecl) :
    LocalValLookup (Γ ++ Δ) i v A := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

/-- The same proof, endpoints and type work in every outer context. -/
theorem TypedDefEq.append {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {s : Lean.DefinitionSafety}
    {Γ : List LocalDecl} {x y A : Expr}
    (proof : TypedDefEq ext pg E eqs U s Γ x y A) (Δ : List LocalDecl) :
    TypedDefEq ext pg E eqs U s (Γ ++ Δ) x y A := by
  induction proof with
  | bvar h => exact .bvar (h.append Δ)
  | bvarZeta enabled h => exact .bvarZeta enabled (h.append Δ)
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right
  | sortDF hu hv same => exact .sortDF hu hv same
  | constDF present safe wf us vs length same => exact .constDF present safe wf us vs length same
  | appDF _ _ fn arg => exact .appDF fn arg
  | lamDF _ _ domain body => exact .lamDF domain body
  | forallEDF _ _ domain body => exact .forallEDF domain body
  | defeqDF _ _ type term => exact .defeqDF type term
  | beta _ _ fn arg => exact .beta fn arg
  | eta _ fn => exact .eta fn
  | proofIrrel _ _ _ prop left right => exact .proofIrrel prop left right
  | delta found safe defn ty body withinLevels length => exact .delta found safe defn ty body withinLevels length
  | extra law safe left right ty withinLevels length => exact .extra law safe left right ty withinLevels length
  | letDF enabled _ _ _ type value body => exact .letDF enabled type value body
  | zeta enabled _ _ value body => exact .zeta enabled value body
  | natLitDF enabled nat _ build => exact .natLitDF enabled nat build
  | strLitDF enabled string _ build => exact .strLitDF enabled string build
  | projDF enabled structureInfo ctor formerLength ctorLength field params indices levels
      ctorLevels scope ctorScope _ _ typesCount domCount bodyCount initial steps next _ last _
      allowed sort structureEq dependencies fieldSort =>
    exact .projDF enabled structureInfo ctor formerLength ctorLength field params indices levels
      ctorLevels scope ctorScope sort structureEq typesCount domCount bodyCount initial steps next
      dependencies last fieldSort allowed
  | projBeta enabled structureInfo ctor formerLength ctorLength levels field count value
      typesCount domCount bodyCount initial steps next _ _ _ arguments proj term =>
    exact .projBeta enabled structureInfo ctor formerLength ctorLength levels field count value
      typesCount domCount bodyCount initial steps next arguments proj term
  | structEta enabled structureInfo ctor formerLength ctorLength levels params _ _ subject build =>
    exact .structEta enabled structureInfo ctor formerLength ctorLength levels params subject build

/-- A proof at the empty telescope is usable in every local context. -/
theorem TypedDefEq.inContext {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {s : Lean.DefinitionSafety} {x y A : Expr}
    (proof : TypedDefEq ext pg E eqs U s [] x y A) (Γ : List LocalDecl) :
    TypedDefEq ext pg E eqs U s Γ x y A :=
  proof.append Γ

/-- The first variable retains its definition under every outer context.
A nearer hypothesis shadows it, so the very same lookup at zero fails. -/
theorem outer_distinguishes_shadow (Γ : List LocalDecl) (A v B : Expr) :
    LocalValLookup ([.ldecl A v] ++ Γ) 0 v.lift A.lift ∧
    ¬ LocalValLookup (.cdecl B :: .ldecl A v :: Γ) 0 v.lift A.lift :=
  ⟨(LocalValLookup.zero (Γ := [])).append Γ, by intro impossible; cases impossible⟩

#print axioms TypedDefEq.append
#print axioms TypedDefEq.inContext
#print axioms outer_distinguishes_shadow

end Mettapedia.Languages.Lean.Spec
