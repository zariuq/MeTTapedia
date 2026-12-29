module

public import Mettapedia.Languages.Lean.Spec.ProjectionStability
public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Projection typing at every universe instance

Suppose the premises of a projection have been derived uniformly over
the universe parameters. For each earlier field the remaining telescope
depends on, retain a derivation of its domain in a sort and the pointwise
field guard. At a specialization to Prop this gives exactly the domain
in Prop required by the ordinary projection rule.

This argument does not assume that a nonzero open level remains nonzero.
The case where a level becomes zero is handled by conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr
open _root_.Lean (DefinitionSafety)

namespace FieldGuard

/-- All instances use the semantic guard of the kernel. -/
def Instances (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety)
    (Γ : List LocalDecl) (x y T : Expr) : Prop :=
  ∀ (U : Nat) (us : List VLevel), (∀ l ∈ us, l.WF U) →
    TypedDefEq true .semEqZero E eqs U safety (Γ.map (LocalDecl.instL us))
      (x.instL us) (y.instL us) (T.instL us)

variable {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety} {Γ : List LocalDecl}
  {l f : VLevel} {A : Expr} {U : Nat} {us : List VLevel}

theorem Pointwise.to_prop (guard : Pointwise l f)
    (h : Instances E eqs safety Γ A A (.sort f))
    (levels : ∀ a ∈ us, a.WF U)
    (becomesProp : ¬ projStructNeverProp .semEqZero (l.inst us)) :
    TypedDefEq true .semEqZero E eqs U safety (Γ.map (LocalDecl.instL us))
      (A.instL us) (A.instL us) (.sort .zero) := by
  have zero := (guard.inst us).semantic.resolve_left becomesProp
  exact .defeqDF (.sortDF (VLevel.WF.inst levels) trivial zero) (h U us levels)

/-- The literal telescope walk, with the dependent arguments required
at the uses where a specialization may demand them. Where the type
former's declared type is not written as a telescope over a sort, it is
uniformly equal to one. -/
theorem Instances.project
    {tn : Name} {indU nP nI nN : Nat} {allNms : List Name} {isRec isRefl uInd : Bool}
    {ctorNm : Name} {ctorU nF : Nat} {uCtor : Bool} {i : Nat}
    {T : Expr} {ΓT ΔC : List Expr} {lT vT : VLevel} {BC : Expr} {ls : List VLevel}
    {params indices : List Expr} {x y : Expr} {fieldLvl : VLevel}
    {fieldTy : Expr} {rTys stepDoms stepBodies : List Expr} {finalBody : Expr}
    (typeInfo : E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (constructor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel ΔC BC) tn 0 nP nF uCtor))
    (typeArity : T.ArityForm indU (nP + nI) ΓT lT)
    (hidden : T.arity? (nP + nI) = none → Instances E eqs safety Γ (T.instL ls)
      ((forallTel ΓT (.sort lT)).instL ls) (.sort vT))
    (ctorArity : ΔC.length = nP + nF)
    (field : i < nF) (paramCount : params.length = nP) (indexCount : indices.length = nI)
    (typeLevels : ls.length = indU) (ctorLevels : ls.length = ctorU)
    (ctorScope : (forallTel ΔC BC).LevelWF ctorU)
    (record : Instances E eqs safety Γ
      ((Expr.const tn ls).appN (params ++ indices))
      ((Expr.const tn ls).appN (params ++ indices)) (.sort (lT.inst ls)))
    (object : Instances E eqs safety Γ x y ((Expr.const tn ls).appN (params ++ indices)))
    (steps : rTys.length = nP + i + 1)
    (domains : stepDoms.length = nP + i) (bodies : stepBodies.length = nP + i)
    (start : rTys[0]? = some ((forallTel ΔC BC).instL ls))
    (head : ∀ k : Fin (nP + i),
      rTys[k.val]? = some (.forallE (stepDoms.getD k.val (.sort .zero))
        (stepBodies.getD k.val (.sort .zero))))
    (next : ∀ k : Fin (nP + i),
      rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
        ((params ++ (List.range i).map (fun j => Expr.proj tn j x)).getD k.val (.sort .zero))))
    (earlier : ∀ k : Fin (nP + i), nP ≤ k.val → ¬ (lT.inst ls).IsNeverZero →
      (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
      ∃ δ, Pointwise (lT.inst ls) δ ∧
        Instances E eqs safety Γ (stepDoms.getD k.val (.sort .zero))
          (stepDoms.getD k.val (.sort .zero)) (.sort δ))
    (last : rTys[nP + i]? = some (.forallE fieldTy finalBody))
    (typed : Instances E eqs safety Γ fieldTy fieldTy (.sort fieldLvl))
    (guard : Pointwise (lT.inst ls) fieldLvl) :
    Instances E eqs safety Γ (.proj tn i x) (.proj tn i y) fieldTy := by
  intro U us levels
  let subst := fun a : Expr => a.instL us
  have z : subst (.sort .zero) = .sort .zero := rfl
  have record' := record U us levels
  have object' := object U us levels
  rw [instL_appN, List.map_append, instL, instL, VLevel.inst_inst] at record'
  rw [instL_appN, List.map_append, instL] at object'
  refine TypedDefEq.projDF (ls := ls.map (VLevel.inst us)) (params := params.map subst)
    (indices := indices.map subst) (ΓT := ΓT) (lT := lT) (vT := vT.inst us) (ΔC := ΔC) (BC := BC)
    (rTys := rTys.map subst) (stepDoms := stepDoms.map subst) (stepBodies := stepBodies.map subst)
    (fieldLvl := fieldLvl.inst us) (finalBody := subst finalBody)
    rfl typeInfo constructor typeArity (fun none => ?_) ctorArity field
    (by simpa using paramCount) (by simpa using indexCount)
    (by simpa using typeLevels) (by simpa using ctorLevels) ?_
    ctorScope record' object' (by simpa using steps)
    (by simpa using domains) (by simpa using bodies) ?_ ?_ ?_ ?_ ?_ (typed U us levels) ?_
  · have equal := hidden none U us levels
    rw [instL_instL, instL_instL] at equal
    exact equal
  · intro l mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact VLevel.WF.inst levels
  · rw [List.getElem?_map, start, Option.map_some, show subst _ = _ from instL_instL _ ls us]
  · intro k
    rw [List.getElem?_map, head k, Option.map_some, getD_map_fix subst stepDoms _ z,
      getD_map_fix subst stepBodies _ z]
    rfl
  · intro k
    rw [List.getElem?_map, next k, Option.map_some, getD_map_fix subst stepBodies _ z,
      ← projArgs_map subst tn params i x (fun _ => rfl), getD_map_fix subst _ _ z]
    exact congrArg some (instL_inst _ _ _ _)
  · intro k hk isProp needed
    rw [getD_map_fix subst stepBodies _ z] at needed
    rw [getD_map_fix subst stepDoms _ z]
    rw [← VLevel.inst_inst] at isProp
    have maybe : ¬ (lT.inst ls).IsNeverZero := by
      intro never
      exact isProp (fun eq => projGuardStable_strict us _ never [] (VLevel.equiv_def.mp eq []))
    obtain ⟨δ, pointwise, derivation⟩ :=
      earlier k hk maybe (by rwa [← hasLooseBVar_instL us _ 0])
    exact pointwise.to_prop derivation levels isProp
  · rw [List.getElem?_map, last, Option.map_some]
    rfl
  · rw [← VLevel.inst_inst]
    exact (guard.inst us).semantic

end FieldGuard

end Mettapedia.Languages.Lean.Spec
