module

public import Mettapedia.Languages.Lean.Spec.Versions.Recursors
public import Mettapedia.Languages.Lean.Spec.CheckControls

/-!
# Distinguishing declarations for elimination and projections

The accessibility predicate supplies a case where large elimination
is lost. A record with a field in the same variable universe supplies
a case where it is gained. Explicitly omitting an operation is tested
separately from requesting a shape-incompatible operation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Controls

open Lean4Lean Features CheckControls Block

/-- `Acc` over a type and a binary relation. Its first field is the
index. Its second is the proof of accessibility at every predecessor. -/
def accessible : InductDecl :=
  let α := Expr.sort (.param 0)
  let r := Expr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let step := Expr.app (.app (.bvar 2) (.bvar 0)) (.bvar 1)
  let pred := Expr.appN (.const `Acc [.param 0]) [.bvar 4,.bvar 3,.bvar 1]
  let ih := Expr.forallE (.bvar 2) (.forallE step pred)
  let x : Field := ⟨.bvar 1,.bvar 1,.param 0,.nonrecursive⟩
  let h : Field := ⟨ih,ih,.zero,.recursive [.bvar 2,step] 0 [.bvar 1]⟩
  { uvars := 1, params := [α,r], types := [
    { name := `Acc, type := Expr.forallTel [α,r,.bvar 1] (.sort .zero),
      indices := [.bvar 1], level := .zero,
      ctors := [⟨`Acc.intro,[α,r],[x,h],[.bvar 1]⟩] }] }

def propOnly : Features := ⟨true,false,false,false,false⟩
def dataRecord : Features := ⟨false,true,false,true,true⟩

theorem accessible_checked (pg : ProjGuardPolicy) :
    Check.checkB true pg Env.empty ((typeInfos accessible false).foldl Env.extend Env.empty)
      [] .safe 40 accessible = true := by
  cases pg <;> rw [Env.foldl_extend_empty] <;> decide +kernel

theorem admit_accessible (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (Env.empty, fun _ => False)
      ((blockInfos accessible false).foldl Env.extend Env.empty,
       fun df => False ∨ df ∈ blockEqns accessible false) := by
  have names : (blockInfos accessible false).map ConstInfo.name =
      [`Acc,`Acc.intro,recName `Acc] := rfl
  refine Check.admit_of_checkB (nil_eqs _) (accessible_checked pg) rfl
    (fun h => nomatch h) ?_ (fun _ _ => rfl) ?_
  · intro ci h
    have mem := List.mem_map_of_mem (f := ConstInfo.name) h
    rw [names] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with m | m | m <;> rw [m] <;>
      simp [recName,isQuotFamily,quotName,quotMkName,quotLiftName,quotIndName]
  · rw [names]
    simp [recName]

theorem accessible_legacy :
    accessible.largeElim = true ∧ (recRules accessible 0).length = 1 ∧ isRecB accessible = true := by
  decide +kernel

theorem accessible_new :
    select .v438 accessible (some [propOnly]) = some [propOnly] := by
  apply select_iff.mpr
  exact .inr ⟨rfl,rfl,decideBlock_iff.mp (by decide +kernel)⟩

theorem accessible_cannot_eliminate {a : Features} {more : List Features}
    (valid : Declared accessible (a :: more)) : a.large = false := by
  obtain ⟨t,ts,eq,perm⟩ := valid.first
  cases eq
  exact perm.recursive_prop (by rfl) (by decide +kernel)
    (c := (accessible.ctors[0]'(by decide +kernel)).2) (by intro h; cases h) rfl rfl

theorem wrap_permissions :
    wrapDecl.largeElim = false ∧ decideBlock wrapDecl [dataRecord] = true ∧
    decideBlock wrapDecl [{ dataRecord with large := false }] = true ∧
    decideBlock wrapDecl [{ dataRecord with projections := false }] = false := by
  decide +kernel

theorem eq_permissions :
    decideBlock eqDecl [⟨false,true,true,false,false⟩] = true ∧
    decideBlock eqDecl [dataRecord] = false ∧
    decideBlock eqDecl [⟨false,true,false,false,false⟩] = false := by
  decide +kernel

theorem nat_permissions :
    decideBlock natDecl [⟨false,true,false,false,false⟩] = true ∧
    decideBlock natDecl [⟨false,false,false,false,false⟩] = true ∧
    decideBlock natDecl [dataRecord] = false ∧
    decideBlock natDecl [propOnly] = false := by
  decide +kernel

open Recursors Expr

/-- The expected type of the propositional recursor, written directly
as the telescope of the accessibility induction principle. -/
def accessibleRec : Expr :=
  let α := Expr.sort (.param 0)
  let rel := Expr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let acc := Expr.const `Acc [.param 0]
  let introC := Expr.const `Acc.intro [.param 0]
  let motive := Expr.forallTel [.bvar 1,acc.appN [.bvar 2,.bvar 1,.bvar 0]] (.sort .zero)
  let children := Expr.forallTel [.bvar 3,appN (.bvar 3) [.bvar 0,.bvar 1]]
    (acc.appN [.bvar 5,.bvar 4,.bvar 1])
  let hypotheses := Expr.forallTel [.bvar 4,appN (.bvar 4) [.bvar 0,.bvar 2]]
    (appN (.bvar 4) [.bvar 1,appN (.bvar 2) [.bvar 1,.bvar 0]])
  let minor := Expr.forallTel [.bvar 2,children,hypotheses]
    (appN (.bvar 3) [.bvar 2,introC.appN [.bvar 5,.bvar 4,.bvar 2,.bvar 1]])
  Expr.forallTel [α,rel,motive,minor,.bvar 3,acc.appN [.bvar 4,.bvar 3,.bvar 0]]
    (appN (.bvar 3) [.bvar 1,.bvar 0])

/-- The new recursor has just the universe of the carrier, no rules
and a propositional motive. Its constructor still has an index and
a functional recursive field. -/
theorem generated_accessible :
    generate accessible .v438 (some [propOnly]) false =
      some [.recInfo `Acc.rec 1 accessibleRec [`Acc] 2 1 1 1 [] false false] := by
  rw [generate_declared _ _ _ _ (decideBlock_iff.mp (by decide +kernel))]
  rfl

theorem accessible_arity_changes :
    (declared propOnly).arity accessible ≠ accessible.recUvars := by
  rw [Ne,same_arity_iff,accessible_legacy.1]
  decide

theorem wrap_arity_changes :
    (declared dataRecord).arity wrapDecl ≠ wrapDecl.recUvars := by
  rw [Ne,same_arity_iff,wrap_permissions.1]
  decide

/-- Large elimination and K can both be declined for an equality
family. Conversely, asserting large elimination while omitting both
K and eta cannot be justified for this family. -/
theorem equality_choices :
    generate eqDecl .v438 (some [⟨false,true,true,false,false⟩]) false =
      generate eqDecl .v436 none false ∧
    decideBlock eqDecl [⟨false,false,false,false,false⟩] = true ∧
    generate eqDecl .v438 (some [⟨false,true,false,false,false⟩]) false = none := by
  refine ⟨?_,by decide +kernel,?_⟩
  · rw [generate_declared _ _ _ _ (decideBlock_iff.mp eq_permissions.1),
      generate_legacy _ (by intro h; cases h)]
    have same := large_transport eqDecl (a := ⟨false,true,true,false,false⟩)
      (by decide +kernel) rfl (by decide +kernel) false
    rw [funext same]
  · simp [generate,select,eq_permissions.2.2]

end Mettapedia.Languages.Lean.Spec.Revision.Controls
