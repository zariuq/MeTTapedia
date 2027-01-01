module

public import Mettapedia.Languages.Lean.Spec.NestedChecks
public import Mettapedia.Languages.Lean.Spec.NestedClosure

/-!
# Soundness of the expansion and restoration checks

Successful checking licenses the original mutual declaration rule for
the generated block. Public judgments concern its restored image over
the base environment, with the old equations throughout.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Block
open Check (Res)

structure Fresh (E : Env) (d : InductDecl) : Prop where
  ordinary : ∀ ci ∈ blockInfos d false, isQuotFamily ci.name = false
  unused : ∀ ci ∈ blockInfos d false, E.lookup ci.name = none
  distinct : ((blockInfos d false).map ConstInfo.name).Nodup

/-- At the public interface each rule has a common type. Its three terms
are in scope for the rule's own universe parameters. -/
structure Rule (J : Judgment) (df : Equation) : Prop where
  scopeL : df.lhs.LevelWF df.uvars
  scopeR : df.rhs.LevelWF df.uvars
  scopeT : df.type.LevelWF df.uvars
  type : J.IsType df.uvars [] df.type
  lhs : J.HasType df.uvars [] df.lhs df.type
  rhs : J.HasType df.uvars [] df.rhs df.type

structure Output (J : Judgment) (d : InductDecl) : Prop where
  records : ∀ ci ∈ blockInfos d false, ci.type.LevelWF ci.uvars ∧ J.IsType ci.uvars [] ci.type
  rules : ∀ df ∈ blockEqns d false, Rule J df

/-- The source, the ordinary checked expansion and the public judgment.
In particular, no externally supplied expansion can witness this without
having been computed from the given source and base environment. -/
structure Checked (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (fuel : Nat) (src : InductDecl) (p : Expansion) : Prop where
  generated : ∃ eqL, (∀ df ∈ eqL, eqs df) ∧ expand E fuel src ext .safe eqL pg = .ok p
  nested : 0 < p.copies.length
  written : parametersB p.auxiliary = true
  temporaryUniform : RawUniform p.auxiliary
  publicUniform : RawUniform (restore p)
  preserved : domainViews (restore p) = domainViews p.auxiliary
  temporary : Fresh E p.auxiliary
  mutualWF : WF (typedJ ext pg E eqs .safe) (InEnvOf E eqs .safe)
    (typedJ ext pg (headers E p.auxiliary) eqs .safe) p.auxiliary
  names : Fresh E (restore p)
  staged : Staged (typedJ ext pg E eqs .safe) (InEnvOf E eqs .safe)
    (typedJ ext pg (headers E (restore p)) eqs .safe) (restore p)
  output : Output (typedJ ext pg (published E (restore p)) eqs .safe) (restore p)

variable {E : Env} {eqs : Equation → Prop} {eqL : List Equation} {prior : List InductDecl}
  {fuel : Nat} {ext : Bool} {pg : ProjGuardPolicy} {src d : InductDecl} {p : Expansion}

theorem freshB_sound (checked : freshB E d = true) : Fresh E d := by
  simp only [freshB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at checked
  exact ⟨fun ci h => (Check.isQuotFamily_eq _).trans (checked.1 _ h).1,
    fun ci h => (checked.1 _ h).2, nodup_of_namesNodupB checked.2⟩

section
variable (hL : ∀ df ∈ eqL, eqs df)
include hL

theorem each_claims {cs : List Claim}
    (ok : each (Check.claimRes ext pg E eqL .safe fuel) cs = .ok ()) :
    (typedJ ext pg E eqs .safe).AllAt cs := by
  intro c hc
  have res := each_iff.mp ok c hc
  exact Check.checkClaim_sound (fuel := fuel) hL (congrArg Res.isOk res)

theorem checkStaged_sound (ok : checkStaged ext pg E eqL prior fuel d = .ok ()) :
    Staged (typedJ ext pg E eqs .safe) (InEnvOf E eqs .safe)
      (typedJ ext pg (headers E d) eqs .safe) d := by
  obtain ⟨⟨cs,ts⟩,issued,ok⟩ := Res.bind_eq_ok ok
  obtain ⟨_,first,second⟩ := Res.bind_eq_ok ok
  exact stagedClaims_sound (fun _ => inEnvOf_of_B hL) issued
    (each_claims hL first) (each_claims hL second)

private theorem sort_sound {A : Expr} {U : Nat} {u : VLevel}
    (ok : Check.sortRes ext pg E eqL [] U .safe fuel A = .ok u) :
    (typedJ ext pg E eqs .safe).IsType U [] A :=
  ⟨u, Check.sortChecked_sound (fuel := fuel) (arithL := []) hL (fun _ h => nomatch h)
    (congrArg Res.toOption ok)⟩

private theorem side_sound {e A : Expr} {U : Nat}
    (ok : Check.checkRes ext pg E eqL [] U .safe fuel [] e e A = .ok ()) :
    (typedJ ext pg E eqs .safe).HasType U [] e A :=
  Check.check_sound (fuel := fuel) (arithL := []) hL (fun _ h => nomatch h)
    (congrArg Res.isOk ok)

theorem checkEquation_sound {df : Equation}
    (ok : checkEquation ext pg E eqL fuel df = .ok ()) :
    Rule (typedJ ext pg E eqs .safe) df := by
  obtain ⟨_,scope,ok⟩ := Res.bind_eq_ok ok
  have levels := Res.guard_eq_ok scope
  simp only [Bool.and_eq_true, Check.levelWFB, decide_eq_true_eq] at levels
  obtain ⟨_,ty,ok⟩ := Res.bind_eq_ok ok
  obtain ⟨_,left,right⟩ := Res.bind_eq_ok ok
  exact ⟨levels.1.1, levels.1.2, levels.2, sort_sound hL ty,
    side_sound hL left, side_sound hL right⟩

theorem checkOutput_sound (ok : checkOutput ext pg E eqL fuel d = .ok ()) :
    Output (typedJ ext pg (published E d) eqs .safe) d := by
  obtain ⟨_,cs,rs⟩ := Res.bind_eq_ok ok
  refine ⟨?_,fun df h => checkEquation_sound hL (each_iff.mp rs df h)⟩
  intro ci h
  obtain ⟨_,scope,ok⟩ := Res.bind_eq_ok (each_iff.mp cs ci h)
  obtain ⟨_,ty,_⟩ := Res.map_eq_ok ok
  exact ⟨Check.levelWF_of_B (Res.guard_eq_ok scope), sort_sound hL ty⟩

/-- Public soundness starts at the source entry point. The only required
compatibility with the base is that its finite equation list uses licensed
equations. The supplied container witnesses are checked in that base. -/
theorem check_sound (ok : check E eqL prior src fuel ext pg = .ok (.ok p)) :
    Checked ext pg E eqs fuel src p := by
  obtain ⟨generated,checked⟩ := check_iff.mp ok
  obtain ⟨_,shape,ok⟩ := Res.bind_eq_ok checked
  obtain ⟨shape,written⟩ := Bool.and_eq_true _ _ |>.mp (Res.guard_eq_ok shape)
  obtain ⟨nested,names⟩ := Bool.and_eq_true _ _ |>.mp shape
  obtain ⟨_,views,ok⟩ := Res.bind_eq_ok ok
  obtain ⟨_,aux,ok⟩ := Res.bind_eq_ok ok
  obtain ⟨_,staged,out⟩ := Res.bind_eq_ok ok
  have aux := Check.verdict_ok_iff.mp aux
  simp only [Check.checkDecl, Bool.and_eq_true] at aux
  exact ⟨⟨eqL, hL, generated⟩, of_decide_eq_true nested, written, Check.checkB_uniform aux.2,
    (checkDomains_ok views).2, (checkDomains_ok views).1,
    freshB_sound
    (Bool.and_eq_true _ _ |>.mpr ⟨aux.1.1.2,aux.1.2⟩), Check.checkB_wf hL aux.2 _, freshB_sound names,
    checkStaged_sound hL staged, checkOutput_sound hL out⟩

end

/-- Register precisely the computation and structure rules of the
restored block alongside the old equations. -/
def equations (eqs : Equation → Prop) (d : InductDecl) : Equation → Prop :=
  fun df => eqs df ∨ df ∈ blockEqns d false

namespace Checked

variable (h : Checked ext pg E eqs fuel src p)
include h

theorem shape : Shape src p := by
  obtain ⟨_, _, hg⟩ := h.generated
  exact expand_shape hg

theorem layout : Layout p :=
  ⟨h.shape.ordinary,h.shape.positive,h.nested,h.temporary.distinct,h.shape.arguments⟩

theorem recursive : recursiveB p.auxiliary := by
  obtain ⟨_, _, hg⟩ := h.generated
  exact (recursive_iff _).mpr (expand_recursive hg h.nested)

/-- The generated declaration meets the original admission rule. -/
theorem admission (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (E, eqs)
      (published E p.auxiliary, equations eqs p.auxiliary) := by
  rw [published_eq]
  have hwf := h.mutualWF
  rw [headers_eq] at hwf
  exact .addInductive false p.auxiliary (fun e => nomatch e)
    h.temporary.ordinary h.temporary.unused h.temporary.distinct hwf
    (.ordinary h.shape.ordinary h.written h.temporaryUniform)

/-- The complete ordered public interface has two equivalent readings. -/
theorem projection :
    (blockInfos p.auxiliary false).filterMap (projectInfo p) = blockInfos (restore p) false ∧
    (blockEqns p.auxiliary false).map (restoreEquation p) = blockEqns (restore p) false :=
  ⟨h.layout.blockInfos h.mutualWF h.preserved false,
    h.layout.blockEqns h.mutualWF h.recursive false⟩

end Checked

#print axioms check_sound
#print axioms Checked.admission
#print axioms Checked.projection

end Mettapedia.Languages.Lean.Spec.Nested
