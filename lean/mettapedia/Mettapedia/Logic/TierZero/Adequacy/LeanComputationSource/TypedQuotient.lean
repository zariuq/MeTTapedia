module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineDeclared
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackQuotient
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientContexts

/-!
# The five dependent domains of a partial quotient lift

From the typing of the actual partial application, recover the five
arguments at their declared types. Only the domains of product types
at partial applications of the lift need to agree. The level scope
comes from introduced declarations, including local definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionWalk (Through Parameters)
open TypedProjection (Typed)
open ReadbackTerms (Entered)
open QuotientReduction (specLiftPartial specLiftDomain LiftSpineInversion EqAllowedAt)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation
open FieldIndices (Scope)
open Files (Names)
open UnseenValues (head)
open QuotientMembers (quotHead classHead)

namespace TypedSpine

variable {N : Type} {U : Nat} {t : Theory} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A D B f p : Expr} {P : Name → Prop} {u v : VLevel}

theorem lift_declaration (installed : t.revision.Installed t.env) (left : u.WF U) (right : v.WF U) :
    Revision.Derives t U s Γ (.const quotLiftName [u,v]) (.const quotLiftName [u,v])
      (canonicalQuotLiftType.instL [u,v]) := by
  have found := (QuotientReduction.installed_visible_quot installed).2.2.1
  have wf : canonicalQuotLiftType.LevelWF 2 := by simp [canonicalQuotLiftType,Expr.LevelWF,VLevel.WF]
  exact .constDF found (by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]) wf
    (by simp [left,right]) (by simp [left,right]) rfl (ReferenceConversion.reflexive _)

theorem lift_domains (closed : EnvClosed t.visible t.equations) (known : Signature t s)
    (issued : Entered .introduced U P t s Γ) (installed : t.revision.Installed t.env)
    (agree : DeclaredDomains t U s Γ (.const quotLiftName [u,v]) (canonicalQuotLiftType.instL [u,v]))
    (left : u.WF U) (right : v.WF U)
    (partialApp : Revision.Derives t U s Γ (specLiftPartial u v A D B f p)
      (specLiftPartial u v A D B f p) (specLiftDomain u A D B)) :
    ∃ z, Through (Typed t U s Γ) 0 (canonicalQuotLiftType.instL [u,v]) [A,D,B,f,p] z := by
  have chain : Spine t U s Γ ((Expr.const quotLiftName [u,v]).appN [A,D,B,f,p]) :=
    (recover closed known issued partialApp).1
  exact ⟨_,agree.walk chain (by nofun) (lift_declaration installed left right)
    (.apply (.apply (.apply (.apply (.apply .start)))))⟩

theorem lift_inversion (closed : EnvClosed t.visible t.equations) (known : Signature t s)
    (issued : Entered .introduced U P t s Γ) (installed : t.revision.Installed t.env)
    (agree : Domains t U s Γ (.const quotLiftName [u,v])) :
    LiftSpineInversion t U s Γ u v A D B f p := by
  intro partialApp
  have scope := ReadbackContexts.levels (fun _ => closed) issued
  obtain ⟨left,right,_⟩ := QuotientContexts.levels (fun _ => closed) scope partialApp
  obtain ⟨_,walk⟩ := lift_domains closed known issued installed agree.declared left right partialApp
  obtain ⟨ty,related,target,fn,respects,_⟩ := ReadbackQuotient.arguments.mp walk
  exact ⟨left,right,ty,related,target,fn,respects⟩

open Mettapedia.GSLT.LanguageDef.Parametric
open FamilyFormation.WrittenOut (T)
variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {h : T (Names N) Ω head}
    {R : CoreReadback.Book N U}

theorem lift_license (closed : EnvClosed R.theory.visible R.theory.equations)
    (known : Signature R.theory R.safety) (issued : Entered .introduced U R.names R.theory R.safety Γ)
    (installed : R.theory.revision.Installed R.theory.env) (safe : EqAllowedAt R.theory R.safety)
    (registered : R.theory.equations quotEqn) (quotient : R.names quotName) (ctor : R.names quotMkName)
    (typeName : env.constantAt quotName [u] = quotHead h) (ctorName : env.constantAt quotMkName [u] = classHead h)
    (agree : DeclaredDomains R.theory U R.safety Γ (.const quotLiftName [u,v]) (canonicalQuotLiftType.instL [u,v]))
    (left : u.WF U) (right : v.WF U) :
    ReadbackQuotient.License R env Γ h u v :=
  ⟨closed,installed,safe,registered,quotient,ctor,typeName,ctorName,
    fun ⦃_ _ _ _ _⦄ proof => lift_domains closed known issued installed agree left right proof⟩

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
