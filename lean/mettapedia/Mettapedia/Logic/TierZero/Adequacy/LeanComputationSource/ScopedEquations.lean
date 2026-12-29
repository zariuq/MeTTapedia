module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedOutput
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerReception

/-!
# Recovering an active equation from a method question

The method selection uses the constructor's family and local ordinal.
The equation in the theory uses the corresponding position in the
whole table. Activity and arity are obtained from the declaration.
The three typed terms are recovered from the actual answer.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open RecursorSubstitution (apply)
open Files (Names)
open QuotientMembers (member)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

open Spec.Revision
open Spec.Revision.Layout (Request)
open CodedDerivations (Places)
open PublicPage (Page)

namespace ScopedDirectory

noncomputable section

variable {N : Type} {Γ : List (Ty H Empty)} {t : Theory} {r : Request} {M : Places N}

open CallerLevels (Registered)
open PublicDirectory (Book)
open ReadbackSpecialization (Layers)
open LevelTransport (assignment)
open HeadLevels (spine)
open Ordinary (From)
open ContextualAssumptions (Locals)
open Files (Issued)
open GuardedPremises (Facts)
open Articles (Judged)
open Revision.CanonicalRecursion (display)

variable {hs : Facts Judged (Names N) Γ} {U : Nat} {env : Scope (Names N) Γ} {D : Book N}
    {a : N} {us : List VLevel} {page : Page M t .v438 r}

open EquationRendering (Writes)
open IssuedDirectory (arguments)
open SpecializedOutput (ruleQuestion)
open ConstructorOrder (Slot)
open QuotientMembers (member)

variable {i : Nat} {s : Slot} {m : VLevel}

open EquationRegistration (row)
open CallerLevels (Receives)

variable {R : CoreReadback.Book N U} {locals : List LocalDecl}

theorem member (page : Page M t .v438 r) (hit : (ConstructorOrder.table r.d)[i]? = some s)
    (active : page.policy.computes = true) :
    row r page.policy i s ∈ r.computations := by
  rw [← Request.all_tagged,EquationRegistration.declared page]
  exact List.mem_map.mpr ⟨_,EquationRegistration.tagged hit active,rfl⟩

theorem registered (known : Registered D a r.d page.policy)
    (path : Layers (D.scope M U) env) (size : us.length = r.d.uvars)
    (wf : HeadDirectory.Good U us) (direct : MemberReferences.Direct r.d)
    (source : page.src = D.scope M r.d.uvars) (facts : Locals hs)
    (supply : Receives M D R.old R.theory r) (safe : R.safety = .safe)
    (names : NameSources R.names R.theory.visible R.theory.equations R.safety)
    (hit : (ConstructorOrder.table r.d)[i]? = some s) (valid : m.WF U)
    (permission : From (Issued R.old) ⟨Γ,hs,EquationPermission.ask (EquationPermission.policy .v438 page.flags)⟩)
    (out : EquationSteps.Equation (Names N) Γ)
    (seen : From (Issued R.old) ⟨Γ,hs,
      ruleQuestion (spine env.universeAt a us) (env.universeAt m) r.d
        (apply (assignment env.universeAt us r.d.uvars) page.text) s out⟩) :
    ReadbackEntries.Registered R env locals out.left out.right out.type (row r page.policy i s)
      (arguments page.policy us m) := by
  have active : page.policy.computes = true := (PublicLicence.equation_under M facts page.granted).mp permission
  have here : (ConstructorOrder.table (display r.d))[i]? = some s := by
    rwa [DisplayedRecursor.fixed direct.canonical]
  have answer := (rule_iff known path size active direct.plain source facts m here out).mp seen
  rw [DisplayedRecursor.fixed direct.canonical,Writes] at answer
  simp only [MotiveReading.specialization] at answer
  have enabled := supply.equations (member page hit active) (CallerLevels.fits page.policy wf valid)
    (CallerLevels.arity size page.policy m)
  have allowed : eqAllowed R.safety (row r page.policy i s) := by rw [safe]; exact enabled.safe
  obtain ⟨left,right,ty⟩ := names.equation enabled.registered allowed
  exact ⟨enabled.registered,allowed,enabled.levels,enabled.actual,enabled.count,
    ⟨Expr.LevelWF.instL enabled.actual _,(Expr.namesIn_instL R.names _ _).mpr left,included path answer.1⟩,
    ⟨Expr.LevelWF.instL enabled.actual _,(Expr.namesIn_instL R.names _ _).mpr right,included path answer.2.1⟩,
    .exact ⟨Expr.LevelWF.instL enabled.actual _,(Expr.namesIn_instL R.names _ _).mpr ty,included path answer.2.2⟩⟩

end
end ScopedDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
