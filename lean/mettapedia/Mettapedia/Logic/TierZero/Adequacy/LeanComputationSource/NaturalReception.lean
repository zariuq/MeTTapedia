module

public import Mettapedia.Logic.TierZero.Adequacy.NaturalInversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicConsequences

/-!
# Receiving arbitrary questions immediately after the natural family

Inversion on introduced contexts provides uniqueness of typing. This
discharges the last typing hypothesis in the arithmetic readback and
in checking later ordinary declarations and public families. A raw
word may use redundant binary digits. Its interpreted comparison has
a canonical spelling that every host accepts.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Lean.Spec
open Revision.Layout (Request)
open ThreeFamilies (Symbol M Base Host)
open ReadbackTerms (Entered)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open GuardedPremises (Facts)
open Articles (Judged)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open NaturalEquations (library theory)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open Files (Issued)
open ValueWords (reading)

namespace NaturalNames

noncomputable section

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {env : Scope Base Ω} {Γ : List LocalDecl} {a b w : TermAt Symbol Ω}
    {F : Host} {p : Articles.Policy} {ci : ConstInfo} {S : Files.Says Symbol}

theorem unique_type (Γ : List LocalDecl) (ctx : Entered .introduced U active theory .safe Γ) :
    TypedSpine.Unique theory U .safe Γ :=
  regular.unique (NaturalInversion.naturalInversion U) ctx

theorem receiver (U other : Nat) : MixedReadback.Correspondence (book U) (reading (book U) other) :=
  correspondence unique_type other

theorem normalization (path : Extension (vocabulary U) env hs Γ)
    (ctx : Entered .introduced U active theory .safe Γ)
    (seen : Selected F (Issued library) ⟨Ω,hs,convert a b w⟩) (other : Nat) :
    let reader := reading (book U) other
    ∃ x y A, reader.term env a x ∧ reader.term env b y ∧ reader.term env w A ∧
      Revision.Derives theory U .safe Γ x y A ∧
      ∃ c d T, Reads U active env c x ∧ Reads U active env d y ∧ Reads U active env T A ∧
        ∀ G : Host, Selected G (Issued library) ⟨Ω,hs,convert c d T⟩ := by
  have raw := (ContextualAssumptions.comparison M _ _ _ (Files.declaresOnce M NaturalMembers.ordered)
    (OpenContributions.aligned path).locals F).mp seen
  have recovered := (receiver U other).recover path
    (ReadbackContexts.levels (fun _ => history.valid.hidden) ctx)
    (ReadbackContexts.names (fun _ => history.valid.hidden) sources ctx) ctx raw
  obtain ⟨x,y,A,l,r,t,proof⟩ := recovered
  obtain ⟨c,d,T,left,right,ty,_⟩ := (NaturalInversion.naturalNames_comparison path ctx F).mpr proof
  exact ⟨x,y,A,l,r,t,proof,c,d,T,left,right,ty,
    fun G => (selected unique_type G path ctx left right ty).mpr proof⟩

theorem ordinary (input : MixedFormation.Printed active (vocabulary U) ci S)
    (policy : MixedFormation.PolicyFor .standard p ci) (F : Host) :
    Execution.Uses F p library S ↔ Revision.Single .standard theory ci :=
  declaration unique_type F input policy

theorem public_family {r : Request} {a : Features} {flags : List Features}
    (fmt : FamilyReading.Format r a flags)
    (input : FamilyReading.Printed r (book r.d.uvars) a S)
    (vacant : PublicationOrder.Vacant theory (.family r)) (F : Host) :
    Execution.Uses F p library S ↔ ∃ choose, FamilyReading.Assigned theory r.d a choose :=
  FamilyReading.labelled rfl fmt input (receiver _ 0) vacant history.valid (NameCoverage.safe history rfl) F

theorem no_projection (path : Extension (vocabulary U) env hs Γ)
    (ctx : Entered .introduced U active theory .safe Γ) (F : Host)
    (n : _root_.Lean.Name) (i : Nat) (x y A : Expr) :
    ¬ ∃ a b w, Reads U active env a (.proj n i x) ∧ Reads U active env b y ∧ Reads U active env w A ∧
      Selected F (Issued library) ⟨Ω,hs,convert a b w⟩ :=
  fun seen => no_fields ctx ((NaturalInversion.naturalNames_comparison path ctx F).mp seen)

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
