module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderAlignment
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderArticle
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleEncoding
public import Mettapedia.Languages.Lean.Spec.PublicFormation
import all Init.Data.Repr
import all Lean.Level

/-!
# Public type formation at the first family of an article

The hypotheses on the public header express how the input is written.
Typing is obtained from the successful judgments on the article.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace PublicFormationSource

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ArticleEncoding (Vocabulary Faithful)
open HeaderContexts (Supports atTerm)
open FormationSpine (Header enter)
open Files (Names)
open Ordinary (params)
open Articles (Policy publishing)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open OriginalArticle (Steps)
open DeclarationOrder (after)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Spec (Revision InductDecl ConstInfo)
open Spec.ProductFormation (signature)
open Spec.FamilyDomains (staged Uniform InhabitedSort)
open Spec.PublicFormation (publicTypes)

variable {N : Type} {M : Places N} {external : Name → N} {refer : N → Name}
    {env : Vocabulary N} {d : InductDecl} {Δ : List (Ty H Empty)}

/-- Directory, arity and spelling checks on the input. Neither the
members nor the signature are assumed to have been admitted. -/
structure Input (env : Vocabulary N) (external : Name → N) (refer : N → Name)
    (d : InductDecl) (header : Header (Names N) (params d.uvars) Δ) : Prop where
  positive : 0 < d.norig
  parameters : ∀ a ∈ d.params, a.LevelWF d.uvars ∧ a.NamesIn (fun c => refer (external c) = c)
  indices : ∀ ty ∈ publicTypes d, (signature ty).LevelWF d.uvars ∧
    (signature ty).NamesIn (fun c => refer (external c) = c)
  written : PublicHeader.render (env d.uvars) d = some ⟨Δ,header⟩

variable {header : Header (Names N) (params d.uvars) Δ}
    {l : T (Names N) (params d.uvars) level} {e : T (Names N) (params d.uvars) elimination}
    {r : T (Names N) (params d.uvars) recTy}
    {members : List (InductiveFiles.Family (Names N) Δ)}
    {t : Revision.Theory} {α : Spec.AxiomPolicy} {constants : List ConstInfo}
    {D : ConstantTable.Table} {old : DeclarationOrder.Library N}

abbrev slots (d : InductDecl) := d.params ++ staged 0 (publicTypes d)

theorem aligned (faithful : Faithful M external env)
    (world : Publication.Prefix M refer old D t)
    (input : Input env external refer d header)
    (ready : Spec.OrdinaryProducts.Ready t)
    (checked : InductiveFiles.Checks old l e r header members) :
    ∃ v : VLevel, v.WF d.uvars ∧ atTerm M l = LocalSyntax.universeAt 0 v ∧
      Uniform d.uvars v (publicTypes d) ∧ (Revision.familyJ t .safe).TelWF d.uvars [] (slots d) ∧
      Supports M D d.uvars (slots d).reverse (enter header (Ordinary.context N d.uvars)) ∧
      HeaderTelescope.Spells M D d.uvars v t [] header (slots d) := by
  obtain ⟨xs,v,wf,lev,record,ok,ctx⟩ :=
    HeaderTelescope.from_checks M world.supply world.reference ready checked
  have ps := fun a mem => OrdinaryTerms.supported M world (input.parameters a mem).1 (input.parameters a mem).2
  have is := fun ty mem => OrdinaryTerms.supported M world (input.indices ty mem).1 (input.indices ty mem).2
  obtain ⟨rfl,uniform⟩ := HeaderAlignment.parameters (Γ := []) (faithful _) ps is input.written record
  exact ⟨v,wf,lev,uniform,ok,ctx,record⟩

theorem formed (faithful : Faithful M external env)
    (world : Publication.Prefix M refer old D t)
    (input : Input env external refer d header)
    (ready : Spec.OrdinaryProducts.Ready t)
    (checked : InductiveFiles.Checks old l e r header members)
    (stated : Spec.PublicFormation.Stated d)
    (seed : 1 < d.norig → InhabitedSort t .safe d.uvars d.params.reverse d.resultLevel) :
    Spec.PublicFormation.Formed t d := by
  obtain ⟨v,wf,_,common,tel,_⟩ := aligned faithful world input ready checked
  obtain ⟨good,same⟩ := Spec.PublicFormation.same_level input.positive common
  exact Spec.PublicFormation.public_block ready input.positive stated wf common
    (fun multiple => InhabitedSort.convert good wf same (seed multiple)) tel

variable [DecidableEq N] {first : N} {p : Policy} {before rest : Steps N p}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}

/-- A successful selection checks the ordinary prefix and supplies
parameter and type formation for the first public group in that
exact prefix. This includes the case of a mutually declared group. -/
theorem first_group
    (ready : Spec.OrdinaryProducts.Ready t)
    (faithful : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p before constants)
    (input : Input env external refer d header)
    (stated : Spec.PublicFormation.Stated d)
    (seed : 1 < d.norig →
      InhabitedSort (t.append constants) .safe d.uvars d.params.reverse d.resultLevel)
    (run : Execution.Checks F p []
      (before ++ .publish first (HeaderArticle.block l e r header members) :: rest)) :
    Spec.OrdinaryHistory.Sequence α t constants ∧ Spec.PublicFormation.Formed (t.append constants) d := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨seq,D,world⟩ := ArticleEncoding.sequence faithful unique free compatible permitted original
    (HeaderArticle.first_part run)
  have permission := DeclarationOrder.before_publish C M (xs := before) (ys := rest) run
  have success := (InductiveFiles.checks_iff C l e r header members).mp
    ((TelescopePublication.allows C _).mp permission)
  exact ⟨seq,formed faithful world input (ready.sequence seq) success stated seed⟩

end PublicFormationSource
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
