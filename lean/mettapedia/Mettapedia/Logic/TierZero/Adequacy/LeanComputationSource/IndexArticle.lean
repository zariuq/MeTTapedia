module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexFormation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderFacts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Formation of indexed inductive groups through the selected program

All indices at recursive occurrences and in return positions use
questions generated from the declared binder types. No constructor
or eliminator of the group is in the input library of a question.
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

namespace IndexArticle

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open ContextualAssumptions (Locals)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Spec (Revision InductDecl)
open Spec.FamilyAssignment (Source headers)
open Spec.ProductFormation (region)
open HeaderContexts (Supports atTerm)
open ScopedConstructors (Owners liftOwners)
open ConstructorPositions (Layout depth)
open OrdinaryTerms (Bound)
open PublicFormationSource (slots)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω : List (Ty H Empty)} {scope : Scope (Names N) Ω} {ns : Owners Ω}
    {hs : Facts Judged (Names N) Ω}
    {D : ConstantTable.Table} {old : DeclarationOrder.Library N}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {d : InductDecl} {t : Revision.Theory} {Γ before : List Spec.Expr}
    {x A a : Spec.Expr} {xs ts : List Spec.Expr} {k i : Nat}

open ConstructorArticle (Input Printed)
open ArticleEncoding (Vocabulary Faithful)
open HeaderScope (owners)
open FormationSpine (Header enter)
open Spec.ConstructorFormation (Pattern Indices)
open OriginalArticle (Steps)
open Articles (Policy)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open Spec (ConstInfo)
open Spec.FieldUniverses (Assignment group annotate)
open Spec.FamilyDomains (InhabitedSort)
open DeclarationOrder (after)

variable {Δ : List (Ty H Empty)}
    {env : Vocabulary N} {refer : N → Name} {c : Spec.Constructor}
    {h : Header (Names N) (params d.uvars) Δ} {members : List (InductiveFiles.Family (Names N) Δ)}
    {α : Spec.AxiomPolicy} {constants : List ConstInfo}
    {l : T (Names N) (params d.uvars) level} {e : T (Names N) (params d.uvars) elimination}
    {r : T (Names N) (params d.uvars) recTy}

/-- The extra questions use only the library before publication. -/
noncomputable def questions (d : InductDecl) (env : Vocabulary N)
    (h : Header (Names N) (params d.uvars) Δ) :=
  IndexQuestions.family d (HeaderScope.push h (env d.uvars)) (owners h) (enter h (Ordinary.context N d.uvars))

theorem at_row (aligned : Faithful M external env)
    (world : Publication.Prefix M refer old D t)
    (ordered : (old.map Prod.fst).Nodup)
    (given : Input env external refer d h members)
    (src : Source t d)
    (ctx : Supports M D d.uvars (slots d).reverse (enter h (Ordinary.context N d.uvars)))
    (member : (i,c) ∈ d.ctors)
    (written : Pattern d c)
    (printed : Printed M D env d h c)
    (run : IndexQuestions.Answered F old (questions d env h)) :
    Indices (headers t d) d i c := by
  obtain ⟨τ,v,cells,ys,encoded,words⟩ := printed
  have library : IndexFormation.Library M D external t d old :=
    ⟨src,world.reference,world.supply,ordered,ScopedArguments.stated src (fun ty mem =>
      OrdinaryTerms.supported M world (given.names.indices ty mem).1 (given.names.indices ty mem).2)⟩
  have start : ScopedArguments.Here M D external d (HeaderScope.push h (env d.uvars)) (owners h)
      (enter h (Ordinary.context N d.uvars)) 0 [] d.params.reverse :=
    ⟨ConstructorPositions.initial (aligned d.uvars) given.publicOnly given.names.written,
      (ContextualAssumptions.initial N d.uvars).enter h,ctx,rfl,ConstructorArticle.depth given,rfl⟩
  have refs := IndexQuestions.one_row member run
  have fields := fun f m => ConstructorArticle.external_field world (given.fields _ member f m)
  have arguments := fun arg m => OrdinaryTerms.supported M world
    (given.indices _ member arg m).1 (given.indices _ member arg m).2
  obtain ⟨recs,ret⟩ := IndexFormation.row library start written.direct.1 fields arguments encoded words refs
  rw [Nat.zero_add] at ret
  exact ⟨recs,ret⟩

/-- Formation and layout of an indexed group, without assuming
product injectivity or unique typing. The finite selections in
`indices` are at the original syntax and binding depths, before
any of the names in the group have been published. -/
theorem first [DecidableEq N] {first : N} {p : Policy} {start rest : Steps N p}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (given : Input env external refer d h members)
    (direct : ∀ q ∈ d.ctors, Pattern d q.2)
    (seed : 1 < d.norig →
      InhabitedSort (t.append constants) .safe d.uvars d.params.reverse d.resultLevel)
    (fresh : ∀ ci ∈ Spec.Block.typeInfos d false, (t.append constants).env.lookup ci.name = none)
    (separate : ((Spec.Block.typeInfos d false).map ConstInfo.name).Nodup)
    (run : Execution.Checks F p []
      (start ++ .publish first (HeaderArticle.block l e r h members) :: rest))
    (indices : IndexQuestions.Answered F (after [] start) (questions d env h)) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
    ∃ choice : Assignment,
      (Input env external refer (group choice d) h members ∧ ConstructorArticle.Limits d e choice) ∧
      Spec.Block.typeInfos (group choice d) false = Spec.Block.typeInfos d false ∧
      (∀ j c, Spec.Block.ctorInfo (group choice d) false j (annotate choice c) =
        Spec.Block.ctorInfo d false j c) ∧
      ∀ prior : InductDecl → Prop,
        Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) prior
          (Revision.familyJ (headers (t.append constants) d) .safe) (group choice d) ∧
        Spec.Block.LaidOut prior (group choice d) := by
  obtain ⟨seq,src,rows,D,world,ctx,printed⟩ := ConstructorArticle.first_group ready aligned unique free
    compatible permitted original given seed fresh separate run
  have ordered := HeaderFacts.prefix_names (old := []) (xs := start) (ys := _::rest)
    List.nodup_nil (DeclarationOrder.scoped_steps run)
  obtain ⟨choice,bounds,formed⟩ := Spec.FamilyReconstruction.formation src given.names.positive rows direct
    (fun q mem => at_row aligned world ordered given src ctx mem (direct q mem) (printed q mem) indices)
  rw [Spec.FamilyReconstruction.same] at formed
  exact ⟨seq,choice,⟨FamilyEncoding.input choice given,bounds⟩,Spec.FieldUniverses.headers ..,
    fun _ _ => Spec.FieldUniverses.record ..,formed t.revision⟩

end IndexArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
