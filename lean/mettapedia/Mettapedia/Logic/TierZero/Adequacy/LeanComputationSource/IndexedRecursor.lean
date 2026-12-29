module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexedApplication
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The indexed recursor and its computation under three binders

The declared group has a single constructor. Its result index is
the old addition applied to the bound field twice. The generated
equation retains that expression in the type and the major premise.
Both the reference lookup and the five source premises are recovered
at the actual position in the mixed article.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image Policy publishing)
open UnseenValues (expr level head sortAt convert saying primitive headSays sameHead declared)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Revision ConstInfo AxiomPolicy natDecl natInductInfo natName natZeroName natSuccName)
open Spec.Revision (Theory History Grows)
open Spec.Revision.Core (Event result)
open Spec.Revision.HistoryControls (largeNat)
open Spec.NatLitArith (natE binTy)
open Spec.CheckControls (addVal)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open MixedAnswers (Observation)
open LevelTransport (publish)
open _root_.Lean (Name)
open LeanDeclarations.Revised (Admits Builds collect)
open OriginalArticle (Steps)
open Execution (Checks)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base Host env)
open NaturalPublication (line oneLevel header family)
open NaturalEquations (scope library theory)
open IndependentWitnesses (Piece)
open MixedFamily (Questions)
open MixedHistory (Plan Decision)
open Lean4Lean (VLevel)

open Spec (Expr LocalDecl InductDecl InductiveType Features Env)
open Spec.Revision.Layout (Request)
open NaturalHistory (one carrier seed addition)
open NaturalMembers (typeOf)
open PublishedAddition (file resultOf)
open AppliedFamily (field appAt)
open OpenContributions (Extension)
open UnseenValues (const headSays sameHead defined)
open ConstructorLookup (first)
open Elimination (inside under)
open HeadLevels (spine)

open IndexedDouble (before source current indexType stage rawAdd argument row body proposal request)
open FormationSpine (enter)
open EquationPermission (large)
open UnseenValues (sameLevel)
open SelectedSpine (reuse)

open IndexedDouble (doubled doubledVar plus box signature resultType kind firstRecord decl constructor)
open IndexedPublication (issued events statements publication)
open PublishedAddition (destination usual)
open NumeralHeader (named)
open QuotientMembers (member constructorOf)
open ConstructorLookup (ctor done stop)
open Spec.NatLitArith (litE)
open MixedAnswers (Compared Spelled)
open RecursorScope (Outside)

open IndexedApplication (lib final introBox owner builder)
open Spec Spec.Revision
open Spec.ConstructorOrder (Slot)
open MotiveSpecialization (arguments)
open Spec.Revision.CanonicalRecursion (display)

namespace IndexedRecursor

noncomputable section

abbrev page := proposal.page IndexedDouble.accepted.valid
abbrev slot : Spec.ConstructorOrder.Slot := ⟨0,0,constructor⟩
abbrev env := RecursorScope.issued page 3
abbrev law := EquationRegistration.row request page.policy 0 slot
abbrev clause := page.policy.record decl false 0

theorem release : RecursorDeployment.Extension .standard request .v438 IndexedDouble.interim final :=
  .revised IndexedDouble.accepted.valid (proposal.basis .standard)

theorem canonical : DisplayedRecursor.Canonical decl := by
  apply DisplayedRecursor.criterion.mpr
  rfl

theorem at_zero : (ConstructorOrder.table decl)[0]? = some slot := rfl
theorem no_second : (ConstructorOrder.table decl)[1]? = none := rfl

theorem entries : request.records = [firstRecord,IndexedApplication.secondRecord,clause] := by
  rw [Revision.Layout.Request.records,RecursorImport.exact_records page]
  rfl

theorem output : IssuedRecursor.update page 3 source = lib := by
  rw [IssuedRecursor.update,ite_eq_right (by decide +kernel)]
  rfl

theorem registered : final.equations law ∧ final.RuleTyped law :=
  EquationRegistration.checked page release at_zero rfl
    (EquationRegistration.original page release rfl (by decide +kernel))

theorem previous : ¬ current.equations law := by
  intro prior
  have inherited : theory.equations law := by
    obtain ⟨o,seen,allowed⟩ := prior
    have valid : theory.Valid := (Revision.HistoryControls.first Revision.HistoryControls.natural.1).valid
    exact ⟨o,seen,valid.active seen⟩
  rcases NaturalConversion.active inherited with bad | bad <;> cases bad

variable {u : VLevel}

theorem received (wf : u.WF 0) : PrimitiveEquation.Row lib env [] law [u] := by
  have entry : ((3 : Symbol),page.line) ∈ lib := List.mem_cons_self
  exact PrimitiveRecursor.original page (u := u) IndexedApplication.ordered entry
    (ContainerParameters.ordinary (by decide +kernel)) canonical wf at_zero rfl (by decide +kernel)

theorem enabled (wf : u.WF 0) : MixedTransport.Enabled lib final 0 .safe env [] law [u] :=
  (received wf).enabled M (by intro _ h; cases h) IndexedApplication.ordered registered.1
    (by nofun) registered.2.levels (List.forall_mem_singleton.mpr wf) rfl

theorem missing : ¬ MixedTransport.Enabled lib final 0 .safe env [] law [] :=
  MixedTransport.Enabled.wrong_count (by nofun)

theorem before : ¬ MixedTransport.Enabled source current 0 .safe env [] law [u] :=
  MixedTransport.Enabled.disabled previous

abbrev Proof (x y T : Expr) := Piece M lib final 0 .safe env [] [] x y T
abbrev atIndex (i : Expr) := Expr.app box i
abbrev made (x : Expr) := Expr.app introBox x
abbrev motive (u : VLevel) := Expr.forallE natE (.forallE (atIndex (.bvar 0)) (.sort u))
abbrev answer (m i x : Expr) := Expr.app (.app m i) x
abbrev branch (m : Expr) := Expr.forallE natE (answer m.lift doubledVar (made (.bvar 0)))
abbrev recursor (u : VLevel) := Expr.const (Lean4Lean.recName `Box) [u]
abbrev run (u : VLevel) (m f i x : Expr) := Expr.app (.app (.app (.app (recursor u) m) f) i) x
abbrev recType (u : VLevel) :=
  Expr.forallE (motive u) (.forallE (branch (.bvar 0)) (.forallE natE
    (.forallE (atIndex (.bvar 0)) (answer (.bvar 3) (.bvar 1) (.bvar 0)))))

abbrev schema (u : VLevel) (body : Expr) :=
  Expr.lam (motive u) (.lam (branch (.bvar 0)) (.lam natE body))
abbrev left (u : VLevel) :=
  schema u (run u (.bvar 2) (.bvar 1) doubledVar (made (.bvar 0)))
abbrev right (u : VLevel) := schema u (.app (.bvar 1) (.bvar 0))
abbrev equationType (u : VLevel) := Expr.forallE (motive u)
  (.forallE (branch (.bvar 0)) (.forallE natE (answer (.bvar 2) doubledVar (made (.bvar 0)))))

theorem signature_at (wf : u.WF 0) : Proof (recursor u) (recursor u) (recType u) := by
  have entry := RecursorImport.build page 3 source (RecursorDeployment.installed page release)
    publication (ContainerParameters.ordinary (by decide +kernel)) rfl (i := 0)
    (by decide +kernel) wf wf (fun _ => rfl) (.same canonical)
  rw [output] at entry
  exact entry

theorem equation_at (wf : u.WF 0) : Proof (left u) (right u) (equationType u) :=
  .equation (enabled wf)

theorem application (F : Host) (wf : u.WF 0) :
    Spelled env (left u) (right u) (equationType u) (fun x y t =>
      ContextualAnswer.Selected F (Issued lib) ⟨[],[],convert x y t⟩) ∧
    Revision.Derives final 0 .safe [] (left u) (right u) (equationType u) := by
  obtain ⟨source,reference⟩ := (equation_at wf).assemble (RecursorImport.aligned page 3)
  exact ⟨source.receive M F,reference⟩

end
end IndexedRecursor
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
