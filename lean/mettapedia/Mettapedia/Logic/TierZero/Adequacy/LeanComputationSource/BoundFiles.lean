module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundPrograms
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRefusals

/-!
# File acceptance and structural refusals for the authored arithmetic rules

A step uses the original rule text with the operand and local-context
conditions of `BoundEvidence.Use`. A file supplies the declarations already
issued and reports of side tests. Neither source of information can supply
an arithmetic judgment. Thus the arithmetic witnesses needed for the
acceptance theorem can be derived at every step of the file.

The result gives an exclusion principle too. Once a public article has
a structural refusal at some prefix of its tests, no such run can
accept the article, even with arbitrary side-test reports.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.Languages.Lean.Spec
open CodedDerivations
open GuardedPremises (Query)
open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open Articles (Policy publishing admitted checked)
open Files (Names Issued inputs onPage)
open Arithmetic.Kernel (isArithmetic)
open _root_.Lean (Name)

namespace BoundEvidence
noncomputable section

variable {N : Type}

theorem publication_quiet (before : List (N × Files.Says N)) :
    ∀ q, inputs (Issued before) q → isArithmetic (Arithmetic.Kernel.numberOf q.conclusion) = false := by
  intro q h
  rcases h with known | report
  · obtain ⟨_,⟨_,⟨e,_,rfl⟩,rfl⟩,rfl⟩ := known
    exact show isArithmetic 5 = false by decide +kernel
  · cases report with
    | claim hs j =>
      obtain ⟨⟨(⟨_ | _⟩ | _ | _),_⟩,_⟩ := j <;> rfl

variable (M : Places N) (C : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))

/-- The selected program asks for the actual admission judgment of
a public line with just the names known at that occurrence. -/
def checksLine (p : Policy) (before : List (N × Files.Says N)) (S : Files.Says N) : Prop :=
  Runs noParameters M C (inputs (Issued before)) ⟨[],[],onPage (admitted p.term S)⟩

theorem admits {p : Policy} {before : List (N × Files.Says N)} {S : Files.Says N}
    (ran : checksLine M C p before S) : Files.Admits C p before S :=
  Files.answers_of_page (certified (publication_quiet before) ran)

variable [DecidableEq N]

/-- Publishing a line checks freshness and scope, and checking a request
introduces no new name. This property does not depend on the admission method. -/
theorem ordered {p : Policy} {test : List (N × Files.Says N) → Files.Says N → Prop} :
    ∀ {ss : OriginalArticle.Steps N p} {before : List (N × Files.Says N)},
      Files.AcceptsBy p test before ss → (publishing N p).Scoped (before.map Prod.fst) ss
  | [], _, _ => trivial
  | .publish _ _ :: _, _, ⟨named,_,tail⟩ => ⟨named,ordered tail⟩
  | .require _ :: _, _, ⟨named,_,tail⟩ => ⟨named,ordered tail⟩
  | .lemma _ :: _, _, no => no.elim

theorem accepts {p : Policy} {before : List (N × Files.Says N)} {ss : OriginalArticle.Steps N p}
    (ran : Files.AcceptsBy p (checksLine M C p) before ss) : Files.Accepts C p before ss :=
  Files.AcceptsBy.mono (fun _ _ => admits M C) ran

theorem derives {p : Policy} {ss : OriginalArticle.Steps N p}
    (D : GuardedPremises.Interpretation (Names N))
    (ran : Files.AcceptsBy p (checksLine M C p) [] ss) :
    DerivesWith (reconstructed logicText) (Names N) D EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf ss)⟩ :=
  (Files.checked_of_accepts M D (accepts M C ran)).2

open ThreeFamilies (Symbol)
open MixedArticleAgreement (Action publications)
open PublicArticle

variable {p : Policy} {ss : OriginalArticle.Steps N p}
    {f : Symbol → N} {refer : N → Name} {α : AxiomPolicy}
    {xs : List Action} {qs : Tests}

variable (pinned : α.allowUnsafe = false) (file : File M f refer α p [] .empty ss xs qs)
    (free : RawPublications.Fits .empty xs)
    (projections : ProjectionUniverses.checked .empty (publications xs) = true)
include pinned file free projections

theorem pending (ran : Files.AcceptsBy p (checksLine M C p) [] ss) :
    (Inspection.scan qs).holds := by
  obtain ⟨D⟩ := exists_interpretation (Names N)
  exact (file.inspect_source pinned free projections D (ordered ran)).mp (derives M C D ran)

theorem refused_prefix (first later : Tests) (splitAt : qs = first ++ later)
    {i : Nat} {why : Inspection.Reason} (bad : Inspection.scan first = .refused i why) :
    ¬ Files.AcceptsBy p (checksLine M C p) [] ss := by
  intro ran
  have yes := pending M C pinned file free projections ran
  rw [splitAt,Inspection.scan_append,bad,Inspection.join] at yes
  exact yes

end
end BoundEvidence
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
