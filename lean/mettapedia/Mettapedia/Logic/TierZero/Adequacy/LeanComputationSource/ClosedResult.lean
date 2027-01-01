module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ResultUniverse
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BoundFiles

/-!
# A wrong result inside a closed declaration

The domains are given from the outside in. Each domain may mention
the earlier parameters. A proof at the advertised product type can be
opened at all the binders even if conversions intervened. Therefore
a separated universe in the body rules out the entire submission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {P : Name → Prop} {A v : Expr}

/-- The type of each argument is already in the scope of its predecessors. -/
def extendBy (Γ : List LocalDecl) (xs : List Expr) :=
  xs.foldl (fun g B => .cdecl B :: g) Γ

/-- In particular, this does not assume uniqueness of all types in the theory. -/
theorem Generation.openBody (ok : Generation t s) (laws : ShapeLaws t U s P)
    (xs : List Expr) (ctx : Entered .introduced U P t s Γ)
    (typed : Revision.Derives t U s Γ (xs.foldr .lam v) (xs.foldr .lam v) (xs.foldr .forallE A)) :
    Entered .introduced U P t s (extendBy Γ xs) ∧
      Revision.Derives t U s (extendBy Γ xs) v v A := by
  induction xs generalizing Γ with
  | nil => exact ⟨ctx,typed⟩
  | cons d xs ih =>
    simp only [List.foldr_cons] at typed
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | lambda domain body =>
      exact ih (.formed ctx domain) ((laws.split ctx path).2.cast body)

/-- A mismatched result in any argument context prevents a typing of
the closed abstraction. It suffices to obtain the principal information
in the context introduced by a putative typing. -/
theorem wrong_body (ok : Generation t s) (laws : ShapeLaws t U s P)
    (xs : List Expr) (fails : Entered .introduced U P t s (extendBy [] xs) →
      ¬ Revision.Derives t U s (extendBy [] xs) v v A) :
    ¬ Revision.Derives t U s [] (xs.foldr .lam v) (xs.foldr .lam v) (xs.foldr .forallE A) := by
  intro typed
  have opened := ok.openBody laws xs .initial typed
  exact fails opened.1 opened.2

namespace ResultUniverse

/-- The third domain uses both of the previous arguments. -/
def domains : List Expr := [family, .sort .zero, .app (.bvar 1) (.bvar 0)]
def term := domains.foldr .lam (Expr.bvar 0)
def request (A : Expr) := PublicArticle.Test.term (.typing 0 term (domains.foldr .forallE A))

theorem accepted : (request (.app (.bvar 2) (.bvar 1))).holds .empty := by
  change Revision.Derives .empty 0 .safe [] term term
    (domains.foldr .forallE (.app (.bvar 2) (.bvar 1)))
  apply Revision.Core.typed (fuel := 48) (eqL := []) (fun _ no => nomatch no)
  decide +kernel

open EliminationInversion (empty_regular emptyInversion empty_product_domain)

theorem refused : ¬ (request (.sort one)).holds .empty :=
  wrong_body (P := fun _ => False) empty_regular.generation
    (.inactive empty_regular (emptyInversion 0 _) (fun ⦃_ _ _ _ _⦄ seen path => empty_product_domain seen path))
    domains (fun _ => wrong_result)

end ResultUniverse
end TypeGeneration

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations
open ThreeFamilies (Symbol)
open MixedArticleAgreement (Action publications)
open PublicArticle

namespace BoundEvidence
noncomputable section

/-- An impossible term question can remain after every projection and
level permission passed. The position is in the original file order. -/
theorem refused_question {N : Type} [DecidableEq N] {M : Places N}
    {p : Articles.Policy} {ss : OriginalArticle.Steps N p}
    {f : Symbol → N} {refer : N → Name} {α : AxiomPolicy}
    {xs : List Action} {qs : Tests} {t : Theory} {q : Test}
    (pinned : α.allowUnsafe = false) (file : File M f refer α p [] .empty ss xs qs)
    (free : RawPublications.Fits .empty xs)
    (projections : ProjectionUniverses.checked .empty (publications xs) = true)
    (C : GuardedPremises.Interpretation (movedFrame logic.withSplices (Files.Names N)))
    (member : (t,q) ∈ qs) (excluded : ¬ q.holds t) :
    ¬ Files.AcceptsBy p (checksLine M C p) [] ss :=
  fun ran => excluded (Inspection.sound qs (pending M C pinned file free projections ran) _ member)

end
end BoundEvidence

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
