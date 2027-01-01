module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConditionalTypes
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TheoremFile

/-!
# Disagreement with a necessary result type in a public article

The source may have a checked prefix or a shorter representation of
that prefix. The obstruction is local to the supplied witness. We
need neither a disproof of the statement nor termination of a search
for a typing of the witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open DeclarationOrder (Library)
open Articles (Policy)
open OriginalArticle (Steps)
open MixedArticleAgreement (Action publications)
open RawPublications (Fits)
open UnseenValues (AlikeLists)
open SelectedSpine (Host)
open Execution (Checks)
open TypeGeneration

variable {t : Theory} {P : Name → Prop} {U : Nat}
    {A B v : Expr} {α : AxiomPolicy}

namespace TheoremProposals

/-- This covers an ill-typed witness as well as a witness proving a
different statement. The conclusion excludes every choice of fuel. -/
theorem wrong_result {eqL : List Equation} {d : _root_.Lean.TheoremVal}
    (ready : Generation t .safe) (rules : ∀ df ∈ eqL, t.equations df)
    (inv : Inversion t d.levelParams.length .safe P)
    (readType : Source.read d.levelParams 0 d.type = some A)
    (readBody : Source.read d.levelParams 0 d.value = some v)
    (result : Required t d.levelParams.length .safe [] v B)
    (apart : ¬ Path t d.levelParams.length .safe [] B A)
    (fuel : Nat) (entry : Check.Decl) :
    ¬ Source.submit false t.guard α t.visible eqL [] fuel (.thmDecl d) = .admitted entry := by
  intro admitted
  exact result.excludes ready inv .initial apart .same
    ((questions ..).mp (submitted ready rules readType readBody admitted)).2

end TheoremProposals

namespace PublicArticle

noncomputable section

variable {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N}
    {refer : N → Name} {old short : Library N} {base : Theory}
    {p : Policy} {ss : Steps N p} {xs : List Action} {qs : Tests}

theorem File.required_result (file : File M f refer α p old base ss xs qs)
    (pinned : α.allowUnsafe = false) (prior : Base f α old base) (same : AlikeLists old short)
    (free : Fits base xs) (projections : ProjectionUniverses.checked base (publications xs) = true)
    (proof : (t,Test.term (.typing U v A)) ∈ qs)
    (ok : Generation t .safe) (inv : Inversion t U .safe P)
    (result : Required t U .safe [] v B) (apart : ¬ Path t U .safe [] B A)
    (F : Host N) : ¬ Checks F p short ss := by
  intro accepts
  have tests := ((file.relative pinned F prior same free projections).mp accepts).2
  exact result.excludes ok inv .initial apart .same (tests _ proof)

end
end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
