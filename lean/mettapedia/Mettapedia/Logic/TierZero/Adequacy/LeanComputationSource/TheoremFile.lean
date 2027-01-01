module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TheoremProposals
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAcceptance

/-!
# An excluded proof in the questions of a file

A proof check and its proposition check need not be adjacent. Earlier
questions may be repeated or still undecided. The two questions must
use the same theory, universe context and proposed statement.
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
open Articles (Policy)
open OriginalArticle (Steps)
open MixedArticleAgreement (Action publications)
open RawPublications (Fits)
open SelectedSpine (Host)
open Execution (Checks)
open TheoremProposals
open TypeGeneration (Generation ShapeLaws)

namespace PublicArticle

noncomputable section

variable {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N} {refer : N → Name}
  {α : AxiomPolicy} {p : Policy} {ss : Steps N p} {xs : List Action} {qs : Tests}
  {t : Theory} {U : Nat} {A v : Expr} {P : Name → Prop}

theorem Satisfied.witness (yes : Satisfied qs)
    (claim : (t,Test.term (.typing U A (.sort .zero))) ∈ qs)
    (proof : (t,Test.term (.typing U v A)) ∈ qs) :
    ProvesSome t U .safe [] v := ⟨A,yes _ claim,yes _ proof⟩

variable (pinned : α.allowUnsafe = false) (file : File M f refer α p [] .empty ss xs qs)
    (free : Fits .empty xs) (projections : ProjectionUniverses.checked .empty (publications xs) = true)
include pinned file free projections

theorem File.excluded_witness (claim : (t,Test.term (.typing U A (.sort .zero))) ∈ qs)
    (proof : (t,Test.term (.typing U v A)) ∈ qs)
    (wrong : ¬ ProvesSome t U .safe [] v) (F : Host N) : ¬ Checks F p [] ss :=
  fun accepted => wrong (((file.selected pinned free projections F).mp accepted).2.witness claim proof)

theorem File.sort_witness {l : Lean4Lean.VLevel}
    (ok : Generation t .safe) (laws : ShapeLaws t U .safe P)
    (claim : (t,Test.term (.typing U A (.sort .zero))) ∈ qs)
    (proof : (t,Test.term (.typing U (.sort l) A)) ∈ qs) (F : Host N) :
    ¬ Checks F p [] ss :=
  file.excluded_witness pinned free projections claim proof
    (sort_excluded ok .initial laws.inversion laws.levels _) F

end
end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
