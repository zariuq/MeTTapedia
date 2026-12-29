module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedQuestions

/-!
# Submitted mixed articles with no inversion premise

One finite address plan suffices from the empty prefix to the
entire input. Arbitrary ordinary declarations may appear between
scheduled entries and before their dependents. Questions use the
reference theory at the point of submission, with no premise
requiring an accepted prefix or a precomputed scope check.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open SelectedSpine (Host)
open Files (Names)
open Ordinary (context)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (Action publications)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all : List Command} {ss : Steps N .open} {acts : List Action} {F : Host N}

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}
    (input : Input M (directory f large all D) f large all all ss acts tests)
    (labels : Labels D f all)
include input labels

theorem independent (numbers : Entry.standard .natural ∉ published all)
    (quotient : Entry.standard .quotient ∉ published all)
    (records : Entry.standard .equivalence ∉ published all)
    (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open ss ↔ Satisfies acts tests :=
  input.source (prepare labels large) ⟨[],List.append_nil _⟩
    (.inactive large numbers quotient records) C

variable (support : published all ⊆ fourTopics)
include support

theorem four_source (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open ss ↔ Satisfies acts tests :=
  input.source (prepare labels large) ⟨[],List.append_nil _⟩ (.four large support) C

theorem four_comparison (U : Nat) (x y T : Expr)
    (C : GuardedPremises.Interpretation (Names N)) (F : Host N) :
    Presented C .open ss ∧ Comparison F (after [] ss) (current acts) U
      ((directory f large all D).book.scope M U) (context N U) x y T ↔
      Satisfies acts tests ∧ Revision.Derives (current acts) U .safe [] x y T :=
  input.comparison (prepare labels large) ⟨[],List.append_nil _⟩ (.four large support) U x y T C F

theorem four_history (C : GuardedPremises.Interpretation (Names N)) (checked : Presented C .open ss) :
    let collected := LeanDeclarations.Revised.collect .empty .empty (publications acts)
    LeanDeclarations.Revised.Builds .standard (current acts) collected ∧
      collected.Exact (current acts) ∧ HeadAction.RankedHistory .standard (current acts) := by
  have yes := ((input.four_source labels support C).mp checked).1
  have built := yes.1.builds .empty
  have site := input.state (prepare labels large) ⟨[],List.append_nil _⟩ yes
  obtain ⟨_,_,stored⟩ := site.sorted
  exact ⟨built,built.exact_library.2,stored.four_ranked_history support⟩

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
