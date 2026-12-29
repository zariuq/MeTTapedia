module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleJoin
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadSourceHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryRanks

/-!
# Histories of interleaved declarations

Both component histories record proof-only projections and the
numeric constructors belonging to any visible natural type.
These properties pass to the union and to ordinary declarations
that follow. The original safe history then supplies a rank for
each visible type instance in the combined signature.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open IndependentFamilies (Sequence)

namespace IndependentSignatures

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open HeadAction (SourceHistory)
open Revision.Core (result)

variable {a b t : Theory} {p q : AxiomPolicy} {xs ys zs : List Event}

theorem Join.history (parts : Join a b t) (l : SourceHistory p a) (r : SourceHistory q b)
    (issued : Revision.History p t) : SourceHistory p t := by
  refine ⟨issued,l.pinned,parts.proofs l.proofs r.proofs,?_⟩
  intro hit
  rcases parts.cover hit with first | second
  · have old := l.numbers first
    exact ⟨issued.valid.hidden,hit,parts.left.visible.lookup old.zero,parts.left.visible.lookup old.successor⟩
  · have old := r.numbers second
    exact ⟨issued.valid.hidden,hit,parts.right.visible.lookup old.zero,parts.right.visible.lookup old.successor⟩

variable (left : Sequence p .empty xs) (right : Sequence p .empty ys)
    (apart : List.Disjoint (IndependentFamilies.names .empty xs) (IndependentFamilies.names .empty ys))
    (l : SourceHistory p (result .empty xs)) (r : SourceHistory p (result .empty ys))
    (order : Shuffle xs ys zs)
include left right apart l r order

theorem shuffle_history : SourceHistory p (result .empty zs) :=
  (joined_shuffle left right apart order).history l r
    ((IndependentArticles.shuffle Theory.init left right apart order).builds .empty).exact_library.1

theorem shuffle_rank {ds : List Event} (later : Sequence p (result .empty zs) ds)
    (ordinary : ∀ d ∈ ds, ∃ ci, d = .constant ci) : Ranked (result (result .empty zs) ds) := by
  have reached := (shuffle_history left right apart l r order).sequence later ordinary
  exact .history reached.history reached.pinned reached.stable

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
