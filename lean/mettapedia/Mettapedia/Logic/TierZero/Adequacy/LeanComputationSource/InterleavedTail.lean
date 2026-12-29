module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedResume

/-!
# All scheduled entries after the last independent question

Every scheduled declaration may follow the interleaved prefix.
The source article compares with the reference at all steps, and
its exact library supports all subsequent typed comparisons. The
restriction on topics applies only up to the last independent
declaration or question.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open CodedDerivations (Places)
open Articles (Judged)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open SelectedSpine (Host)
open FieldIndices (Scope)
open Files (Names)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (Action publications)
open Revision.Core (result)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs ys : List Command} {t : Theory} {ss : Steps N .open} {acts : List Action}
    {F : Host N}

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}
    (input : Input M (directory f large (xs ++ ys) D) f large (xs ++ ys) xs ss acts tests)
    (labels : Labels D f (xs ++ ys))
    (prefixClass : published xs ⊆ fourTopics ∨
      Entry.standard .natural ∉ published xs ∧ Entry.standard .quotient ∉ published xs ∧
        Entry.standard .equivalence ∉ published xs)
include input labels prefixClass

theorem unrestricted_tail (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ article f large ys) ↔ Satisfies (acts ++ actions large ys) tests := by
  have coverage : Coverage large xs := prefixClass.elim
    (Coverage.four large) (fun h => .inactive large h.1 h.2.1 h.2.2)
  exact input.resumed_source (prepare labels large) coverage ⟨[],List.append_nil _⟩ C

variable (C : GuardedPremises.Interpretation (Names N))
    (checked : Presented C .open (ss ++ article f large ys))
include checked

theorem resulting_history :
    let events := publications (acts ++ actions large ys)
    let t := result .empty events
    let collected := LeanDeclarations.Revised.collect .empty .empty events
    LeanDeclarations.Revised.Builds .standard t collected ∧ Revision.History .standard t ∧
      collected.Exact t ∧ ProjectionUniverses.Stable t ∧ TypeGeneration.ProofRecords t := by
  have run := ((input.unrestricted_tail labels prefixClass C).mp checked).1
  have built := run.1.builds .empty
  have site := (input.append ys).state (prepare labels large) ⟨[],List.append_nil _⟩ run
  obtain ⟨_,_,stored⟩ := site.sorted
  exact ⟨built,built.exact_library.1,built.exact_library.2,stored.state.stable,
    stored.state.proof_records.proof_records⟩

open OpenContributions (Extension)
open ReadbackTerms (Entered)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop}

theorem resulting_comparison
    (path : Extension ((directory f large (xs ++ ys) D).book.scope M U) env hs Γ)
    (ctx : Entered .introduced U P (current (acts ++ actions large ys)) .safe Γ)
    (typed : Revision.Derives (current (acts ++ actions large ys)) U .safe Γ x y T) :
    ∀ F : Host N, Comparison F (after [] (ss ++ article f large ys))
      (current (acts ++ actions large ys)) U env hs x y T := by
  have run := ((input.unrestricted_tail labels prefixClass C).mp checked).1
  exact (input.append ys).terms (prepare labels large) ⟨[],List.append_nil _⟩ run path ctx typed

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
