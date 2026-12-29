module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedNumerals

/-!
# Separating selected numerals throughout mixed libraries

The conclusion for raw digit trees is equality of their numerical
values. Their spellings need not match. The same separation rules
out the exceptional case where a proof-valued selector would
identify every pair of natural results.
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
open SelectedSpine (Host TermAt)
open FieldIndices (Scope)
open Files (Names Issued)
open Ordinary (context)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (Action)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old : Library N} {t : Theory} {i : N} {e : Entry}
    {c : Command} {ss : Steps N .open} {acts : List Action} {F : Host N}

open TypeGeneration (Proposition)
open NatLitArith (litE natE)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open OpenContributions (Extension)
open ReadbackTerms (Entered)
open ContextualAnswer (Selected)
open UnseenValues (convert)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {A : Expr} {P : Name → Prop} {w : TermAt N Ω}

variable {a b : Nat}

namespace State

variable (site : State M D f large all xs old t)
    (support : published xs ⊆ fourTopics) (used : Entry.standard .natural ∈ published xs)
    (ctx : Entered .introduced U P t .safe Γ)
include site support used ctx

theorem same_value (typed : Revision.Derives t U .safe Γ (litE a) (litE b) A) : a = b :=
  (site.natural used support).literals .ranked ctx typed

theorem selector {R yes no op c : Expr} {i j k : Bool}
    (table : ConditionalRounds.Table t U .safe Γ R yes no op c i j k) :
    ¬ Proposition t U .safe Γ R ∧ CommonCalls.Operations t U .safe Γ R op c := by
  have separate := (site.natural used support).distinct .ranked (site.installed used) ctx
  refine ⟨?_,table.support.resolve_right separate⟩
  intro small
  obtain ⟨_,_,stored⟩ := site.sorted
  have image := stored.four_ranked_history support
  exact separate ((image.inversion U P).1.selector image.generation ctx image.proofs
    small (table.ff.symm.trans table.ff) table.first table.second)

variable (path : Extension (D.book.scope M U) env hs Γ)
include path

theorem literals (F : Host N) (i j : Nat) :
    Comparison F old t U env hs (litE i) (litE j) natE ↔ i = j := by
  obtain ⟨_,_,stored⟩ := site.sorted
  rw [site.comparison (stored.four_conditions support U) path ctx]
  refine ⟨site.same_value support used ctx,?_⟩
  rintro rfl
  exact (site.installed used).basis.numeral i

theorem digit_values {h g : T (Names N) Ω head} {d e : T (Names N) Ω Arithmetic.digits}
    (other : Nat) (seen : Selected F (Issued old)
      ⟨Ω,hs,convert (Scope.literal (LiteralSyntax.number h d)) (Scope.literal (LiteralSyntax.number g e)) w⟩) :
    DigitSubstitution.number M other d = DigitSubstitution.number M other e := by
  obtain ⟨_,_,stored⟩ := site.sorted
  obtain ⟨_,_,_,left,right,_,typed,_⟩ :=
    site.normalization (stored.four_conditions support U) path ctx other seen
  cases left with
  | numeric first _ =>
    cases right with
    | numeric second _ => exact first.trans ((site.same_value support used ctx typed).trans second.symm)

end State

theorem Input.numerals {tests : List (Theory × PublicArticle.Test)}
    (input : Input M (directory f large all D) f large all all ss acts tests)
    (labels : Labels D f all) (support : published all ⊆ fourTopics)
    (used : Entry.standard .natural ∈ published all) (U i j : Nat)
    (C : GuardedPremises.Interpretation (Names N)) (F : Host N) :
    Presented C .open ss ∧ Comparison F (after [] ss) (current acts) U
      ((directory f large all D).book.scope M U) (context N U) (litE i) (litE j) natE ↔
      Satisfies acts tests ∧ i = j := by
  rw [input.four_source labels support]
  refine and_congr_right fun accepted => ?_
  have site := input.state (prepare labels large) ⟨[],List.append_nil _⟩ accepted.1
  exact site.literals support used (P := Active (current acts)) .initial (.start (fun _ => rfl)) F i j

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
