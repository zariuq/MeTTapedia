module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualitySort
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleHeaders
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedLibrary
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleFieldChecks

/-!
# An observable difference between declarations and conversions

When canonical equality has been published, the source can compare
a closed recursor application to Prop. The same records with only
the equations erased cannot derive this comparison. At any mixed
cut the source can also compare the recursor at an arbitrary proof
of a reflexive equality, including a newly introduced variable.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Controls (eqNew)
open _root_.Lean (Name)

namespace BranchSchedule

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open CodedDerivations (Places)
open Articles (Judged)
open DeclarationOrder (Library)
open Files (Names)
open FieldIndices (Scope)
open SelectedSpine (Host TermAt)
open OpenContributions (Extension)
open ReadbackTerms (Entered)
open Revision.HistoryControls (admitted)
open EqualityRecursion (compute_equal relation motiveType minorType resultType call)
open EqualityRecursion.SortCase (expression constructorProof proofAt carrier)
open IndependentSignatures (headers)
open InversionTransfer (ConservativeRetraction)
open Lean4Lean (VLevel)

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old : Library N} {t : Theory}
    {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {P : Name → Prop} {A a b motive z h : Expr} {u v : VLevel}

theorem equality_extension (large : Bool) (good : ordered [] xs = true)
    (used : Entry.standard .equality ∈ published xs) : Grows (admitted eqNew) (finalTheory large xs) :=
  growth Theory.init (Subject.standard .equality).issued ((reference large).mpr good).1 (posted large used)

theorem equality_question (M : Places N) (D : Index N) (assigned : Labels D f xs)
    (large : Bool) (good : ordered [] xs = true) (used : Entry.standard .equality ∈ published xs)
    (U : Nat) (F : Host N) :
    let t := finalTheory large xs
    Question M D f large xs U (expression constructorProof) EqualityRecursion.SortCase.point carrier F ∧
      Revision.Derives t U .safe [] (expression constructorProof) EqualityRecursion.SortCase.point carrier ∧
      ¬ Revision.Derives (headers t) U .safe [] (expression constructorProof) EqualityRecursion.SortCase.point carrier := by
  have typed := EqualityRecursion.SortCase.closed (equality_extension large good used)
    (library large good).2.1.valid (stable large good) U
  refine ⟨question_of_comparison M D assigned large good F typed,typed,?_⟩
  unfold expression call EqualityRecursion.SortCase.point
  exact InertHead.no_constant (header_model large good)

theorem quotient_needs_translation (large : Bool) (good : ordered [] xs = true)
    (used : Entry.standard .quotient ∈ published xs) (U : Nat) :
    ¬ ConservativeRetraction (finalTheory large xs) (headers (finalTheory large xs)) U id :=
  EqualityRecursion.SortCase.no_identity (equality_extension large good (required good used List.mem_cons_self))
    (library large good).2.1.valid (stable large good) (header_model large good)

namespace Interleaving.State

variable (site : Interleaving.State M D f large all xs old t)
    (used : Entry.standard .equality ∈ published xs)
    (path : Extension (D.book.scope M U) env hs Γ) (ctx : Entered .introduced U P t .safe Γ)
include site used path ctx

theorem compare_equal (wv : v.WF U) (wu : u.WF U)
    (kind : Revision.Derives t U .safe Γ A A (.sort u))
    (index : Revision.Derives t U .safe Γ a a A)
    (family : Revision.Derives t U .safe Γ motive motive (motiveType v u A a))
    (minor : Revision.Derives t U .safe Γ z z (minorType u A a motive))
    (shift : Revision.Derives t U .safe Γ b a A)
    (proof : Revision.Derives t U .safe Γ h h (relation u A a b)) :
    ∀ F : Host N, Comparison F old t U env hs (call v u A a motive z b h) z (resultType motive b h) := by
  have more := (equality_extension large site.good used).trans site.continued.grows
  have typed := compute_equal more site.continued.history.valid site.continued.stable
    wv wu kind index family minor shift proof
  obtain ⟨l,r,c,left,right,ty,select⟩ := site.words path ctx typed
  exact fun F => ⟨l,r,c,left,right,ty,select F⟩

theorem proof_variable :
    ∃ word : TermAt N Ω, env.write (proofAt EqualityRecursion.SortCase.point) = some word ∧
      ∀ F : Host N, Comparison F old t U env.push (Elimination.inside hs word)
        (expression (.bvar 0)) EqualityRecursion.SortCase.point carrier := by
  have more := (equality_extension large site.good used).trans site.continued.grows
  have domain : Revision.Derives t U .safe Γ (proofAt EqualityRecursion.SortCase.point) (proofAt EqualityRecursion.SortCase.point) (.sort .zero) :=
    EqualityRecursion.compare_indices more (u := NaturalCases.two) trivial EqualityRecursion.SortCase.domain
      EqualityRecursion.SortCase.input EqualityRecursion.SortCase.input
  obtain ⟨q,_,_,written,_⟩ := site.words path ctx domain
  have loop := EqualityRecursion.SortCase.fresh more site.continued.history.valid site.continued.stable U Γ
  obtain ⟨l,r,c,left,right,ty,select⟩ := site.words (.next path written.word) (.formed ctx domain) loop
  exact ⟨q,written.word,fun F => ⟨l,r,c,left,right,ty,select F⟩⟩

end Interleaving.State
end

end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
