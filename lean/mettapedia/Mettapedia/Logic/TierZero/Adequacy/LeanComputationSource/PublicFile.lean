module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSubmission

/-!
# Interleaving public groups and ordinary declarations

The lists of reference actions and of questions are distinct.
Each question is paired with the theory immediately before its
entry. Concatenation and splitting preserve both orders, even for
unpublished questions and entries with no term comparisons.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open DeclarationOrder (Library after)
open Articles (Policy)
open OriginalArticle (Steps)
open MixedArticleAgreement (Action publications)
open RawPublications (Reserved)

namespace PublicArticle

noncomputable section

abbrev Tests := List (Theory × Test)

inductive File {N : Type} [DecidableEq N] (M : Places N) (f : Symbol → N)
    (refer : N → Name) (α : AxiomPolicy) (p : Policy) :
    Library N → Theory → Steps N p → List Action → Tests → Prop where
  | empty {before base} : File M f refer α p before base [] [] []
  | publish {before base j line ss event rest tests later} :
      Submission M f α before base p (refer j) line event tests →
      Reserved f base j line event →
      File M f refer α p ((j,line)::before) (event.commit base) ss rest later →
      File M f refer α p before base (.publish j line :: ss) (.publish event :: rest)
        (tests.map (base,·) ++ later)
  | ask {before base name line ss event rest tests later} :
      Submission M f α before base p name line event tests →
      File M f refer α p before base ss rest later →
      File M f refer α p before base (.require line :: ss) (.ask event :: rest)
        (tests.map (base,·) ++ later)

variable {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N} {refer : N → Name} {α : AxiomPolicy}
    {old : Library N} {t : Theory} {p : Policy} {ss tail : Steps N p} {xs ys : List Action} {qs rs : Tests}

theorem File.append (first : File M f refer α p old t ss xs qs)
    (second : File M f refer α p (after old ss) (result t (publications xs)) tail ys rs) :
    File M f refer α p old t (ss ++ tail) (xs ++ ys) (qs ++ rs) := by
  induction first with
  | empty => exact second
  | ask item _ ih =>
    rw [List.append_assoc]
    exact .ask item (ih second)
  | publish item addresses _ ih =>
    rw [publications,result,List.foldl_cons,Event.next_eq] at second
    rw [List.append_assoc]
    exact .publish item addresses (ih second)

theorem File.split (whole : File M f refer α p old t (ss ++ tail) xs qs) :
    ∃ left right first last, xs = left ++ right ∧ qs = first ++ last ∧
      File M f refer α p old t ss left first ∧
      File M f refer α p (after old ss) (result t (publications left)) tail right last := by
  induction ss generalizing old t xs qs with
  | nil => exact ⟨[],xs,[],qs,rfl,rfl,.empty,whole⟩
  | cons step ss ih =>
    cases whole with
    | ask item rest =>
      obtain ⟨left,right,first,last,rfl,rfl,head,tail⟩ := ih rest
      refine ⟨_::left,right,_ ++ first,last,rfl,?_,.ask item head,tail⟩
      exact (List.append_assoc ..).symm
    | publish item addresses rest =>
      obtain ⟨left,right,first,last,rfl,rfl,head,tail⟩ := ih rest
      refine ⟨_::left,right,_ ++ first,last,rfl,?_,.publish item addresses head,?_⟩
      · exact (List.append_assoc ..).symm
      rw [publications,result,List.foldl_cons,Event.next_eq]
      exact tail

def promote (q : Theory × RawArticle.CheckTerm) := (q.1,Test.term q.2)

theorem of_standard (pinned : α.allowedAxioms.isSome = true)
    (file : RawArticle.File M f refer α p old t ss xs) :
    File M f refer α p old t ss xs ((RawArticle.pending t xs).map promote) := by
  induction file with
  | empty => exact .empty
  | @ask prior base n line ss event rest item _ ih =>
    rw [RawArticle.pending,List.map_append,List.map_map,← RawArticle.pinned_terms α pinned event]
    have first := File.ask (.standard item) ih
    rw [ordinary,List.map_map] at first
    exact first
  | @publish prior base j line ss event rest item addresses _ ih =>
    rw [RawArticle.pending,List.map_append,List.map_map,← RawArticle.pinned_terms α pinned event]
    have first := File.publish (.standard item) addresses ih
    rw [ordinary,List.map_map] at first
    exact first

end
end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
