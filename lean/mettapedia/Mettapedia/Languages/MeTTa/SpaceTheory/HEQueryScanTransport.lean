module

public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuerySupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryReadSupportRenaming

@[expose] public section

/-!
# Transporting successive parts of one ordered space scan

A later opening can extend the name map on coordinates not already
protected. Earlier requests, replies, and retained matches still
have exactly the same images. An unfinished scan has a read word
but publishes neither a match word nor an opening.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

open Mettapedia.Machines.ReadOnlyQuery
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (Request Reply Query continueWith readSupport renameRead trace_rename_agrees
  frameSupport wordSupport renameWord frame_rename_agrees word_rename_agrees)

structure NameExtension (p : Equiv.Perm String) (live : List String)
    (q : Equiv.Perm String) (reached : List String) : Prop where
  keeps : live ⊆ reached
  agrees : ∀ name ∈ live, q name = p name

namespace NameExtension

theorem refl (p : Equiv.Perm String) (live : List String) : NameExtension p live p live :=
  ⟨fun _ member => member, fun _ _ => rfl⟩

theorem trans {p q r : Equiv.Perm String} {live middle reached : List String}
    (first : NameExtension p live q middle) (later : NameExtension q middle r reached) :
    NameExtension p live r reached :=
  ⟨fun _ present => later.keeps (first.keeps present),
    fun name present => (later.agrees name (first.keeps present)).trans (first.agrees name present)⟩

theorem expose (p : Equiv.Perm String) (live extra : List String) :
    NameExtension p live p (live ++ extra) :=
  ⟨fun _ present => List.mem_append_left _ present, fun _ _ => rfl⟩

end NameExtension

structure RelatedReads (p : Equiv.Perm String) (live : List String)
    (first second : Reads Request Reply) : Prop where
  covered : first.flatMap readSupport ⊆ live
  ordered : second = first.map (renameRead p)

namespace RelatedReads

theorem empty (p : Equiv.Perm String) (live : List String) : RelatedReads p live [] [] :=
  ⟨(fun _ member => by cases member),rfl⟩

theorem extend {p q : Equiv.Perm String} {live reached : List String} {first second : Reads Request Reply}
    (related : RelatedReads p live first second) (grows : NameExtension p live q reached) :
    RelatedReads q reached first second :=
  ⟨fun _ member => grows.keeps (related.covered member),
    related.ordered.trans (trace_rename_agrees _ related.covered (fun name mem => (grows.agrees name mem).symm))⟩

theorem append {p : Equiv.Perm String} {live : List String}
    {first second later afterwards : Reads Request Reply}
    (earlier : RelatedReads p live first second) (suffix : RelatedReads p live later afterwards) :
    RelatedReads p live (first ++ later) (second ++ afterwards) := by
  refine ⟨?_,by rw [List.map_append, earlier.ordered, suffix.ordered]⟩
  intro name member
  rw [List.flatMap_append] at member
  exact (List.mem_append.mp member).elim (fun inside => earlier.covered inside) (fun inside => suffix.covered inside)

end RelatedReads

structure OutputCoordinates (A : Type) where
  support : A → List String
  rename : Equiv.Perm String → A → A
  agrees : ∀ (p q : Equiv.Perm String) (live : List String) (value : A),
    support value ⊆ live → (∀ name ∈ live, p name = q name) → rename p value = rename q value

def frameCoordinates : OutputCoordinates (List Frame) :=
  ⟨wordSupport,renameWord,fun _ _ _ word known same => word_rename_agrees word known same⟩

def candidateCoordinates : OutputCoordinates (List Candidate) where
  support := candidateSupport
  rename p word := word.map (renameCandidate p)
  agrees p q _ word known same := by
    apply List.map_congr_left
    intro candidate found
    exact congrArg (candidate.1, ·) (frame_rename_agrees candidate.2
      (fun _ name => known (List.mem_flatMap.mpr ⟨candidate,found,name⟩)) same)

inductive RelatedAnswer {A : Type} (action : OutputCoordinates A) (p : Equiv.Perm String) (live : List String) :
    Option (A × Opening) → Option (A × Opening) → Prop where
  | unfinished : RelatedAnswer action p live none none
  | completed {word : A} {first second : Opening} (covered : action.support word ⊆ live)
      (opening : RelatedOpening p live first second) :
      RelatedAnswer action p live (some (word,first)) (some (action.rename p word,second))

def RelatedRun {A : Type} (action : OutputCoordinates A) (p : Equiv.Perm String) (live : List String)
    (first second : Observation Request Reply (Option (A × Opening))) : Prop :=
  ∃ q reached,
    NameExtension p live q reached ∧ RelatedReads q reached first.reads second.reads ∧
      RelatedAnswer action q reached first.answer second.answer

namespace RelatedRun

variable {p q : Equiv.Perm String} {live reached : List String}
variable {firstRead secondRead : Request → Reply}

theorem fromEarlier {A : Type} {action : OutputCoordinates A}
    {first second : Observation Request Reply (Option (A × Opening))}
    (earlier : NameExtension p live q reached) (observed : RelatedRun action q reached first second) :
    RelatedRun action p live first second := by
  obtain ⟨next,names,growth,reads,answer⟩ := observed
  exact ⟨next,names,earlier.trans growth,reads,answer⟩

theorem missing {A : Type} (action : OutputCoordinates A) (p : Equiv.Perm String) (live : List String)
    (firstRead secondRead : Request → Reply) :
    RelatedRun action p live (run firstRead (.pure none)) (run secondRead (.pure none)) :=
  ⟨p,live,.refl _ _,.empty _ _,.unfinished⟩

theorem publish {A : Type} (action : OutputCoordinates A) (firstRead secondRead : Request → Reply)
    {word : A} {first second : Opening}
    (covered : action.support word ⊆ live) (opening : RelatedOpening p live first second) :
    RelatedRun action p live (run firstRead (.pure (some (word,first))))
      (run secondRead (.pure (some (action.rename p word,second)))) :=
  ⟨p,live,.refl _ _,.empty _ _,.completed covered opening⟩

theorem thenChecked {A B : Type} {source : OutputCoordinates A} {result : OutputCoordinates B}
    {before after : Query (Option (A × Opening))}
    {resumeFirst resumeSecond : (A × Opening) → Query (Option (B × Opening))}
    (producer : RelatedRun source p live (run firstRead before) (run secondRead after))
    (resume : ∀ next names, NameExtension p live next names →
      ∀ word first second, source.support word ⊆ names → RelatedOpening next names first second →
        RelatedRun result next names (run firstRead (resumeFirst (word,first)))
          (run secondRead (resumeSecond (source.rename next word,second)))) :
    RelatedRun result p live (run firstRead (continueWith before resumeFirst))
      (run secondRead (continueWith after resumeSecond)) := by
  obtain ⟨next,names,grew,visited,answer⟩ := producer
  simp only [continueWith, run_bind]
  generalize (run firstRead before).answer = left at answer ⊢
  generalize (run secondRead after).answer = right at answer ⊢
  cases answer with
  | unfinished =>
    exact ⟨next,names,grew,by simpa only [run, List.append_nil] using visited,.unfinished⟩
  | @completed word first second supported opened =>
    obtain ⟨last,seen,continued,more,conclusion⟩ := resume next names grew word first second supported opened
    exact ⟨last,seen,grew.trans continued,(visited.extend continued).append more,conclusion⟩

/-- Concatenation keeps every earlier occurrence in its original place,
even when the second scan extends the map with additional coordinates. -/
theorem prepend {before after : Query (Option Scan)} (earlier : List Candidate)
    (covered : candidateSupport earlier ⊆ live)
    (later : RelatedRun candidateCoordinates p live (run firstRead before) (run secondRead after)) :
    RelatedRun candidateCoordinates p live
      (run firstRead (map (Option.map (fun (word,opening) => (earlier ++ word,opening))) before))
      (run secondRead (map (Option.map (fun (word,opening) =>
        (earlier.map (renameCandidate p) ++ word,opening))) after)) := by
  obtain ⟨next,names,grew,reads,answer⟩ := later
  simp only [run_map]
  generalize (run firstRead before).answer = left at answer ⊢
  generalize (run secondRead after).answer = right at answer ⊢
  refine ⟨next,names,grew,reads,?_⟩
  cases answer with
  | unfinished => exact .unfinished
  | @completed word first second supported opening =>
    have stable : earlier.map (renameCandidate p) = earlier.map (renameCandidate next) :=
      candidateCoordinates.agrees p next live earlier covered (fun name member => (grew.agrees name member).symm)
    change RelatedAnswer candidateCoordinates next names (some (earlier ++ word,first))
      (some (earlier.map (renameCandidate p) ++ word.map (renameCandidate next),second))
    rw [stable, ← List.map_append]
    refine .completed ?_ opening
    intro name member
    change name ∈ ((earlier ++ word).flatMap (fun (_,frame) => frameSupport frame)) at member
    rw [List.flatMap_append] at member
    exact (List.mem_append.mp member).elim (fun mem => grew.keeps (covered mem)) (fun mem => supported mem)

end RelatedRun

#print axioms RelatedReads.extend
#print axioms RelatedRun.thenChecked
#print axioms RelatedRun.prepend

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

end
