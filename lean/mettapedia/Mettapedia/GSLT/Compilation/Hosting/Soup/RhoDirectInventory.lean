module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correspondence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagMemberSearch

/-! # Direct member selection and the compiled closed ρ calculus
The physical member list may be presented in any order. Channel equality,
formation, reflective substitution and the quotient of final processes are
those of the existing authored ρ calculus. A visible communication is
compared with a finite prefix of silent administration followed by one
actual compiled communication, not with a particular number of heat steps. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoDirectInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalBag
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReaction.GroundComm

def takes (r : GroundComm) : List Pattern := [input r.inputChannel r.body,output r.outputChannel r.payload]

def direct (xs : List Pattern) (target : Bag) : Prop :=
  ∃ (r : GroundComm) (rest : Multiset Pattern),
    (takes r,rest) ∈ (search 2 xs).map observe ∧ target.1 = r.reactum.1 + rest

theorem reaction_iff {xs : List Pattern} {s : Bag} (inventory : (xs : Multiset Pattern) = s.1) (t : Bag) :
    direct xs t ↔ Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReaction.Reaction s t := by
  constructor
  · rintro ⟨r,rest,found,answer⟩
    have split_ := (answers_iff xs (takes r) rest).mp found
    have whole : s.1 = r.redex.1 + rest := inventory.symm.trans split_
    let kept : Bag := ⟨rest,fun p present => s.2 p (whole ▸ Multiset.mem_add.mpr (.inr present))⟩
    exact ⟨r,kept,Subtype.ext whole,Subtype.ext answer⟩
  · rintro ⟨r,keep,rfl,rfl⟩
    exact ⟨r,keep.1,(answers_iff xs (takes r) keep.1).mpr inventory,rfl⟩

theorem source_exact {xs : List Pattern} (P Q : RhoProcess)
    (inv : (xs : Multiset Pattern) = (fromProcess P).1) :
    direct xs (fromProcess Q) ↔ rhoLanguageDefGSLT.Step P Q :=
  (reaction_iff inv _).trans (publicStep_iff P Q).symm

/-- Target-side observation includes the state reached by the administrative
prefix. No arbitrary target step can be counted as a communication. -/
def compiled (s : State) (Q : RhoProcess) : Prop :=
  ∃ mid out, Relation.ReflTransGen Administers s mid ∧ Communicates mid out ∧ Represents out Q

private theorem prefix_represents {s mid : State} {P : RhoProcess} (start : Represents s P)
    (pre : Relation.ReflTransGen Administers s mid) : Represents mid P := by
  induction pre with
  | refl => exact start
  | tail _ step ih =>
    obtain ⟨value,ok⟩ := ih
    obtain ⟨next,reads,_⟩ := administration_decreases ok step
    exact ⟨next,reads⟩

theorem compiled_exact {s : State} {P Q : RhoProcess} (start : Represents s P) {xs : List Pattern}
    (inv : (xs : Multiset Pattern) = (fromProcess P).1) :
    compiled s Q ↔ direct xs (fromProcess Q) := by
  rw [source_exact _ _ inv]
  constructor
  · rintro ⟨mid,out,pre,fire,done_⟩
    obtain ⟨_,reads⟩ := prefix_represents start pre
    obtain ⟨R,v,step,actual⟩ := communication_sound reads fire
    exact rhoProcessRewrites_resp_right step (represents_functional ⟨v,actual⟩ done_)
  · intro step; obtain ⟨v,reads⟩ := start
    obtain ⟨mid,out,v',pre,fire,h⟩ := communication_complete reads step
    exact ⟨mid,out,pre,fire,v',h⟩

/-- A selected inner reaction can execute inside any finite stack of
parallel residues. This direction does not say that all outer reactions
must be local: a sender and receiver in different components can interact. -/
def surround (s : Bag) : List Bag → Bag
  | [] => s
  | b::bs => surround (append s b) bs

theorem context_run {s t : Bag} {xs : List Pattern} (inv : (xs : Multiset Pattern) = s.1)
    (chosen : direct xs t) (frames : List Bag) {st : State}
    (start : Represents st (toProcess (surround s frames))) :
    compiled st (toProcess (surround t frames)) := by
  have inside := (reaction_iff inv t).mp chosen
  have whole : Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReaction.Reaction (surround s frames) (surround t frames) := by
    clear chosen inv start xs
    induction frames generalizing s t with
    | nil => exact inside
    | cons b bs ih =>
      exact ih (s := append s b) (t := append t b) (reaction_frame inside b)
  have read : rhoLanguageDefGSLT.Step (toProcess (surround s frames)) (toProcess (surround t frames)) :=
    (publicStep_iff ..).mpr (by simpa only [fromProcess_toProcess] using whole)
  obtain ⟨v,reads⟩ := start
  obtain ⟨mid,out,v',pre,fire,h⟩ := communication_complete reads read
  exact ⟨mid,out,pre,fire,v',h⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoDirectInventory
