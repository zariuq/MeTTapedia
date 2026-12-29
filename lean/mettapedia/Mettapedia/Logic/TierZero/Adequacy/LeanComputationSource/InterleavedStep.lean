module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedState

/-!
# Advancing the scheduled part of a mixed article

All records of the next declaration are still vacant. For a
quotient installation its marker is vacant too. Commuting a
publication through the older ordinary lines preserves the
reference theory. A request changes neither library.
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
open Revision (Theory Grows)
open _root_.Lean (Name)
open DeclarationOrder (Library after)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)
open MixedArticleAgreement (publications)
open Revision.Core (Event result)
open PublicationOrder (Vacant)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs ys : List Command} {old now : Library N} {t u : Theory} {ci : ConstInfo} {n : Name}
    {e : Entry} {c : Command}

theorem right_keys (cut : List.IsPrefix (xs ++ ys) all) : keys ys ⊆ keys all := by
  apply List.Subset.trans _ (included_keys cut)
  rw [keys,keys,published_append,List.map_append,List.append_assoc]
  exact fun _ h => List.mem_append_right _ h

theorem same_at {d : Event} (more : Grows t u)
    (first : Admits .standard t d) (now : Admits .standard u d)
    (unchanged : u.env.lookup n = t.env.lookup n) :
    (d.commit u).env.lookup n = (d.commit t).env.lookup n := by
  apply Option.ext
  intro c
  rw [now.lookup_iff,first.lookup_iff,PublicationOrder.same_records more,unchanged]

namespace State

variable (site : State M D f large all xs old t)
include site

theorem available (cut : List.IsPrefix (xs ++ [.publish e]) all)
    (good : ordered [] (xs ++ [.publish e]) = true) : Vacant t (event large e) := by
  obtain ⟨_,_,run⟩ := site.sorted
  have earlier := PublicationOrder.vacant (declares large good)
  constructor
  · intro ci member
    have name : ci.name ∈ exports e := by
      rw [← exported large t e]
      exact List.mem_map_of_mem member
    have here : e ∈ published all := by
      apply included cut
      rw [published_append]
      exact List.mem_append_right _ List.mem_cons_self
    have present : ci.name ∈ vocabulary all :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,here,name⟩)
    rw [site.names _ present]
    rw [PublicationOrder.same_records run.state.grows] at member
    exact earlier.1 ci member
  · intro quotient
    rw [flag run]
    exact earlier.2 quotient

theorem advance (cut : List.IsPrefix (xs ++ [c]) all)
    (good : ordered [] (xs ++ [c]) = true) :
    State M D f large all (xs ++ [c]) (after old (article f large [c]))
      (result t (publications (actions large [c]))) := by
  obtain ⟨stored,swap,run⟩ := site.sorted
  cases c with
  | ask item role =>
    rw [actions,actions,publications,publications]
    refine ⟨site.prepared,cut,?_,stored,swap,ask site.prepared cut good run⟩
    rw [next_theory,actions,actions,publications,publications]
    exact site.names
  | publish entry =>
    obtain ⟨admitted,next,changed,ready⟩ :=
      insert site.prepared cut good run (site.available cut good)
    rw [actions,actions,publications,publications,result,List.foldl_cons,Event.next_eq,List.foldl_nil]
    refine ⟨site.prepared,cut,?_,next,(List.Perm.cons _ swap).trans changed,ready⟩
    rw [appended]
    exact fun _ m => same_at run.state.grows (declares large good) admitted (site.names _ m)

end State

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
