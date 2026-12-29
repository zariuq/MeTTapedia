module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedOrder

/-!
# Moving a scheduled entry before earlier ordinary lines

An earlier declaration was checked before the fresh scheduled
entry, and the scheduled entry needs only its scheduled predecessors.
The two can be exchanged. Their stored bodies, permissions and
computational equations give exactly the same reference theory.
Only the list order of the source library changes.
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
open DeclarationOrder (Library)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)
open IndependentFamilies (Sequence)
open Revision.Core (Event result)
open PublicationOrder (Vacant)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs : List Command} {old : Library N} {t u : Theory} {i : N} {S : Files.Says N}
    {ci : ConstInfo} {e : Entry}

theorem vacancy_before {d : Event} (more : Grows t u) (free : Vacant u d) : Vacant t d := by
  constructor
  · intro ci member
    have empty := free.1 ci ((PublicationOrder.same_records more d).symm ▸ member)
    cases hit : t.env.lookup ci.name with
    | none => rfl
    | some => cases (more.names.lookup hit).symm.trans empty
  · intro eq
    exact Bool.eq_false_iff.mpr fun hit =>
      Bool.false_ne_true ((free.2 eq).symm.trans (more.names.quotInit hit))

theorem exchange {p : AxiomPolicy} {a b : Event} (valid : t.Valid)
    (first : Admits p t a) (independent : Admits p t b) (next : Admits p (a.commit t) b) :
    Admits p (b.commit t) a ∧ b.commit (a.commit t) = a.commit (b.commit t) := by
  have original : Sequence p t [a,b] := .next first (.next next .empty)
  have both : IndependentFamilies.IndependentAt p t [a,b] := by
    refine ⟨(original.distinct valid).1,?_⟩
    intro e hit
    rcases List.mem_cons.mp hit with rfl | other
    · exact first
    obtain rfl := List.mem_singleton.mp other
    exact independent
  have perm : [a,b].Perm [b,a] := .swap _ _ _
  have final := FamilySchedules.all_orders valid both perm
  rw [result,result,List.foldl_cons,List.foldl_cons,List.foldl_cons,List.foldl_cons,
    List.foldl_nil,List.foldl_nil] at final
  simp only [Event.next_eq] at final
  cases (IndependentFamilies.all_orders valid).mpr both _ perm with
  | next _ rest =>
    cases rest with
    | next later _ => exact ⟨later,final⟩

variable (prepared : Prepared D f large all)
include prepared

theorem insert (cut : List.IsPrefix (xs ++ [.publish e]) all)
    (good : ordered [] (xs ++ [.publish e]) = true) (prior : Published M D f large xs old t)
    (free : Vacant t (event large e)) :
    Admits .standard t (event large e) ∧
      ∃ stored, ((f (key e),line f large e)::old).Perm stored ∧
        Published M D f large (xs ++ [.publish e]) stored ((event large e).commit t) := by
  induction prior with
  | start =>
    have start := Published.start (M := M) (large := large) (prepared.prefix_labels cut) good
    rw [appended,article_append,NameTransport.after_append] at start
    exact ⟨declares large good,_,.refl _,start⟩
  | @add old t i S ci prior site step ih =>
    have valid := prior.state.history.valid
    obtain ⟨more,next⟩ := step.step.preserves valid
    obtain ⟨early,stored,order,issued⟩ := ih (vacancy_before more free)
    have admitted := (PublicationOrder.reuse more next early).mpr free
    obtain ⟨later,equal⟩ := exchange valid step early admitted
    have swapped : (event large e).commit (t.append [ci]) = ((event large e).commit t).append [ci] :=
      equal
    refine ⟨admitted,(i,S)::stored,(List.Perm.swap _ _ _).trans (.cons _ order),?_⟩
    rw [swapped]
    refine .add issued ?_ later
    rw [prepared.fixed xs (earlier cut)] at site
    rw [prepared.fixed _ cut]
    exact site.grow (fun _ known => NameCoverage.grow (early.step.preserves valid).1 known)

theorem ask {j : CanonicalSchedule.Item} {role}
    (cut : List.IsPrefix (xs ++ [.ask j role]) all) (good : ordered [] (xs ++ [.ask j role]) = true)
    (prior : Published M D f large xs old t) :
    Published M D f large (xs ++ [.ask j role]) old t := by
  induction prior with
  | start =>
    have start := Published.start (M := M) (large := large) (prepared.prefix_labels cut) good
    rw [next_theory,article_append,NameTransport.after_append] at start
    exact start
  | add _ site step ih =>
    refine .add ih ?_ step
    rw [prepared.fixed xs (earlier cut)] at site
    rw [prepared.fixed _ cut]
    exact site

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
