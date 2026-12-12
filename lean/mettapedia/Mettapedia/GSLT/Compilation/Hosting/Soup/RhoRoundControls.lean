module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoSourceRounds
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReactionControls

import all Mettapedia.GSLT.Compilation.Hosting.Soup.RhoSourceRounds
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReactionControls
import all Mettapedia.GSLT.Compilation.Hosting.Soup.RhoChannelCapacity
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReactionOccurrences
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.HennessyMilnerRho
import all Mettapedia.GSLT.Compilation.Hosting.Soup.RhoChannelMembers
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReaction
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical
import all Mettapedia.Machines.ConstructorSummary
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalStepperCompleteness
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.HennessyMilnerInstance
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefSemanticAgreement
import all Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Div.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.List.Basic
import all Init.Data.List.Impl
import all Init.Data.List.TakeDrop
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Decode
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.String.Pattern.String
import all Init.Data.ByteArray.Basic
import all Init.Data.Option.Basic
import all Init.Data.Bool

import all Mathlib.Data.Nat.Pairing
import all Mathlib.Data.List.Sort

public section

/-! # Two choices, two orders, and two different matchings
With one receiver two identical sends give two choices but a round of at
most one. With two receivers a change of partners can change the process
itself, even when both matchings are maximum. -/
namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedPresentationSyntax
open Mettapedia.OSLF.MeTTaIL.ScopedPattern
open Mettapedia.OSLF.Framework.ConstructorCategory
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical CanonicalTyping DerivedContextualStep LanguageDefRewriteSystem LanguageDefGSLT
open CanonicalBag CanonicalReaction
open CanonicalReactionControls (channel zero body payload rule input_prime output_prime)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

def copies (r : GroundComm) (n m : ℕ) : Bag :=
  ⟨Multiset.replicate n (input r.inputChannel r.body) + Multiset.replicate m (output r.outputChannel r.payload),
    fun _ h => by
      rcases Multiset.mem_add.mp h with i|j
      · exact (Multiset.eq_of_mem_replicate i) ▸ r.inputPrime
      · exact (Multiset.eq_of_mem_replicate j) ▸ r.outputPrime⟩

theorem repeated_choices (r : GroundComm) (n m : ℕ) {s : State}
    (start : Represents s (toProcess (copies r n m))) :
    ∃ mid v, Relation.ReflTransGen Administers s mid ∧
      (pairs mid v r).card = n*m ∧ ∀ i j, (i,j) ∈ pairs mid v r →
      (∃ t, Selected mid i j t) ∧ ∀ t, Selected mid i j t → ∀ k, ¬ ∃ u, Selected t i k u := by
  obtain ⟨_,rep⟩ := start
  obtain ⟨mid,v,pre,observed,hot⟩ := heats_to_primes rep
  refine ⟨mid,v,pre,?_,fun i j h => ⟨((pairs_exact observed hot r i j).mp h).1,
    fun _ step _ => competing step⟩⟩
  rw [pairs_count observed hot,fromProcess_toProcess]
  simp [copies,Multiset.count_replicate,input,output]

theorem duplicate_source :
    ∃ s mid v, Represents s (toProcess (copies rule 1 2)) ∧ Relation.ReflTransGen Administers s mid ∧
      (pairs mid v rule).card = 2 ∧ ∀ i j, (i,j) ∈ pairs mid v rule →
        ∀ t, Selected mid i j t → ∀ k, ¬ ∃ u, Selected t i k u := by
  obtain ⟨s,start⟩ := every_process_represented (toProcess (copies rule 1 2))
  obtain ⟨mid,v,pre,count,block⟩ := repeated_choices rule 1 2 start
  exact ⟨s,mid,v,start,pre,count,fun i j h => (block i j h).2⟩

private theorem drop_input : IsPrime (input channel zero) := by
  refine ⟨(rhoClosedTermWellSorted_process_iff _).mpr ⟨.input (.quote .unit) .unit, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · simp [input,channel,zero,IsCanonical,IsCanonicalList]
  · simp [input]
  · intro l; simp [input]

private theorem zero_output : IsPrime (output channel zero) := by
  refine ⟨(rhoClosedTermWellSorted_process_iff _).mpr ⟨.output (.quote .unit) .unit, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · simp [output,channel,zero,IsCanonical,IsCanonicalList]
  · simp [output]
  · intro l; simp [output]

def discardZero : GroundComm := ⟨channel,channel,zero,zero,drop_input,zero_output,rfl⟩
def forwardZero : GroundComm := ⟨channel,channel,body,zero,input_prime,zero_output,rfl⟩
def discardMessage : GroundComm := ⟨channel,channel,zero,payload,drop_input,output_prime,rfl⟩

def straight := [rule,discardZero]
def crossed := [forwardZero,discardMessage]

theorem re_pair : inputs straight = inputs crossed := by
  change (([_,_] : List Pattern) : Multiset Pattern) + (([_,_] : List Pattern) : Multiset Pattern) + 0 =
    (([_,_] : List Pattern) : Multiset Pattern) + (([_,_] : List Pattern) : Multiset Pattern) + 0
  simp only [← Multiset.cons_coe,Multiset.coe_nil,← Multiset.singleton_add,add_zero]
  change ({input channel body} + {output channel payload}) + ({input channel zero} + {output channel zero}) =
    ({input channel body} + {output channel zero}) + ({input channel zero} + {output channel payload})
  ac_rfl

theorem distinct_answers : outputs straight = {payload} ∧ outputs crossed = 0 := by
  constructor <;> decide +kernel

/-- The extra parallel frame is arbitrary. Both matchings run from the
same compiled state, not just from separately chosen initial encodings. -/
theorem different_completed_rounds (frame : Bag) {s : State}
    (start : Represents s (toProcess (append (append rule.redex discardZero.redex) frame))) :
    ∃ mid es ds t u Q R, Relation.ReflTransGen Administers s mid ∧
      es.map Event.rule = straight ∧ ds.map Event.rule = crossed ∧
      Round mid es t ∧ Round mid ds u ∧ Represents t Q ∧ Represents u R ∧
      (fromProcess Q).1 = {payload} + frame.1 ∧ (fromProcess R).1 = frame.1 ∧
      fromProcess Q ≠ fromProcess R := by
  obtain ⟨mid,_,pre,_,can⟩ := shared_prefix start
  have inv : (fromProcess (toProcess (append (append rule.redex discardZero.redex) frame))).1 =
      inputs straight + frame.1 := by rw [fromProcess_toProcess]; simp [inputs,straight]
  obtain ⟨es,assigned,_,ok⟩ := can straight frame.1 inv
  obtain ⟨ds,assigned',_,ok'⟩ := can crossed frame.1 (inv.trans (congrArg (· + frame.1) re_pair))
  obtain ⟨⟨t,run⟩,all_⟩ := ok es (.refl _)
  obtain ⟨⟨u,run'⟩,all'⟩ := ok' ds (.refl _)
  obtain ⟨Q,q,answer⟩ := all_ t run
  obtain ⟨R,r,answer'⟩ := all' u run'
  rw [distinct_answers.1] at answer
  rw [distinct_answers.2, zero_add] at answer'
  refine ⟨mid,es,ds,t,u,Q,R,pre,assigned,assigned',run,run',q,r,answer,answer',?_⟩
  intro eq
  have same := congrArg (fun b : Bag => b.1.card) eq
  simp [answer,answer'] at same

theorem input_card (rs : List GroundComm) : (inputs rs).card = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (r.redex.1 + inputs rs).card = _
    rw [Multiset.card_add,ih]
    have two : r.redex.1.card = 2 := rfl
    rw [two,List.length_cons]; omega

/-- Without the extra frame, both matchings are maximum: no snapshot
round on these four agents can consume a third pair. The initial compiled
state and the two distinguishable final inventories all exist. -/
theorem maximum_not_deterministic :
    let P := toProcess (append (append rule.redex discardZero.redex) empty)
    (∀ rs rest, (fromProcess P).1 = inputs rs + rest → rs.length ≤ 2) ∧
    ∃ s mid es ds t u Q R, Represents s P ∧ Relation.ReflTransGen Administers s mid ∧
      es.length = 2 ∧ ds.length = 2 ∧ Round mid es t ∧ Round mid ds u ∧
      Represents t Q ∧ Represents u R ∧ fromProcess Q ≠ fromProcess R := by
  dsimp only
  constructor
  · intro rs rest src
    have card := congrArg Multiset.card src
    rw [fromProcess_toProcess,Multiset.card_add,input_card] at card
    have four : (append (append rule.redex discardZero.redex) empty).1.card = 4 := rfl
    rw [four] at card
    omega
  · obtain ⟨s,start⟩ := every_process_represented (toProcess (append (append rule.redex discardZero.redex) empty))
    obtain ⟨mid,es,ds,t,u,Q,R,pre,l,r,run,run',rep,rep',_,_,ne⟩ := different_completed_rounds empty start
    have le := congrArg List.length l
    have de := congrArg List.length r
    exact ⟨s,mid,es,ds,t,u,Q,R,start,pre,by simpa [straight] using le,by simpa [crossed] using de,
      run,run',rep,rep',ne⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment.Controls
