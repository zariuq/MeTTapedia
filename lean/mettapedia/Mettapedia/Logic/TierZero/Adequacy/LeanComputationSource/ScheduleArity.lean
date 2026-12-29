module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSubmitted

/-!
# Complete and incomplete calls after interleaved declarations

For any finite directed graph, register its dependent family between
a request for choice and the actual declaration of choice. Every
recursor in the graph accepts two well-scoped levels. Omitting either
coordinate makes every proposed answer to that question impossible.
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
open Revision
open MutualBranches (Graph canonical options)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open NameCoverage (Active)
open Lean4Lean (VLevel)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {e : Entry} {ci : ConstInfo} {U other : Nat} {us : List VLevel}
    {Ω : List (Ty H Empty)}

open SelectedSpine (TermAt Host)
open CodedDerivations

variable {P : Name → Prop} {y A : Expr} {w : TermAt N Ω} {F : Host N}

open Execution (Checks)

open MutualBranches (group)

variable {j : Nat} {b : Graph} {u : VLevel}

theorem question_arity [DecidableEq N] (M : Places N) (D : Index N) (labels : Labels D f xs)
    (large : Bool) (good : ordered [] xs = true) (coherent : SpineConditions large xs U)
    (used : e ∈ published xs) (entry : ci ∈ LeanDeclarations.Revised.records .empty (event large e))
    (us : List VLevel) (F : Host N) :
    (∃ y A, Question M D f large xs U (.const ci.name us) y A F) ↔
      HeadDirectory.Good U us ∧ us.length = ci.uvars := by
  constructor
  · rintro ⟨y,A,seen⟩
    have proof := (question M D labels large good coherent _ _ _ F).mp seen
    obtain ⟨other,read⟩ := ConstantArity.entry (library large good).2.1
      (P := Active (finalTheory large xs)) .initial proof
    obtain rfl := Option.some.inj (read.seen.symm.trans (stored large good used entry))
    exact ⟨read.left,read.arity⟩
  · rintro ⟨wf,size⟩
    have read := certified large good used entry wf size
    exact ⟨_,_,(question M D labels large good coherent _ _ _ F).mpr
      (.constDF read.seen read.safe read.levels wf wf size read.same)⟩

theorem graph_entry (b : Graph) (inside : j < b.size) (large : Bool) :
    (Recursors.declared options).record (group b canonical) false j ∈
      LeanDeclarations.Revised.records .empty (event large (.family b)) := by
  have within : j < (group b canonical).ntypes := by rw [MutualBranches.count]; exact inside
  refine List.mem_append_right _ ?_
  exact List.mem_map_of_mem (List.mem_range.mpr within)

def between (b : Graph) : List Command :=
  [.publish (.standard .existence),.ask .choice (by decide),.publish (.family b),
    .publish (.standard .equality),.publish (.standard .choice)]

theorem ordered_between (b : Graph) : ordered [] (between b) = true := rfl

theorem conditions_between (b : Graph) (large : Bool) (U : Nat) :
    SpineConditions large (between b) U := by
  have entries : published (between b) = [.standard .existence,.family b,.standard .equality,.standard .choice] := rfl
  apply SpineConditions.without <;> rw [entries] <;> simp

theorem graph_query (b : Graph) (inside : j < b.size) (large : Bool) (U : Nat) (us : List VLevel)
    (F : Host (Alphabet (between b))) :
    let xs := between b
    let M := Places.fin ((vocabulary xs).length + 1)
    let name := (group b canonical).recNameOf j
    Checks F .open [] (article (addressesOf xs) large xs) ∧
      ((∃ y A, Question M (alphabet_index xs) (addressesOf xs) large xs U (.const name us) y A F) ↔
        HeadDirectory.Good U us ∧ us.length = 2) := by
  intro xs M name
  have good := ordered_between b
  exact ⟨(criterion M (labels xs).distinct large F).mpr good,
    question_arity M _ (labels xs) large good (conditions_between b large U)
      (.tail _ List.mem_cons_self) (graph_entry b inside large) us F⟩

theorem required_coordinates (b : Graph) (large : Bool) (U : Nat) (F : Host (Alphabet (between b))) :
    let xs := between b
    let M := Places.fin ((vocabulary xs).length + 1)
    let query := fun us y A => Question M (alphabet_index xs) (addressesOf xs) large xs U
      (.const ((group b canonical).recNameOf 0) us) y A F
    (∃ y A, query [.succ .zero,.zero] y A) ∧
      (∀ u y A, ¬ query [u] y A) ∧ (∀ u v w y A, ¬ query [u,v,w] y A) := by
  intro xs M query
  have exactAt := fun us => (graph_query b b.positive large U us F).2
  refine ⟨(exactAt _).mpr ⟨List.forall_mem_cons.mpr ⟨trivial,List.forall_mem_singleton.mpr trivial⟩,rfl⟩,?_,?_⟩
  · intro u y A seen
    cases ((exactAt [u]).mp ⟨y,A,seen⟩).2
  · intro u v w y A seen
    cases ((exactAt [u,v,w]).mp ⟨y,A,seen⟩).2

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
