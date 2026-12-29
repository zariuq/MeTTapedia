module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedSubmission

/-!
# Resuming scheduled work after arbitrary ordinary declarations

Once the earlier mixed article has been read, the scheduled suffix
requires exactly its dependency test. All selected comparisons of
closed terms remain available over the enlarged signature.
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
open Revision (Theory)
open SelectedSpine (Host)
open Files (Names)
open Ordinary (context)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

open MixedArticleAgreement (Action)
open OriginalArticle (Steps)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs ys : List Command} {c : Command} {ss : Steps N .open}
    {acts : List Action} {F : Host N}

namespace Input

variable {tests : List (Theory × PublicArticle.Test)}
    (input : Input M D f large all xs ss acts tests)
include input

theorem append (ys : List Command) :
    Input M D f large all (xs ++ ys) (ss ++ article f large ys) (acts ++ actions large ys) tests := by
  induction ys using List.reverseRecOn with
  | nil => rw [article,actions,List.append_nil,List.append_nil,List.append_nil]; exact input
  | append_singleton ys item ih =>
    rw [article_append,actions_append,← List.append_assoc,← List.append_assoc,← List.append_assoc]
    exact .scheduled item ih

omit input in
theorem scheduled_input (M : Places N) (D : Index N) (f : Key → N)
    (large : Bool) (all xs : List Command) :
    Input M D f large all xs (article f large xs) (actions large xs) [] :=
  Input.append (xs := []) (ss := []) (acts := []) .start xs

variable (planned : Prepared D f large all) (coverage : Coverage large all)
include planned coverage

theorem next (cut : List.IsPrefix (xs ++ [c]) all)
    (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ article f large [c]) ↔
      Presented C .open ss ∧ ordered [] (xs ++ [c]) = true := by
  rw [(input.append [c]).source planned cut coverage,input.source planned (earlier cut) coverage,
    Satisfies.append]
  exact and_congr_right fun accepted =>
    (input.state planned (earlier cut) accepted.1).reference_step cut

theorem scheduled_suffix (cut : List.IsPrefix (xs ++ ys) all)
    (C : GuardedPremises.Interpretation (Names N)) :
    Presented C .open (ss ++ article f large ys) ↔
      Presented C .open ss ∧ ordered [] (xs ++ ys) = true := by
  induction ys using List.reverseRecOn with
  | nil =>
    rw [article,List.append_nil,List.append_nil]
    have before := earlier cut
    exact (and_iff_left_of_imp (fun accepted =>
      (input.state planned before ((input.source planned before coverage C).mp accepted).1).good)).symm
  | append_singleton ys item ih =>
    rw [← List.append_assoc] at cut
    rw [article_append,← List.append_assoc,← List.append_assoc xs ys [item],
      (input.append ys).next planned coverage cut,ih (earlier cut),and_assoc]
    exact and_congr_right fun _ => and_iff_right_of_imp fun good => (order [] _ _).mp good |>.1

theorem retained (cut : List.IsPrefix (xs ++ ys) all) (good : ordered [] (xs ++ ys) = true)
    (C : GuardedPremises.Interpretation (Names N)) {x y T : Expr} {F : Host N}
    (checked : Presented C .open ss)
    (comparison : Comparison F (after [] ss) (current acts) U (D.book.scope M U) (context N U) x y T)
    (G : Host N) :
    Presented C .open (ss ++ article f large ys) ∧
      Comparison G (after [] (ss ++ article f large ys)) (current (acts ++ actions large ys)) U
        (D.book.scope M U) (context N U) x y T := by
  have reached := (input.scheduled_suffix planned coverage cut C).mpr ⟨checked,good⟩
  have whole := input.append ys
  have later := (whole.source planned cut coverage C).mp reached
  have typed := ((input.comparison planned (earlier cut) coverage U x y T C F).mp ⟨checked,comparison⟩).2
  have site := input.state planned (earlier cut) (Satisfies.append.mp later).1.1
  obtain ⟨_,_,stored⟩ := site.sorted
  have growth := ((Satisfies.append.mp later).2.1.grows stored.state.history.valid).1
  apply (whole.comparison planned cut coverage U x y T C G).mpr
  refine ⟨later,?_⟩
  rw [current_append]
  exact typed.weakenTheory growth

end Input

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
