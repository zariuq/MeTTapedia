import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundCheck
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundDomain
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-! # The finite cube counterexample as actual labelled rule firings
Events 0 and 1 consume their respective occurrences of the same atom.
Event 2 asks for any witness and makes an alarm. The ask sees the current
prefix, not the initial round snapshot. The checker is not a new evaluator. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound.Model
open RuleDomains RuleDomains.ClosedValues Interface
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open MeTTaCalculus.OccurrenceCommits (fire)
private def token : Tree := .leaf []
private def alarm : Tree := .leaf [true]
private def tag (o : Nat) : Tree := if o < 2 then token else alarm
def source (s : Finset Nat) (k : EquationStore Tree) : State T Nat := ⟨(),k,s,tag⟩
private def consume : Rule T := ⟨(),⟨[token],[],[],[],[]⟩,[]⟩
private def emit_ : Rule T := ⟨(),⟨[],[],[],[.predicate .any token],[alarm]⟩,[]⟩
def program : Program T := {consume,emit_}
private def takeEvent (i : Nat) : Firing Nat E program () :=
  ⟨consume,by simp [program],PUnit.unit,(),⟨[i],[],[]⟩,[]⟩
private def signalEvent : Firing Nat E program () :=
  ⟨emit_,by simp [program],PUnit.unit,(),⟨[],[],[2]⟩,[]⟩
def event (i : Nat) := if i < 2 then takeEvent i else signalEvent
def delta (i : Nat) : EquationStore Tree := if i < 2 then [(token,token)] else []
private theorem fresh (s k) (f : Firing Nat E program ()) : f.Fresh ground (source s k) :=
  fun _ _ _ => ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩

private theorem take_info (s k i) (h : i < 2) :
    (takeEvent i).information ground (source s k) = k++[(token,token)] := by
  change k.map (fun p => (p.1,p.2)) ++ [(token,tag i)] ++ [] ++ [] = _
  simp [tag,h]

private theorem emit_info (s k) : signalEvent.information ground (source s k) = k := by
  change k.map (fun p => (p.1,p.2)) ++ [] ++ [] ++ [] = _; simp

private theorem take_iff (s k i) (small : i < 2) (known : ground.Models (a := ()) (b := ()) () k) :
    (takeEvent i).Admits ground (source s k) ↔ i ∈ s := by
  constructor
  · intro step; exact step.2.1.taken_subset (List.mem_toFinset.mpr (.head _))
  · intro live
    apply (admits_iff (X := ground) (s := source s k) (takeEvent i)).mpr
    refine ⟨fresh s k _,?_,(RootCommit.validate_iff ..).mp ?_,?_,?_,?_⟩
    · simp [takeEvent,consume]
    · simp [RootCommit.validate,takeEvent,source,live]
    · rw [take_info s k i small]
      exact ⟨(),(),(Frames.models_append (X := ground) () _ _).mpr ⟨known,fun e hm => by
        obtain rfl := List.mem_singleton.mp hm; rfl⟩⟩
    · intro c hm; cases hm
    · intro c hm; cases hm

private theorem emit_iff (s k) (known : ground.Models (a := ()) (b := ()) () k) :
    signalEvent.Admits ground (source s k) ↔ 2 ∉ s ∧ (0 ∈ s ∨ 1 ∈ s) := by
  have holds : checkHolds (a := ()) (b := ()) ground () (signalEvent.row ground (source s k)) s (.predicate .any token) ↔
      0 ∈ s ∨ 1 ∈ s := by
    change (∃ o ∈ s, token = tag o) ↔ _
    constructor
    · rintro ⟨o,live,eq⟩
      by_cases less : o < 2
      · rcases (show o=0 ∨ o=1 by omega) with rfl|rfl <;> simp_all
      · simp [tag,less,token,alarm] at eq
    · rintro (h|h); exact ⟨0,h,rfl⟩; exact ⟨1,h,rfl⟩
  constructor
  · intro adm
    have chk := (RootCommit.validate_iff ..).mpr adm.2.1
    have orig := (adm.2.2.2 () () ((emit_info s k).symm ▸ known)).1 (.predicate .any token) (.head _)
    simp [signalEvent,RootCommit.validate,source] at chk
    exact ⟨of_decide_eq_true chk,holds.mp orig⟩
  · rintro ⟨new_,available⟩
    apply (admits_iff (X := ground) (s := source s k) signalEvent).mpr
    refine ⟨fresh s k _,?_,(RootCommit.validate_iff ..).mp ?_,⟨(),(),(emit_info s k).symm ▸ known⟩,?_,?_⟩
    · simp [signalEvent,emit_]
    · simp [RootCommit.validate,signalEvent,source,new_]
    · intro c hm b σ _; change c ∈ [Check.predicate .any token] at hm
      obtain rfl := List.mem_singleton.mp hm; cases b; cases σ; exact holds.mpr available
    · intro c hm; cases hm

theorem admitted_iff (s : Finset Nat) (k : EquationStore Tree) (i : Nat) (range_ : i < 3)
    (known : ground.Models (a := ()) (b := ()) () k) :
    (event i).Admits ground (source s k) ↔ (exampleStep s i).isSome := by
  by_cases small : i < 2
  · rw [event,ite_eq_left small,take_iff s k i small known]
    by_cases h : i ∈ s <;> simp [exampleStep,small,h]
  · have eq : i = 2 := by omega
    subst i; change signalEvent.Admits ground (source s k) ↔ _
    rw [emit_iff s k known]; simp [exampleStep]

theorem actual_result (s : Finset Nat) (k : EquationStore Tree) (i : Nat) (range_ : i < 3)
    {out : Finset Nat} (ok : exampleStep s i = some out) :
    (event i).result ground (source s k) = source out (k++delta i) := by
  by_cases small : i < 2
  · have live : i ∈ s := by by_cases h : i ∈ s; exact h; simp [exampleStep,small,h] at ok
    simp [exampleStep,small,live] at ok; subst out
    rw [event,ite_eq_left small,Firing.result,take_info s k i small,delta,ite_eq_left small]
    simp [takeEvent,source,consume,Firing.row,ground,Firing.opened,RuleInstance.map,relabel,Selection.commit,fire]
    ext o; simp [and_comm]
  · have eq : i = 2 := by omega
    subst i; simp [exampleStep] at ok
    obtain ⟨_,rfl⟩ := ok
    change signalEvent.result ground (source s k) = source _ _
    rw [Firing.result,emit_info]
    simp [signalEvent,source,emit_,Firing.row,ground,Firing.opened,RuleInstance.map,delta,
      relabel,Selection.commit,fire]
    funext o; by_cases eq : o = 2 <;> simp [eq,tag]

theorem actual_step (s : Finset Nat) (k : EquationStore Tree) (i : Nat) (range_ : i < 3)
    (known : ground.Models (a := ()) (b := ()) () k) {out : Finset Nat} (ok : exampleStep s i = some out) :
    Fires (E := E) (.roots program) ground (source s k) (source out (k++delta i)) (fun _ => true,fun _ _ _ => true) :=
  (roots_exact ..).mpr ⟨event i,(admitted_iff s k i range_ known).mpr (by simp [ok]),actual_result s k i range_ ok⟩

theorem knowledge_after {k : EquationStore Tree} (i : Nat) (known : ground.Models (a := ()) (b := ()) () k) :
    ground.Models (a := ()) (b := ()) () (k++delta i) := by
  apply (Frames.models_append (X := ground) () _ _).mpr
  refine ⟨known,?_⟩; intro e h
  by_cases small : i < 2
  · obtain rfl : e = (token,token) := by simpa [delta,small] using h
    rfl
  · simp [delta,small] at h

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound.Model
