import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringInterchange

/-! # Two real firings whose jointly accumulated constraints have no solution
Both rules read the same open occurrence, never consume or make an atom,
and have a ground tell. Separately either color can be chosen. The frame
action fixes literal payloads, so both colors cannot be chosen together. -/
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange.JointControl
open Interface Publication RulePositions
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
abbrev T := @Values Unit

structure Assignment where
  act : Tree → Tree
  literals : ∀ bs, act (.leaf bs) = .leaf bs

def frames : Frames T (fun _ _ => Assignment) where
  E := Eq
  equivalence _ := ⟨Eq.refl,@Eq.symm _,@Eq.trans _⟩
  act f := f.act
  id _ := ⟨id,fun _ => rfl⟩
  comp f g := ⟨f.act ∘ g.act,fun n => by simp [f.literals,g.literals]⟩
  act_id _ := rfl
  act_comp _ _ _ := rfl
  preserves := by intro a b f x y eq; exact congrArg f.act eq

private def x : Tree := .node [] []
private def lit (b : Bool) : Tree := .leaf [b]
private def assign (b : Bool) : Assignment :=
  ⟨fun | .node _ _ => lit b | .leaf n => .leaf n,fun _ => rfl⟩

private def rule (b : Bool) : Rule T :=
  ⟨(),⟨[],[lit b],[(lit b,lit b)],[],[]⟩,[]⟩
private def clause (b : Bool) : Clause Unit := {core := rule b,outputs := []}
private def rs : Rules Unit := {clauses := Set.range clause}
private def source : Store Nat := ⟨{0},fun _ => x⟩
private def event (b : Bool) : Event frames rs Nat () :=
  ⟨rule b,⟨clause b,⟨b,rfl⟩,[],rfl⟩,PUnit.unit,frames.id (),⟨[],[.site (0,[])],[]⟩,[]⟩

private def prepared (b : Bool) : Prepared frames rs Nat () where
  event := event b
  clause := clause b
  captures := []
  edits := []
  member := ⟨b,rfl⟩
  specialized := rfl
  literals := by simp
  placement := rfl
  plan := rfl

private theorem delta (b : Bool) :
    contribution frames top source (event b) = [(lit b,x),(lit b,lit b)] := rfl

private theorem ready (b : Bool) : Ready frames top [] source (prepared b) := by
  refine ⟨⟨by simp [prepared,clause],.nil⟩,?_⟩
  apply (admits_iff (X := frames) (s := entered top () [] source) (event b)).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro obj g h
    refine ⟨g,fun _ _ => rfl,?_⟩
    intro t ht
    have only : t = lit b := by simpa [event,rule,Rule.terms] using ht
    subst t; exact (g.literals [b]).trans (h.literals [b]).symm
  · decide +revert +kernel
  · rw [← RootCommit.validate_iff]; rfl
  · rw [information_eq,delta]
    exact ⟨(),assign b,fun e hm => by simp at hm; rcases hm with rfl|rfl <;> rfl⟩
  · intro ch mem; cases mem
  · intro q mem; cases mem

theorem separately_fire (b : Bool) :
    Fires (E := Extensions.identity.{0,0,0,0} frames) (.parts top rs) frames (state () [] source)
      (state () (contribution frames top source (event b)) source) (fun _ => true) :=
  fires_of_ready frames top [] source source (prepared b) (fun _ => true) (ready b) .nil

theorem no_joint_model :
    ¬ frames.Solvable (a := ()) (contribution frames top source (event true) ++
      contribution frames top source (event false)) := by
  rintro ⟨_,σ,solves⟩
  rw [delta,delta] at solves
  have one : σ.act (lit true) = σ.act x := solves _ (.head _)
  have two : σ.act (lit false) = σ.act x := solves _ (.tail _ (.tail _ (.head _)))
  have eq := (σ.literals [true]).symm.trans (one.trans (two.symm.trans (σ.literals [false])))
  cases eq

theorem residual_refused (b : Bool) :
    ¬ Ready frames top (contribution frames top source (event b)) source (prepared (!b)) := by
  intro allowed
  have sol := allowed.2.2.2.1
  rw [information_eq] at sol
  cases b with
  | true => exact no_joint_model sol
  | false =>
    obtain ⟨c,σ,h⟩ := sol
    exact no_joint_model ⟨c,σ,fun e mem => h e (List.perm_append_comm.mem_iff.mp mem)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange.JointControl
