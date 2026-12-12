module

public import Mettapedia.Logic.Relation.TerminalPhase
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBagSteps

/-! # Unconditional phase changes are an instance, not a second calculus
When edits leave the data bag alone and never consult it, the semantics
recovers the earlier phase model exactly. The terminal-phase theorem
can use that extra structure without requiring the earlier rules to
decrease the final phase's rank. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag
open GroundBagConfluence (Bag)
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.Logic.Relation.TerminalPhase (confluent_iff)
open _root_.Relation
variable {P A : Type}

def simple (stages : List P) (changes : List (P × P))
    (rs : P → List (GroundBagConfluence.Rule A)) : List (Entry P A) :=
  (stages.flatMap fun p => (rs p).map (fun r => (⟨p,p,r⟩ : Entry P A))) ++
    changes.map (fun (p,q) => ⟨p,q,([],[])⟩)

def permission (changes : List (P × P)) (p q : P) := (p,q)∈changes

theorem simple_step (stages : List P) (covers : ∀ p, p∈stages) (changes : List (P × P))
    (rs : P → List (GroundBagConfluence.Rule A)) (s t : World P A) :
    Step (simple stages changes rs) s t ↔
      Mettapedia.Logic.Relation.TerminalPhase.Step (permission changes) (fun k => GroundBagConfluence.Step (rs k)) s t := by
  constructor
  · rcases s with ⟨p,x⟩; rcases t with ⟨q,y⟩
    rintro ⟨e,mem,left,right,z,before,after⟩
    rcases List.mem_append.mp mem with work|edit
    · obtain ⟨i,_,here⟩ := List.mem_flatMap.mp work
      obtain ⟨r,rule,rfl⟩ := List.mem_map.mp here
      change p=i at left; change q=i at right
      subst p; subst q
      exact .fire ⟨r,rule,z,before,after⟩
    · obtain ⟨⟨i,j⟩,under,rfl⟩ := List.mem_map.mp edit
      change p=i at left; change q=j at right
      subst p; subst q
      have same : x=y := (show x=z by simpa using before).trans (show y=z by simpa using after).symm
      subst y; exact .edit under
  · intro step
    cases step with
    | @edit p q x under =>
      exact ⟨⟨p,q,([],[])⟩,List.mem_append_right _ (List.mem_map.mpr ⟨(p,q),under,rfl⟩),rfl,rfl,x,by simp,by simp⟩
    | fire move =>
      obtain ⟨r,read,z,left,right⟩ := move
      exact ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,covers _,List.mem_map_of_mem read⟩),
        rfl,rfl,z,left,right⟩

theorem terminal_instance (stages : List P) (covers : ∀ p, p∈stages) (changes : List (P × P))
    (rs : P → List (GroundBagConfluence.Rule A)) (last : P)
    (reachable : ∀ p, ReflTransGen (permission changes) p last)
    (closed : ∀ p, permission changes last p → p=last) :
    Confluent (Step (simple stages changes rs)) ↔ Confluent (GroundBagConfluence.Step (rs last)) ∧
      ∀ p x y, GroundBagConfluence.Step (rs p) x y → Join (ReflTransGen (GroundBagConfluence.Step (rs last))) x y := by
  rw [funext₂ (fun s t => propext (simple_step stages covers changes rs s t))]
  exact confluent_iff reachable closed

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag
