module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralFiringProjection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrencewiseRuns

/-! # What confluence means for actual addressed runs
Any finite set of live root occurrences, unrestricted writes, a fixed
replacement map and a finite ground program. The streams of matching
equations are carried through every firing. The branches must rejoin on
each occurrence, not merely on the set of values or on a common count.
Their ordered logs need not be identical. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralRunConfluence
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions Publication RuleDomains ClosedValues Relation
open AddressedCriticalPairs (Map)
variable {O : Type} [DecidableEq O]
abbrev World (O : Type) := (O → Tree) × EquationStore Tree
def snap (d : Finset O) (w : World O) : State T O := ⟨(),w.2,d,w.1⟩
def Good (k : EquationStore Tree) := ground.Models (a := ()) (b := ()) () k
def FiresHere (d : Finset O) (mu : Map) (rs : List AddressedCriticalPairs.Rule) (v w : World O) :=
  Fires (E := CollectionPublication.E) (.parts (replacementMap mu) (LiteralFiringProjection.program rs))
    ground (snap d v) (snap d w) (fun _ => true)

theorem one {d : Finset O} {mu : Map} {rs : List AddressedCriticalPairs.Rule} {s t : O → Tree}
    {k k' : EquationStore Tree} (ok : Good k) :
    FiresHere d mu rs (s,k) (t,k') ↔ ∃ o ∈ d, ∃ p r v, (p,r,v) ∈ AddressedCriticalPairs.choices mu rs (s o) ∧
      t = Function.update s o v ∧ k' = k ++ [(r.1,r.1)] := by
  let src : Store O := ⟨d,s⟩
  have law := LiteralFiringProjection.exact_firing src k mu rs (fun _ => true) (snap d (t,k')) ok
  constructor
  · intro step
    obtain ⟨o,p,r,v,live,hit,_,eq⟩ := law.mp step
    refine ⟨o,live,p,r,v,hit,?_,?_⟩
    · change (snap d (t,k')).label = _; rw [eq]
    · change (snap d (t,k')).knowledge = _; rw [eq]
  · rintro ⟨o,live,p,r,v,hit,rfl,rfl⟩
    exact law.mpr ⟨o,p,r,v,live,hit,rfl,rfl⟩

private theorem extend {k : EquationStore Tree} (ok : Good k) (t : Tree) : Good (k++[(t,t)]) :=
  (Interface.Frames.models_append (X := ground) () _ _).mpr ⟨ok,fun e hm => by
    obtain rfl := List.mem_singleton.mp hm; rfl⟩

abbrev DataStep (d : Finset O) (mu : Map) (rs : List AddressedCriticalPairs.Rule) :=
  OccurrencewiseRuns.Step d (AddressedCriticalPairs.Step mu rs)

theorem project {d : Finset O} {mu : Map} {rs : List AddressedCriticalPairs.Rule} {start final : World O}
    (ok : Good start.2) (h : ReflTransGen (FiresHere d mu rs) start final) :
    ReflTransGen (DataStep d mu rs) start.1 final.1 ∧ Good final.2 := by
  induction h with
  | refl => exact ⟨.refl,ok⟩
  | tail _ step ih =>
    obtain ⟨o,live,p,r,v,hit,teq,keq⟩ := (one ih.2).mp step
    exact ⟨ih.1.tail ⟨o,live,v,(AddressedCriticalPairs.next_exact ..).mp (List.mem_map.mpr ⟨(p,r,v),hit,rfl⟩),teq⟩,
      keq ▸ extend ih.2 r.1⟩

theorem lift {d : Finset O} {mu : Map} {rs : List AddressedCriticalPairs.Rule} {s t : O → Tree}
    (k : EquationStore Tree) (ok : Good k) (h : ReflTransGen (DataStep d mu rs) s t) :
    ∃ k', ReflTransGen (FiresHere d mu rs) (s,k) (t,k') ∧ Good k' := by
  induction h with
  | refl => exact ⟨k,.refl,ok⟩
  | tail _ step ih =>
    obtain ⟨mid,steps,valid⟩ := ih
    obtain ⟨o,live,v,local_,rfl⟩ := step
    obtain ⟨⟨p,r,z⟩,hit,rfl⟩ := List.mem_map.mp ((AddressedCriticalPairs.next_exact ..).mpr local_)
    exact ⟨_,steps.tail ((one valid).mpr ⟨o,live,p,r,z,hit,rfl,rfl⟩),extend valid r.1⟩

def DataConfluent (d : Finset O) (mu : Map) (rs : List AddressedCriticalPairs.Rule) : Prop :=
  ∀ start a b : World O, Good start.2 → ReflTransGen (FiresHere d mu rs) start a → ReflTransGen (FiresHere d mu rs) start b →
    ∃ end_ : O → Tree, ∃ l r : EquationStore Tree, ReflTransGen (FiresHere d mu rs) a (end_,l) ∧ ReflTransGen (FiresHere d mu rs) b (end_,r)

theorem projection_exact (d : Finset O) (mu : Map) (rs : List AddressedCriticalPairs.Rule) :
    DataConfluent d mu rs ↔ Mettapedia.Logic.Relation.Confluent (DataStep d mu rs) := by
  constructor
  · intro agree s x y l r
    have empty : Good [] := by intro pair mem; cases mem
    obtain ⟨kx,lx,vx⟩ := lift [] empty l
    obtain ⟨ky,ly,vy⟩ := lift [] empty r
    obtain ⟨z,_,_,xz,yz⟩ := agree _ _ _ empty lx ly
    exact ⟨z,(project vx xz).1,(project vy yz).1⟩
  · intro agree start a b ok l r
    obtain ⟨lx,vx⟩ := project ok l
    obtain ⟨ly,vy⟩ := project ok r
    obtain ⟨z,xz,yz⟩ := agree _ _ _ lx ly
    obtain ⟨k,l',_⟩ := lift _ vx xz
    obtain ⟨j,r',_⟩ := lift _ vy yz
    exact ⟨z,k,j,l',r'⟩

theorem check_exact (d : Finset O) (live : d.Nonempty) (mu : Map) (w : AddressedConfluenceCheck.Weights)
    (rs : List AddressedCriticalPairs.Rule) :
    AddressedConfluenceCheck.diagnose mu w rs = .confluent ↔
      AddressedConfluenceCheck.ranked w rs = true ∧ DataConfluent d mu rs := by
  rw [projection_exact,OccurrencewiseRuns.confluent_iff _ _ live,AddressedConfluenceCheck.confluent_exact]

theorem empty_space (mu : Map) (rs : List AddressedCriticalPairs.Rule) : DataConfluent (∅ : Finset O) mu rs := by
  rw [projection_exact]
  intro s l r left right
  have le := (OccurrencewiseRuns.project _ _ left).2
  have ri := (OccurrencewiseRuns.project _ _ right).2
  have eq : l = r := funext (fun i => (le i (by simp)).symm.trans (ri i (by simp)))
  exact ⟨r,eq ▸ .refl,.refl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralRunConfluence
