module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundDomain

/-! # A real Transform rule selecting parts and a different root
The two equal children occupy different ports. Count and collect see both,
and one firing can replace them differently while reading another occurrence.
There is no intermediate visible update. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Controls
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Interface RulePositions Publication

abbrev T := @Values Unit
abbrev H := fun (_ _ : Unit) => Unit
abbrev ground := ClosedValues.ground
abbrev E := Extensions.identity.{0,0,0} ground
def seed : Tree := .leaf []
def blue : Tree := .leaf [true]
def red : Tree := .leaf [false]
def marker : Tree := .leaf [true,true]
def pair (x y : Tree) : Tree := .node [] [x,y]
def start : State T Nat := ⟨(),[],{0,1},fun o => if o = 0 then pair seed seed else marker⟩
def left : Slot Nat := .site (0,[0])
def right : Slot Nat := .site (0,[1])
def mark : Slot Nat := .site (1,[])
def change : Rule T := ⟨(),⟨[seed,seed],[marker],[],[.count seed 2],[blue,red]⟩,[seed]⟩
def places : List Placement := [.atTake 0,.atTake 1]
def clause : Clause Unit := {core := change, outputs := places}
def declared : Rules Unit := {clauses := {clause}}
def prog : Program T := rulesOf declared
def f : Firing (Slot Nat) E prog () :=
  ⟨change,⟨⟨(clause,[]),rfl⟩,rfl⟩,PUnit.unit,(),⟨[left,right],[mark],[.output (0,[0]),.output (0,[1])]⟩,[{left,right}]⟩

abbrev v := expose anywhere start

private theorem domain : v.present = {Slot.site (0,[]),left,right,mark} := by
  decide +kernel

theorem hits : matchesAt (b := ()) ground () v.label v.present seed = {left,right} := by
  ext a
  rw [mem_matchesAt,domain]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl|rfl|rfl|rfl),h⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
  · rintro (rfl|rfl) <;> simp [ground,ClosedValues.ground,v,expose,start,left,right,seed,anywhere,probe,pair]

private theorem fresh : f.Fresh ground v := by
  intro b g h; exact ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩

private theorem information : f.information ground v = [(seed,seed),(seed,seed),(marker,marker)] := rfl

theorem admitted : f.Admits ground v := by
  apply (admits_iff (X := ground) (s := v) f).mpr
  refine ⟨fresh,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · rw [← RootCommit.validate_iff]; rw [domain]; decide +kernel
  · rw [information]
    refine ⟨(),(),?_⟩
    intro e mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> rfl
  · intro c mem b σ _
    change c ∈ [Check.count seed 2] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases b; cases σ
    change (matchesAt (b := ()) ground () v.label v.present seed).card = 2
    rw [hits]; decide +kernel
  · intro q mem b σ _
    change q ∈ [(seed,({left,right} : Finset _))] at mem
    obtain rfl := List.mem_singleton.mp mem
    cases b; cases σ; exact hits

private theorem goes : stableSelection ground start anywhere f := by
  intro o p mem
  change Slot.site (o,p) ∈ [left,right,mark] at mem
  simp [left,right,mark] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem two_ports_one_firing :
    ∃ out, Fires (E := E) (.parts anywhere declared) ground start out (fun _ => true) ∧
      out.present = start.present ∧ out.label 0 = pair blue red ∧ out.label 1 = marker := by
  let edits : List (Write Nat) := [.put (0,[0]) blue,.put (0,[1]) red]
  have plan : writes? f.selection (f.opened ground).produce = some edits := rfl
  let old : Store Nat := ⟨start.present,start.label⟩
  let changed := Function.update (Function.update old.label 0 (pair blue seed)) 0 (pair blue red)
  let result : Store Nat := ⟨old.live,changed⟩
  have ran : stage (fun _ => true) old edits = some result := by rfl
  exact ⟨_,⟨f,clause,[],edits,result,rfl,rfl,⟨by simp [clause],.nil⟩,by simp,rfl,
    admitted,goes,plan,ran,rfl⟩,rfl,rfl,rfl⟩

theorem top_miss_deep_hit :
    matchesAt (b := ()) ground () (expose top start).label (visible top start) seed = ∅ ∧
      matchesAt (b := ()) ground () v.label v.present seed ≠ ∅ := by
  constructor
  · rw [top_matches]
    have empty : matchesAt (b := ()) ground () start.label start.present seed = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro o h
      obtain ⟨live,eq⟩ := (mem_matchesAt ..).mp h
      change o ∈ ({0,1} : Finset Nat) at live
      simp only [Finset.mem_insert,Finset.mem_singleton] at live
      rcases live with rfl|rfl <;> cases eq
    simp [empty]
  · rw [hits]; simp

/-- Two fresh makes cannot overwrite intersecting paths, and an interior take
without a paired replacement cannot amputate a constructor argument. -/
theorem invalid_shapes :
    writes? (O := Nat) ⟨[left],[],[]⟩ [] = none ∧
    writes? (O := Nat) ⟨[.site (0,[]),left],[],[.output (0,[]),.output (0,[0])]⟩
      [seed,blue] = none := ⟨rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Controls
