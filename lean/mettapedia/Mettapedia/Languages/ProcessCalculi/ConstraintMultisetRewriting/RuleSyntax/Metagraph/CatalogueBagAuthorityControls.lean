module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBagCounted

/-! # Conditions on a code edit are read at the reached world
Executable controls separate source phases, positive authority, and
changing negative guards. The catalogue itself is observable, even
when two final worlds contain the same data. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Controls
open GroundBagConfluence (Bag)
open Mettapedia.Logic.Relation (Confluent IsNormal)
open _root_.Relation
def data_ (a : Nat) : Bag Nat := [a]
def price (a : Nat) := 4-a
def phaseRank (b : Bool) : Nat := if b then 0 else 1

def separate : List (Entry Bool Nat) :=
  [⟨false,false,([0],[1])⟩,⟨true,true,([0],[2])⟩]

/-- A proof representation with *two* selected catalogues would invent
a nonjoinable fork on data atom 0. No valid source world has both rules. -/
theorem incompatible_catalogues_are_not_a_fork :
    check phaseRank price separate=true ∧
      GroundBagConfluence.checkBy (Sum.elim phaseRank price) (separate.map toRule)=false := by
  decide +kernel

def spend : Positive.Entry Bool Nat := ⟨false,false,⟨[0],[],[],[1]⟩⟩
def after : Positive.Entry Bool Nat := ⟨true,true,⟨[0],[],[],[1]⟩⟩
def install (auth : Nat) : Positive.Entry Bool Nat :=
  ⟨false,true,⟨[],[auth],[],[]⟩⟩
def unrepair := [spend,install 0,after]
def repair_ := unrepair++[install 1]

/-- The selected catalogue can get stuck on the old version although
its data equals the new version's data. Providing a valid grant for
the spent case repairs the conflict. -/
theorem linear_authority :
    decreases phaseRank price (unrepair.map Positive.compile)=true ∧
      Positive.checked phaseRank price unrepair=false ∧
      Confluent (Positive.Step repair_) := by
  exact ⟨by decide +kernel,by decide +kernel,
    ((Positive.confirmed phaseRank price repair_).mp (by decide +kernel)).2⟩

def enough : Positive.Entry Bool Nat := ⟨false,true,⟨[],[0],[0,0],[1]⟩⟩

/-- This edit both updates the selected code and publishes an atom.
A single authorization occurrence does not meet the two-copy threshold.
The two authorizations remain in the reached bag. -/
theorem counted_grant :
    Positive.Step [enough] (false,([0,0] : Bag Nat)) (true,([1,0,0] : Bag Nat)) ∧
      ¬∃ t, Positive.Step [enough] (false,data_ 0) t := by
  constructor
  · refine ⟨enough,List.mem_cons_self ..,rfl,rfl,([0,0]:Bag Nat),?_,?_,?_,?_⟩ <;> decide
  · rintro ⟨t,e,mem,_,_,ready⟩
    obtain rfl : e=enough := List.mem_singleton.mp mem
    obtain ⟨_,_,_,_,need⟩ := ready
    exact (by decide : ¬ (([0,0] : Bag Nat) ≤ data_ 0)) need

def noLock : Counted.Entry Bool Nat :=
  ⟨false,true,⟨⟨[],[],[],[]⟩,.exactly 1 0⟩⟩
def spendLock (p : Bool) : Counted.Entry Bool Nat :=
  ⟨p,p,⟨⟨[0],[],[],[1]⟩,.yes⟩⟩
def lockProgram := [spendLock false,noLock,spendLock true]
def unlocked : World Bool Nat := (false,data_ 0)
def oldLocked : World Bool Nat := (false,data_ 1)
def newLocked : World Bool Nat := (true,data_ 1)

theorem fresh_absence :
    Counted.Step lockProgram unlocked (true,data_ 0) ∧
      ¬ Counted.Step lockProgram oldLocked newLocked := by
  constructor
  · refine ⟨noLock,by simp [lockProgram],rfl,rfl,by decide,data_ 0,?_,?_,?_,?_⟩ <;> decide
  · rintro ⟨e,mem,left,right,ok,_⟩
    rcases (show e=spendLock false ∨ e=noLock ∨ e=spendLock true by simpa [lockProgram] using mem) with h|h|h
    · subst e; exact Bool.noConfusion right
    · subst e; exact Bool.noConfusion ok
    · subst e; exact Bool.noConfusion left

theorem absent_gate_has_two_normal_worlds :
    let go := Counted.Step lockProgram
    ∃ x y, x≠y ∧ x.2=y.2 ∧ ReflTransGen go unlocked x ∧ IsNormal go x ∧
      ReflTransGen go unlocked y ∧ IsNormal go y := by
  have observed : Counted.diagnose phaseRank price lockProgram unlocked =
    .disagree (Counted.packWorld oldLocked) (Counted.packWorld newLocked) := by decide +kernel
  obtain ⟨x,y,hx,hy,ne,l,ln,r,rn⟩ := Counted.different_normals observed
  have eqX : x=oldLocked := (Counted.embedding lockProgram).injective hx
  have eqY : y=newLocked := (Counted.embedding lockProgram).injective hy
  exact ⟨x,y,ne,by rw [eqX,eqY]; rfl,l,ln,r,rn⟩

def fireWhile (a b : Nat) (g : StableCountGuards.Guard Nat := .yes) : Counted.Entry Bool Nat :=
  ⟨false,false,⟨⟨[a],[],[],[b]⟩,g⟩⟩
def forkWithInhibitor :=
  [fireWhile 0 1, fireWhile 0 2, fireWhile 1 3 (.exactly 4 0), fireWhile 2 3]

/-- A join at the minimum input does not lift through arbitrary surplus
when a guard can see that surplus. The extra atom 4 is never consumed
or produced; it prevents only one joining arm. -/
theorem remainder_can_disable_a_join :
    Counted.diagnose phaseRank price forkWithInhibitor (false,data_ 0) =
      .unique (Counted.packWorld (false,data_ 3)) ∧
    Counted.diagnose phaseRank price forkWithInhibitor (false,([0,4] : Bag Nat)) =
      .disagree (Counted.packWorld (false,([1,4] : Bag Nat))) (Counted.packWorld (false,([3,4] : Bag Nat))) := by
  decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Controls
