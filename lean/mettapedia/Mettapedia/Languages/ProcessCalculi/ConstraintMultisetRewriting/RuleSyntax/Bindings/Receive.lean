module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Program
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages

/-!
# One program for receiving, computing and installing arbitrary private worlds

The site contains no world, path or policy proof. These are bound during
execution. The old ground presentation is used only to compare semantics.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings

open Worlds.Packages
open Interface (Frames Execution)
open MeTTaCalculus.OccurrenceCommits (Enabled fire)

inductive WorldOp (Slot W Evidence : Type) : Type → Type → Type 1
  | fetch : WorldOp Slot W Evidence Slot W
  | run : WorldOp Slot W Evidence W Evidence
  | output : WorldOp Slot W Evidence Evidence W

/-- Input is a pair of source and destination addresses. The result
keeps the proof with the value, including when several paths agree. -/
def receive {Slot W Evidence : Type} :
    Body (WorldOp Slot W Evidence) (Slot × Slot) (Evidence × W) :=
  .bind .fetch (.fst .here) <|
  .bind .run (.snd .here) <|
  .bind .output (.snd .here) <|
  .ret (.pair (.snd (.fst .here)) (.snd .here))

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {X : Frames Tm Hom} {W I : Type} [DecidableEq I] {F : W → Type}
  {A : Execution X I W F} {permit : Policy.{0,0,0,0,0,0,0} X A} {Slot : Type} [DecidableEq Slot]

namespace Receive

abbrev Outer (Tm : Obj → Type) (W Slot : Type) := State (Term Tm W) Slot

def readAt (s : Outer Tm W Slot) (mode : Access) :
    Meaning (WorldOp Slot W (Trial A permit)) := fun op =>
  match op with
  | .fetch => fun i w => i ∈ s.present ∧ s.label i = .inr w
  | .run => fun w h => h.mode = mode ∧ h.before = w
  | .output => fun h w => h.after = w

variable (s : Outer Tm W Slot) (mode : Access) (i j : Slot) (h : Trial A permit) (w : W)

omit [DecidableEq Slot] in
theorem binds :
    receive.Yields (readAt s mode) (i,j) (h,w) ↔
      i ∈ s.present ∧ s.label i = .inr h.before ∧ h.mode = mode ∧ h.after = w := by
  simp [receive, Body.Yields, Expr.get, readAt, and_assoc, and_left_comm, and_comm]

/-- Admission is evaluated at the publication state. -/
def Ready : Prop :=
  (extend X W).Solvable s.knowledge ∧
  receive.Yields (readAt s mode) (i,j) (h,w) ∧ (mode = .move → j ∉ s.present)

theorem ready_iff :
    Ready s mode i j h w ↔
      h.mode = mode ∧ h.after = w ∧ (offer s.frame h i j).Admits (extend X W) s := by
  rw [Ready, binds, Worlds.Packages.admits_iff]
  constructor
  · rintro ⟨sol,⟨live,val,m,out⟩,fresh⟩
    exact ⟨m,out,sol,val,live, m.symm ▸ fresh⟩
  · rintro ⟨m,out,sol,val,live,fresh⟩
    exact ⟨sol,⟨live,val,m,out⟩, m ▸ fresh⟩

/-- Use the variable returned by the last premise in the outer product. -/
def install : Outer Tm W Slot :=
  ⟨s.frame, s.knowledge ++ [(.inr h.before,s.label i)],
   fire s.present ((plan mode i j).commit (T := Unit)),
   match mode with
   | .inspect => s.label
   | .move => fun k => if k = j then .inr w else s.label k⟩

theorem install_eq (ok : Ready s mode i j h w) :
    install s mode i j h w = commit s h i j := by
  obtain ⟨rfl,rfl,_⟩ := (ready_iff ..).mp ok
  have lab : (offer s.frame h i j).row (extend X W) s = s.label := by
    funext k
    exact Frames.act_id _ _
  unfold commit Firing.result
  rw [info,lab]
  cases h with
  | mk m a b t allowed =>
    cases m <;> rfl

/-- Candidates carry data rather than program locations. -/
structure Attempt (A : Execution X I W F) (permit : Policy X A) (Slot : Type) where
  src : Slot
  dst : Slot
  evidence : Trial A permit
  value : W

def execution (A : Execution X I W F) (permit : Policy X A) (Slot : Type)
    [DecidableEq Slot] (m : Access) :
    Execution (extend X W) Slot (Outer Tm W Slot) (fun _ => Attempt A permit Slot) where
  frame x := x.frame
  knowledge x := x.knowledge
  present x := x.present
  select p := plan m p.src p.dst
  allows {x} p := Ready x m p.src p.dst p.evidence p.value
  enabled p ok := by
    obtain ⟨eq,_,yes⟩ := (ready_iff ..).mp ok
    rw [← eq]
    exact yes.2.1
  result {x} p _ := install x m p.src p.dst p.evidence p.value
  effect _ _ := rfl
  along {x} _ _ := X.id x.frame

theorem moves_iff (t : Outer Tm W Slot) :
    (execution A permit Slot mode).Moves s t ↔
      ∃ (p : Trial A permit) (src dst : Slot), p.mode = mode ∧
        (offer s.frame p src dst).Admits (extend X W) s ∧ commit s p src dst = t := by
  constructor
  · rintro ⟨⟨src,dst,p,v⟩,ok,rfl⟩
    obtain ⟨eq,_,yes⟩ := (ready_iff ..).mp ok
    exact ⟨p,src,dst,eq,yes,(install_eq _ _ _ _ _ _ ok).symm⟩
  · rintro ⟨p,src,dst,eq,ok,rfl⟩
    have r := (ready_iff s mode src dst p p.after).mpr ⟨eq,rfl,ok⟩
    exact ⟨⟨src,dst,p,p.after⟩,r,install_eq _ _ _ _ _ _ r⟩

end Receive
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
