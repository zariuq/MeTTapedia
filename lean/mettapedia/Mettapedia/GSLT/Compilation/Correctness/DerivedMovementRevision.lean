module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementStreams
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementInstructions

/-!
# Revising a record while retaining every firing and its boundaries

A revision acts separately on the stored command at each position.
It may rewrite evidence. The immediate observation of all proper
firings is unchanged, as is progress. Revisions admit ordinary
composition, even at unbounded run length.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

open _root_.CategoryTheory

structure Revision (X : Object) where
  edit : Command → Command
  first : ∀ c, (edit c).first = c.first
  last : ∀ c, (edit c).last = c.last
  event : ∀ c, (edit c).event = c.event
  valid : ∀ c, c.valid X.stage → (edit c).valid X.stage

namespace Revision

variable {X : Object} (r : Revision X)

def reader : Reader X X Unit where
  term := id
  read c _ :=
    some ⟨[r.edit c.val],by
      rw [cons,nil,r.first,r.last]
      exact ⟨rfl,r.valid _ c.property,rfl⟩,
      fun h => by simp [Silent,proper,r.event,h]⟩

abbrev arrow : X ⟶ X := r.reader.view

theorem single (c : Command) (out : Word) :
    r.arrow.sends c out ↔ c.valid X.stage ∧ out = [r.edit c] := by
  constructor
  · rintro ⟨valid,_,_,step,rfl⟩
    cases step
    exact ⟨valid,rfl⟩
  rintro ⟨valid,rfl⟩
  exact ⟨valid,(),_,rfl,rfl⟩

theorem command_list (xs ys : Word) :
    r.arrow.along xs ys ↔ (∀ c ∈ xs, c.valid X.stage) ∧ ys = xs.map r.edit := by
  induction xs generalizing ys with
  | nil => simp [Map.along]
  | cons c cs ih =>
    rw [Map.along,List.forall_mem_cons,List.map_cons]
    constructor
    · rintro ⟨u,v,yes,more,rfl⟩
      obtain ⟨ok,rfl⟩ := (r.single ..).mp yes
      obtain ⟨rest,rfl⟩ := (ih _).mp more
      exact ⟨⟨ok,rest⟩,rfl⟩
    · rintro ⟨⟨ok,rest⟩,rfl⟩
      exact ⟨_,_,(r.single ..).mpr ⟨ok,rfl⟩,(ih _).mpr ⟨rest,rfl⟩,rfl⟩

theorem keeps (xs : Word) : proper (xs.map r.edit) = proper xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [proper] at ih ⊢
    rw [List.map_cons,List.filterMap_cons,r.event,ih,List.filterMap_cons]

theorem live : r.arrow.PreservesProgress := by
  rintro x y ⟨_,each⟩ active n
  obtain ⟨i,le,yes⟩ := active n
  exact ⟨i,le,by rw [((r.command_list ..).mp (each i)).2,Silent,r.keeps];exact yes⟩

def revise (x : Run X) : Run X :=
  ⟨x.state,fun i => (x.part i).map r.edit,fun i =>
    r.arrow.run (x.checked i) ((r.command_list ..).mpr ⟨(x.checked i).2,rfl⟩)⟩

theorem produces (x : Run X) : r.arrow.runs x (r.revise x) :=
  ⟨fun _ => rfl,fun i => (r.command_list ..).mpr ⟨(x.checked i).2,rfl⟩⟩

theorem unique (x y : Run X) :
    r.arrow.runs x y ↔ r.revise x = y := by
  constructor
  · intro step
    have same : x.state = y.state := funext fun i => (step.1 i).symm
    have parts : (fun i => (x.part i).map r.edit) = y.part :=
      funext fun i => ((r.command_list ..).mp (step.2 i)).2.symm
    cases y
    cases same
    cases parts
    rfl
  · rintro rfl
    exact r.produces _

def update (t : Stream X) : Stream X :=
  ⟨r.revise t.val,r.live _ _ (r.produces _) t.property⟩

def path (p : Path X.stage) : Path X.stage :=
  ⟨p.start,p.finish,p.steps.map r.edit,r.arrow.run p.checked
    ((r.command_list ..).mpr ⟨p.checked.2,rfl⟩)⟩

theorem path_iff (p q : Path X.stage) : r.arrow.carries p q ↔ r.path p = q := by
  constructor
  · rintro ⟨l,m,h⟩
    exact Path.ext l.symm m.symm ((r.command_list ..).mp h).2.symm
  rintro rfl
  exact ⟨rfl,rfl,(r.command_list ..).mpr ⟨p.checked.2,rfl⟩⟩

theorem square (t : Stream X) (i n : ℕ) :
    r.path (t.val.take i n) = (r.update t).val.take i n :=
  (r.path_iff ..).mp (r.arrow.piece (r.produces _) i n)

end Revision

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
