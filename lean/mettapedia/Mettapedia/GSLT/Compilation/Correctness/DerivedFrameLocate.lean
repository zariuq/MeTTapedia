module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameLineage

/-!
# Following the actual selected source path

Read the surrounding term at exactly the selected ordinary arguments,
consumed members and binder bodies. Crossing a port uses the recorded
opening tuple. The source must reassemble with the same proof at the
same location. Group cuts and retaining steps require other operations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Origin

open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector)
open Prefixes (eventEq)

variable (guide : Stage.Guide A)

def locate : Position → List (List String) → Pattern → Option (Context A)
  | [],[],_ => some []
  | i::ps,ns,.apply op xs => do
    let x ← xs[i]?
    match ps,ns,binderOf x with
    | 0::rest,keys::other,some (_,body) =>
      let inside ← locate rest other (openNames 0 keys body)
      return .scope ⟨guide,op,xs.take i,xs.drop (i+1),x,keys⟩ :: inside
    | path,keys,_ =>
      let inside ← locate path keys x
      return .arg op (xs.take i) (xs.drop (i+1)) :: inside
  | i::ps,ns,.collection k xs re => do
    let x ← xs[i]?
    let inside ← locate ps ns x
    return .element k (xs.take i) (xs.drop (i+1)) re :: inside
  | _,_,_ => none
termination_by p _ _ => p.length

theorem located {p : Position} {ns : List (List String)} {x : Pattern} {ss : Context A}
    (found : locate guide p ns x = some ss) :
    address ss = p ∧ openings ss = ns := by
  cases p with
  | nil =>
    cases ns <;> simp only [locate,Option.some.injEq,reduceCtorEq] at found
    subst ss
    exact ⟨rfl,rfl⟩
  | cons i ps =>
    cases x with
    | apply op xs =>
      rw [locate] at found
      obtain ⟨y,hit,rest⟩ := Option.bind_eq_some_iff.mp found
      have length := List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hit).1)
      split at rest
      · obtain ⟨ts,got,eq⟩ := Option.bind_eq_some_iff.mp rest
        obtain rfl := Option.some.inj eq
        obtain ⟨a,n⟩ := located got
        simp only [address,openings] at a n
        simp [address,openings,names,track,a,n,length]
      · obtain ⟨ts,got,eq⟩ := Option.bind_eq_some_iff.mp rest
        obtain rfl := Option.some.inj eq
        obtain ⟨a,n⟩ := located got
        simp only [address,openings] at a n
        simp [address,openings,names,track,a,n,length]
    | collection k xs re =>
      rw [locate] at found
      obtain ⟨y,hit,rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨ts,got,eq⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj eq
      have length := List.length_take_of_le (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hit).1)
      obtain ⟨a,n⟩ := located got
      simp only [address,openings] at a n
      simp [address,openings,names,track,a,n,length]
    | _ => simp [locate] at found
termination_by p.length

theorem selected_rule {F : FrameSet} {D : Type*} {R : Pattern → D → Pattern → Prop}
    {x y : Pattern} {p} {v : Focus D} (hit : Selected F R x p y v) :
    R v.first v.proof v.last := by
  induction hit <;> assumption

def focus (e : Event) := root e.focus.first e.focus.proof e.focus.last

def inner (e : Firing A) : Firing A :=
  ⟨focus e.val,(Event.check_iff ..).mpr
    ⟨rfl,.root (selected_rule ((Event.check_iff ..).mp e.property).2.1),rfl⟩⟩

def indices : Selector → Position
  | .argument i | .consume i => [i]
  | .port i => [i,0]
  | _ => []

local instance : DecidableEq Event := eventEq

/-- Only the source and its selected opening determine the marked
position. Reassembly excludes a different selection on equal terms. -/
def source (e : Event) : Option (Context A) :=
  (locate guide (e.place.flatMap indices) e.focus.openings e.before).filter fun ss =>
    accepts ss (focus e) && decide (frame ss (focus e) = core e)

theorem precise (e : Event) (ss : Context A) :
    source guide e = some ss ↔
      locate guide (e.place.flatMap indices) e.focus.openings e.before = some ss ∧
      accepts ss (focus e) ∧ frame ss (focus e) = core e := by
  simp [source,Option.filter_eq_some_iff]

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
