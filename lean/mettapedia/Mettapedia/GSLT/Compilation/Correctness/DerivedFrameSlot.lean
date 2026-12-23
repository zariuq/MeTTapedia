module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePort

/-!
# Selecting and recovering one enclosing position

An event in an active slot keeps its original proof. The event carries
the new position and, at a binder, the chosen opening. Projection is
only an inverse on the admitted inputs. It does not certify an arbitrary
incoming event.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)

inductive Slot (A : Stage) where
  | arg (op : String) (left right : List Pattern)
  | element (k : CollType) (left right : List Pattern) (rest : Option String)
  | scope (p : Port A)

namespace Slot

def wrap : Slot A → Pattern → Pattern
  | .arg op left right => args op left right
  | .element k left right rest => members k left right rest
  | .scope p => p.wrap

def mark : Slot A → Selector
  | .arg _ left _ => .argument left.length
  | .element _ left _ _ => .consume left.length
  | .scope p => .port p.left.length

def frame : Slot A → Event → Event
  | .arg op left right => nest (.argument left.length) (args op left right)
  | .element k left right rest => nest (.consume left.length) (members k left right rest)
  | .scope p => p.frame

def accepts : Slot A → Event → Bool
  | .arg op left right,e =>
    (A.places.argument () op (left ++ e.before :: right) left.length).isSome
  | .element k left right rest,e =>
    (A.places.element () k (left ++ e.before :: right) rest left.length).isSome
  | .scope p,e => p.accepts e

variable (s : Slot A)

theorem boundaries (e : Event) :
    ((s.frame e).start,(s.frame e).finish) = (s.wrap e.start,s.wrap e.finish) := by
  cases s <;> rfl

theorem address (e : Event) : (s.frame e).place = s.mark :: e.place := by
  cases s <;> rfl

theorem proof (e : Event) : (s.frame e).focus.proof = e.focus.proof := by
  cases s <;> rfl

theorem checked (e : Firing A) (allowed : s.accepts e.val) : Event.program A (s.frame e.val) := by
  cases s with
  | arg op left right => exact argument e.property op left right allowed
  | element k left right rest => exact member e.property k left right rest allowed
  | scope p => exact p.checked e allowed

/-- Each slot selects a definite occurrence, including in an unordered
collection. An opening is undone with exactly its own tuple. -/
def project : Slot A → Pattern → Option Pattern
  | .arg _ left _,.apply _ xs => xs[left.length]?
  | .element _ left _ _,.collection _ xs _ => xs[left.length]?
  | .scope p,.apply _ xs => do
    let field ← xs[p.left.length]?
    let (_,b) ← binderOf field
    return openNames 0 p.names b
  | _,_ => none

theorem recover (e : Event) (ok : s.accepts e) :
    s.project (s.wrap e.start) = some e.start ∧ s.project (s.wrap e.before) = some e.before ∧
    s.project (s.wrap e.after) = some e.after ∧ s.project (s.wrap e.finish) = some e.finish := by
  cases s with
  | arg => simp [project,wrap,args]
  | element => simp [project,wrap,members]
  | scope p =>
    simp only [accepts,Port.accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨first,last⟩,shape⟩,_⟩,_⟩,before⟩,after⟩,_⟩ := ok
    rw [first,← last]
    simp [project,wrap,Port.wrap,args,p.read shape,before,after]

def peel (e : Event) : Option Event := do
  let src ← s.project e.start
  let lhs ← s.project e.before
  let rhs ← s.project e.after
  let dst ← s.project e.finish
  let inside := match s with
    | .scope _ => {e.focus with openings := e.focus.openings.tail}
    | _ => e.focus
  return ⟨src,lhs,e.place.tail,inside,rhs,dst,e.enter,e.leave⟩

theorem roundtrip (e : Event) (ok : s.accepts e) : s.peel (s.frame e) = some e := by
  obtain ⟨i,j,k,l⟩ := s.recover e ok
  cases s <;> unfold peel <;> simp only [frame,nest,Port.frame,wrap] at i j k l ⊢ <;> rw [i,j,k,l] <;> rfl

end Slot

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
