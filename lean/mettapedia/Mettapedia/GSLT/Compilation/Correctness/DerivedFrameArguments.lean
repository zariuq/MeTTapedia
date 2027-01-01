module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentExecution
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredExpansion
public import Mettapedia.GSLT.Compilation.Correctness.ConversionNames
public import Mettapedia.GSLT.Control.SelectedOpening

/-!
# Moving an entire checked event into a larger term

For arguments and consumed collection members, pre- and post-conversion
transport at the very same level by congruence. The new address records
the chosen occurrence. No guess about an occurrence is made from the
output term.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames closeNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector)
open EquationClosure (level)

abbrev conversion (A : Stage) (n : ℕ) :=
  level .schematic A.provider A.definition n

theorem fill (A : Stage) (context : OneHoleContext) (n : ℕ) {x y : Pattern}
    (h : (conversion A n).r x y) :
    (conversion A n).r (context.fill x) (context.fill y) := by
  cases n with
  | zero => exact congrArg context.fill h
  | succ n => exact Expansion.under A.provider A.definition _ context h

def nest (place : Selector) (wrap : Pattern → Pattern) (e : Event) : Event :=
  ⟨wrap e.start,wrap e.before,place :: e.place,e.focus,
    wrap e.after,wrap e.finish,e.enter,e.leave⟩

def args (op : String) (left right : List Pattern) (x : Pattern) :=
  Pattern.apply op (left ++ x :: right)

def members (k : CollType) (left right : List Pattern) (rest : Option String)
    (x : Pattern) := Pattern.collection k (left ++ x :: right) rest

theorem argument {e : Event} (step : Event.program A e) (op : String)
    (left right : List Pattern)
    (ready : (A.places.argument () op (left ++ e.before :: right) left.length).isSome) :
    Event.program A (nest (.argument left.length) (args op left right) e) := by
  obtain ⟨pre,selected,post⟩ := (Event.check_iff ..).mp step
  let c := OneHoleContext.apply op left .hole right
  refine (Event.check_iff ..).mpr ⟨fill A c e.enter pre,?_,fill A c e.leave post⟩
  obtain ⟨⟨⟩,atSlot⟩ := Option.isSome_iff_exists.mp ready
  have move := Selected.argument atSlot
    (by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl) selected
  rw [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at move
  exact move

theorem member {e : Event} (step : Event.program A e) (k : CollType)
    (left right : List Pattern) (rest : Option String)
    (ready : (A.places.element () k (left ++ e.before :: right) rest left.length).isSome) :
    Event.program A (nest (.consume left.length) (members k left right rest) e) := by
  obtain ⟨pre,selected,post⟩ := (Event.check_iff ..).mp step
  let c := OneHoleContext.collection k left .hole right rest
  refine (Event.check_iff ..).mpr ⟨fill A c e.enter pre,?_,fill A c e.leave post⟩
  obtain ⟨⟨⟩,atSlot⟩ := Option.isSome_iff_exists.mp ready
  have move := Selected.consume atSlot
    (by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl) selected
  rw [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at move
  exact move

theorem compatible (l : LanguageDef.Source) : (ContextualReduction.compatible l).Equivariant :=
  ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
