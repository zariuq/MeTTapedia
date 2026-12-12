module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPayload
public import Mettapedia.GSLT.Control.LocalStrategyCursor

/-! # A source field selection on the public Transform store

Each site identifies an authored constructor row and the named parameter
resolved by the compiler. Ordinary arguments and the bodies of single binders
share the same argument-vector operation. Source display labels survive a
source refill and are erased at the physical object boundary.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Sites
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Control.LocalStrategy (Item Word Place namedSlot)
open Control.AuthoredEvaluation.Named (parameters)
open PortRules (str object cells frame cons state Licensed Operates)
open Payload (publicObject)
open Publication (form)

inductive Wrapper where
  | argument
  | binder (display : Option String)
  deriving DecidableEq

def Wrapper.put : Wrapper → Pattern → Pattern
  | .argument,v => v
  | .binder d,v => .lambda d v

def Wrapper.fits : Wrapper → TermParam → Bool
  | .argument,.simple .. | .binder _,.abstractionNamed .. => true
  | _,_ => false

structure Address (p : Program) where
  ordinal : Nat
  grammar : GrammarRule
  registered : p.presentation.terms[ordinal]? = some grammar
  slot : Fin grammar.params.length
  parametersAt : parameters p.presentation grammar.label = .ok grammar.params
  byName : namedSlot grammar.params (grammar.params.get slot).bodyName = some slot

structure Site (p : Program) extends Address p where
  arguments : List Pattern
  arity : arguments.length = grammar.params.length
  wrapper : Wrapper
  supported : wrapper.fits (grammar.params.get slot) = true
  child : Pattern
  selected : arguments[slot.val]? = some (wrapper.put child)

variable {p : Program}

def Site.parent (s : Site p) := Pattern.apply s.grammar.label s.arguments
def Site.key (s : Site p) := (s.grammar.params.get s.slot).bodyName
def Site.put (s : Site p) (v : Pattern) := Pattern.apply s.grammar.label (s.arguments.set s.slot.val (s.wrapper.put v))

theorem Site.located (s : Site p) : p.interface.locate s.parent s.key = some (⟨s.child,s.put⟩ : Place Pattern) := by
  change (place p.presentation s.parent s.key).map Subtype.val =
    some ⟨s.child,fun v => Pattern.apply s.grammar.label (s.arguments.set s.slot.val (s.wrapper.put v))⟩
  obtain ⟨index,get⟩ := List.getElem?_eq_some_iff.mp s.selected
  simp only [Site.parent,place,Site.key,s.parametersAt,Except.toOption,
    bind,Option.bind,s.byName,dite_eq_left index]
  have fits := s.supported
  cases pm : s.grammar.params.get s.slot <;> cases w : s.wrapper <;>
    simp only [w,pm,Wrapper.fits] at fits <;> try contradiction
  · simp [get,w,Wrapper.put]
  · simp only [w,Wrapper.put] at get ⊢
    split
    · rename_i d b eq
      obtain ⟨rfl,rfl⟩ := Pattern.lambda.inj (eq.symm.trans get)
      rfl
    · grind

private theorem wire_wrap (s : Site p) (v : Pattern) :
    publicObject (s.wrapper.put v) = PortRules.wrap (s.grammar.params.get s.slot) (publicObject v) := by
  have fits := s.supported
  cases pm : s.grammar.params.get s.slot <;> cases w : s.wrapper <;>
    simp only [w,pm,Wrapper.fits] at fits <;> first | contradiction | rfl

private theorem slot_read (s : Site p) :
    (s.arguments.map publicObject)[s.slot.val]? = some (PortRules.wrap (s.grammar.params.get s.slot) (publicObject s.child)) := by
  simp [s.selected,wire_wrap]

private theorem filled_value (s : Site p) (v : Pattern) :
    publicObject (s.put v) =
      object s.grammar.label ((s.arguments.map publicObject).set s.slot.val
        (PortRules.wrap (s.grammar.params.get s.slot) (publicObject v))) := by
  simp [Site.put,List.map_set,wire_wrap]

def word (m : String) (items : Word) := cells (items.map (Inventory.instruction m))

def log (reverseChronology : List Pattern) := cells (reverseChronology.map publicObject)

def Site.hole (s : Site p) := object s.grammar.label ((s.arguments.map publicObject).set s.slot.val (.symbol "hole"))

def Site.saved (s : Site p) (mode : String) (rest : Word) (parent : Atom) :=
  frame (str mode) (str s.key) s.hole (word mode rest) parent

@[simp] private theorem ground_instruction (m : String) (item : Item String String) :
    isGroundAtom (Inventory.instruction m item) = true := by
  cases item with
  | root => rfl
  | field => rfl
  | guarded g f sub => cases x : g.positive <;> rfl

@[simp] theorem ground_word (m : String) (items : Word) : isGroundAtom (word m items) = true := by simp [word]
@[simp] theorem ground_log (w : List Pattern) : isGroundAtom (log w) = true := by simp [log]

private theorem ground_hole (s : Site p) : isGroundAtom s.hole = true := by
  simp only [Site.hole,object,Payload.ground_form,List.all_cons,List.all_nil,Payload.ground_str,
    Payload.ground_cells,Bool.and_true,Bool.true_and,List.all_eq_true]
  intro a found
  rcases List.mem_or_eq_of_mem_set found with old | rfl
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp old; exact Payload.ground_public v
  · rfl

@[simp] theorem ground_saved (s : Site p) (m : String) (rest : Word) {k : Atom} (ground : isGroundAtom k = true) :
    isGroundAtom (s.saved m rest k) = true := by simp [Site.saved,frame,ground_hole,ground]

theorem Site.pushes (s : Site p) (mode subsidiary : String) (rest : Word) (k : Atom) (fuel : Nat) (hist : List Pattern) :
    Operates s.grammar s.slot .push
      (state (str mode) (publicObject s.parent) (cons (form "visit" [str subsidiary,str s.key]) (word mode rest)) k (Payload.nat fuel) (log hist))
      (form "w-eval" [str subsidiary,publicObject s.child,s.saved mode rest k,Payload.nat fuel,log hist]) := by
  simpa only [Site.parent,Payload.public_app,Site.saved,Site.key,Site.hole,PortRules.wordField] using
    Operates.push (g := s.grammar) (i := s.slot) (s.arguments.map publicObject) (str mode) (word mode rest) k (Payload.nat fuel)
      (log hist) (str subsidiary) (publicObject s.child) (by simp [s.arity]) (slot_read s)

theorem Site.pops (s : Site p) (mode : String) (rest : Word) (k : Atom) (fuel : Nat) (hist : List Pattern) (v : Pattern) :
    Operates s.grammar s.slot .pop
      (form "w-ret" [publicObject v,s.saved mode rest k,Payload.nat fuel,log hist])
      (state (str mode) (publicObject (s.put v)) (word mode rest) k (Payload.nat fuel) (log hist)) := by
  have lt : s.slot.val < (s.arguments.map publicObject).length := by simp [s.arity]
  simpa [Site.saved,Site.hole,Site.key,filled_value,PortRules.wordField] using
    Operates.pop (g := s.grammar) (i := s.slot) ((s.arguments.map publicObject).set s.slot.val (.symbol "hole"))
      (str mode) (word mode rest) k (Payload.nat fuel) (log hist) (publicObject v) (by simp [s.arity]) (List.getElem?_set_self lt)

/-- Every physical output of the selected push is the stated child call.
The other operand slots and the parent's suffix have been saved together. -/
theorem Site.push_iff {n text} (image : Frames.Inspected p n text) (s : Site p) (m sub : String) (rest : Word)
    (k : Atom) (ground : isGroundAtom k = true) (fuel : Nat) (hist : List Pattern) (out : Atom) :
    Licensed image.rows (PortRules.Action.push.label s.ordinal s.slot.val)
      (state (str m) (publicObject s.parent) (cons (form "visit" [str sub,str s.key]) (word m rest)) k (Payload.nat fuel) (log hist)) out ↔
      out = form "w-eval" [str sub,publicObject s.child,s.saved m rest k,Payload.nat fuel,log hist] := by
  rw [PortRules.installed_iff image .push s.registered]
  constructor
  · intro h; exact h.1.deterministic (s.pushes ..)
  · rintro rfl; exact ⟨s.pushes ..,by simp [state,cons,ground],by simp [ground]⟩

/-- Pop uses the newly returned child's budget and history, for any values
of those registers. It reinstates the saved parent without rerunning it. -/
theorem Site.pop_iff {n text} (image : Frames.Inspected p n text) (s : Site p) (m : String) (rest : Word)
    (k : Atom) (ground : isGroundAtom k = true) (fuel : Nat) (hist : List Pattern) (v : Pattern) (out : Atom) :
    Licensed image.rows (PortRules.Action.pop.label s.ordinal s.slot.val)
      (form "w-ret" [publicObject v,s.saved m rest k,Payload.nat fuel,log hist]) out ↔
      out = state (str m) (publicObject (s.put v)) (word m rest) k (Payload.nat fuel) (log hist) := by
  rw [PortRules.installed_iff image .pop s.registered]
  constructor
  · intro h; exact h.1.deterministic (s.pops ..)
  · rintro rfl; exact ⟨s.pops ..,by simp [ground],by simp [state,ground]⟩

/-- The guarded instruction tests the previously selected sibling. Its
successful continuation performs the authored visit; its other continuation
resumes the suffix. Both retain the complete parent term and registers. -/
theorem Site.guard_iff {n text} (image : Frames.Inspected p n text) (s : Site p) (m field expected : String)
    (sub : Option String) (yes : Bool) (rest : Word) (k : Atom) (ground : isGroundAtom k = true)
    (fuel : Nat) (hist : List Pattern) (out : Atom) :
    let polarity := str (if yes then "when" else "unless")
    let visit := Inventory.instruction m (.field field sub)
    let parent := publicObject s.parent
    let tail := word m rest
    let run (ops : Atom) := state (str m) parent ops k (Payload.nat fuel) (log hist)
    Licensed image.rows (PortRules.Action.guardField.label s.ordinal s.slot.val)
      (run (cons (form "w-guard" [polarity,str s.key,str expected,visit]) tail)) out ↔
      out = form "w-test" [publicObject s.child,str expected,polarity,run (cons visit tail),run tail] := by
  intro polarity visit parent tail run
  have step := Operates.guardField (g := s.grammar) (i := s.slot) (s.arguments.map publicObject)
    (str m) tail k (Payload.nat fuel) (log hist) (publicObject s.child) polarity (str expected) visit
    (by simp [s.arity]) (slot_read s)
  rw [PortRules.installed_iff image .guardField s.registered]
  constructor
  · intro h; exact h.1.deterministic (by simpa only [parent,Site.parent,Payload.public_app,run,PortRules.wordField,Site.key] using step)
  · rintro rfl
    refine ⟨?_,?_,?_⟩
    · simpa only [parent,Site.parent,Payload.public_app,run,PortRules.wordField,Site.key] using step
    · simp [run,parent,polarity,visit,tail,state,cons,ground]
    · simp [run,parent,polarity,visit,tail,state,cons,ground]

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Sites
