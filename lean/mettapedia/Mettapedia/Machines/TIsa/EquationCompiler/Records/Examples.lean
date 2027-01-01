module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Publication
public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Collection
public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Sharing
public import Mettapedia.Machines.TIsa.EquationCompiler.Records.WordBounds

/-!
# Controls for ground records

Two addresses can contain the very same expression. Conversely an
old address can still point into the packed heap but name the wrong
expression. A complete prefix remains available after either an early
handoff or failure of a subsequent allocation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Examples

def emptyParts : Fin 0 → Word := Fin.elim0
def garbage := append emptyHeap emptyParts (by decide)
def child := append garbage emptyParts (by decide)
def tree := append child (fun _ : Fin 3 => ptr 3) (by decide)

theorem arranged : Layout tree := layout_empty.add.add.add

theorem same_expression :
    ptr 1 ≠ ptr 3 ∧ Holds child (ptr 1) (.tuple []) ∧ Holds child (ptr 3) (.tuple []) := by
  refine ⟨by decide,?_,?_⟩
  · have row : Row garbage 1 0 := append_header
    exact .tuple (row.later append_extends) (fun i => Fin.elim0 i)
  · exact .tuple append_header (fun i => Fin.elim0 i)

def empty : Payload := .tuple []
def three : Payload := .tuple [empty,empty,empty]

theorem shared : Holds tree (ptr 5) three := by
  refine .tuple append_header (fun i => ?_)
  have atSlot : field tree 5 i.val = ptr 3 :=
    append_field (parts := fun _ : Fin 3 => ptr 3) (room := (by decide : child.used + 2 + 3 < 2^61)) i
  rw [atSlot]
  have same : [empty,empty,empty].get i = empty := by
    obtain ⟨i,lt⟩ := i
    change i < 3 at lt
    have choices : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases choices with rfl|rfl|rfl <;> rfl
  change Holds tree (ptr 3) ([empty,empty,empty].get i)
  rw [same]
  exact same_expression.2.2.later append_extends

def move : Compact.Plan tree where
  live := {3,5}
  inside := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> decide
  layout := arranged

theorem new_places :
    move.move 3 = 1 ∧ move.move 5 = 3 ∧ move.image.used = 7 := by decide +kernel

/-- The length three has the same low bits as an expression. -/
theorem header_preserved :
    tag (tree.cells 5) = 3 ∧ move.image.cells 3 = 3 ∧
      ∀ i : Fin 3, field move.image 3 i.val = ptr 1 := by
  have row : Row tree 5 3 := append_header
  have hit : 5 ∈ move.live := by decide
  refine ⟨by decide,?_,?_⟩
  · rw [← new_places.2.1,(move.row hit row).length]; rfl
  · intro i
    rw [show field move.image 3 i.val = field move.image (move.move 5) i.val from
      congrArg (fun loc => field move.image loc i.val) new_places.2.1.symm,move.field hit row]
    have same : field tree 5 i.val = ptr 3 :=
      append_field (parts := fun _ : Fin 3 => ptr 3)
        (room := (by decide : child.used + 2 + 3 < 2^61)) i
    rw [same,move.pointer (by decide),new_places.1]

theorem stale_address : ¬Holds move.image (ptr 3) empty := by
  intro hit
  obtain ⟨q,eq,old,_⟩ := tuple_iff.mp hit
  have row : Row tree 5 3 := append_header
  have now := move.row (by decide : 5 ∈ move.live) row
  rw [new_places.2.1] at now
  have absurdSize := (now.at_ptr old eq).2
  contradiction

def delayed : Build Bool := .new [false,true] (.whole (2^62) (.answer none))
def repeated : Build Bool := .new [false,true] (.new [none,none] (.answer none))
def uneven : Build Bool :=
  .same false (.truth true) (.new [] (.answer none)) repeated

def args (b : Bool) : Word := (Literal.truth b).word

def back (out : Output) := match out.status with | .back => true | _ => false
def full (out : Output) := match out.status with | .full => true | _ => false
def value (out : Output) := match out.status with | .answer v => some v | _ => none

theorem uncommitted :
    let a := delayed.run 8 args emptyHeap
    let b := repeated.run 4 args emptyHeap
    back a ∧ a.privateHeap.used = 4 ∧ (commit emptyHeap a).used = 0 ∧
    full b ∧ b.privateHeap.used = 4 ∧ (commit emptyHeap b).used = 0 := by decide +kernel

theorem short_arm : uneven.room = 8 ∧
    value (uneven.reserve 2 (by decide) (fun _ => args true) emptyHeap) = some (ptr 1) ∧
    full (uneven.reserve 2 (by decide) args emptyHeap) := by decide +kernel

theorem wrong_shape : test child (ptr 1) (.tuple 1) = some false ∧
    part child (ptr 1) 1 = some 0 := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.EquationCompiler.Records
