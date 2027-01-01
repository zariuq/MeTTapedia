module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Make
public import Mettapedia.Machines.TIsa.EquationCompiler.Bindings

/-!
# Construction is a command with a continuation

An input name denotes one complete ground payload. Each new name
is scoped by the continuation of its producer. Opening an expression
binds a field only on the matching arm. Construction allocates exactly
once at its position in the chosen branch. A checked whole word can
be injected into the term domain only when its signed value fits.

The source computes the answer and the number of record words used,
including on a path that later hands control back. The target works
with the heap and machine words alone. Fresh names use the existing
option extension for lexical binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

inductive Build : Type → Type 1 where
  | answer {X : Type} (x : X) : Build X
  | back {X : Type} : Build X
  | atom {X : Type} (a : Literal) (next : Build (Option X)) : Build X
  | whole {X : Type} (value : Word) (next : Build (Option X)) : Build X
  | new {X : Type} (args : List X) (next : Build (Option X)) : Build X
  | same {X : Type} (x : X) (lit : Literal) (yes no : Build X) : Build X
  | openPart {X : Type} (x : X) {n : Nat} (fit : n < 2^64) (i : Fin n)
      (yes : Build (Option X)) (no : Build X) : Build X

def inject (w : Word) : Option Payload :=
  if -(2^62 : Int) ≤ w.toInt ∧ w.toInt < 2^62 then
    some (.atom (.integer (BitVec.ofInt 63 w.toInt)))
  else none

def project (x : Payload) {n : Nat} (i : Fin n) : Option Payload :=
  match x with
  | .atom _ | .foreign _ => none
  | .tuple xs => if xs.length = n then xs[i.val]? else none

structure Reading where
  result : Option Payload
  words : Nat

def Reading.charge (bill : Reading) (extra : Nat) : Reading :=
  ⟨bill.result,extra + bill.words⟩

def Build.read : {X : Type} → Build X → (X → Payload) → Reading
  | _, .answer x, env => ⟨some (env x),0⟩
  | _, .back, _ => ⟨none,0⟩
  | _, .atom a next, env => next.read (extend env (.atom a))
  | _, .whole w next, env =>
    match inject w with
    | none => ⟨none,0⟩
    | some y => next.read (extend env y)
  | _, .new args next, env =>
    (next.read (extend env (.tuple (args.map env)))).charge (2+args.length)
  | _, .same x lit yes no, env =>
    if agrees (env x) (.is lit) then yes.read env else no.read env
  | _, .openPart x _ i yes no, env =>
    match project (env x) i with
    | some v => yes.read (extend env v)
    | none => no.read env

/-- An upper bound for a turn before any branch has been chosen. -/
def Build.room : {X : Type} → Build X → Nat
  | _, .answer _ | _, .back => 0
  | _, .whole _ k | _, .atom _ k => k.room
  | _, .new xs k => 2 + xs.length + k.room
  | _, .same _ _ y n | _, .openPart _ _ _ y n => max y.room n.room

theorem Build.within {X : Type} (b : Build X) (env : X → Payload) :
    (b.read env).words ≤ b.room := by
  induction b with
  | answer | back => exact le_rfl
  | atom _ _ ih => exact ih _
  | whole w _ ih =>
    rw [read,room]
    cases inject w with
    | some => exact ih _
    | none => exact Nat.zero_le _
  | new xs _ ih => exact Nat.add_le_add_left (ih _) _
  | same _ _ _ _ yes no =>
    rw [read,room]
    split
    · exact le_max_of_le_left (yes _)
    · exact le_max_of_le_right (no _)
  | openPart _ _ _ _ _ yes no =>
    rw [read,room]
    split
    · exact le_max_of_le_left (yes _)
    · exact le_max_of_le_right (no _)

inductive Status where
  | answer (w : Word)
  | back
  | full

structure Output where
  status : Status
  privateHeap : Heap

/-- A single field behind the successful shape test. -/
def projectWord (h : Heap) (w : Word) {n : Nat} (i : Fin n) : Option Word :=
  if test h w (.tuple n) = some true then part h w (i.val+1) else none

def Build.run (limit : Nat) : {X : Type} → Build X → (X → Word) → Heap → Output
  | _, .answer x, regs, h => ⟨.answer (regs x),h⟩
  | _, .back, _, h => ⟨.back,h⟩
  | _, .atom a next, regs, h => next.run limit (extend regs a.word) h
  | _, .whole w next, regs, h =>
    match pack w with
    | none => ⟨.back,h⟩
    | some code => next.run limit (extend regs code) h
  | _, .new args next, regs, h =>
    match make limit h (fun i => regs (args.get i)) with
    | none => ⟨.full,h⟩
    | some (root,g) => next.run limit (extend regs root) g
  | _, .same x lit yes no, regs, h =>
    if regs x = lit.word then yes.run limit regs h else no.run limit regs h
  | _, .openPart x _ i yes no, regs, h =>
    match projectWord h (regs x) i with
    | some value => yes.run limit (extend regs value) h
    | none => no.run limit regs h

def Bindings {X : Type} (h : Heap) (env : X → Payload) (regs : X → Word) :=
  ∀ x, Holds h (regs x) (env x)

theorem Bindings.later {X : Type} {h g : Heap} {env : X → Payload} {regs : X → Word}
    (givenRoots : Bindings h env regs) (later : Extends h g) : Bindings g env regs :=
  fun x => (givenRoots x).later later

theorem Bindings.add {X : Type} {h : Heap} {env : X → Payload} {regs : X → Word}
    (givenRoots : Bindings h env regs) {v : Payload} {w : Word} (newRoot : Holds h w v) :
    Bindings h (extend env v) (extend regs w) := by
  intro x
  cases x with
  | none => exact newRoot
  | some x => exact givenRoots x

end Mettapedia.Machines.TIsa.EquationCompiler.Records
