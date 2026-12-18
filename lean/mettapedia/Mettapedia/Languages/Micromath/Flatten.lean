module

public import Mettapedia.Languages.Micromath.Terms
public import Mettapedia.Languages.Micromath.InstructionSemantics
public import Std.Data.HashMap

/-!
# Flattening derivations over terms into kernel instructions

A composite term `node f x y` becomes one symbol defined as `f(x,y)`: the
symbol of an existing definition with the same parts, or a fresh definition.
The kernel identities `X(x,y) = x`, `Y(x,y) = y` and `f(X,Y) = f` hold for every
interpretation, and flattening applies them, so a term built by the
definition library flattens to the symbol that library chose.

Each derivation step becomes one kernel step whose conclusion is the
flattened claim. A claim that is already in a slot is reused, so a proof
shared in memory is emitted once. Every new fact gets a fresh slot, and the
instructions are kept in the order they must run (`ops`).

The functions are pure state transformers; `FlattenSound` proves that the
instructions they emit derive the flattened claim in the kernel semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.Flatten

open Terms

/-- One kernel instruction, with the expected symbol of a definition. -/
inductive Op where
  | define (s f x y dest : Nat)
  | proj1 (x y dest : Nat)
  | proj2 (x y dest : Nat)
  | refl (a dest : Nat)
  | sub1 (main left right result dest : Nat)
  | sub2 (main left right result dest : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- The instruction of the formal semantics. -/
def Op.toInstruction : Op → InstructionSemantics.Instruction
  | .define _ f x y d => .define f x y d
  | .proj1 x y d => .infer (.proj1 x y) d
  | .proj2 x y d => .infer (.proj2 x y) d
  | .refl a d => .infer (.refl a) d
  | .sub1 i j k l d => .infer (.subst1 i j k l) d
  | .sub2 i j k l d => .infer (.subst2 i j k l) d

/-- The key of a claim. -/
abbrev Key := Symbol × Symbol × Symbol × Symbol

/-- The claim of a key. -/
def Key.claim (k : Key) : Claim := ⟨k.1, k.2.1, k.2.2.1, k.2.2.2⟩

/-- The state of flattening. -/
structure State where
  /-- Named composite terms: `(f,x,y)` ↦ its symbol. -/
  names : Std.HashMap (Symbol × Symbol × Symbol) Symbol
  /-- The last allocated symbol. -/
  frontier : Nat
  /-- The next free slot. -/
  nextSlot : Nat
  /-- The instructions emitted so far, in the order they run. -/
  ops : Array Op := #[]
  /-- The slot of each fact already established. -/
  facts : Std.HashMap Key Nat
  /-- False once a composite term used a symbol that is not yet allocated;
  such a term is not defined, and the caller declines. -/
  ok : Bool := true

/-- Allocate the next symbol, defined as `f(x,y)`, in the next slot. -/
def State.define (st : State) (f x y : Symbol) : State :=
  { names := st.names.insert (f, x, y) (st.frontier + 1)
    frontier := st.frontier + 1
    nextSlot := st.nextSlot + 1
    ops := st.ops.push (.define (st.frontier + 1) f x y st.nextSlot)
    facts := st.facts.insert (st.frontier + 1, f, x, y) st.nextSlot
    ok := st.ok }

/-- The symbol of `f(x,y)` for flattened parts: a kernel identity, an existing
name, or a fresh definition. -/
def node (f x y : Symbol) (st : State) : Symbol × State :=
  if f = 0 then (x, st)
  else if f = 1 then (y, st)
  else if x = 0 ∧ y = 1 then (f, st)
  else match st.names[(f, x, y)]? with
    | some s => (s, st)
    | none =>
      if f ≤ st.frontier ∧ x ≤ st.frontier ∧ y ≤ st.frontier then (st.frontier + 1, st.define f x y)
      else (0, { st with names := st.names.insert (f, x, y) 0, ok := false })

/-- The symbol of a term. -/
def flat : Term → State → Symbol × State
  | .sym s, st => (s, st)
  | .node f x y, st =>
    let a := flat f st
    let b := flat x a.2
    let c := flat y b.2
    node a.1 b.1 c.1 c.2

/-- The key of a claim over terms. -/
def flatClaim (c : TClaim) (st : State) : Key × State :=
  let o := flat c.out st
  let f := flat c.f o.2
  let x := flat c.x f.2
  let y := flat c.y x.2
  ((o.1, f.1, x.1, y.1), y.2)

/-- Establish a fact, unless it is already in a slot. -/
def record (k : Key) (op : Nat → Op) (st : State) : Nat × State :=
  match st.facts[k]? with
  | some slot => (slot, st)
  | none =>
    (st.nextSlot, { st with nextSlot := st.nextSlot + 1, ops := st.ops.push (op st.nextSlot)
                            facts := st.facts.insert k st.nextSlot })

variable {base : Facts}

/-- The slot holding the conclusion of a derivation, emitting what is missing. -/
def emit : {c : TClaim} → TDeriv base c → State → Except String (Nat × State)
  | _, .fact slot _, st => .ok (slot, st)
  | _, .proj1 a b, st =>
    let a' := flat a st
    let b' := flat b a'.2
    .ok (record (a'.1, 0, a'.1, b'.1) (.proj1 a'.1 b'.1) b'.2)
  | _, .proj2 a b, st =>
    let a' := flat a st
    let b' := flat b a'.2
    .ok (record (b'.1, 1, a'.1, b'.1) (.proj2 a'.1 b'.1) b'.2)
  | _, .refl a, st =>
    let a' := flat a st
    .ok (record (a'.1, a'.1, 0, 1) (.refl a'.1) a'.2)
  | _, .define f x y, st =>
    let k := flatClaim ⟨.node f x y, f, x, y⟩ st
    match k.2.facts[k.1]? with
    | some slot => .ok (slot, k.2)
    | none =>
      if k.1.2.1 = 0 then .ok (record k.1 (.proj1 k.1.2.2.1 k.1.2.2.2) k.2)
      else if k.1.2.1 = 1 then .ok (record k.1 (.proj2 k.1.2.2.1 k.1.2.2.2) k.2)
      else if k.1.2.2.1 = 0 ∧ k.1.2.2.2 = 1 then .ok (record k.1 (.refl k.1.2.1) k.2)
      else .error s!"definition of symbol {k.1.1} is not established"
  | _, @TDeriv.sub1 _ main left right result pm pl pr ps _, st =>
    let k := flatClaim ⟨result.out, main.f, left.out, right.out⟩ st
    match k.2.facts[k.1]? with
    | some slot => .ok (slot, k.2)
    | none =>
      match emit pm k.2 with
      | .error e => .error e
      | .ok (i, st1) =>
        match emit pl st1 with
        | .error e => .error e
        | .ok (j, st2) =>
          match emit pr st2 with
          | .error e => .error e
          | .ok (l, st3) =>
            match emit ps st3 with
            | .error e => .error e
            | .ok (n, st4) => .ok (record k.1 (.sub1 i j l n) st4)
  | _, @TDeriv.sub2 _ main left _ result pm pl pr ps _, st =>
    let k := flatClaim ⟨result.out, main.out, left.x, left.y⟩ st
    match k.2.facts[k.1]? with
    | some slot => .ok (slot, k.2)
    | none =>
      match emit pm k.2 with
      | .error e => .error e
      | .ok (i, st1) =>
        match emit pl st1 with
        | .error e => .error e
        | .ok (j, st2) =>
          match emit pr st2 with
          | .error e => .error e
          | .ok (l, st3) =>
            match emit ps st3 with
            | .error e => .error e
            | .ok (n, st4) => .ok (record k.1 (.sub2 i j l n) st4)

/-- Make a fact in a slot the last instruction, by substituting the identity. -/
def restate (slot : Nat) (c : Claim) (st : State) : State :=
  let u := st.nextSlot
  { st with
    nextSlot := u + 4
    ops := st.ops ++ (#[.refl c.x u, .refl c.y (u+1), .refl c.out (u+2), .sub1 slot u (u+1) (u+2) (u+3)] : Array Op) }

end Mettapedia.Languages.Micromath.Flatten
