module

public import Mettapedia.GSLT.Compilation.BottomUp.ResidualFunctions
public import Mettapedia.GSLT.Compilation.BottomUp.DiscoveryControls

/-!
# Holding the operands of a partially known question

An operand is a value the host can hold intact, or an exposed form
whose fields are themselves operands. The held type is unrestricted.
In particular, a closure retains its environment and its binding
structure. There is no inspection of the inside of a held value.

The static form forgets every value, including names given to holes.
The argument list uses left-to-right occurrence order. Reassembly
consumes exactly this list, even when values or subtrees repeat.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Residual

open AnswerSearch Ranked

universe u v w z b
variable {L : Type u} {J : Type v} {V : Type w} {W : Type z} {X : Type b}

namespace Fields

/-- Prepending to a supplied tail avoids copying the values in a
deep left field every time another parent is visited. -/
def pack : {n : ℕ} → (Fin n → List W → List W) → List W → List W
  | 0, _, rest => rest
  | _+1, f, rest => f 0 (pack (fun i => f i.succ) rest)

def read : {n : ℕ} → (Fin n → List W → Option (X × List W)) →
    List W → Option ((Fin n → X) × List W)
  | 0, _, rest => some (Fin.elim0, rest)
  | _+1, f, values => do
    let (a, tail) ← f 0 values
    let (args, rest) ← read (fun i => f i.succ) tail
    return (Fin.cons a args, rest)

theorem roundtrip {n : ℕ} (put : Fin n → List W → List W)
    (get : Fin n → List W → Option (X × List W)) (x : Fin n → X)
    (each : ∀ i rest, get i (put i rest) = some (x i, rest)) (rest : List W) :
    read get (pack put rest) = some (x, rest) := by
  induction n with
  | zero =>
    rw [read, pack]
    have eq : (@Fin.elim0 X) = x := funext fun i => Fin.elim0 i
    rw [eq]
  | succ n ih =>
    have tail := ih (fun i => put i.succ) (fun i => get i.succ)
      (fun i => x i.succ) (fun i => each i.succ)
    simp only [pack, read, each, Option.bind_eq_bind, Option.bind_some, tail, pure]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

end Fields

/-- Marking a whole value as held gives it a single argument position,
independently of its representation in the host. -/
inductive Operand (arity : L → ℕ) (V : Type w) where
  | held (value : V)
  | form (op : L) (args : Fin (arity op) → Operand arity V)

variable {arity : L → ℕ} {inputs : J → ℕ}

namespace Operand

def width (arity : L → ℕ) : Option L → ℕ
  | none => 0
  | some op => arity op

def shape : Operand arity V → Tree (width arity)
  | held _ => .node none Fin.elim0
  | form op args => .node (some op) (fun i => shape (args i))

variable (E : Encoding V W)

def put : Operand arity V → List W → List W
  | held x, rest => E.send x :: rest
  | form _ args, rest => Fields.pack (fun i => put (args i)) rest

def get : Tree (width arity) → List W → Option (Operand arity V × List W)
  | .node none _, [] => none
  | .node none _, x :: rest => (E.read x).map fun v => (held v, rest)
  | .node (some op) fields, vs =>
    match Fields.read (n := arity op) (fun i => get (fields i)) vs with
    | none => none
    | some (args, rest) => some (form op args, rest)

theorem roundtrip (x : Operand arity V) (rest : List W) :
    get E x.shape (x.put E rest) = some (x, rest) := by
  induction x generalizing rest with
  | held v => simp [shape, put, get, E.recover]
  | form op args ih =>
    have fields := Fields.roundtrip (fun i => put E (args i))
      (fun i => get E (args i).shape) args ih rest
    simp only [shape, put, get]
    rw [fields]

end Operand

/-- Judgment name and its original operands, before specialization. -/
inductive Request (arity : L → ℕ) (inputs : J → ℕ) (V : Type w) where
  | ask (j : J) (args : Fin (inputs j) → Operand arity V)

namespace Request

def shape : Request arity inputs V → Question (Operand.width arity) inputs
  | ask j args => .ask j (fun i => (args i).shape)

variable (E : Encoding V W)

def held : Request arity inputs V → List W
  | ask _ args => Fields.pack (fun i => (args i).put E) []

def fill : Question (Operand.width arity) inputs → List W → Option (Request arity inputs V)
  | .ask j fields, vs =>
    match Fields.read (fun i => Operand.get E (fields i)) vs with
    | some (args, []) => some (ask j args)
    | _ => none

theorem recover (q : Request arity inputs V) : fill E q.shape (held E q) = some q := by
  cases q with
  | ask j args =>
    have fields := Fields.roundtrip (fun i => (args i).put E)
      (fun i => Operand.get E (args i).shape) args (fun i => (args i).roundtrip E) []
    simp only [shape, held, fill]
    rw [fields]

def split : Split (Request arity inputs V) (Question (Operand.width arity) inputs) (List W) :=
  ⟨shape, held E, fill E, recover E⟩

/-- The table compares only finite control shapes. The set of possible
argument lists may be infinite even for a single question shape. -/
theorem finite [Finite L] [Finite J] :
    WellQuasiOrdered (Question.Stop (id : Question (Operand.width arity) inputs → _)) :=
  Question.canonical _ Function.injective_id

end Request
end Mettapedia.GSLT.Compilation.BottomUp.Residual
