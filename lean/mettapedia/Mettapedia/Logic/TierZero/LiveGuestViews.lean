module

public import Std

/-! Live calling conventions for a guest proof kernel. The input values are
session-local operands after the public seal check. A guest supplies its
primitive issuer and its operand signatures. Logical refusal, resource limits
and loss of the worker remain different observations. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.LiveGuestViews

inductive PortSort where
  | type | term | context | proof | proposal | rule | number
  deriving DecidableEq, Repr

structure Slot where
  kind : PortSort
  id : Nat
  deriving DecidableEq, Repr

inductive Failure where | refused | incomplete | disconnected deriving DecidableEq, Repr
abbrev Result := Except Failure
@[local simp] private theorem ok_bind (x : α) (f : α → Result β) : (Except.ok x >>= f) = f x := rfl
@[local simp] private theorem err_bind (e : Failure) (f : α → Result β) :
    (Except.error e >>= f) = Except.error e := rfl

structure Machine (Store : Type) (Op : Type) where
  signature : Op → List PortSort
  issue : Store → Op → List Slot → Result (Store × Nat)

variable {Store : Type} {Op : Type}

def direct (m : Machine Store Op) (s : Store) (op : Op) (values : List Slot) : Result (Store × Nat) :=
  if values.map Slot.kind = m.signature op then m.issue s op values else .error .refused

def readRegister (bank : Array Slot) (i : Nat) : Result Slot :=
  match bank[i]? with | some x => .ok x | none => .error .refused

def indirect (m : Machine Store Op) (s : Store) (bank : Array Slot) (op : Op) (indices : List Nat) :
    Result (Store × Nat) := do
  let values ← indices.mapM (readRegister bank)
  direct m s op values

private theorem read_indices (bank : Array Slot) (values : List Slot) (base : Nat)
    (agree : ∀ i value, values[i]? = some value → bank[base+i]? = some value) :
    (List.range' base values.length).mapM (readRegister bank) = .ok values := by
  induction values generalizing base with
  | nil => rfl
  | cons x xs ih =>
    have head : bank[base]? = some x := by simpa using agree 0 x rfl
    have tail := ih (base+1) (fun i value atI => by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using agree (i+1) value (by simpa using atI))
    simp [List.range'_succ,List.mapM_cons,readRegister,head,tail]; rfl

/-- Register numbers can repeat; their complete ordered contents reach the
guest. An unbound register refuses before any inference. -/
theorem indirect_at (m : Machine Store Op) (s : Store) (op : Op) (bank : Array Slot) (indices : List Nat)
    (values : List Slot) (read : indices.mapM (readRegister bank) = .ok values) :
    indirect m s bank op indices = direct m s op values := by simp [indirect,read]

def flat (m : Machine Store Op) (s : Store) (op : Op) (values : List Slot) :=
  indirect m s values.toArray op (List.range' 0 values.length)

theorem flat_direct (m : Machine Store Op) (s : Store) (op : Op) (vs : List Slot) :
    flat m s op vs = direct m s op vs :=
  indirect_at m s op vs.toArray _ vs (read_indices vs.toArray vs 0 fun i value r => by simpa using r)

structure Frame (Op : Type) where
  op : Op
  pending : List PortSort
  revInputs : List Slot

def enter (m : Machine Store Op) (op : Op) : Frame Op := ⟨op,m.signature op,[]⟩

def cite (f : Frame Op) (value : Slot) : Result (Frame Op) :=
  match f.pending with
  | [] => .error .refused
  | k::ks => if k = value.kind then .ok ⟨f.op,ks,value::f.revInputs⟩ else .error .refused

/-- Separate client commands may stop before the last premise is available. -/
def citations (f : Frame Op) : List Slot → Result (Frame Op)
  | [] => .ok f
  | v::rest => do citations (← cite f v) rest

private theorem consume (op : Op) (ks : List PortSort) (acc vs : List Slot) :
    (do let done ← citations (⟨op,ks,acc⟩ : Frame Op) vs
        if done.pending.isEmpty then pure done.revInputs.reverse else throw .refused) =
      (if vs.map Slot.kind = ks then .ok (acc.reverse ++ vs) else .error .refused : Result (List Slot)) := by
  induction vs generalizing ks acc with
  | nil => cases ks <;> simp [citations] <;> rfl
  | cons v rest ih =>
    cases ks with
    | nil => simp [citations,cite]
    | cons k ks =>
      by_cases good : k = v.kind
      · subst k
        simpa [citations,cite,List.reverse_cons,List.append_assoc] using ih ks (v::acc)
      · simp [citations,cite,good,Ne.symm good]

def frameOperands (m : Machine Store Op) (op : Op) (vs : List Slot) : Result (List Slot) := do
  let done ← citations (enter m op) vs
  if done.pending.isEmpty then return done.revInputs.reverse else throw .refused

def framed (m : Machine Store Op) (s : Store) (op : Op) (vs : List Slot) : Result (Store × Nat) := do
  m.issue s op (← frameOperands m op vs)

theorem framed_direct (m : Machine Store Op) (s : Store) (op : Op) (values : List Slot) :
    framed m s op values = direct m s op values := by
  have operands := consume op (m.signature op) [] values
  change frameOperands m op values = _ at operands
  simp only [List.reverse_nil,List.nil_append] at operands
  unfold framed direct
  rw [operands]
  split <;> rfl

inductive View where | dag | flat | frames deriving DecidableEq, Repr

def invoke (m : Machine Store Op) (s : Store) : View → Op → List Slot → Result (Store × Nat)
  | .dag => direct m s
  | .flat => flat m s
  | .frames => framed m s

theorem triangle (m : Machine Store Op) (s : Store) (v : View) (op : Op) (vs : List Slot) :
    invoke m s v op vs = direct m s op vs := by
  cases v with
  | dag => rfl
  | flat => exact flat_direct ..
  | frames => exact framed_direct ..

structure Call (Op : Type) where
  view : View
  op : Op
  inputs : List Slot

/-- A refused or interrupted request makes no new handle available. The issuer
can represent an unavailable worker explicitly on subsequent calls. -/
def observe (m : Machine Store Op) (s : Store) : List (Call Op) → List (Result Nat) × Store
  | [] => ([],s)
  | c::cs =>
    match invoke m s c.view c.op c.inputs with
    | .error e => let (obs,out) := observe m s cs; (.error e::obs,out)
    | .ok (next,id) => let (obs,out) := observe m next cs; (.ok id::obs,out)

theorem interleaving (m : Machine Store Op) (s : Store) (cs : List (Call Op)) :
    observe m s cs = observe m s (cs.map fun c => {c with view := .dag}) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,observe,triangle]
    split <;> simp [ih]

end Mettapedia.Logic.TierZero.LiveGuestViews
