module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Entries
public import Mathlib.Data.Fintype.Basic

/-!
# A non-tail call leaves a lexical continuation

The equation judgment evaluates a producer before its continuation.
The instruction boundary is a call of the function or the delivery of
a result to waiting code. The natural number in the judgment counts
such boundaries *after* entering the first turn. Taking the first turn
also costs one unit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m d : Nat}

/-- All next arguments see one lexical environment. -/
def operands (args : Fin m → Expr (Fin d) Word) (x : Env d) : Option (Env m) :=
  if ready : ∀ i, ((args i).eval x).isSome then
    some (fun i => ((args i).eval x).get (ready i))
  else none

inductive Returns (f : FunctionBody m) :
    {d : Nat} → Phrase m d → Env d → Nat → Word → Prop where
  | answer {d : Nat} {e : Expr (Fin d) Word} {x : Env d} {v} :
      e.eval x = some v → Returns f (.answer e) x 0 v
  | choose {d : Nat} {e : Expr (Fin d) Word} {truth : Word → Bool}
      {a b : Phrase m d} {x : Env d} {v n out} : e.eval x = some v →
      Returns f (if truth v then a else b) x n out → Returns f (.choose e truth a b) x n out
  | assign {d : Nat} {a : Value Word (Fin d)} {b : Phrase m (d+1)} {x : Env d} {v n out} :
      a.eval x = some v → Returns f b (extend x v) n out → Returns f (.assign a b) x n out
  | again {d : Nat} {args : Fin m → Expr (Fin d) Word} {x : Env d} {y n out} :
      operands args x = some y → Returns f f y n out → Returns f (.again args) x (n+1) out
  | wait {d : Nat} {a : Phrase m d} {b : Phrase m (d+1)} {x : Env d} {v n k out} :
      Returns f a x n v → Returns f b (extend x v) k out →
      Returns f (.wait a b) x (n+1+k) out

/-- A proof-level closure retains the code, the route to its binder
and exactly the environment in scope before that binder. -/
structure Pending (m : Nat) where
  place : Path
  site : Site m
  saved : Env site.depth

inductive Entry (m : Nat) where
  | call (args : Env m)
  | resume (k : Pending m) (value : Word)

structure Job (m : Nat) where
  entry : Entry m
  rest : List (Pending m)

inductive Exit (m : Nat) where
  | answer (value : Word)
  | handoff
  | next (job : Job m)

def deliver (v : Word) : List (Pending m) → Exit m
  | [] => .answer v
  | k :: ks => .next ⟨.resume k v,ks⟩

def turn : {d : Nat} → Phrase m d → Path → Env d → List (Pending m) → Exit m
  | _, .answer e, _, x, ks =>
    match e.eval x with
    | none => .handoff
    | some v => deliver v ks
  | _, .other, _, _, _ => .handoff
  | _, .choose test truth a b, p, x, ks =>
    match test.eval x with
    | none => .handoff
    | some v => if truth v then turn a (false::p) x ks else turn b (true::p) x ks
  | _, .assign a b, p, x, ks =>
    match a.eval x with
    | none => .handoff
    | some v => turn b (true::p) (extend x v) ks
  | _, .again args, _, x, ks =>
    match operands args x with
    | none => .handoff
    | some y => .next ⟨.call y,ks⟩
  | d, .wait a b, p, x, ks =>
    turn a (false::p) x (⟨p,⟨d,b⟩,x⟩ :: ks)

def step (f : FunctionBody m) : Job m → Exit m
  | ⟨.call args,ks⟩ => turn f [] args ks
  | ⟨.resume k v,ks⟩ => turn k.site.body (true::k.place) (extend k.saved v) ks

def drive (f : FunctionBody m) : Nat → Exit m → Exit m
  | 0, e => e
  | n+1, .next job => drive f n (step f job)
  | _+1, .answer v => .answer v
  | _+1, .handoff => .handoff

theorem drive_answer (f : FunctionBody m) (n : Nat) (v : Word) :
    drive f n (.answer v) = .answer v := by cases n <;> rfl

theorem drive_handoff (f : FunctionBody m) (n : Nat) :
    drive f n .handoff = .handoff := by cases n <;> rfl

theorem drive_add (f : FunctionBody m) (n k : Nat) (e : Exit m) :
    drive f (n+k) e = drive f k (drive f n e) := by
  induction n generalizing e with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add]
    cases e with
    | next job => exact ih (step f job)
    | answer => simp only [drive_answer]
    | handoff => simp only [drive_handoff]

variable {f : FunctionBody m} {b : Phrase m d} {x : Env d} {n : Nat} {v : Word}

/-- The caller's continuation is arbitrary. In particular it need not
be a final return. -/
theorem Returns.resume (derived : Returns f b x n v) (p : Path) (ks : List (Pending m)) :
    drive f n (turn b p x ks) = deliver v ks := by
  induction derived generalizing p ks with
  | answer ok => rw [turn,ok]; rfl
  | @choose d e truth a b x y k out ok _ ih =>
    rw [turn,ok]
    cases h : truth y
    · simpa only [h,Bool.false_eq_true,↓reduceIte] using ih (true::p) ks
    · simpa only [h,↓reduceIte] using ih (false::p) ks
  | assign ok _ ih => rw [turn,ok];exact ih _ _
  | again ok _ ih => rw [turn,ok]; exact ih [] ks
  | @wait d a b x y n k out _ _ first second =>
    rw [turn,drive_add _ (n+1) k,drive_add _ n 1,first]
    exact second (true::p) ks

def enter (args : Env m) : Exit m := .next ⟨.call args,[]⟩

theorem Returns.initial {args : Env m} (derived : Returns f f args n v) :
    drive f (n+1) (enter args) = .answer v := derived.resume [] []

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
