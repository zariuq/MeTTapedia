module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Destinations
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Closures

/-!
# Calls and suspended lexical continuations

The group equations give a result and charge one unit for each
transfer to another turn, including delivery to a waiting binder.
Function names remain lexical at this level. In particular there
are no return labels, register numbers or stack slots in a closure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Env operands)

variable {F : Type} {sig : Signature F} {d : Nat}

structure Call (sig : Signature F) where
  name : F
  args : Env (sig.arity name)

structure Waiting (sig : Signature F) where
  depth : Nat
  saved : Env depth
  body : Code sig (depth+1)

inductive Job (sig : Signature F) where
  | start (input : Call sig) (rest : List (Waiting sig))
  | resume (k : Waiting sig) (v : Word) (rest : List (Waiting sig))

inductive Response (A : Type*) where
  | answer (v : Word)
  | handoff
  | pause (a : A)

abbrev Exit (sig : Signature F) := Response (Job sig)

inductive Returns (code : Family sig) :
    {d : Nat} → Code sig d → Env d → Nat → Word → Prop where
  | answer {d : Nat} {e : Expr (Fin d) Word} {x : Env d} {v} :
      e.eval x = some v → Returns code (.answer e) x 0 v
  | branch {d : Nat} {e : Expr (Fin d) Word} {truth : Word → Bool}
      {a b : Code sig d} {x : Env d} {v n out} : e.eval x = some v →
      Returns code (if truth v then a else b) x n out →
      Returns code (.choose e truth a b) x n out
  | assign {d : Nat} {a : Value Word (Fin d)} {b : Code sig (d+1)} {x : Env d} {v n out} :
      a.eval x = some v → Returns code b (Stack.extend x v) n out → Returns code (.assign a b) x n out
  | call {d : Nat} {c : Transfer sig d} {x : Env d} {y n out} :
      operands c.args x = some y → Returns code (code c.target) y n out →
      Returns code (.again c) x (n+1) out
  | wait {d : Nat} {a : Code sig d} {b : Code sig (d+1)} {x : Env d} {v n k out} :
      Returns code a x n v → Returns code b (Stack.extend x v) k out →
      Returns code (.wait a b) x (n+1+k) out

def deliver (v : Word) : List (Waiting sig) → Exit sig
  | [] => .answer v
  | k::ks => .pause (.resume k v ks)

def turn : {d : Nat} → Code sig d → Env d → List (Waiting sig) → Exit sig
  | _, .answer e, x, ks =>
    match e.eval x with
    | none => .handoff
    | some v => deliver v ks
  | _, .other, _, _ => .handoff
  | _, .choose t truth a b, x, ks =>
    match t.eval x with
    | none => .handoff
    | some v => if truth v then turn a x ks else turn b x ks
  | _, .assign a b, x, ks =>
    match a.eval x with
    | none => .handoff
    | some v => turn b (Stack.extend x v) ks
  | _, .again c, x, ks =>
    match operands c.args x with
    | none => .handoff
    | some y => .pause (.start ⟨c.target,y⟩ ks)
  | d, .wait a b, x, ks => turn a x (⟨d,x,b⟩::ks)

def step (code : Family sig) : Job sig → Exit sig
  | .start ⟨f,x⟩ ks => turn (code f) x ks
  | .resume k v ks => turn k.body (Stack.extend k.saved v) ks

def drive (code : Family sig) : Nat → Exit sig → Exit sig
  | 0, e => e
  | n+1, .pause job => drive code n (step code job)
  | _+1, .answer v => .answer v
  | _+1, .handoff => .handoff

theorem drive_answer (code : Family sig) (n : Nat) (v : Word) :
    drive code n (.answer v) = .answer v := by cases n <;> rfl

theorem drive_back (code : Family sig) (n : Nat) :
    drive code n .handoff = .handoff := by cases n <;> rfl

theorem drive_add (code : Family sig) (n k : Nat) (input : Exit sig) :
    drive code (n+k) input = drive code k (drive code n input) := by
  induction n generalizing input with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add]
    cases input with
    | pause job => exact ih (step code job)
    | answer => simp only [drive_answer]
    | handoff => simp only [drive_back]

variable {code : Family sig} {b : Code sig d} {x : Env d} {n : Nat} {v : Word}

theorem Returns.resume (derived : Returns code b x n v) (ks : List (Waiting sig)) :
    drive code n (turn b x ks) = deliver v ks := by
  induction derived generalizing ks with
  | answer ok => rw [turn,ok]; rfl
  | @branch d e truth a b x y k out ok _ ih =>
    rw [turn,ok]
    cases h : truth y <;> simpa only [h,Bool.false_eq_true,↓reduceIte] using ih ks
  | assign ok _ ih => rw [turn,ok];exact ih _
  | call ok _ ih => rw [turn,ok];exact ih _
  | @wait d a b x y n k out _ _ first second =>
    rw [turn,drive_add _ (n+1) k,drive_add _ n 1,first]
    exact second ks

def enter (c : Call sig) : Exit sig := .pause (.start c [])

theorem Returns.initial {c : Call sig} (derived : Returns code (code c.name) c.args n v) :
    drive code (n+1) (enter c) = .answer v := derived.resume []

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
