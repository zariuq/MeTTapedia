module

public import Mettapedia.Machines.TIsa.EquationCompiler.Bindings
public import Mettapedia.Machines.TIsa.EquationCompiler.Unchanged

/-!
# From a function body to one executable turn

A call at the end of a branch produces the next parameter values.
Bindings have lexical scope and only the selected branch is evaluated.
A failed checked operation and an unimplemented expression both
hand the current turn to the language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X Y L V : Type}

inductive Result (X V : Type) where
  | answer (value : V)
  | again (values : X → V)
  | elsewhere

namespace Result

def read (r : Y → X) : Result X V → Result Y V
  | .answer v => .answer v
  | .again values => .again (values ∘ r)
  | .elsewhere => .elsewhere

theorem read_read {Z : Type} (x : Result X V) (r : Y → X) (s : Z → Y) :
    (x.read r).read s = x.read (r ∘ s) := by cases x <;> rfl

def finish : Option V → Result X V
  | some v => .answer v
  | none => .elsewhere

def recur : Option (X → V) → Result X V
  | some t => .again t
  | none => .elsewhere

theorem read_finish (r : Y → X) (v : Option V) :
    (finish v).read r = finish v := by cases v <;> rfl

theorem read_recur (r : Y → X) (v : Option (X → V)) :
    (recur v).read r = recur (v.map fun s => s ∘ r) := by cases v <;> rfl

end Result

/-- At the root the names are the distinct parameters. Under a binder
an additional local is present. Returning to the head forgets it. -/
inductive Body (V : Type) : Type → Type 1 where
  | answer {X : Type} (e : Expr X V) : Body V X
  | choose {X : Type} (test : Expr X V) (truth : V → Bool) (a b : Body V X) : Body V X
  | bind {X : Type} (a : Value V X) (b : Body V (Option X)) : Body V X
  | again {X : Type} (assignments : Moves X V) : Body V X
  | other {X : Type} : Body V X

def Body.Valid : {X : Type} → Body V X → Prop
  | _, .answer _ | _, .other => True
  | _, .choose _ _ a b => a.Valid ∧ b.Valid
  | _, .bind _ b => b.Valid
  | _, .again ms => (ms.map Move.dst).Nodup

def Body.eval : {X : Type} → [DecidableEq X] → Body V X → (X → V) → Result X V
  | _, _, .answer e, s => .finish (e.eval s)
  | _, _, .choose e truth a b, s =>
    match e.eval s with
    | none => .elsewhere
    | some x => if truth x then a.eval s else b.eval s
  | _, _, .bind v b, s =>
    match v.eval s with
    | none => .elsewhere
    | some x => (b.eval (extend s x)).read some
  | _, _, .again ms, s => .recur (together s ms)
  | _, _, .other, _ => .elsewhere

/-- A block updates active places. The final instruction chooses
between publishing a word, taking the back edge and returning control. -/
inductive Turn (L V : Type) where
  | answer (e : Expr L V)
  | choose (test : Expr L V) (truth : V → Bool) (a b : Turn L V)
  | seq (code : Block L V) (next : Turn L V)
  | back (code : Block L V)
  | elsewhere

def Turn.run [DecidableEq L] : Turn L V → (L → V) → Result L V
  | .answer e, s => .finish (e.eval s)
  | .choose e truth a b, s =>
    match e.eval s with
    | none => .elsewhere
    | some x => if truth x then a.run s else b.run s
  | .seq block next, s =>
    match block.run s with
    | none => .elsewhere
    | some t => next.run t
  | .back code, s => .recur (code.run s)
  | .elsewhere, _ => .elsewhere

def Body.compile : {X : Type} → [DecidableEq X] → Body V X → Layout X L → Turn L V
  | _, _, .answer e, ρ => .answer (e.rename ρ.name)
  | _, _, .choose e truth a b, ρ =>
    .choose (e.rename ρ.name) truth (a.compile ρ) (b.compile ρ)
  | _, _, .bind a b, ρ =>
    .seq (a.put ρ.reserve (ρ.spare 0)) (b.compile ρ.push)
  | _, _, .again ms, ρ => .back ((schedule (changes ms)).emit ρ)
  | _, _, .other, _ => .elsewhere

variable [instX : DecidableEq X] [DecidableEq L]

theorem Body.turn (b : Body V X) (valid : b.Valid) (ρ : Layout X L) (s : L → V) :
    ((b.compile ρ).run s).read ρ.name = b.eval (ρ.read s) := by
  revert valid ρ s
  revert instX
  induction b <;> intro dec valid ρ s
  case answer e =>
    rw [compile,Turn.run,Expr.rename_eval,Result.read_finish]; rfl
  case other => rfl
  case again ms =>
    rw [compile,Turn.run,Result.read_recur,eval]
    change Result.recur (Option.map ρ.read _) = _
    rw [placed_moves _ (changes_unique valid), omission valid]
  case choose e truth a b ha hb =>
    rw [compile,Turn.run,Expr.rename_eval,eval]
    have same : s ∘ ρ.name = ρ.read s := rfl
    rw [same]
    cases e.eval (ρ.read s) with
    | none => rfl
    | some x =>
      cases hx : truth x
      · simp only [hx,Bool.false_eq_true,↓reduceIte]
        exact hb valid.2 ρ s
      · simp only [hx,↓reduceIte]
        exact ha valid.1 ρ s
  case bind a b ih =>
    rw [compile,Turn.run,eval]
    have step := a.placed ρ.reserve s ρ.held
    change _ = a.eval (ρ.read s) at step
    rw [← step]
    cases run : (a.put ρ.reserve (ρ.spare 0)).run s with
    | none => rfl
    | some t =>
      have later := ih valid ρ.push t
      rw [Value.scope run] at later
      exact (Result.read_read _ ρ.push.name some).symm.trans (congrArg (Result.read some) later)

end Mettapedia.Machines.TIsa.EquationCompiler
