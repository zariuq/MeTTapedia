module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Simultaneous updates with checked expressions

A new argument may read several old parameters and may fail, for
example on overflow. A ready assignment can go first. If none is
ready, evaluate one right hand side but postpone the write, giving
the rest of the schedule one fewer assignment. The postponed value
is scoped, so different cycles can have different waiting values.

The parallel move problem for copies is studied by Rideau, Serpette
and Leroy in [Tilting at Windmills with Coq](https://xavierleroy.org/publi/parallel-move.pdf).
The result here allows arbitrarily many operands. There is no global
one-temporary assertion for these expressions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X V : Type}

/-- A right hand side with explicit reads. All its effects are
contained in the optional result. -/
inductive Expr (X V : Type) where
  | num (v : V)
  | var (x : X)
  | pair (op : V → V → Option V) (left right : Expr X V)

def Expr.reads : Expr X V → List X
  | .num _ => []
  | .var x => [x]
  | .pair _ a b => a.reads ++ b.reads

def Expr.eval (env : X → V) : Expr X V → Option V
  | .num v => some v
  | .var x => some (env x)
  | .pair f a b => do f (← a.eval env) (← b.eval env)

theorem Expr.agree (e : Expr X V) {s t : X → V}
    (same : ∀ x ∈ e.reads, s x = t x) : e.eval s = e.eval t := by
  induction e with
  | num => rfl
  | var x => exact congrArg some (same x List.mem_cons_self)
  | pair f a b ha hb =>
    rw [eval, eval, ha (fun i m => same i (List.mem_append_left _ m)),
      hb (fun i m => same i (List.mem_append_right _ m))]

structure Move (X V : Type) where
  dst : X
  rhs : Expr X V

abbrev Moves (X V : Type) := List (Move X V)

def Ready (x : X) (ms : Moves X V) := ∀ a ∈ ms, x ∉ a.rhs.reads

variable [DecidableEq X]

/-- Every read in a simultaneous update sees the original inputs. -/
def together (s : X → V) : Moves X V → Option (X → V)
  | [] => some s
  | m :: ms => do
    let v ← m.rhs.eval s
    let out ← together s ms
    return Function.update out m.dst v

inductive Plan (X V : Type) where
  | done
  | early (m : Move X V) (rest : Plan X V)
  | wait (m : Move X V) (rest : Plan X V)

def Plan.run : Plan X V → (X → V) → Option (X → V)
  | .done, s => some s
  | .early m p, s => do
    let v ← m.rhs.eval s
    p.run (Function.update s m.dst v)
  | .wait m p, s => do
    let v ← m.rhs.eval s
    let out ← p.run s
    return Function.update out m.dst v

/-- All legal choices of a ready element are covered. Waiting is sound
even if a more economical choice was available. -/
inductive Moved : Moves X V → Plan X V → Prop
  | done : Moved [] .done
  | early {ms m rest p} : ms.Perm (m :: rest) → Ready m.dst rest →
      Moved rest p → Moved ms (.early m p)
  | wait {m ms p} : Moved ms p → Moved (m :: ms) (.wait m p)

theorem reorder {xs ys : Moves X V} (perm : xs.Perm ys)
    (unique : (xs.map Move.dst).Nodup) (s : X → V) :
    together s xs = together s ys := by
  induction perm with
  | nil => rfl
  | cons m h ih =>
    rw [together, together, ih (List.nodup_cons.mp unique).2]
  | swap a b ms =>
    have diff : b.dst ≠ a.dst := by
      exact fun eq => (List.nodup_cons.mp unique).1 (List.mem_cons.mpr (.inl eq))
    cases ha : a.rhs.eval s <;> cases hb : b.rhs.eval s <;> cases hm : together s ms <;>
      simp [together,ha,hb,hm,Function.update_comm diff]
  | trans p q hp hq => exact (hp unique).trans (hq ((p.map Move.dst).nodup_iff.mp unique))

theorem untouched (s : X → V) (x : X) (v : V) (ms : Moves X V)
    (away : x ∉ ms.map Move.dst) (unread : Ready x ms) :
    together (Function.update s x v) ms =
      (together s ms).map (fun out => Function.update out x v) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at away
    have same : m.rhs.eval (Function.update s x v) = m.rhs.eval s := by
      apply Expr.agree
      intro i mem
      exact Function.update_of_ne (show i ≠ x from fun eq =>
        unread m List.mem_cons_self (eq ▸ mem)) _ _
    rw [together, same, ih away.2 (fun a h => unread a (List.mem_cons_of_mem _ h)), together]
    cases m.rhs.eval s <;> cases together s ms <;> simp [Function.update_comm away.1]

theorem Moved.correct {ms : Moves X V} {p : Plan X V} (ok : Moved ms p)
    (unique : (ms.map Move.dst).Nodup) (s : X → V) :
    p.run s = together s ms := by
  induction ok generalizing s with
  | done => rfl
  | @early ms m rest p perm ready _ ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp ((perm.map Move.dst).nodup_iff.mp unique)
    rw [reorder perm unique, Plan.run, together]
    cases m.rhs.eval s with
    | none => rfl
    | some v =>
      change p.run (Function.update s m.dst v) = _
      rw [ih tail, untouched _ _ _ _ away ready]
      cases together s rest <;> rfl
  | wait _ ih =>
    rw [Plan.run, together, ih (List.nodup_cons.mp unique).2]

end Mettapedia.Machines.TIsa.EquationCompiler
