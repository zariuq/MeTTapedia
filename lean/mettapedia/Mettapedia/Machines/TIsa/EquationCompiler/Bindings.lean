module

public import Mettapedia.Machines.TIsa.EquationCompiler.Locations

/-!
# Computing a lexical binding into a place

The body of a binder has one more name. Its old names are carried
under `some`, the new one under `none`. The chosen branch alone runs.
A subcomputation can use all the later places and gives them back
before its caller enters the next scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X L V : Type}

def extend (s : X → V) (w : V) : Option X → V := fun x => x.elim w s

inductive Value (V : Type) : Type → Type 1 where
  | answer {X : Type} (e : Expr X V) : Value V X
  | choose {X : Type} (test : Expr X V) (truth : V → Bool) (a b : Value V X) : Value V X
  | bind {X : Type} (a : Value V X) (b : Value V (Option X)) : Value V X
  | other {X : Type} : Value V X

def Value.eval : {X : Type} → Value V X → (X → V) → Option V
  | _, .answer e, s => e.eval s
  | _, .choose e truth a b, s => do
    let x ← e.eval s
    if truth x then a.eval s else b.eval s
  | _, .bind a b, s => do
    let w ← a.eval s
    b.eval (extend s w)
  | _, .other, _ => none

def Value.put : {X : Type} → Value V X → Layout X L → L → Block L V
  | _, .answer e, ρ, d => .set d (e.rename ρ.name)
  | _, .choose e truth a b, ρ, d =>
    .branch (e.rename ρ.name) truth (a.put ρ d) (b.put ρ d)
  | _, .bind a b, ρ, d => .seq (a.put ρ.reserve (ρ.spare 0)) (b.put ρ.push d)
  | _, .other, _, _ => .decline

variable [DecidableEq L]

theorem Block.Keeps.branch {a b : Block L V} {e : Expr L V} {truth : V → Bool} {y : L}
    (l : a.Keeps y) (r : b.Keeps y) : (Block.branch e truth a b).Keeps y := by
  intro s t run
  obtain ⟨x,_,eq⟩ := Option.bind_eq_some_iff.mp run
  change (if truth x then a.run s else b.run s) = some t at eq
  split at eq
  · exact l _ _ eq
  · exact r _ _ eq

theorem Value.keeps (v : Value V X) (ρ : Layout X L) {d y : L}
    (away : ∀ i, ρ.spare i ≠ y) (other : d ≠ y) : (v.put ρ d).Keeps y := by
  induction v generalizing d with
  | answer => exact .set other
  | choose _ _ _ _ ha hb => exact .branch (ha _ away other) (hb _ away other)
  | other => intro _ _ bad; cases bad
  | bind a b ha hb =>
    exact .seq (ha ρ.reserve (fun i => away (i+1)) (away 0))
      (hb ρ.push (fun i => away (i+1)) other)

theorem Value.scope {v : Value V X} {ρ : Layout X L} {s t : L → V}
    (run : (v.put ρ.reserve (ρ.spare 0)).run s = some t) :
    ρ.push.read t = extend (ρ.read s) (t (ρ.spare 0)) := by
  funext x
  cases x with
  | none => rfl
  | some i =>
    exact v.keeps ρ.reserve (y := ρ.name i) (fun j => (ρ.apart i (j+1)).symm)
      (ρ.apart i 0).symm s t run

theorem Value.placed (v : Value V X) (ρ : Layout X L) (s : L → V) {d : L}
    (dst : ρ.Outside d) :
    ((v.put ρ d).run s).map (fun t => t d) = v.eval (ρ.read s) := by
  induction v generalizing s d with
  | answer e =>
    rw [put,Block.run,Expr.rename_eval,eval]
    change ((e.eval (ρ.read s)).map _).map _ = _
    cases e.eval (ρ.read s) <;> simp
  | other => rfl
  | choose e truth a b ha hb =>
    rw [put,Block.run,Expr.rename_eval,eval]
    change ((e.eval (ρ.read s)).bind _).map _ = _
    cases e.eval (ρ.read s) with
    | none => rfl
    | some x =>
      simp only [Option.bind_some,Bind.bind]
      split
      · exact ha _ _ dst
      · exact hb _ _ dst
  | bind a b ha hb =>
    have step := ha ρ.reserve s ρ.held
    change _ = a.eval (ρ.read s) at step
    rw [put,Block.run,eval,← step]
    cases run : (a.put ρ.reserve (ρ.spare 0)).run s with
    | none => rfl
    | some t =>
      simp only [Option.map_some,Option.bind_some,Bind.bind]
      rw [hb _ _ dst.push,scope run]

end Mettapedia.Machines.TIsa.EquationCompiler
