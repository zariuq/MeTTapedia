module

public import Mettapedia.Languages.MeTTa.Relay.EquationRecursion
public import Mettapedia.Languages.MeTTa.Relay.IntegerMethod

/-!
# Specializing recursion with a changing parameter

At depth k retain how the function acts on *any* second argument.
For the binary natural equation language the action is a translation
or a constant. This is stronger than memoizing the result at one point.
Its composition law turns nested calls into a single loop that can use
the same register machine as ordinary integer methods.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.EquationMethod

open EquationRecursion

structure Action where
  gain : ℕ
  offset : ℕ
  deriving DecidableEq

def Action.atInput (p : Action) (x : ℕ) := p.gain * x + p.offset

def compose (outer inner : Action) : Action :=
  ⟨outer.gain * inner.gain, outer.gain * inner.offset + outer.offset⟩

theorem at_compose (f g : Action) (x : ℕ) :
    (compose f g).atInput x = f.atInput (g.atInput x) := by
  simp [Action.atInput, compose, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Any observation that can predict answers at every argument can
recover both entries. Observing zero alone loses the gain. -/
theorem recover (f g : Action) :
    (∀ x, f.atInput x = g.atInput x) ↔
      f.atInput 0 = g.atInput 0 ∧ f.atInput 1 = g.atInput 1 := by
  constructor
  · intro h
    exact ⟨h 0,h 1⟩
  · obtain ⟨a,b⟩ := f
    obtain ⟨c,d⟩ := g
    simp only [Action.atInput, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    rintro ⟨rfl,h⟩ x
    rw [Nat.add_right_cancel h]

def summarize {b : Bool} (k : ℕ) (prior : Action) : Body b → Action
  | .zero => ⟨0,0⟩
  | .argument => ⟨1,0⟩
  | .previous => ⟨0,k⟩
  | .succ u => let p := summarize k prior u; ⟨p.gain,p.offset+1⟩
  | .call u => compose prior (summarize k prior u)

theorem summarize_correct {b : Bool} (body : Body b) (k x : ℕ) (prior : Action) :
    (summarize k prior body).atInput x = body.read k prior.atInput x := by
  induction body with
  | call _ ih => rw [summarize, Body.read, at_compose, ih]
  | succ _ ih => simpa [summarize, Body.read, Action.atInput, Nat.add_assoc] using (congrArg Nat.succ ih)
  | _ => simp [summarize, Body.read, Action.atInput]

def atDepth (z : Body false) (s : Body true) : ℕ → Action
  | 0 => summarize 0 ⟨1,0⟩ z
  | n+1 => summarize n (atDepth z s n) s

theorem atDepth_correct (z : Body false) (s : Body true) (n : ℕ) :
    (atDepth z s n).atInput = eval z s n := by
  induction n with
  | zero =>
    funext x
    rw [atDepth, summarize_correct, EquationRecursion.eval]
    have h : (Action.mk 1 0).atInput = id := by funext y; simp [Action.atInput]
    rw [h]
  | succ n ih =>
    funext x
    rw [atDepth, summarize_correct, EquationRecursion.eval, ih]

theorem gain_bound {b : Bool} (k : ℕ) (u : Body b) (p : Action) (h : p.gain ≤ 1) :
    (summarize k p u).gain ≤ 1 := by
  induction u with
  | call _ ih => exact Nat.mul_le_mul h ih
  | succ _ ih => exact ih
  | _ => simp [summarize]

theorem constant_or_translation (z : Body false) (s : Body true) (n : ℕ) :
    (∀ x, eval z s n x = eval z s n 0) ∨ (∀ x, eval z s n x = x + eval z s n 0) := by
  have bound : (atDepth z s n).gain ≤ 1 := by
    induction n with
    | zero => exact gain_bound _ z _ (by decide)
    | succ k ih => exact gain_bound k s _ ih
  rw [← atDepth_correct]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with h | h <;> simp [Action.atInput, h]

theorem one_point_loses_input :
    eval .zero .zero 0 0 = eval .argument .zero 0 0 ∧
    eval .zero .zero 0 1 ≠ eval .argument .zero 0 1 := by decide

open Mettapedia.Machines.RegisterCode Mettapedia.Machines.RegisterCode.Refinement
open IntegerMethod

inductive Label where
  | entry | scan
  deriving DecidableEq

abbrev Expr := IntegerMethod.Body Label

/-- At a step, slots 0 through 3 are the remaining depth,
predecessor, prior gain and prior offset. -/
def coefficients {b : Bool} : EquationRecursion.Body b → Expr × Expr
  | .zero => (.lit 0,.lit 0)
  | .argument => (.lit 1,.lit 0)
  | .previous => (.lit 0,.slot 1)
  | .succ u =>
    let (a,b) := coefficients u
    (a,.op .add [b,.lit 1])
  | .call u =>
    let (a,b) := coefficients u
    (.op .mul [.slot 2,a], .op .add [.op .mul [.slot 2,b],.slot 3])

def loop (s : EquationRecursion.Body true) (x : ℕ) : Expr :=
  let (a,b) := coefficients s
  .ite (.op .le [.slot 0,.lit 0])
    (.op .add [.op .mul [.slot 2,.lit x],.slot 3])
    (.call .scan [.op .sub [.slot 0,.lit 1],.op .add [.slot 1,.lit 1],a,b])

variable (z : EquationRecursion.Body false) (s : EquationRecursion.Body true) (x : ℕ)

def code : Label → Expr
  | .entry =>
    let start := summarize 0 ⟨1,0⟩ z
    .call .scan [.slot 0,.lit 0,.lit start.gain,.lit start.offset]
  | .scan => loop s x

def arity : Label → ℕ
  | .entry => 1
  | .scan => 4

def table : Lookup Label := fun h vs =>
  if vs.length = arity h then
    some ⟨code z s x h, arity h, Finset.range (arity h), fun i => vs[i]?⟩
  else none

theorem coefficients_scoped {b : Bool} (s : EquationRecursion.Body b) (π : Patterns Empty) :
    Scoped π 4 (Finset.range 4) (coefficients s).1 ∧
    Scoped π 4 (Finset.range 4) (coefficients s).2 := by
  induction s with
  | argument | zero | previous => simp [coefficients,Scoped]
  | succ u ih | call u ih => simp [coefficients, Scoped, ScopedArgs, ih]

theorem table_scoped : EntersScoped (semantics (table z s x)) := by
  intro h vs e entered
  change table z s x h vs = some e at entered
  unfold table at entered
  split at entered
  · cases entered
    cases h <;> simp [arity, code, loop, Scoped, ScopedArgs, (coefficients_scoped s _).1,
      (coefficients_scoped s _).2]
  · contradiction

def slots (n k : ℕ) (p : Action) : List Value := [.num n,.num k,.num p.gain,.num p.offset]
def frame (n k : ℕ) (p : Action) : Regs Value := fun i => (slots n k p)[i]?

open Mettapedia.Machines
theorem coefficients_correct {b : Bool} (s : EquationRecursion.Body b) (lookup : Lookup Label) (ans : Label → List Value → Option Value)
    (n k : ℕ) (p : Action) :
    let run := RegisterCode.eval (semantics lookup) ans (frame n k p)
    run (coefficients s).1 = some (.num (summarize k p s).gain,frame n k p) ∧
    run (coefficients s).2 = some (.num (summarize k p s).offset,frame n k p) := by
  dsimp only
  induction s with
  | argument | zero | previous => exact ⟨rfl,rfl⟩
  | succ u ih | call u ih =>
    simp only [semantics] at ih
    simp [coefficients, RegisterCode.eval, evalList, ih, summarize, compose, semantics, frame,
      slots, exactOp, arithmetic]

abbrev execute := nodeAnswer (semantics (table z s x))

theorem stop (k : ℕ) (p : Action) (fuel : ℕ) :
    execute z s x (fuel+1) .scan (slots 0 k p) = some (.num (p.atInput x)) := by
  simp [execute, nodeAnswer, semantics, table, slots, code, arity, loop,
    RegisterCode.eval, evalList, exactOp, arithmetic, Action.atInput]

theorem tick (left k fuel : ℕ) (p : Action) :
    execute z s x (fuel+1) .scan (slots (left+1) k p) =
      execute z s x fuel .scan (slots left (k+1) (summarize k p s)) := by
  have ops := coefficients_correct s (table z s x) (execute z s x fuel) (left+1) k p
  unfold execute semantics frame slots at ops
  simp at ops
  simp [execute, nodeAnswer, semantics, table, slots, code, arity, loop,
    RegisterCode.eval, evalList, exactOp, arithmetic, ops, Function.comp_def, Int.not_lt.mpr (Int.natCast_nonneg left)]

theorem loop_answer (left k fuel : ℕ) :
    execute z s x (fuel+left+1) .scan (slots left k (atDepth z s k)) =
      some (.num (EquationRecursion.eval z s (k+left) x)) := by
  induction left generalizing k with
  | zero =>
    rw [stop, atDepth_correct, Nat.add_zero]
  | succ left ih =>
    rw [show fuel + left.succ = fuel + left + 1 from rfl, tick, ← atDepth]
    rw [ih, show k + 1 + left = k + (left+1) by omega]

theorem entry (n fuel : ℕ) :
    execute z s x (fuel+1) .entry [.num n] =
      execute z s x fuel .scan (slots n 0 (atDepth z s 0)) := by
  simp [execute, nodeAnswer, semantics, table, slots, code, arity, atDepth,
    RegisterCode.eval, evalList, Function.comp_def]

theorem node_answer (n fuel : ℕ) :
    execute z s x (fuel+n+2) .entry [.num n] =
      some (.num (EquationRecursion.eval z s n x)) := by
  rw [entry, loop_answer, Nat.zero_add]

theorem guarded_exact (junk : ℕ → Label → List Value → Regs Value) (n fuel : ℕ) :
    dispatch (portion (table z s x) (fun _ => true)) fuse junk (fuel+n+2) .entry [.num n] =
      some (.num (EquationRecursion.eval z s n x)) :=
  (dispatch_exact _ _ junk (table_scoped z s x) (fuel+n+2) .entry [.num n]).trans
    (node_answer z s x n fuel)

theorem insufficient_scan (left k fuel : ℕ) (p : Action) (short : fuel ≤ left) :
    execute z s x fuel .scan (slots left k p) = none := by
  induction fuel generalizing left k p with
  | zero => rfl
  | succ fuel ih =>
    cases left with
    | zero => omega
    | succ left =>
      rw [tick]
      exact ih left _ _ (by omega)

theorem succeeds_iff (junk : ℕ → Label → List Value → Regs Value) (n fuel : ℕ) (v : Value) :
    dispatch (portion (table z s x) (fun _ => true)) fuse junk fuel .entry [.num n] = some v ↔
      n+2 ≤ fuel ∧ v = .num (EquationRecursion.eval z s n x) := by
  by_cases enough : n+2 ≤ fuel
  · have eq := guarded_exact z s x junk n (fuel - (n+2))
    rw [show fuel - (n+2) + n + 2 = fuel by omega] at eq
    rw [eq, Option.some.injEq, and_iff_right enough, eq_comm]
  · rw [dispatch_exact _ _ _ (table_scoped z s x)]
    change execute z s x fuel .entry [.num n] = some v ↔ _
    cases fuel with
    | zero => simp [execute, nodeAnswer]
    | succ fuel =>
      rw [entry, insufficient_scan z s x n 0 fuel _ (by omega)]
      simp [enough]

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativePrimitiveRecursion
open CumulativePiSigmaId.NativeNaturalVectorFamilies

/-- The two compilers have a common mathematical observation, without
identifying their terms, their costs, or their representations. -/
theorem agreement (junk : ℕ → Label → List Value → Regs Value) (n fuel : ℕ) :
    let source := EquationRecursion.compile z s
    let y := EquationRecursion.eval z s n x
    ParameterizedPiSigmaId.Presentation.HasType rules .nil source
      (.pi natTm EquationRecursion.arrow) ∧
    Computes (.app (.app source (numeral n)) (numeral x)) (numeral y) ∧
    dispatch (portion (table z s x) (fun _ => true)) fuse junk (fuel+n+2)
      .entry [.num n] = some (.num y) :=
  ⟨well_typed z s, correct z s n x, guarded_exact z s x junk n fuel⟩

theorem discarded_argument :
    let body : EquationRecursion.Body true := .succ (.call (.succ (.succ .argument)))
    EquationRecursion.eval (.succ .zero) body 3 19 = 4 ∧
    EquationRecursion.eval (.succ .argument) body 3 19 = 29 := by decide

end Mettapedia.Languages.MeTTa.Relay.EquationMethod
