module

public import Mettapedia.Machines.TIsa.EquationCompiler.Schedule
public import Mathlib.Data.Nat.Basic

/-!
# Lexical names in registers and private frame words

A placement names the live variables and the successive places available
to a local binder. A waiting assignment gets its own place. The frame
condition proves that a nested wait cannot overwrite it. Once its body
has ended the same place is available again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X Y L V : Type}

def Expr.rename (ρ : X → Y) : Expr X V → Expr Y V
  | .num v => .num v
  | .var x => .var (ρ x)
  | .pair f a b => .pair f (a.rename ρ) (b.rename ρ)

theorem Expr.rename_eval (ρ : X → Y) (s : Y → V) (a : Expr X V) :
    (a.rename ρ).eval s = a.eval (s ∘ ρ) := by
  induction a <;> simp_all [rename,eval]

/-- Every inhabitant represents one choice of register or frame word.
An ordinal in the free part is relative to the current scope. -/
structure Layout (X L : Type) where
  name : X → L
  spare : Nat → L
  unique : Function.Injective name
  distinct : Function.Injective spare
  apart : ∀ x i, name x ≠ spare i

namespace Layout

def reserve (ρ : Layout X L) : Layout X L where
  name := ρ.name
  spare n := ρ.spare (n+1)
  unique := ρ.unique
  distinct := fun _ _ h => Nat.succ.inj (ρ.distinct h)
  apart x i := ρ.apart x (i+1)

def push (ρ : Layout X L) : Layout (Option X) L where
  name x := x.elim (ρ.spare 0) ρ.name
  spare := ρ.reserve.spare
  unique := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact (ρ.apart _ _ h.symm).elim
    · exact (ρ.apart _ _ h).elim
    · exact congrArg some (ρ.unique h)
  distinct := ρ.reserve.distinct
  apart x i := by
    cases x with
    | none => exact fun h => Nat.zero_ne_add_one i (ρ.distinct h)
    | some x => exact ρ.apart x (i+1)

def read (ρ : Layout X L) (s : L → V) : X → V := s ∘ ρ.name

def Outside (ρ : Layout X L) (y : L) :=
  (∀ x, ρ.name x ≠ y) ∧ (∀ i, ρ.spare i ≠ y)

theorem Outside.reserve {ρ : Layout X L} {y : L} (h : Outside ρ y) :
    Outside ρ.reserve y := ⟨h.1,fun i => h.2 (i+1)⟩

theorem Outside.push {ρ : Layout X L} {y : L} (h : Outside ρ y) :
    Outside ρ.push y := by
  refine ⟨?_,fun i => h.2 (i+1)⟩
  rintro (_|x)
  · exact h.2 0
  · exact h.1 x

theorem held (ρ : Layout X L) : Outside ρ.reserve (ρ.spare 0) :=
  ⟨fun x => ρ.apart x 0,fun _ h => Nat.succ_ne_zero _ (ρ.distinct h)⟩

variable [DecidableEq X] [DecidableEq L]

theorem write (ρ : Layout X L) (s : L → V) (x : X) (v : V) :
    ρ.read (Function.update s (ρ.name x) v) = Function.update (ρ.read s) x v := by
  funext y
  by_cases same : y = x
  · subst y; simp [read]
  · simp [read, same, Function.update_of_ne (ρ.unique.ne same)]

omit [DecidableEq X] in
theorem saved (ρ : Layout X L) (s : L → V) (v : V) :
    ρ.reserve.read (Function.update s (ρ.spare 0) v) = ρ.read s :=
  funext fun x => Function.update_of_ne (ρ.apart x 0) _ _

end Layout

inductive Block (L V : Type) where
  | skip
  | set (dst : L) (rhs : Expr L V)
  | seq (a b : Block L V)
  | branch (test : Expr L V) (truth : V → Bool) (a b : Block L V)
  | decline

variable [DecidableEq L]

def Block.run : Block L V → (L → V) → Option (L → V)
  | .skip, s => some s
  | .set i a, s => (a.eval s).map (Function.update s i)
  | .seq a b, s => (a.run s).bind b.run
  | .branch t truth a b, s => do
    let x ← t.eval s
    if truth x then a.run s else b.run s
  | .decline, _ => none

def Block.Keeps (c : Block L V) (y : L) :=
  ∀ s t, c.run s = some t → t y = s y

theorem Block.Keeps.seq {a b : Block L V} {y : L}
    (l : a.Keeps y) (r : b.Keeps y) : (Block.seq a b).Keeps y := by
  intro s t run
  obtain ⟨u,h,k⟩ := Option.bind_eq_some_iff.mp run
  exact (r u t k).trans (l s u h)

theorem Block.Keeps.set {x y : L} {a : Expr L V} (ne : x ≠ y) :
    (Block.set x a).Keeps y := by
  intro s t run
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp run
  exact Function.update_of_ne ne.symm _ _

def Plan.emit : Plan X V → Layout X L → Block L V
  | .done, _ => .skip
  | .early m p, ρ => .seq (.set (ρ.name m.dst) (m.rhs.rename ρ.name)) (p.emit ρ)
  | .wait m p, ρ => .seq (.set (ρ.spare 0) (m.rhs.rename ρ.name))
      (.seq (p.emit ρ.reserve) (.set (ρ.name m.dst) (.var (ρ.spare 0))))

theorem Plan.keeps (p : Plan X V) (ρ : Layout X L) {y : L} (away : ρ.Outside y) :
    (p.emit ρ).Keeps y := by
  induction p generalizing ρ with
  | done =>
    intro s t h
    cases h
    rfl
  | early m p ih => exact .seq (.set (away.1 m.dst)) (ih _ away)
  | wait m p ih =>
    exact .seq (.set (away.2 0)) (.seq (ih _ away.reserve) (.set (away.1 m.dst)))

variable [DecidableEq X]

theorem Plan.placed (p : Plan X V) (ρ : Layout X L) (s : L → V) :
    ((p.emit ρ).run s).map ρ.read = p.run (ρ.read s) := by
  induction p generalizing ρ s with
  | done => rfl
  | early m p ih =>
    simp only [emit, Block.run, Expr.rename_eval, Plan.run]
    change (((m.rhs.eval (ρ.read s)).map _).bind _).map _ = _
    cases m.rhs.eval (ρ.read s) with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.bind_some,bind]
      rw [ih, Layout.write]
  | wait m p ih =>
    simp only [emit, Block.run, Expr.rename_eval, Plan.run]
    change (((m.rhs.eval (ρ.read s)).map _).bind _).map _ = _
    cases m.rhs.eval (ρ.read s) with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.bind_some,bind]
      have prev := ih ρ.reserve (Function.update s (ρ.spare 0) v)
      rw [ρ.saved] at prev
      rw [← prev]
      cases eq : (p.emit ρ.reserve).run (Function.update s (ρ.spare 0) v) with
      | none => rfl
      | some t =>
        have kept := p.keeps _ ρ.held _ _ eq
        rw [Function.update_self] at kept
        simp only [Option.map_some,Option.bind_some,Expr.eval,kept,Layout.write]
        rfl

theorem placed_moves (ms : Moves X V) (unique : (ms.map Move.dst).Nodup)
    (ρ : Layout X L) (s : L → V) :
    (((schedule ms).emit ρ).run s).map ρ.read = together (ρ.read s) ms := by
  rw [Plan.placed,scheduled_correct ms unique]

end Mettapedia.Machines.TIsa.EquationCompiler
