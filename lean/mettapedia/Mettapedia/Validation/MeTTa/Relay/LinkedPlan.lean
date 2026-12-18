module

public import Mettapedia.Algebra.NaturalPolynomialComparison
public import Mettapedia.Languages.MeTTa.Relay.LinkedArithmetic
public import Mettapedia.Languages.MeTTa.Relay.ReturnedEvidence
public import Mettapedia.Validation.MeTTa.Relay.EquationMethod

/-!
# Numerical replay of linked plans

The receiver reads every operand, including those of dead writes. Shared
registers are not expanded into syntax trees. Two bounded evaluations
decide equality with a specified affine action on all natural inputs.
Checked-word execution can still decline: the observation includes
retry from the original argument, not cost or the overflow trace.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.LinkedPlan

open Mettapedia.Algebra.NaturalPolynomialLinearity
open Mettapedia.Languages.MeTTa.Relay IntegerMethod LinkedEquations
open Mettapedia.Machines.RegisterCode
open EquationMethod (Block Write Arg Exit Calls instructions fast executeBlock)

structure Arithmetic (α : Type) where
  constant : ℕ → α
  plus : α → α → α
  times : α → α → α

variable {α β : Type}

namespace Arithmetic

def arg (A : Arithmetic α) (r : Regs α) : Arg → Option α
  | .lit n => if n < 0 then none else some (A.constant n.toNat)
  | .reg i => r i

def apply (A : Arithmetic α) (x y : α) : Op → Option α
  | .add => some (A.plus x y)
  | .mul => some (A.times x y)
  | _ => none

def run (A : Arithmetic α) (r : Regs α) : List Write → Exit → Option α
  | [], .result a => A.arg r a
  | [], .again _ => none
  | w :: rest, e => do
    let x ← A.arg r w.left
    let y ← A.arg r w.right
    let z ← A.apply x y w.op
    A.run (Function.update r w.dst (some z)) rest e

def initial (x : α) : Regs α := fun i => if i = 0 then some x else none
def replay (A : Arithmetic α) (b : Block) (x : α) :=
  A.run (initial x) b.writes b.leave

structure Preserves (A : Arithmetic α) (B : Arithmetic β) (f : α → β) : Prop where
  constant : ∀ n, B.constant n = f (A.constant n)
  plus : ∀ x y, B.plus (f x) (f y) = f (A.plus x y)
  times : ∀ x y, B.times (f x) (f y) = f (A.times x y)

variable {A : Arithmetic α} {B : Arithmetic β} {f : α → β}

theorem Preserves.read (ok : Preserves A B f) (r : Regs α) (a : Arg) :
    B.arg (fun i => (r i).map f) a = (A.arg r a).map f := by
  cases a with
  | reg => rfl
  | lit n => simp [arg, ok.constant, apply_ite (Option.map f)]

theorem Preserves.apply (ok : Preserves A B f) (x y : α) (op : Op) :
    B.apply (f x) (f y) op = (A.apply x y op).map f := by
  cases op <;> simp [Arithmetic.apply, ok.plus, ok.times]

theorem Preserves.run (ok : Preserves A B f) (r : Regs α) (ws : List Write) (e : Exit) :
    B.run (fun i => (r i).map f) ws e = (A.run r ws e).map f := by
  induction ws generalizing r with
  | nil => cases e with
    | result => exact ok.read ..
    | again => rfl
  | cons w rest ih =>
    rw [Arithmetic.run, Arithmetic.run, ok.read, ok.read]
    cases A.arg r w.left with
    | none => rfl
    | some x =>
      cases A.arg r w.right with
      | none => rfl
      | some y =>
        simp only [Bind.bind, Option.map_some, Option.bind_some, ok.apply]
        cases A.apply x y w.op with
        | none => rfl
        | some z =>
          have push :
              Function.update (fun i => (r i).map f) w.dst (some (f z)) =
              (fun i => (Function.update r w.dst (some z) i).map f) := by
            funext i
            by_cases h : i = w.dst <;> simp [h]
          simp only [Option.map_some, Option.bind_some, push, ih]

theorem Preserves.replay (ok : Preserves A B f) (b : Block) (n : α) :
    B.replay b (f n) = (A.replay b n).map f := by
  have first : initial (f n) = (fun i => (initial n i).map f) := by
    funext i
    by_cases h : i = 0 <;> simp [initial, h]
  rw [Arithmetic.replay, Arithmetic.replay, first, ok.run]

end Arithmetic

def exactNat : Arithmetic ℕ := ⟨id, Nat.add, Nat.mul⟩
def clip (cap : ℕ) : Arithmetic ℕ :=
  ⟨(min · cap), fun a b => min (a+b) cap, fun a b => min (a*b) cap⟩

theorem clip_preserves (cap : ℕ) : exactNat.Preserves (clip cap) (min · cap) :=
  ⟨fun _ => rfl, cap_add cap, cap_mul cap⟩

abbrev Positive := { p : Map₂ // Polynomial p }

def poly : Arithmetic Positive :=
  ⟨fun c => ⟨_, .constant c⟩, fun a b => ⟨_, .add a.property b.property⟩,
    fun a b => ⟨_, .mul a.property b.property⟩⟩

theorem point_preserves (n : ℕ) :
    poly.Preserves exactNat (fun p => p.val n n) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- No register has to hold a larger integer than the first value that
already exceeds the requested answer. -/
def matchesAt (b : Block) (n expected : ℕ) : Bool :=
  let cap := expected + 1
  decide ((clip cap).replay b (min n cap) = some expected)

theorem matchesAt_iff (b : Block) (n expected : ℕ) :
    matchesAt b n expected = true ↔ exactNat.replay b n = some expected := by
  simp only [matchesAt, decide_eq_true_eq, (clip_preserves (expected+1)).replay]
  cases exactNat.replay b n with
  | none => simp
  | some v => simp [cap_eq_iff (Nat.lt_succ_self expected)]

def compares (b : Block) (c k : ℕ) : Bool :=
  matchesAt b 0 c && matchesAt b (k+1) (c+(k+1)*k)

theorem compares_iff (b : Block) (c k : ℕ) :
    compares b c k = true ↔ ∀ n, exactNat.replay b n = some (c + n*k) := by
  have law (n : ℕ) := (point_preserves n).replay b ⟨_, .left⟩
  change ∀ n : ℕ, exactNat.replay b n = _ at law
  simp only [compares, Bool.and_eq_true, matchesAt_iff, law]
  cases poly.replay b ⟨_, .left⟩ with
  | none => simp
  | some p =>
    simp only [Option.map_some, Option.some.injEq]
    exact p.property.agrees_iff (Nat.lt_succ_self k)

def embed (r : Regs ℕ) : Regs Value :=
  fun i => (r i).map (fun n => .num n)

theorem embed_write (r : Regs ℕ) (i n : ℕ) :
    embed (Function.update r i (some n)) =
      Function.update (embed r) i (some (.num n)) := by
  funext j
  by_cases h : j = i <;> simp [embed, h]

variable {r : Regs ℕ} {a : Arg} {n x y : ℕ}
variable (l : Lookup Mettapedia.Languages.MeTTa.Relay.EquationMethod.Label)

theorem arg_read (ok : exactNat.arg r a = some x) :
    read (fast l) (embed r) a = some (.num x) := by
  cases a with
  | reg i =>
    change r i = some x at ok
    change embed r i = _
    simp [embed, ok]
  | lit z =>
    simp [Arithmetic.arg, exactNat] at ok
    change some (Value.num z) = some (.num x)
    congr 2
    omega

theorem op_read {o : Op} {v : Value} (defined : exactNat.apply x y o = some n)
    (ran : checkedOp o [.num x,.num y] = some v) : v = .num n := by
  have observed := scalar _ _ _ ran
  cases o <;> simp [exactNat, Arithmetic.apply] at defined
  all_goals subst n; simpa [exactOp, arithmetic] using observed.symm

private theorem next_write
    {S : Sem Value ℤ Op Empty Mettapedia.Languages.MeTTa.Relay.EquationMethod.Label}
    {calls : Calls} {regs : Regs Value} {w : Write} {ws : List Write} {e : Exit}
    {args : List Value} {v : Value}
    (argsOk : readAll S regs [w.left,w.right] = some args)
    (ran : answer (exec S calls (instructions (w::ws) e) regs) = some v) :
    ∃ z, S.op w.op args = some z ∧ answer (exec S calls (instructions ws e)
      (Function.update regs w.dst (some z))) = some v := by
  rw [instructions, exec, step, argsOk] at ran
  cases checked : S.op w.op args with
  | none => simp [checked, andThen, answer] at ran
  | some z =>
    exact ⟨z, rfl, by simpa only [checked, Option.bind_some, Option.map_some, andThen] using ran⟩

theorem refines {ws : List Write} {e : Exit} {v : Value} (calls : Calls)
    (known : exactNat.run r ws e = some n)
    (ran : answer (exec (fast l) calls (instructions ws e) (embed r)) = some v) :
    v = .num n := by
  induction ws generalizing r with
  | nil =>
    cases e with
    | again => contradiction
    | result a =>
      have got := arg_read l (r := r) (a := a) (x := n) known
      simpa [instructions, exec_singleton, step, got, answer] using ran.symm
  | cons w rest ih =>
    simp only [Arithmetic.run, Bind.bind, Option.bind_eq_some_iff] at known
    obtain ⟨x, left, y, right, z, value, tail⟩ := known
    have readPair : readAll (fast l) (embed r) [w.left,w.right] = some [.num x,.num y] := by
      simp [readAll, arg_read l left, arg_read l right]
    obtain ⟨result, op, later⟩ := next_write readPair ran
    have projected : (fast l).op = checkedOp := rfl
    rw [projected] at op
    rw [op_read value op, ← embed_write] at later
    exact ih tail later

/-- A numerical observation, including the cold retry from the original
input. No live register of a declined attempt becomes an argument. -/
def observe (calls : Calls) (b : Block) (n : ℕ) : Option Value :=
  match executeBlock l calls (embed (Arithmetic.initial n)) b with
  | some v => some v
  | none => (exactNat.replay b n).map fun y => .num y

theorem retry {b : Block} {n y : ℕ} (calls : Calls)
    (value : exactNat.replay b n = some y) :
    observe l calls b n = some (.num y) := by
  unfold observe
  cases ran : executeBlock l calls (embed (Arithmetic.initial n)) b with
  | none => rw [value]; rfl
  | some v =>
    exact congrArg some (refines l (r := Arithmetic.initial n) (ws := b.writes)
      (e := b.leave) calls value ran)

variable {h : ℕ} {lib : Library h} {i : Fin h} {plan : Form}

def review (decision : Option Form) (fixed : Fixed) (b : Block) : Option Bool :=
  decision.map fun p => compares b (fixed.coefficients p).1 (fixed.coefficients p).2

theorem accepts_iff (summary : lib.lower i = some plan) (fixed : Fixed) (b : Block) :
    review (lib.lower i) fixed b = some true ↔ ∀ n, exactNat.replay b n = some (lib.meaning i (fixed.arguments n).1 (fixed.arguments n).2) := by
  simp only [review, summary, Option.map_some, Option.some.injEq, compares_iff,
    lib.lower_correct i plan summary, Fixed.action]

/-- A negative decision has an explicit failed query. This includes
ill-initialized blocks; an unsupported source instead has no decision. -/
theorem rejects_iff (summary : lib.lower i = some plan) (fixed : Fixed) (b : Block) :
    review (lib.lower i) fixed b = some false ↔
      ∃ n ∈ [0, (fixed.coefficients plan).2 + 1],
        exactNat.replay b n ≠ some (lib.meaning i (fixed.arguments n).1 (fixed.arguments n).2) := by
  simp only [review, summary, Option.map_some, Option.some.injEq, compares]
  rw [← Bool.not_eq_true, Bool.and_eq_true, matchesAt_iff, matchesAt_iff, not_and_or]
  simp [lib.lower_correct i plan summary, Fixed.action]

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativePrimitiveRecursion
open CumulativePiSigmaId.NativeNaturalVectorFamilies

theorem realizes {b : Block} {fixed : Fixed} (ok : review (lib.lower i) fixed b = some true)
    (calls : Calls) (n : ℕ) :
    let source := lib.compiled i
    let y := lib.meaning i (fixed.arguments n).1 (fixed.arguments n).2
    HasType rules .nil source (.pi natTm EquationRecursion.arrow) ∧
    Computes (.app (.app source (numeral (fixed.arguments n).1)) (numeral (fixed.arguments n).2)) (numeral y) ∧
    observe l calls b n = some (.num y) := by
  refine ⟨lib.typed i, lib.realizes i _ _, ?_⟩
  cases summary : lib.lower i with
  | none => simp [review, summary] at ok
  | some p => exact retry l calls ((accepts_iff summary fixed b).mp ok n)

/-- The old block may have a different expression and register layout.
After one successful review it can be revalidated for a new question by
comparing just the two actions, even when the fixed positions differ. -/
theorem transfer_iff {k : ℕ} {other : Library k} {j : Fin k} {q : Form}
    {old new : Fixed} {b : Block}
    (source : lib.lower i = some plan) (target : other.lower j = some q)
    (accepted : review (lib.lower i) old b = some true) :
    review (other.lower j) new b = some true ↔ old.coefficients plan = new.coefficients q := by
  have known := (accepts_iff source old b).mp accepted
  rw [accepts_iff target, Fixed.same_iff]
  simp only [known, Option.some.injEq, lib.lower_correct i plan source,
    other.lower_correct j q target]

/-- At fixed depth the same reviewed plan serves every later argument
to the *returned* function. The caller does not have to supply those
arguments or their answers at review time. -/
theorem returned {p : Clauses h} {k : ℕ} {b : Block}
    (ok : review ((lib.extend p).lower 0) (.depth k) b = some true) (calls : Calls) :
    let fn := p.returned lib.compiled k
    HasType rules .nil fn EquationRecursion.arrow ∧
    ∀ x, ∃ y : ℕ, Computes (.app fn (numeral x)) (numeral y) ∧
      observe l calls b x = some (.num y) := by
  refine ⟨p.returned_typed _ lib.typed k, fun x => ?_⟩
  have call := realizes (lib := lib.extend p) (i := 0) l ok calls x
  exact ⟨p.run lib.meaning k x, p.apply_later _ lib.realizes k x, call.2.2⟩

/-- A plan accepted for numbers realizes the first projection of the
dependent result. Its evidence is computed separately by the source. -/
theorem projection {p : Clauses h} {k : ℕ} {b : Block}
    (ok : review ((lib.extend p).lower 0) (.depth k) b = some true) (calls : Calls) :
    let pair := Evidence.carry (p.returned lib.compiled k)
    let target := Tm.app (p.compile lib.compiled) (numeral k)
    HasType rules .nil pair (Evidence.result target) ∧
    ∀ x : ℕ, ∃ y : ℕ,
      Computes (.fst (.app pair (numeral x))) (numeral y) ∧
      observe l calls b x = some (.num y) ∧
      Computes (.app pair (numeral x)) (.pair (numeral y) (.refl (numeral y))) := by
  obtain ⟨_, typed, run⟩ := Evidence.linked lib p k
  refine ⟨typed, fun x => ⟨p.run lib.meaning k x, (run x).2, ?_, (run x).1⟩⟩
  exact (realizes (lib := lib.extend p) (i := 0) l ok calls x).2.2

namespace Controls

/-- A different schedule for 3*n+1, reusing the input register.
The second attempt reads slot 9 in a dead write before defining it. -/
def triple : Block :=
  ⟨[⟨1,.add,.reg 0,.reg 0⟩, ⟨0,.add,.reg 1,.reg 0⟩,
    ⟨1,.add,.reg 0,.lit 1⟩], .result (.reg 1)⟩

theorem retimed : ∀ n, exactNat.replay triple n = some (1 + n*3) :=
  (compares_iff triple _ _).mp (by decide)

theorem unread : compares { triple with writes :=
    ⟨9,.mul,.reg 9,.lit 0⟩ :: triple.writes } 1 3 = false := by decide

def square : Block := ⟨[⟨0,.mul,.reg 0,.reg 0⟩], .result (.reg 0)⟩

theorem two_small_tests :
    matchesAt square 0 0 = true ∧ matchesAt square 1 1 = true ∧
      compares square 0 1 = false := by decide

def cancel : Block :=
  ⟨[⟨1,.mul,.reg 0,.reg 0⟩, ⟨1,.mul,.reg 1,.lit 0⟩,
    ⟨0,.add,.reg 0,.reg 1⟩], .result (.reg 0)⟩

theorem erased_intermediate : compares cancel 0 1 = true := by decide

def squarings (depth : ℕ) : Block :=
  ⟨List.replicate depth ⟨0,.mul,.reg 0,.reg 0⟩, .result (.reg 0)⟩

theorem repeated (depth n : ℕ) :
    exactNat.replay (squarings depth) n = some (n ^ (2 ^ depth)) := by
  induction depth generalizing n with
  | zero => simp [squarings, Arithmetic.replay, Arithmetic.run, Arithmetic.arg, Arithmetic.initial]
  | succ d ih =>
    have reset : Function.update (Arithmetic.initial n) 0 (some (n*n)) =
        Arithmetic.initial (n*n) := by
      funext i
      by_cases h : i = 0 <;> simp [h, Arithmetic.initial]
    rw [pow_succ, Nat.mul_comm (2^d), pow_mul, sq]
    rw [← ih]
    unfold Arithmetic.replay squarings
    simp only [List.replicate_succ, Arithmetic.run, Arithmetic.arg, Arithmetic.initial,
      ↓reduceIte, Bind.bind, Option.bind_some]
    exact congrArg (fun r => exactNat.run r _ _) reset

theorem replay_capped (depth : ℕ) :
    (clip 3).replay (squarings depth) 2 = some (min (2 ^ (2 ^ depth)) 3) := by
  have law := (clip_preserves 3).replay (squarings depth) 2
  rw [repeated] at law
  exact law

end Controls

end Mettapedia.Validation.MeTTa.Relay.LinkedPlan
