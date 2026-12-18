module

public import Mettapedia.Languages.MeTTa.Relay.LinkedEquations
public import Mettapedia.Languages.MeTTa.Relay.IntegerMethod
public import Mettapedia.Algebra.NaturalPolynomialLinearity

/-!
# Arithmetic summaries for linked definitions

The base and step are evaluated as expressions of the unchanged argument
and the preceding result. A helper can be called at arbitrary expressions
in these two inputs. A self-call must pass the argument unchanged. Only a
step with unit coefficient on the preceding result becomes a translation.
No agreement on small inputs of the completed recursive function is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LinkedEquations

open Mettapedia.Algebra.NaturalPolynomialLinearity

structure Form where
  start : ℕ
  parameter : ℕ
  increment : ℕ
  mixed : ℕ
  deriving DecidableEq, Repr

def Form.eval (f : Form) (n x : ℕ) :=
  f.start + f.parameter*x + n*(f.increment + f.mixed*x)

variable {h : ℕ}

abbrev Decisions (h : ℕ) := Fin h → Option Form

variable {b : Bool}

def Expr.analyze (plans : Decisions h) : {b : Bool} → Expr h b → Option Map₂
  | _, .input => some (fun x _ => x)
  | _, .act .zero .input => some (fun _ _ => 0)
  | _, .act (.succ .argument) u => do
    let a ← u.analyze plans
    return fun x y => a x y + 1
  | _, .act (.call .argument) .input => some (fun _ y => y)
  | _, .invoke i u v => do
    let f ← plans i
    let a ← u.analyze plans
    let b ← v.analyze plans
    return fun x y => f.eval (a x y) (b x y)
  | _, _ => none

def Accurate (plans : Decisions h) (ops : Fin h → Operation) : Prop :=
  ∀ i p, plans i = some p → ∀ n x, ops i n x = p.eval n x

variable {ops : Fin h → Operation} {slots : Decisions h}

theorem Expr.analyze_spec (ok : Accurate slots ops) (e : Expr h b) {f : Map₂}
    (found : e.analyze slots = some f) :
    Polynomial f ∧ ∀ k x prior, e.read ops k prior x = f x (prior x) := by
  fun_induction Expr.analyze slots e generalizing f
  all_goals try simp only [Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  all_goals try contradiction
  all_goals try subst f
  · exact ⟨.left, fun _ _ _ => rfl⟩
  · exact ⟨.constant 0, fun _ _ _ => rfl⟩
  · obtain ⟨a, read, rfl⟩ := found
    rename_i ih
    obtain ⟨pos,sound⟩ := ih read
    exact ⟨.add pos (.constant 1), fun k x prior => congrArg Nat.succ (sound k x prior)⟩
  · exact ⟨.right, fun _ _ _ => rfl⟩
  · obtain ⟨p, has, a, ra, b, rb, rfl⟩ := found
    rename_i i u v hu hv
    obtain ⟨pa,sa⟩ := hu ra
    obtain ⟨pb,sb⟩ := hv rb
    refine ⟨.add (.add (.constant p.start) (.mul (.constant p.parameter) pb))
      (.mul pa (.add (.constant p.increment) (.mul (.constant p.mixed) pb))), ?_⟩
    intro k x prior
    rw [Expr.read, sa, sb, ok i p has]

def classify (base step : Map₂) : Option Form := do
  let a ← probe base
  let d ← probe step
  if a.second = 0 ∧ d.second = 1 then
    some ⟨a.bias, a.first, d.bias, d.first⟩
  else none

def Translation (base step : Map₂) (plan : Form) : Prop :=
  (∀ x y, base x y = plan.start + plan.parameter*x) ∧
  (∀ x y, step x y = plan.increment + plan.mixed*x + y)

variable {p : Clauses h} {plan : Form}

theorem classify_iff {base step : Map₂} (z : Polynomial base) (s : Polynomial step) :
    classify base step = some plan ↔ Translation base step plan := by
  simp only [classify, Bind.bind, Option.bind_eq_some_iff, probe_iff z, probe_iff s]
  constructor
  · rintro ⟨a, ha, d, hd, ok⟩
    split at ok
    · rename_i h
      cases ok
      constructor
      · intro x y
        simp [ha, Line.eval, h.1]
      · intro x y
        simp [hd, Line.eval, h.2]
    · contradiction
  · rintro ⟨ha, hd⟩
    refine ⟨⟨plan.start, plan.parameter, 0⟩, ?_, ⟨plan.increment, plan.mixed, 1⟩, ?_, ?_⟩
    · simp [ha, Line.eval]
    · simp [hd, Line.eval]
    · simp

def summarize (p : Clauses h) (slots : Decisions h) : Option Form := do
  let z ← p.start.analyze slots
  let s ← p.next.analyze slots
  classify z s

theorem run_summary (accurate : Accurate slots ops)
    (ok : summarize p slots = some plan) (n x : ℕ) :
    p.run ops n x = plan.eval n x := by
  simp only [summarize, Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨a, ha, d, hd, classified⟩ := ok
  obtain ⟨pa, za⟩ := p.start.analyze_spec accurate ha
  obtain ⟨pd, sd⟩ := p.next.analyze_spec accurate hd
  obtain ⟨start, step⟩ := (classify_iff pa pd).mp classified
  induction n with
  | zero =>
    rw [Clauses.run, za, start]
    simp [Form.eval]
  | succ k ih =>
    rw [Clauses.run, sd, step, ih]
    unfold Form.eval
    ring

namespace Library

/-- Declining one operation does not erase the other decisions. -/
def lower : {l : ℕ} → Library l → Decisions l
  | _, .empty => Fin.elim0
  | _, .extend older q =>
    let known := older.lower
    Fin.cases (summarize q known) known

theorem lower_correct (l : Library h) : Accurate l.lower l.meaning := by
  induction l with
  | empty => intro i; exact Fin.elim0 i
  | extend older q ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun _ found => run_summary ih (p := q) found
    · exact ih j

end Library

/-- The arithmetic observer at one parameter can reuse a specialization
across a change in the helper library. It does not get to reuse proofs. -/
def Form.atParameter (f : Form) (x : ℕ) :=
  (f.start + f.parameter*x, f.increment + f.mixed*x)

/-- Fixing the depth returns the function awaiting its argument.
Fixing the parameter instead leaves the recursion depth open. -/
inductive Fixed where
  | depth (n : ℕ)
  | parameter (x : ℕ)
  deriving DecidableEq, Repr

namespace Fixed

def arguments : Fixed → ℕ → ℕ × ℕ
  | .depth n, y => (n,y)
  | .parameter x, y => (y,x)

def coefficients (p : Form) : Fixed → ℕ × ℕ
  | .parameter x => p.atParameter x
  | .depth n => (p.start + n*p.increment, p.parameter + n*p.mixed)

theorem action (a : Fixed) (p : Form) (u : ℕ) :
    p.eval (a.arguments u).1 (a.arguments u).2 =
      (a.coefficients p).1 + u * (a.coefficients p).2 := by
  cases a with
  | parameter => rfl
  | depth => simp only [arguments, coefficients, Form.eval]; ring

theorem same_iff (a b : Fixed) (p q : Form) :
    a.coefficients p = b.coefficients q ↔
      ∀ u, p.eval (a.arguments u).1 (a.arguments u).2 =
        q.eval (b.arguments u).1 (b.arguments u).2 := by
  simp only [action]
  constructor
  · intro equal u
    rw [equal]
  · intro same
    have low := same 0
    have high := same 1
    simp only [zero_mul, add_zero, one_mul] at low high
    rw [low] at high
    exact Prod.ext low (Nat.add_left_cancel high)

end Fixed

theorem Form.same_iff (f g : Form) (x y : ℕ) :
    f.atParameter x = g.atParameter y ↔ ∀ n, f.eval n x = g.eval n y :=
  Fixed.same_iff (.parameter x) (.parameter y) f g

namespace Arithmetic

/-- A spelling of exponentiation that is accepted for reasoning and
execution, but whose step multiplies the preceding result by the input. -/
def power : Clauses 2 :=
  ⟨.act (.succ .argument) (.act .zero .input), .invoke 0 .input (.act (.call .argument) .input)⟩

theorem power_value (n x : ℕ) : power.run arithmetic.meaning n x = x^n := by
  induction n with
  | zero => exact (pow_zero x).symm
  | succ k ih =>
    change arithmetic.meaning 0 x (power.run arithmetic.meaning k x) = _
    rw [product, ih, pow_succ, Nat.mul_comm]

theorem nonlinear_step : (arithmetic.extend power).lower 0 = none := by
  simp [arithmetic, addLib, power, plus, times, Library.lower, summarize, Expr.analyze, classify, probe, Form.eval]

end Arithmetic

namespace Form

open Mettapedia.Machines.RegisterCode Mettapedia.Machines.RegisterCode.Refinement
open IntegerMethod

/-- Only the fixed parameter is specialized. The active input is slot zero. -/
def entry (p : Form) (x : ℕ) : IntegerMethod.Body Unit :=
  .op .add [.lit (p.atParameter x).1, .op .mul [.slot 0, .lit (p.atParameter x).2]]

def table (p : Form) (x : ℕ) : Lookup Unit := fun _ vs =>
  if vs.length = 1 then
    some ⟨entry p x, 1, {0}, fun i => vs[i]?⟩
  else none

theorem entry_scoped (p : Form) (x : ℕ) : EntersScoped (semantics (p.table x)) := by
  intro h vs e entered
  change p.table x h vs = some e at entered
  unfold table at entered
  split at entered
  · cases entered
    simp [entry, Scoped, ScopedArgs]
  · contradiction

theorem guarded (p : Form) (x n : ℕ) (junk : ℕ → Unit → List Value → Regs Value) :
    dispatch (portion (p.table x) (fun _ => true)) fuse junk 1 () [.num n] =
      some (.num (p.eval n x)) := by
  rw [dispatch_exact _ _ _ (p.entry_scoped x)]
  simp [nodeAnswer, semantics, table, entry, Mettapedia.Machines.RegisterCode.eval,
    evalList, exactOp, arithmetic, atParameter, Form.eval]

end Form

/-- Three independent readings: source recursion, scoped dependent
computation and checked-word register dispatch with exact retry. -/
theorem Library.agreement {l : Library h} {i : Fin h} (compiled : l.lower i = some plan)
    (n x : ℕ)
    (junk : ℕ → Unit → List IntegerMethod.Value →
      Mettapedia.Machines.RegisterCode.Regs IntegerMethod.Value) :
    let y := l.meaning i n x
    open Mettapedia.TypeTheory.Calculi in
    open ParameterizedPiSigmaId ParameterizedPiSigmaId.Presentation in
    open CumulativePiSigmaId.NativeNaturalVectorFamilies CumulativePiSigmaId.NativePrimitiveRecursion in
    open Mettapedia.Machines.RegisterCode.Refinement IntegerMethod in
    HasType rules .nil (l.compiled i) (.pi natTm EquationRecursion.arrow) ∧
    Computes (.app (.app (l.compiled i) (numeral n)) (numeral x)) (numeral y) ∧
    dispatch (portion (plan.table x) (fun _ => true)) fuse junk 1 () [.num n] =
      some (.num y) := by
  refine ⟨l.typed i, l.realizes i n x, ?_⟩
  rw [l.lower_correct i plan compiled n x]
  exact Form.guarded ..

/-- Reusing the result rule is justified at these parameters exactly
when no future depth query separates the two definitions. -/
theorem reuse_iff {k : ℕ} {a : Library h} {b : Library k} {other : Form}
    {i : Fin h} {j : Fin k} (ca : a.lower i = some plan) (cb : b.lower j = some other)
    (x y : ℕ) :
    plan.atParameter x = other.atParameter y ↔
      ∀ n, a.meaning i n x = b.meaning j n y := by
  simp only [Form.same_iff, a.lower_correct i plan ca, b.lower_correct j other cb]

namespace Arithmetic

theorem product_plan : arithmetic.lower 0 = some ⟨0,0,0,1⟩ := by
  simp [arithmetic, addLib, plus, times, Library.lower, summarize, Expr.analyze, classify, probe, Form.eval]
theorem addition_plan : arithmetic.lower 1 = some ⟨0,1,1,0⟩ := by
  change addLib.lower 0 = _
  simp [addLib, plus, Library.lower, summarize, Expr.analyze, classify, probe]

theorem same_at_one : ∀ n, arithmetic.meaning 0 n 1 = arithmetic.meaning 1 n 0 :=
  (reuse_iff product_plan addition_plan 1 0).mp (by decide)

theorem different_at_two : ¬ ∀ n, arithmetic.meaning 0 n 2 = arithmetic.meaning 1 n 0 :=
  mt (reuse_iff product_plan addition_plan 2 0).mpr (by decide)

def beyondPower := (arithmetic.extend power).extend
  ⟨.act .zero .input, .invoke 2 .input (.act (.call .argument) .input)⟩

theorem independent_after_decline :
    beyondPower.lower 0 = some ⟨0,0,0,1⟩ ∧ beyondPower.lower 1 = none ∧
    beyondPower.lower 2 = some ⟨0,0,0,1⟩ := by
  refine ⟨?_, nonlinear_step, product_plan⟩
  have skip (e : Option Form) :
      Fin.cases (motive := fun _ => Option Form) e arithmetic.lower 2 =
        some ⟨0,1,1,0⟩ := addition_plan
  simp [beyondPower, Library.lower, summarize, Expr.analyze, classify, probe, Form.eval, skip]

end Arithmetic

end Mettapedia.Languages.MeTTa.Relay.LinkedEquations
