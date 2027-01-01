module

public import Mettapedia.Languages.MeTTa.Relay.EquationRecursion

/-!
# Linking checked recursive equations

A clause can apply a local operation of the two-clause grammar to a
computed argument, or invoke an earlier binary definition at two computed
arguments. The first call of a helper need not decrease the caller's
recursion variable. Only self-reference is restricted to the predecessor.
The index of a definition is a position in the earlier signature.

The target of linking is the expansion of transparent references into
closed terms. It uses the actual scoped calculus and its Nat eliminator.
This is a numerical observation; opaque proofs, reflected names, evaluation
order and the cost of expansion are not identified by it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LinkedEquations

open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativeNaturalVectorFamilies
open CumulativePiSigmaId.NativePrimitiveRecursion
open EquationRecursion (Body Represents arrow)

abbrev Operation := ℕ → ℕ → ℕ

inductive Expr (h : ℕ) (b : Bool) where
  | input
  | act : Body b → Expr h b → Expr h b
  | invoke : Fin h → Expr h b → Expr h b → Expr h b

variable {h n m : ℕ} {b : Bool}

/-- The supply of earlier definitions is unchanged by recursion. -/
def Expr.read (lib : Fin h → Operation) (k : ℕ) (prior : ℕ → ℕ) (x : ℕ) :
    Expr h b → ℕ
  | .input => x
  | .act op u => op.read k prior (u.read lib k prior x)
  | .invoke i a u => lib i (a.read lib k prior x) (u.read lib k prior x)

def Expr.emit (lib : Fin h → Tower.Tm 0) (x k ih : Tower.Tm n) :
    Expr h b → Tower.Tm n
  | .input => x
  | .act op u => op.emit (u.emit lib x k ih) k ih
  | .invoke i a u =>
    .app (.app (liftClosed (lib i)) (a.emit lib x k ih)) (u.emit lib x k ih)

theorem Expr.substitute (e : Expr h b) (σ : Sub Tower.Head n m)
    (lib : Fin h → Tower.Tm 0) (x k ih : Tower.Tm n) :
    subst σ (e.emit lib x k ih) =
      e.emit lib (subst σ x) (subst σ k) (subst σ ih) := by
  induction e <;> simp_all only [emit, EquationRecursion.Body.substitute, subst, subst_liftClosed]

def Matches (defs : Fin h → Tower.Tm 0) (lib : Fin h → Operation) : Prop :=
  ∀ i n x, Computes (.app (.app (defs i) (numeral n)) (numeral x)) (numeral (lib i n x))

def Typed (defs : Fin h → Tower.Tm 0) : Prop :=
  ∀ i, HasType rules .nil (defs i) (.pi natTm arrow)

private theorem at_zero (term : Tower.Tm 0) : (liftClosed term : Tower.Tm 0) = term := by
  exact (rename_ext (rho := Fin.elim0) (xi := idRen) (fun i => Fin.elim0 i) term).trans
    (rename_id term)

private theorem pass_argument (o : Body b) {u v : Tower.Tm 0} (k ih : Tower.Tm 0)
    (path : Computes u v) : Computes (o.emit u k ih) (o.emit v k ih) := by
  induction o with
  | argument => exact path
  | zero | previous => exact .refl
  | succ _ step => exact step.appArg (.const succName)
  | call _ step => exact step.appArg ih

variable {defs : Fin h → Tower.Tm 0} {lib : Fin h → Operation}

theorem Expr.realizes (e : Expr h b) (matched : Matches defs lib) (k x : ℕ)
    {ih : Tower.Tm 0} {f : ℕ → ℕ} (earlier : Represents ih f) :
    Computes (e.emit defs (numeral x) (numeral k) ih) (numeral (e.read lib k f x)) := by
  induction e with
  | input => exact .refl
  | act op u run =>
    exact (pass_argument op _ _ run).trans (op.realizes k _ earlier)
  | invoke i a u depth arg =>
    simp only [emit, read, at_zero]
    exact ((depth.appArg _).appFun _).trans ((arg.appArg _).trans (matched i _ _))

theorem Expr.typed {Γ : Tower.Ctx n} {x k ih : Tower.Tm n} (e : Expr h b)
    (known : Typed defs) (arg : HasType rules Γ x natTm)
    (prev : HasType rules Γ k natTm) (calls : HasType rules Γ ih arrow) :
    HasType rules Γ (e.emit defs x k ih) natTm := by
  induction e with
  | input => exact arg
  | act op _ step => exact op.typed step prev calls
  | invoke i _ _ depth step =>
    have lifted : HasType rules Γ (liftClosed (defs i)) (.pi natTm arrow) :=
      (known i).renameTyping (rho := Fin.elim0) (Delta := Γ) (fun j => Fin.elim0 j)
    exact .appElim (.appElim lifted depth) step

structure Clauses (h : ℕ) where
  start : Expr h false
  next : Expr h true

namespace Clauses

variable (p : Clauses h)

def run (lib : Fin h → Operation) : ℕ → ℕ → ℕ
  | 0, x => p.start.read lib 0 id x
  | k+1, x => p.next.read lib k (run lib k) x

def base (defs : Fin h → Tower.Tm 0) : Tower.Tm 0 :=
  .lam (p.start.emit defs (.var 0) zeroTm (.lam (.var 0)))

def step (defs : Fin h → Tower.Tm 0) : Tower.Tm 0 :=
  .lam (.lam (.lam (p.next.emit defs (.var 0) (.var 2) (.var 1))))

def compile (defs : Fin h → Tower.Tm 0) : Tower.Tm 0 :=
  program (constantMotive arrow) (p.base defs) (p.step defs)

theorem well_typed (known : Typed defs) :
    HasType rules .nil (p.compile defs) (.pi natTm arrow) := by
  apply program_typed
  · refine .cumul (.piForm natTm_hasType (.sort _) natTm_hasType (.sort _) (.sorts _ _)) ?_
    intro valuation
    exact Nat.zero_le _
  · exact .lamIntro (p.start.typed known (.var 0) zeroTm_hasType (.lamIntro (.var 0)))
  · exact .lamIntro (.lamIntro (.lamIntro (p.next.typed known (.var 0) (.var 2) (.var 1))))

theorem base_realizes (matched : Matches defs lib) :
    Represents (p.base defs) (p.run lib 0) := by
  intro x
  refine (Computes.beta _ _).trans ?_
  unfold inst0
  rw [Expr.substitute]
  exact p.start.realizes matched 0 x EquationRecursion.identity

theorem step_realizes (matched : Matches defs lib) (k : ℕ) {ih : Tower.Tm 0}
    (calls : Represents ih (p.run lib k)) :
    Represents (.app (.app (p.step defs) (numeral k)) ih) (p.run lib (k+1)) := by
  intro x
  refine (((Computes.beta _ _).appFun _).appFun _).trans ?_
  simp only [inst0, subst, Expr.substitute]
  refine ((Computes.beta _ _).appFun _).trans ?_
  simp only [inst0, subst, Expr.substitute]
  refine (Computes.beta _ _).trans ?_
  simp only [inst0, Expr.substitute]
  change Computes
    (p.next.emit defs (numeral x)
      (inst0 (numeral x) (subst (liftSub (subst0 ih)) (rename wk (rename wk (numeral k)))))
      (inst0 (numeral x) (rename wk ih))) _
  rw [subst_liftSub_wk]
  simp only [inst0_rename_wk]
  rw [show subst (subst0 ih) (rename wk (numeral k)) = numeral k from
    inst0_rename_wk _ _]
  exact p.next.realizes matched k x calls

theorem correct (matched : Matches defs lib) (n x : ℕ) :
    Computes (.app (.app (p.compile defs) (numeral n)) (numeral x))
      (numeral (p.run lib n x)) := by
  refine ((program_applies ..).appFun _).trans ?_
  suffices Represents (CumulativePiSigmaId.NativePrimitiveRecursion.run (constantMotive arrow)
      (p.base defs) (p.step defs) n) (p.run lib n) from this x
  clear x
  induction n with
  | zero =>
    intro x
    exact ((run_zero ..).appFun _).trans (p.base_realizes matched x)
  | succ k ih =>
    intro x
    exact ((run_succ ..).appFun _).trans (p.step_realizes matched k ih x)

end Clauses

/-- The newest declaration is at slot zero. Earlier definitions cannot
observe a later extension, even if the new body calls them. -/
inductive Library : ℕ → Type where
  | empty : Library 0
  | extend {l : ℕ} : Library l → Clauses l → Library (l+1)

namespace Library

def meaning : {l : ℕ} → Library l → Fin l → Operation
  | _, .empty => Fin.elim0
  | _, .extend older p => Fin.cases (p.run older.meaning) older.meaning

def compiled : {l : ℕ} → Library l → Fin l → Tower.Tm 0
  | _, .empty => Fin.elim0
  | _, .extend older p => Fin.cases (p.compile older.compiled) older.compiled

theorem typed (l : Library h) : Typed l.compiled := by
  induction l with
  | empty => exact fun i => Fin.elim0 i
  | extend older p ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact p.well_typed ih
    · exact ih j

theorem realizes (l : Library h) : Matches l.compiled l.meaning := by
  induction l with
  | empty => exact fun i => Fin.elim0 i
  | extend older p ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact p.correct ih
    · exact ih j

end Library

/-! ### Reading ordinary constructor clauses

The input can contain any number of clauses for each pattern. A matching
occurrence contributes a separate answer, even when two bodies agree.
Earlier linked functions are total. Only the step body can call this
function, and only on the predecessor with a possibly changed argument. -/

namespace Source

abbrev Row (h : ℕ) := Expr h false ⊕ Expr h true

def starts (rows : List (Row h)) : List (Expr h false) :=
  rows.filterMap fun | .inl z => some z | .inr _ => none

def steps (rows : List (Row h)) : List (Expr h true) :=
  rows.filterMap fun | .inl _ => none | .inr s => some s

def collect (rows : List (Row h)) : Option (Clauses h) :=
  match starts rows, steps rows with
  | [z], [s] => some ⟨z, s⟩
  | _, _ => none

def act {b : Bool} (k : ℕ) (prior : ℕ → List ℕ) (x : ℕ) : Body b → List ℕ
  | .argument => [x]
  | .zero => [0]
  | .previous => [k]
  | .succ u => (act k prior x u).map Nat.succ
  | .call u => (act k prior x u).flatMap prior

def read (lib : Fin h → Operation) (k : ℕ) (prior : ℕ → List ℕ) (x : ℕ) :
    Expr h b → List ℕ
  | .input => [x]
  | .act op u => (read lib k prior x u).flatMap (fun y => act k prior y op)
  | .invoke i a u => (read lib k prior x a).flatMap fun y =>
      (read lib k prior x u).map (lib i y)

def answers (lib : Fin h → Operation) (rows : List (Row h)) : ℕ → ℕ → List ℕ
  | 0, x => (starts rows).flatMap (read lib 0 (fun y => [y]) x)
  | k+1, x => (steps rows).flatMap (read lib k (answers lib rows k) x)

variable (lib : Fin h → Operation) (rows : List (Row h))

theorem act_one (k x : ℕ) (f : ℕ → ℕ) (u : Body b) :
    act k (fun y => [f y]) x u = [u.read k f x] := by
  induction u <;> simp_all [act, EquationRecursion.Body.read]

theorem read_one (k x : ℕ) (f : ℕ → ℕ) (u : Expr h b) :
    read lib k (fun y => [f y]) x u = [u.read lib k f x] := by
  induction u <;> simp_all [read, Expr.read, act_one]

theorem collect_iff (c : Clauses h) :
    collect rows = some c ↔ starts rows = [c.start] ∧ steps rows = [c.next] := by
  cases c
  unfold collect
  split <;> simp_all

theorem single {c : Clauses h} (ok : collect rows = some c) (n x : ℕ) :
    answers lib rows n x = [c.run lib n x] := by
  obtain ⟨hz, hs⟩ := (collect_iff rows c).mp ok
  induction n generalizing x with
  | zero =>
    rw [answers, hz, Clauses.run]
    simpa using read_one lib 0 x id c.start
  | succ k ih =>
    rw [answers, hs, funext ih, Clauses.run]
    simpa using read_one lib k x (c.run lib k) c.next

/-- At zero each matching body contributes one answer. A single
base clause makes the same statement true at one for every step
body, even one that calls its predecessor repeatedly. -/
theorem coverage_iff :
    (∃ c, collect rows = some c) ↔
      (answers lib rows 0 0).length = 1 ∧ (answers lib rows 1 0).length = 1 := by
  constructor
  · rintro ⟨c, ok⟩
    simp [single lib rows ok]
  rintro ⟨hz, hs⟩
  have first (x : ℕ) :
      answers lib rows 0 x = (starts rows).map (fun z => z.read lib 0 id x) := by
    rw [answers, show read lib 0 (fun y => [y]) x =
        (fun z : Expr h false => [z.read lib 0 id x]) from funext (read_one lib 0 x id)]
    exact List.map_eq_flatMap.symm
  rw [first, List.length_map] at hz
  obtain ⟨z, ez⟩ := List.length_eq_one_iff.mp hz
  have base : answers lib rows 0 = fun x => [z.read lib 0 id x] := by
    funext x
    simp [first, ez]
  rw [answers, base, show read lib 0 (fun x => [z.read lib 0 id x]) 0 =
      (fun s : Expr h true => [s.read lib 0 (z.read lib 0 id) 0]) from
      funext (read_one lib 0 0 (z.read lib 0 id))] at hs
  have size : (steps rows).length = 1 := by
    rwa [← List.map_eq_flatMap, List.length_map] at hs
  obtain ⟨s, es⟩ := List.length_eq_one_iff.mp size
  exact ⟨⟨z,s⟩, (collect_iff rows _).mpr ⟨ez,es⟩⟩

/-- Characterization for this structurally decreasing grammar.
Two cardinalities settle coverage. They do not settle which function
was defined. Compilation uses the actual bodies of both clauses. -/
theorem compile_iff (older : Library h) :
    ((answers older.meaning rows 0 0).length = 1 ∧
     (answers older.meaning rows 1 0).length = 1) ↔
    ∃ t : Tower.Tm 0, HasType rules .nil t (.pi natTm arrow) ∧
      ∀ n x, ∃ y, answers older.meaning rows n x = [y] ∧
        Computes (.app (.app t (numeral n)) (numeral x)) (numeral y) := by
  constructor
  · intro probes
    obtain ⟨c, ok⟩ := (coverage_iff older.meaning rows).mpr probes
    exact ⟨c.compile older.compiled, c.well_typed older.typed, fun n x =>
      ⟨c.run older.meaning n x, single older.meaning rows ok n x, c.correct older.realizes n x⟩⟩
  · rintro ⟨_, _, run⟩
    obtain ⟨_, low, _⟩ := run 0 0
    obtain ⟨_, high, _⟩ := run 1 0
    simp only [low, high, List.length_singleton, and_self]

/-- Two identical step clauses cannot be compressed to a single
function if a caller can count occurrences. Both answers have the
right numerical value. -/
theorem duplicate_step (c : Clauses h) (x : ℕ) :
    answers lib [.inl c.start, .inr c.next, .inr c.next] 1 x =
      [c.run lib 1 x, c.run lib 1 x] := by
  have base : answers lib [.inl c.start, .inr c.next, .inr c.next] 0 =
      (fun y => [c.run lib 0 y]) := by
    funext y
    rw [answers, Clauses.run]
    simpa [starts] using read_one lib 0 y id c.start
  rw [answers, base, Clauses.run]
  simp [steps, read_one]

#print axioms duplicate_step
#print axioms coverage_iff
#print axioms compile_iff

end Source

namespace Arithmetic

def plus : Clauses 0 := ⟨.input, .act (.succ .argument) (.act (.call .argument) .input)⟩
def times : Clauses 1 :=
  ⟨.act .zero .input, .invoke 0 .input (.act (.call .argument) .input)⟩

def addLib := Library.empty.extend plus
def arithmetic := addLib.extend times

theorem plus_value (n x : ℕ) : addLib.meaning 0 n x = x + n := by
  change plus.run _ n x = _
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem product (n x : ℕ) : arithmetic.meaning 0 n x = n * x := by
  change times.run addLib.meaning n x = _
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih =>
    change addLib.meaning 0 x (times.run addLib.meaning k x) = _
    rw [plus_value, ih, Nat.succ_mul]

end Arithmetic

namespace Cutoff

def predecessor : Clauses 0 := ⟨.act .zero .input, .act .previous .input⟩
def helpers := Library.empty.extend predecessor

theorem pred_eval (n x : ℕ) : helpers.meaning 0 n x = n - 1 := by
  cases n <;> rfl

/-- Each layer calls the same earlier definition, with the result of the
previous layer as its first argument. -/
def strip : ℕ → Expr 1 true
  | 0 => .act (.succ .previous) .input
  | d+1 => .invoke 0 (strip d) .input

theorem strip_eval (d k x : ℕ) (f : ℕ → ℕ) :
    (strip d).read helpers.meaning k f x = k+1-d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [strip, Expr.read, pred_eval, ih]
    omega

def threshold (d : ℕ) := helpers.extend ⟨.act .zero .input, strip d⟩

theorem threshold_eval (d n x : ℕ) : (threshold d).meaning 0 n x = n-d := by
  change Clauses.run ⟨.act .zero .input, strip d⟩ helpers.meaning n x = _
  cases n with
  | zero => exact (Nat.zero_sub d).symm
  | succ n => rw [Clauses.run]; exact strip_eval d n x _

/-- No fixed finite set of numerical queries determines the functions of
even two linked declarations. Each witness is typed and computes on every
natural input by Library.typed and Library.realizes. -/
theorem no_finite_test (tests : List (ℕ × ℕ)) :
    ∃ a b : Library 2, (∀ t ∈ tests, a.meaning 0 t.1 t.2 = b.meaning 0 t.1 t.2) ∧
      ∃ n, ∀ x, a.meaning 0 n x ≠ b.meaning 0 n x := by
  obtain ⟨d, bound⟩ : ∃ d : ℕ, ∀ t ∈ tests, t.1 ≤ d := by
    induction tests with
    | nil => exact ⟨0, by simp⟩
    | cons t ts ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨max t.1 m, ?_⟩
      intro u present
      rcases List.mem_cons.mp present with rfl | old
      · exact le_max_left ..
      · exact le_trans (hm u old) (le_max_right ..)
  refine ⟨threshold d, threshold (d+1), ?_, d+1, ?_⟩
  · intro t present
    have := bound t present
    rw [threshold_eval, threshold_eval]
    omega
  · intro x
    rw [threshold_eval, threshold_eval]
    omega

end Cutoff

end Mettapedia.Languages.MeTTa.Relay.LinkedEquations
