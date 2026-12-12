module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck

/-!
# Linear measures of values

`DescentCheck` compares two calls by the number of constructors of a part of their inputs. Some questions have more
constructors than the call they come from, and still shrink when a constructor counts its arguments more than once, or
not at all. A **linear measure** reads a value from its root: at each application it adds a number and counts each part
some number of times. How it counts depends on a state, and the state of a part on the symbol applied, so a label of the
encoded terms can have a weight of its own and a coefficient for each of its arguments. This is a linear interpretation
of terms (Lankford 1979), read by a top-down tree automaton.

* **The measure** (`Weights.weigh`), at a state.
* **The form of a pattern** (`Weights.formAt`): the measure of an instance is linear in the measures of the values of the
  pattern's unknowns, each at the state where it occurs (`formAt_value`). A pattern whose applied symbol is unknown has
  no form where the symbol matters.
* **Comparing forms** (`Form.atLeast`): a form whose unknowns have no negative total is at least its number and what its
  unknowns are at least (`atLeast_sound`).
* **The size of a part is a linear measure** (`partMeasure`, `weigh_partWeights`): its states are the paths.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.LinearMeasures

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck

/-! ## The measure -/

/-- **How an application is counted**: a number of its own, and its function and its argument some number of times each,
at a state. -/
structure Count (σ : Type) where
  own : ℕ
  function : ℕ × σ
  argument : ℕ × σ

/-- **The weights of a linear measure**, by state: of a symbol or a name, of a code, and of an application. The
applications of the symbols listed in `heads` are counted apart. -/
structure Weights (σ : Type) where
  leaf : σ → ℕ
  code : σ → ℕ × ℕ × σ
  app : σ → Count σ
  heads : σ → List (ℕ × Count σ)

namespace Weights

variable {σ : Type} (w : Weights σ)

/-- How an application of a function is counted at a state. -/
def countAt (q : σ) : Expr → Count σ
  | .sym k => ((w.heads q).lookup k).getD (w.app q)
  | _ => w.app q

/-- **The measure of a value at a state.** -/
def weigh : σ → Expr → ℕ
  | q, .sym _ => w.leaf q
  | q, .name _ => w.leaf q
  | q, .code e => (w.code q).1 + (w.code q).2.1 * weigh (w.code q).2.2 e
  | q, .app f a => (w.countAt q f).own + (w.countAt q f).function.1 * weigh (w.countAt q f).function.2 f +
      (w.countAt q f).argument.1 * weigh (w.countAt q f).argument.2 a

end Weights

/-! ## Forms -/

/-- **A linear form**: a number, and some unknowns, each with a coefficient and a state. -/
structure Form (σ : Type) where
  number : ℤ
  addends : List (ℤ × σ × ℕ)

namespace Form

variable {σ : Type}

/-- The value of a form, given the measure of each unknown at each state. -/
def value (v : σ → ℕ → ℤ) (f : Form σ) : ℤ := f.number + (f.addends.map fun t => t.1 * v t.2.1 t.2.2).sum

/-- A form plus a multiple of another. -/
def addTimes (f : Form σ) (k : ℤ) (g : Form σ) : Form σ :=
  ⟨f.number + k * g.number, f.addends ++ g.addends.map fun t => (k * t.1, t.2)⟩

@[simp] theorem value_addTimes (v : σ → ℕ → ℤ) (f : Form σ) (k : ℤ) (g : Form σ) :
    (f.addTimes k g).value v = f.value v + k * g.value v := by
  have scaled : ∀ l : List (ℤ × σ × ℕ), ((l.map fun t => (k * t.1, t.2)).map fun t => t.1 * v t.2.1 t.2.2).sum =
      k * (l.map fun t => t.1 * v t.2.1 t.2.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  simp only [value, addTimes, List.map_append, List.sum_append, scaled]
  ring

/-- The states of a form's unknowns, changed. -/
def atStates (change : σ → σ) (f : Form σ) : Form σ := ⟨f.number, f.addends.map fun t => (t.1, change t.2.1, t.2.2)⟩

/-- The total coefficient of an unknown at a state. -/
def total [DecidableEq σ] (addends : List (ℤ × σ × ℕ)) (key : σ × ℕ) : ℤ :=
  (addends.map fun t => if t.2 = key then t.1 else 0).sum

/-- A sum over the addends is a sum over their unknowns, each with its total coefficient. -/
theorem sum_by_unknown [DecidableEq σ] (g : σ × ℕ → ℤ) (keys : Finset (σ × ℕ)) :
    ∀ addends : List (ℤ × σ × ℕ), (∀ t ∈ addends, t.2 ∈ keys) →
      (addends.map fun t => t.1 * g t.2).sum = ∑ key ∈ keys, total addends key * g key
  | [], _ => by simp [total]
  | t :: rest, inside => by
      have later := sum_by_unknown g keys rest fun u inRest => inside u (List.mem_cons_of_mem _ inRest)
      have here : t.1 * g t.2 = ∑ key ∈ keys, (if t.2 = key then t.1 else 0) * g key := by
        simp [ite_mul, inside t List.mem_cons_self]
      rw [List.map_cons, List.sum_cons, later, here, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun key _ => ?_
      simp only [total, List.map_cons, List.sum_cons]
      ring

end Form

namespace Weights

variable {σ : Type} (w : Weights σ)

/-- How an application is counted at a state, read from the pattern of its function: undetermined when the function is
an unknown and some symbols are counted apart. -/
def countTm (q : σ) : Tm → Option (Count σ)
  | .var _ => if (w.heads q).isEmpty then some (w.app q) else none
  | .const (.sym k) => some (((w.heads q).lookup k).getD (w.app q))
  | _ => some (w.app q)

theorem countTm_inst {w : Weights σ} {q : σ} {θ : ℕ → Expr} : ∀ {t : Tm} {c : Count σ}, w.countTm q t = some c →
    w.countAt q (inst θ t) = c
  | .var x, c, found => by
      simp only [countTm] at found
      split at found
      · rename_i empty
        have none : w.heads q = [] := List.isEmpty_iff.mp empty
        obtain rfl := Option.some.inj found
        show w.countAt q (θ x) = w.app q
        cases θ x <;> simp [countAt, none]
      · cases found
  | .const (.sym _), _, found => Option.some.inj found
  | .const (.name _), _, found => Option.some.inj found
  | .app .app _, _, found => Option.some.inj found
  | .app .code _, _, found => Option.some.inj found

/-- A multiple of a form; nothing is asked of a part counted no times. -/
def times (k : ℕ) (f : Option (Form σ)) : Option (Form σ) :=
  if k = 0 then some ⟨0, []⟩ else f.map fun g => Form.addTimes ⟨0, []⟩ k g

theorem times_value {k : ℕ} {f : Option (Form σ)} {g : Form σ} {v : σ → ℕ → ℤ} {m : ℤ}
    (known : ∀ h, f = some h → h.value v = m) (found : times k f = some g) : g.value v = k * m := by
  unfold times at found
  split at found
  · rename_i zero
    obtain rfl := Option.some.inj found
    simp [Form.value, zero]
  · obtain ⟨h, isH, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [Form.value_addTimes, known h isH]
    simp [Form.value]

/-- **The form of a pattern at a state.** -/
def formAt : σ → Tm → Option (Form σ)
  | q, .var x => some ⟨0, [(1, q, x)]⟩
  | q, .const _ => some ⟨w.leaf q, []⟩
  | q, .app .code ts => (times (w.code q).2.1 (formAt (w.code q).2.2 (ts body))).map fun g =>
      Form.addTimes ⟨(w.code q).1, []⟩ 1 g
  | q, .app .app ts => (w.countTm q (ts head)).bind fun c =>
      (times c.function.1 (formAt c.function.2 (ts head))).bind fun f =>
        (times c.argument.1 (formAt c.argument.2 (ts tail))).map fun a =>
          Form.addTimes (Form.addTimes ⟨c.own, []⟩ 1 f) 1 a

/-- **The measure of an instance is the value of the pattern's form.** -/
theorem formAt_value (θ : ℕ → Expr) : ∀ (t : Tm) (q : σ) {f : Form σ}, w.formAt q t = some f →
    f.value (fun q x => (w.weigh q (θ x) : ℤ)) = w.weigh q (inst θ t)
  | .var x, q, f, found => by
      obtain rfl := Option.some.inj found
      simp [Form.value]
  | .const (.sym _), q, f, found => by
      obtain rfl := Option.some.inj found
      simp [Form.value, inst, weigh]
  | .const (.name _), q, f, found => by
      obtain rfl := Option.some.inj found
      simp [Form.value, inst, weigh]
  | .app .code ts, q, f, found => by
      obtain ⟨g, isG, rfl⟩ := Option.map_eq_some_iff.mp found
      have inner := times_value (v := fun q x => (w.weigh q (θ x) : ℤ)) (fun h isH => formAt_value θ (ts body) _ isH) isG
      rw [Form.value_addTimes, inner]
      simp [Form.value, inst, weigh]
  | .app .app ts, q, f, found => by
      obtain ⟨c, isC, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨f₁, isF, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨a, isA, rfl⟩ := Option.map_eq_some_iff.mp found
      have first := times_value (v := fun q x => (w.weigh q (θ x) : ℤ)) (fun h isH => formAt_value θ (ts head) _ isH) isF
      have second := times_value (v := fun q x => (w.weigh q (θ x) : ℤ)) (fun h isH => formAt_value θ (ts tail) _ isH) isA
      rw [Form.value_addTimes, Form.value_addTimes, first, second]
      simp only [Form.value, inst, weigh, countTm_inst isC]
      push_cast
      simp

theorem times_nonneg {k : ℕ} {f : Option (Form σ)} {g : Form σ} (known : ∀ h, f = some h → ∀ t ∈ h.addends, 0 ≤ t.1)
    (found : times k f = some g) : ∀ t ∈ g.addends, 0 ≤ t.1 := by
  unfold times at found
  split at found
  · obtain rfl := Option.some.inj found
    simp
  · obtain ⟨h, isH, rfl⟩ := Option.map_eq_some_iff.mp found
    intro t inside
    simp only [Form.addTimes, List.nil_append, List.mem_map] at inside
    obtain ⟨u, inH, rfl⟩ := inside
    exact mul_nonneg (Int.natCast_nonneg k) (known h isH u inH)

/-- The coefficients of a pattern's form are not negative. -/
theorem formAt_nonneg : ∀ (t : Tm) (q : σ) {f : Form σ}, w.formAt q t = some f → ∀ u ∈ f.addends, 0 ≤ u.1
  | .var x, q, f, found => by
      obtain rfl := Option.some.inj found
      simp
  | .const _, q, f, found => by
      obtain rfl := Option.some.inj found
      simp
  | .app .code ts, q, f, found => by
      obtain ⟨g, isG, rfl⟩ := Option.map_eq_some_iff.mp found
      have inner := times_nonneg (fun h isH => formAt_nonneg (ts body) _ isH) isG
      simpa [Form.addTimes] using inner
  | .app .app ts, q, f, found => by
      obtain ⟨c, isC, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨f₁, isF, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨a, isA, rfl⟩ := Option.map_eq_some_iff.mp found
      have first := times_nonneg (fun h isH => formAt_nonneg (ts head) _ isH) isF
      have second := times_nonneg (fun h isH => formAt_nonneg (ts tail) _ isH) isA
      intro u inside
      simp only [Form.addTimes, List.nil_append, List.mem_append, List.mem_map] at inside
      rcases inside with ⟨t, inF, rfl⟩ | ⟨t, inA, rfl⟩
      · simpa using first t inF
      · simpa using second t inA

end Weights

/-! ## Measures -/

/-- **A linear measure**: weights, a number every value's measure is at least at each state, and for each state one at
which no value weighs less. -/
structure Measure (σ : Type) extends Weights σ where
  least : σ → ℕ
  above : σ → σ
  least_le : ∀ (q : σ) (e : Expr), least q ≤ toWeights.weigh q e
  le_above : ∀ (q : σ) (e : Expr), toWeights.weigh q e ≤ toWeights.weigh (above q) e

/-- Weights as a measure, with nothing said of what values weigh. -/
def Weights.measure {σ : Type} (w : Weights σ) : Measure σ :=
  { w with least := fun _ => 0, above := id, least_le := fun _ _ => Nat.zero_le _, le_above := fun _ _ => le_rfl }

section Compare

variable {σ : Type} [DecidableEq σ] (m : Measure σ)

/-- **A form is at least a number**: no unknown has a negative total, and the form's number with what its unknowns are at
least reaches the number. -/
def Form.atLeast (k : ℤ) (f : Form σ) : Bool :=
  f.addends.all (fun t => decide (0 ≤ Form.total f.addends t.2)) &&
    decide (k ≤ f.number + (f.addends.map fun t => t.1 * (m.least t.2.1 : ℤ)).sum)

theorem Form.atLeast_sound {k : ℤ} {f : Form σ} (checked : f.atLeast m k = true) (θ : ℕ → Expr) :
    k ≤ f.value fun q x => (m.weigh q (θ x) : ℤ) := by
  simp only [Form.atLeast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨totals, number⟩ := checked
  let keys := (f.addends.map (·.2)).toFinset
  have inside : ∀ t ∈ f.addends, t.2 ∈ keys := fun t inAddends =>
    List.mem_toFinset.mpr (List.mem_map_of_mem inAddends)
  have above : (f.addends.map fun t => t.1 * (m.least t.2.1 : ℤ)).sum ≤
      (f.addends.map fun t => t.1 * (m.weigh t.2.1 (θ t.2.2) : ℤ)).sum := by
    rw [Form.sum_by_unknown (fun key => (m.least key.1 : ℤ)) keys f.addends inside,
      Form.sum_by_unknown (fun key => (m.weigh key.1 (θ key.2) : ℤ)) keys f.addends inside]
    refine Finset.sum_le_sum fun key inKeys => ?_
    obtain ⟨t, inAddends, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inKeys)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast m.least_le _ _) (totals t inAddends)
  simp only [Form.value]
  linarith

omit [DecidableEq σ] in
/-- Measured at the states above, a form whose coefficients are not negative is no smaller. -/
theorem Form.value_le_above {f : Form σ} (positive : ∀ t ∈ f.addends, 0 ≤ t.1) (θ : ℕ → Expr) :
    (f.value fun q x => (m.weigh q (θ x) : ℤ)) ≤ (f.atStates m.above).value fun q x => (m.weigh q (θ x) : ℤ) := by
  have each : ∀ l : List (ℤ × σ × ℕ), (∀ t ∈ l, 0 ≤ t.1) →
      (l.map fun t => t.1 * (m.weigh t.2.1 (θ t.2.2) : ℤ)).sum ≤
        ((l.map fun t => (t.1, m.above t.2.1, t.2.2)).map fun t => t.1 * (m.weigh t.2.1 (θ t.2.2) : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
        intro nonneg
        have here : t.1 * (m.weigh t.2.1 (θ t.2.2) : ℤ) ≤ t.1 * (m.weigh (m.above t.2.1) (θ t.2.2) : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast m.le_above _ _) (nonneg t List.mem_cons_self)
        simp only [List.map_cons, List.sum_cons]
        linarith [ih fun u inL => nonneg u (List.mem_cons_of_mem _ inL)]
  simp only [Form.value, Form.atStates]
  linarith [each f.addends positive]

end Compare

/-! ## The size of a part -/

/-- How the size of the part at a path counts an application: the part the path goes into, or both and one more at the end
of the path. -/
def partCount : List Bool → Count (List Bool)
  | [] => ⟨1, (1, []), (1, [])⟩
  | false :: path => ⟨0, (1, path), (0, [])⟩
  | true :: path => ⟨0, (0, []), (1, path)⟩

/-- **The size of a part, as weights**: the states are the paths. -/
def partWeights : Weights (List Bool) :=
  ⟨fun _ => 1, fun _ => (1, 1, []), partCount, fun _ => []⟩

theorem countAt_partWeights (path : List Bool) (e : Expr) : partWeights.countAt path e = partCount path := by
  cases e <;> rfl

theorem weigh_partWeights : ∀ (e : Expr) (path : List Bool), partWeights.weigh path e = nodes (part path e)
  | .sym _, path => by cases path <;> simp [Weights.weigh, partWeights, part, nodes]
  | .name _, path => by cases path <;> simp [Weights.weigh, partWeights, part, nodes]
  | .code e, path => by
      have inner := weigh_partWeights e []
      cases path <;> simp_all [Weights.weigh, partWeights, part, nodes, Nat.add_comm]
  | .app f a, [] => by
      have first := weigh_partWeights f []
      have second := weigh_partWeights a []
      simp only [Weights.weigh, countAt_partWeights, partCount, first, second, part, nodes]
      omega
  | .app f a, false :: path => by
      simp [Weights.weigh, countAt_partWeights, partCount, weigh_partWeights f path, part]
  | .app f a, true :: path => by
      simp [Weights.weigh, countAt_partWeights, partCount, weigh_partWeights a path, part]

/-- **The size of a part is a linear measure.** -/
def partMeasure : Measure (List Bool) :=
  { partWeights with
    least := fun _ => 1
    above := fun _ => []
    least_le := fun path e => by
      rw [weigh_partWeights]
      exact one_le_nodes _
    le_above := fun path e => by
      rw [weigh_partWeights, weigh_partWeights]
      exact nodes_part_le path e }

end Mettapedia.GSLT.Compilation.Hosting.Premises.LinearMeasures
