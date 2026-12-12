module

public import Mettapedia.GSLT.Dynamics.MemoizationObserver
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Action.Defs

/-!
# Memoized well-founded recursion

A **recursion** computes its value at an input by a program that calls the recursion at smaller inputs
(`Recursion`). The program is a tree of calls (`Calls`, the free monad on one operation), so a call may depend
on the answers of earlier calls, as in Hashlife's nested recursion. The value `eval` is the unique solution of
the recursion's equations (`eval_eq`, `eval_unique`).

## A table of correct entries changes no result

`evalWith` looks each input up in a table, by its key, before computing it. A table is **coherent** when
every entry is the value of every input carrying its key (`Coherent`, from `MemoizationObserver`). A coherent
table, and every subtable of one, changes no result (`evalWith_eq`, `evalWith_eq_of_subtable`). Coherence may be
asked on a domain closed under the recursion's calls only (`evalWith_eq_on`); Hashlife's recursion is the advance
only on blocks of the right length.

**The key must hold every input the value reads.** An entry that is the correct value of the input it was
computed from answers another input with the same key and another value wrongly (`evalWith_forgetful`).

## A table filled as the recursion runs

`fill` is memoization proper. It threads a ledger (the table, the inputs it computed, the number of lookups)
through the run and stores each computed value under its key. When the key holds every input the value reads
(`SoundKey` on the domain), the run returns the value and keeps the table coherent, and the inputs it computes are
distinct and reachable in the call graph (`fill_spec`). Hence:

* **body evaluations** (misses): at most one per input reachable from the root (`fill_misses_le`);
* **lookups**: one per call that an evaluated body makes, plus one (`fill_lookups_eq`, `fill_lookups_le`).

The recursion without a table evaluates its body once per node of its call tree (`callList`, with
multiplicity). **Without repeated keys a table only adds work** (`fill_no_repeats`): every lookup misses, the
body is evaluated at exactly the nodes of the call tree, and each call pays one lookup and one insertion on top
(`fill_cost_no_repeats`).

## Two points: bodies as functions of the recursive call, and bodies as call trees

A body may also be any function of the recursive call, as `WellFounded.fix` takes it (`FixRecursion`). Its value
and its oracle table are defined the same way, and a coherent table changes no result there too
(`FixRecursion.evalWith_eq`). That form cannot thread a table through the run or count calls, since it does not
say which calls are made; call trees can, and every call-tree recursion is a fix-style one with the same value
and the same oracle table (`Recursion.toFix`, `Recursion.toFix_eval`, `Recursion.toFix_evalWith`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo

open Mettapedia.GSLT.Dynamics.MemoizationObserver

universe u v w uK uσ

/-! ## Programs that call a function -/

/-- **A program calling a function** `X → Obs` and returning an `A`: the free monad on one operation. The
argument of a call may depend on the answers of earlier calls. -/
inductive Calls (X : Type u) (Obs : Type v) (A : Type w) : Type (max u v w) where
  | pure (a : A) : Calls X Obs A
  | call (x : X) (next : Obs → Calls X Obs A) : Calls X Obs A

namespace Calls

variable {X : Type u} {Obs : Type v} {A : Type w}

/-- Run a program, answering every call by `f`. -/
def run (f : X → Obs) : Calls X Obs A → A
  | pure a => a
  | call x next => run f (next (f x))

/-- The calls a program makes when every call is answered by `f`, in order. -/
def trace (f : X → Obs) : Calls X Obs A → List X
  | pure _ => []
  | call x next => x :: trace f (next (f x))

/-- **Every call the program can make, under every answer, satisfies `P`.** -/
inductive Within (P : X → Prop) : Calls X Obs A → Prop where
  | pure (a : A) : Within P (pure a)
  | call {x : X} {next : Obs → Calls X Obs A} : P x → (∀ o, Within P (next o)) → Within P (call x next)

theorem Within.head {P : X → Prop} {x : X} {next : Obs → Calls X Obs A} (h : (Calls.call x next).Within P) :
    P x := by
  cases h with
  | call hx _ => exact hx

theorem Within.tail {P : X → Prop} {x : X} {next : Obs → Calls X Obs A} (h : (Calls.call x next).Within P)
    (o : Obs) :
    (next o).Within P := by
  cases h with
  | call _ hn => exact hn o

theorem Within.mem_trace {P : X → Prop} (f : X → Obs) {p : Calls X Obs A} (h : p.Within P) :
    ∀ y ∈ p.trace f, P y := by
  induction p with
  | pure a => intro y member; simp [trace] at member
  | call x next ih =>
      intro y member
      simp only [trace, List.mem_cons] at member
      rcases member with rfl | member
      · exact h.head
      · exact ih (f x) (h.tail _) y member

/-- Run a program whose calls satisfy `P`, answering them by a function defined on `P`. -/
def runOn (P : X → Prop) (f : (y : X) → P y → Obs) : (p : Calls X Obs A) → p.Within P → A
  | pure a, _ => a
  | call x next, h => runOn P f (next (f x h.head)) (h.tail _)

theorem runOn_eq_run (P : X → Prop) (f : (y : X) → P y → Obs) (g : X → Obs) (agree : ∀ y hy, f y hy = g y)
    (p : Calls X Obs A) (h : p.Within P) : p.runOn P f h = p.run g := by
  induction p with
  | pure a => rfl
  | call x next ih =>
      show runOn P f (next (f x h.head)) (h.tail _) = run g (next (g x))
      rw [ih (f x h.head) (h.tail _), agree]

/-- **A run reads its oracle only at the calls it makes.** -/
theorem run_congr {f g : X → Obs} (p : Calls X Obs A) (agree : ∀ y ∈ p.trace g, f y = g y) : p.run f = p.run g := by
  induction p with
  | pure a => rfl
  | call x next ih =>
      have head : f x = g x := agree x (by simp [trace])
      show run f (next (f x)) = run g (next (g x))
      rw [head]
      exact ih (g x) fun y member => agree y (by simp [trace, member])

/-- **Thread a state through a program**, answering each call by `f`. -/
def thread {σ : Type uσ} (P : X → Prop) (f : (y : X) → P y → σ → Obs × σ) :
    (p : Calls X Obs A) → p.Within P → σ → A × σ
  | pure a, _, s => (a, s)
  | call x next, h, s => thread P f (next (f x h.head s).1) (h.tail _) (f x h.head s).2

/-- Threading a list, appending the list each call returns, collects the lists of the calls made. -/
theorem thread_append (P : X → Prop) (g : X → Obs) (l : X → List X) (p : Calls X Obs A) (h : p.Within P)
    (acc : List X) :
    p.thread P (fun y _ acc => (g y, acc ++ l y)) h acc = (p.run g, acc ++ (p.trace g).flatMap l) := by
  induction p generalizing acc with
  | pure a => simp [thread, run, trace]
  | call x next ih =>
      show thread P _ (next (g x)) (h.tail _) (acc ++ l x) = (run g (next (g x)), _)
      rw [ih (g x) (h.tail _)]
      simp [trace, List.append_assoc]

/-- **At most `n` calls along every path** of the program. -/
inductive AtMost : ℕ → Calls X Obs A → Prop where
  | pure (n : ℕ) (a : A) : AtMost n (pure a)
  | call {n : ℕ} {x : X} {next : Obs → Calls X Obs A} : (∀ o, AtMost n (next o)) → AtMost (n + 1) (call x next)

theorem AtMost.length_trace_le (f : X → Obs) {n : ℕ} {p : Calls X Obs A} (h : p.AtMost n) :
    (p.trace f).length ≤ n := by
  induction h with
  | pure n a => simp [trace]
  | @call n x next _ ih => simpa [trace] using ih (f x)

theorem AtMost.mono {n m : ℕ} {p : Calls X Obs A} (h : p.AtMost n) (le : n ≤ m) : p.AtMost m := by
  induction h generalizing m with
  | pure n a => exact .pure m a
  | @call n x next _ ih =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact .call fun o => ih o (by omega)

end Calls

/-! ## Recursions -/

/-- **A well-founded recursion**: at each input, a program calling the recursion at inputs below it. -/
structure Recursion (X : Type u) (Obs : Type v) where
  below : X → X → Prop
  wf : WellFounded below
  body : X → Calls X Obs Obs
  decreasing : ∀ x, (body x).Within (below · x)

namespace Recursion

variable {X : Type u} {Obs : Type v} (R : Recursion X Obs)

/-- **The value of a recursion.** -/
noncomputable def eval : X → Obs :=
  R.wf.fix fun x rec => (R.body x).runOn (R.below · x) rec (R.decreasing x)

/-- The value is a solution of the recursion's equations. -/
theorem eval_eq (x : X) : R.eval x = (R.body x).run R.eval := by
  unfold eval
  rw [WellFounded.fix_eq]
  exact Calls.runOn_eq_run (R.below · x) _ (R.wf.fix _) (fun _ _ => rfl) _ _

/-- **The recursion's equations have one solution.** -/
theorem eval_unique (g : X → Obs) (solves : ∀ x, g x = (R.body x).run g) : g = R.eval := by
  funext x
  refine R.wf.induction (C := fun x => g x = R.eval x) x ?_
  intro x ih
  rw [solves, R.eval_eq x]
  exact Calls.run_congr _ fun y member => ih y ((R.decreasing x).mem_trace _ y member)

/-- `y` is called when the body at `x` runs with the recursion's own answers. -/
def CallsAt (x y : X) : Prop := y ∈ (R.body x).trace R.eval

/-- **Reachable in the call graph.** -/
def Reaches (x y : X) : Prop := Relation.ReflTransGen R.CallsAt x y

theorem below_of_callsAt {x y : X} (h : R.CallsAt x y) : R.below y x :=
  (R.decreasing x).mem_trace _ y h

theorem ne_of_transGen_callsAt {x y : X} (h : Relation.TransGen R.CallsAt x y) : y ≠ x := by
  have below : Relation.TransGen R.below y x := by
    induction h with
    | single step => exact .single (R.below_of_callsAt step)
    | tail _ step ih => exact .head (R.below_of_callsAt step) ih
  rintro rfl
  have wf := R.wf.transGen
  exact (wf.apply y).rec (motive := fun z _ => ¬ Relation.TransGen R.below z z)
    (fun z _ ih self => ih z self self) below

/-- The number of calls the body at `x` makes. -/
noncomputable def callCount (x : X) : ℕ := ((R.body x).trace R.eval).length

/-! ## A table consulted before each computation -/

variable {K : Type uK}

/-- **The recursion with a table**: look the input up by its key before computing it. -/
noncomputable def evalWith (key : X → K) (table : Table K Obs) : X → Obs :=
  R.wf.fix fun x rec => (table (key x)).getD ((R.body x).runOn (R.below · x) rec (R.decreasing x))

theorem evalWith_apply (key : X → K) (table : Table K Obs) (x : X) :
    R.evalWith key table x = (table (key x)).getD ((R.body x).run (R.evalWith key table)) := by
  unfold evalWith
  rw [WellFounded.fix_eq]
  congr 1
  exact Calls.runOn_eq_run (R.below · x) _ (R.wf.fix _) (fun _ _ => rfl) _ _

/-- **A table of correct entries changes no result**, on a domain closed under the calls the recursion makes:
every entry is the value of every input of the domain carrying its key. -/
theorem evalWith_eq_on {key : X → K} {table : Table K Obs} (D : X → Prop)
    (closed : ∀ x, D x → ∀ y, R.CallsAt x y → D y)
    (coherent : Coherent (fun y : Subtype D => key y.1) (fun y => R.eval y.1) table) :
    ∀ x, D x → R.evalWith key table x = R.eval x := by
  intro x
  refine R.wf.induction (C := fun x => D x → R.evalWith key table x = R.eval x) x ?_
  intro x ih hx
  rw [evalWith_apply]
  cases found : table (key x) with
  | some o => exact (coherent (key x) o found ⟨x, hx⟩ rfl).symm
  | none =>
      rw [Option.getD_none, R.eval_eq x]
      exact Calls.run_congr _ fun y member => ih y (R.below_of_callsAt member) (closed x hx y member)

/-- **A coherent table changes no result.** -/
theorem evalWith_eq {key : X → K} {table : Table K Obs} (coherent : Coherent key R.eval table) :
    R.evalWith key table = R.eval := by
  funext x
  exact R.evalWith_eq_on (fun _ => True) (fun _ _ _ _ => trivial)
    (fun k o found y same => coherent k o found y.1 same) x trivial

/-- **A table serving any subset of correct entries changes no result.** -/
theorem evalWith_eq_of_subtable {key : X → K} {table table' : Table K Obs} (coherent : Coherent key R.eval table)
    (sub : Subtable table' table) : R.evalWith key table' = R.eval :=
  R.evalWith_eq (coherent_of_subtable coherent sub)

/-- The empty table changes no result. -/
theorem evalWith_empty (key : X → K) : R.evalWith key Table.empty = R.eval :=
  R.evalWith_eq (coherent_empty key R.eval)

/-- **A key that forgets an input the value reads is unsound**: store the correct value of `x`; the table then
answers `y`, which carries the same key and has another value, with the value of `x`. -/
theorem evalWith_forgetful [DecidableEq K] (key : X → K) {x y : X} (same : key x = key y)
    (differ : R.eval x ≠ R.eval y) :
    R.evalWith key (store key R.eval Table.empty x) y = R.eval x ∧ R.evalWith key (store key R.eval Table.empty x) y ≠ R.eval y := by
  have answered : R.evalWith key (store key R.eval Table.empty x) y = R.eval x := by
    rw [evalWith_apply, ← same, store_key, Option.getD_some]
  exact ⟨answered, answered ▸ differ⟩

/-! ## A table filled as the recursion runs -/

/-- **The ledger of a memoized run**: the table, the inputs whose body was evaluated (most recent first), and the
number of lookups. -/
structure Ledger (X : Type u) (K : Type uK) (Obs : Type v) where
  table : Table K Obs
  missed : List X
  lookups : ℕ

/-- The empty ledger. -/
def Ledger.empty : Ledger X K Obs := ⟨Table.empty, [], 0⟩

variable [DecidableEq K]

/-- Enter a value under a key. -/
def insertEntry (table : Table K Obs) (k : K) (o : Obs) : Table K Obs :=
  fun k' => if k' = k then some o else table k'

theorem insertEntry_eq_store (key : X → K) (obs : X → Obs) (table : Table K Obs) (x : X) :
    insertEntry table (key x) (obs x) = store key obs table x := rfl

/-- One step of the memoized run, given the run at the inputs below. -/
def fillStep (key : X → K) (x : X) (rec : (y : X) → R.below y x → Ledger X K Obs → Obs × Ledger X K Obs)
    (L : Ledger X K Obs) : Obs × Ledger X K Obs :=
  match L.table (key x) with
  | some o => (o, { L with lookups := L.lookups + 1 })
  | none =>
      let r := (R.body x).thread (R.below · x) rec (R.decreasing x) { L with lookups := L.lookups + 1 }
      (r.1, { r.2 with table := insertEntry r.2.table (key x) r.1, missed := x :: r.2.missed })

/-- **The memoized run**: look the input up; on a miss, run the body with the table threaded through its calls,
then store the value under the input's key. -/
noncomputable def fill (key : X → K) : X → Ledger X K Obs → Obs × Ledger X K Obs :=
  R.wf.fix (R.fillStep key)

theorem fill_apply (key : X → K) (x : X) (L : Ledger X K Obs) :
    R.fill key x L = R.fillStep key x (fun y _ => R.fill key y) L := by
  unfold fill
  rw [WellFounded.fix_eq]

theorem fill_hit (key : X → K) {x : X} {L : Ledger X K Obs} {o : Obs} (found : L.table (key x) = some o) :
    R.fill key x L = (o, { L with lookups := L.lookups + 1 }) := by
  rw [fill_apply, fillStep, found]

theorem fill_miss (key : X → K) {x : X} {L : Ledger X K Obs} (absent : L.table (key x) = none) :
    R.fill key x L =
      let r := (R.body x).thread (R.below · x) (fun y _ => R.fill key y) (R.decreasing x)
        { L with lookups := L.lookups + 1 }
      (r.1, { r.2 with table := insertEntry r.2.table (key x) r.1, missed := x :: r.2.missed }) := by
  rw [fill_apply, fillStep, absent]

/-- **A good ledger** on a domain: its table is coherent there, and every input it computed has its key in the
table. -/
structure Good (key : X → K) (D : X → Prop) (L : Ledger X K Obs) : Prop where
  coherent : Coherent (fun y : Subtype D => key y.1) (fun y => R.eval y.1) L.table
  recorded : ∀ y ∈ L.missed, (L.table (key y)).isSome

omit [DecidableEq K] in
theorem good_empty (key : X → K) (D : X → Prop) : R.Good key D (Ledger.empty : Ledger X K Obs) :=
  ⟨coherent_empty _ _, fun _ member => by simp [Ledger.empty] at member⟩

/-- The specification of a memoized run from a ledger, for inputs computed below a set of roots. -/
def FillSpec (key : X → K) (D : X → Prop) (roots : List X) (calls : ℕ) (L : Ledger X K Obs)
    (L' : Ledger X K Obs) : Prop :=
  R.Good key D L' ∧ Subtable L.table L'.table ∧
    ∃ new : List X, L'.missed = new ++ L.missed ∧ new.Nodup ∧
      (∀ y ∈ new, (∃ z ∈ roots, R.Reaches z y) ∧ L.table (key y) = none) ∧
      L'.lookups = L.lookups + calls + (new.map R.callCount).sum

omit [DecidableEq K] in
theorem subtable_refl (t : Table K Obs) : Subtable t t := fun _ _ h => h

omit [DecidableEq K] in
theorem subtable_trans {t₁ t₂ t₃ : Table K Obs} (h₁ : Subtable t₁ t₂) (h₂ : Subtable t₂ t₃) : Subtable t₁ t₃ :=
  fun k o h => h₂ k o (h₁ k o h)

/-- Threading the memoized run through a program whose calls lie in the domain. -/
theorem thread_spec (key : X → K) (D : X → Prop)
    {x : X} (ih : ∀ y, R.below y x → D y → ∀ L : Ledger X K Obs, R.Good key D L →
      (R.fill key y L).1 = R.eval y ∧ ((R.fill key y L).2.table (key y)).isSome ∧
        R.FillSpec key D [y] 1 L (R.fill key y L).2) :
    ∀ (p : Calls X Obs Obs) (hp : p.Within (R.below · x)), (∀ y ∈ p.trace R.eval, D y) →
      ∀ L : Ledger X K Obs, R.Good key D L →
        (p.thread (R.below · x) (fun y _ => R.fill key y) hp L).1 = p.run R.eval ∧
        R.FillSpec key D (p.trace R.eval) (p.trace R.eval).length L
          (p.thread (R.below · x) (fun y _ => R.fill key y) hp L).2 := by
  intro p
  induction p with
  | pure a =>
      intro _ _ L good
      refine ⟨rfl, good, subtable_refl _, [], by simp [Calls.thread], List.nodup_nil, by simp, ?_⟩
      simp [Calls.thread, Calls.trace]
  | call y next ihp =>
      intro hp inside L good
      have hy : D y := inside y (by simp [Calls.trace])
      obtain ⟨value, -, good₁, sub₁, new₁, missed₁, nodup₁, fresh₁, lookups₁⟩ :=
        ih y hp.head hy L good
      have rest := ihp (R.eval y) (hp.tail _) (fun z member => inside z (by simp [Calls.trace, member]))
        (R.fill key y L).2 good₁
      have unfold : (Calls.call y next).thread (R.below · x) (fun y _ => R.fill key y) hp L =
          (next (R.fill key y L).1).thread (R.below · x) (fun y _ => R.fill key y) (hp.tail _)
            (R.fill key y L).2 := rfl
      rw [value] at unfold
      rw [unfold]
      obtain ⟨result, good₂, sub₂, new₂, missed₂, nodup₂, fresh₂, lookups₂⟩ := rest
      refine ⟨result, good₂, subtable_trans sub₁ sub₂, new₂ ++ new₁, ?_, ?_, ?_, ?_⟩
      · rw [missed₂, missed₁, List.append_assoc]
      · refine List.nodup_append.mpr ⟨nodup₂, nodup₁, ?_⟩
        intro a member₂ b member₁ same
        subst same
        have present := good₁.recorded a (by rw [missed₁]; exact List.mem_append_left _ member₁)
        rw [(fresh₂ a member₂).2] at present
        simp at present
      · intro z member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨⟨w, wIn, reach⟩, absent⟩ := fresh₂ z member
          refine ⟨⟨w, by simp [Calls.trace, wIn], reach⟩, ?_⟩
          cases found : L.table (key z) with
          | none => rfl
          | some o => rw [sub₁ _ o found] at absent; cases absent
        · obtain ⟨⟨w, wIn, reach⟩, absent⟩ := fresh₁ z member
          simp only [List.mem_singleton] at wIn
          subst wIn
          exact ⟨⟨w, by simp [Calls.trace], reach⟩, absent⟩
      · rw [lookups₂, lookups₁]
        simp only [Calls.trace, List.length_cons, List.map_append, List.sum_append]
        omega

/-- **The memoized run is correct and keeps its ledger good**, when the key holds every input the value reads
on a domain closed under the calls. It computes only inputs reachable from the root, each once, and looks up
once for the root and once for every call of an evaluated body. -/
theorem fill_spec (key : X → K) (D : X → Prop) (closed : ∀ x, D x → ∀ y, R.CallsAt x y → D y)
    (sound : SoundKey (fun y : Subtype D => key y.1) (fun y => R.eval y.1)) :
    ∀ x, D x → ∀ L : Ledger X K Obs, R.Good key D L →
      (R.fill key x L).1 = R.eval x ∧ ((R.fill key x L).2.table (key x)).isSome ∧
        R.FillSpec key D [x] 1 L (R.fill key x L).2 := by
  intro x
  refine R.wf.induction (C := fun x => D x → ∀ L : Ledger X K Obs, R.Good key D L →
      (R.fill key x L).1 = R.eval x ∧ ((R.fill key x L).2.table (key x)).isSome ∧
        R.FillSpec key D [x] 1 L (R.fill key x L).2) x ?_
  intro x ih hx L good
  cases found : L.table (key x) with
  | some o =>
      rw [R.fill_hit key found]
      refine ⟨(good.coherent (key x) o found ⟨x, hx⟩ rfl).symm, by simp [found], ⟨good.coherent, good.recorded⟩,
        subtable_refl _, [], by simp, List.nodup_nil, by simp, by simp⟩
  | none =>
      rw [R.fill_miss key found]
      let L₀ : Ledger X K Obs := { L with lookups := L.lookups + 1 }
      have good₀ : R.Good key D L₀ := ⟨good.coherent, good.recorded⟩
      obtain ⟨result, good₁, sub₁, new, missed₁, nodup₁, fresh₁, lookups₁⟩ :=
        R.thread_spec key D (fun y below hy L good => ih y below hy L good) (R.body x) (R.decreasing x)
          (fun y member => closed x hx y member) L₀ good₀
      set r := (R.body x).thread (R.below · x) (fun y _ => R.fill key y) (R.decreasing x) L₀ with hr
      have value : r.1 = R.eval x := by rw [result, ← R.eval_eq]
      have coherent' : Coherent (fun y : Subtype D => key y.1) (fun y => R.eval y.1)
          (insertEntry r.2.table (key x) r.1) := by
        rw [value]
        exact coherent_store_of_soundKey sound good₁.coherent ⟨x, hx⟩
      refine ⟨value, by simp [insertEntry], ⟨coherent', ?_⟩, ?_, x :: new, ?_, ?_, ?_, ?_⟩
      · intro y member
        simp only [List.mem_cons] at member
        by_cases same : key y = key x
        · simp [insertEntry, same]
        · simp only [insertEntry, same, ite_false]
          rcases member with rfl | member
          · exact absurd rfl same
          · exact good₁.recorded y member
      · intro k o present
        have inR : r.2.table k = some o := sub₁ k o present
        by_cases same : k = key x
        · subst same; rw [found] at present; cases present
        · simp [insertEntry, same, inR]
      · show x :: r.2.missed = (x :: new) ++ L.missed
        rw [missed₁]; rfl
      · refine List.nodup_cons.mpr ⟨?_, nodup₁⟩
        intro member
        obtain ⟨⟨z, zIn, reach⟩, -⟩ := fresh₁ x member
        have trans : Relation.TransGen R.CallsAt x x := Relation.TransGen.head' zIn reach
        exact R.ne_of_transGen_callsAt trans rfl
      · intro y member
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · exact ⟨⟨y, by simp, Relation.ReflTransGen.refl⟩, found⟩
        · obtain ⟨⟨z, zIn, reach⟩, absent⟩ := fresh₁ y member
          exact ⟨⟨x, by simp, Relation.ReflTransGen.head zIn reach⟩, absent⟩
      · show r.2.lookups = L.lookups + 1 + ((x :: new).map R.callCount).sum
        rw [lookups₁]
        simp only [List.map_cons, List.sum_cons, callCount, L₀]
        omega

/-- **Memoization returns the value** (from the empty ledger, with a key that holds every input). -/
theorem fill_eval (key : X → K) (sound : SoundKey key R.eval) (x : X) :
    (R.fill key x Ledger.empty).1 = R.eval x :=
  (R.fill_spec key (fun _ => True) (fun _ _ _ _ => trivial) (fun a b same => sound a.1 b.1 same) x trivial
    Ledger.empty (R.good_empty key _)).1

/-- **The body is evaluated at most once per input reachable from the root**: the inputs computed are distinct
and reachable, so a finite set of reachable inputs bounds the misses. -/
theorem fill_misses_le (key : X → K) (D : X → Prop) (closed : ∀ x, D x → ∀ y, R.CallsAt x y → D y)
    (sound : SoundKey (fun y : Subtype D => key y.1) (fun y => R.eval y.1)) {x : X} (hx : D x)
    [DecidableEq X] (B : Finset X) (bound : ∀ y, R.Reaches x y → y ∈ B) :
    (R.fill key x Ledger.empty).2.missed.length ≤ B.card := by
  obtain ⟨-, -, -, -, new, missed, nodup, fresh, -⟩ :=
    R.fill_spec key D closed sound x hx Ledger.empty (R.good_empty key D)
  have same : (R.fill key x Ledger.empty).2.missed = new := by simpa [Ledger.empty] using missed
  rw [same, ← List.toFinset_card_of_nodup nodup]
  apply Finset.card_le_card
  intro y member
  obtain ⟨⟨z, zIn, reach⟩, -⟩ := fresh y (List.mem_toFinset.mp member)
  simp only [List.mem_singleton] at zIn
  subst zIn
  exact bound y reach

/-- **Lookups**: one for the root, and one for every call made by an evaluated body. -/
theorem fill_lookups_eq (key : X → K) (D : X → Prop) (closed : ∀ x, D x → ∀ y, R.CallsAt x y → D y)
    (sound : SoundKey (fun y : Subtype D => key y.1) (fun y => R.eval y.1)) {x : X} (hx : D x) :
    (R.fill key x Ledger.empty).2.lookups = 1 + ((R.fill key x Ledger.empty).2.missed.map R.callCount).sum := by
  obtain ⟨-, -, -, -, new, missed, -, -, lookups⟩ :=
    R.fill_spec key D closed sound x hx Ledger.empty (R.good_empty key D)
  have same : (R.fill key x Ledger.empty).2.missed = new := by simpa [Ledger.empty] using missed
  rw [same, lookups]
  simp [Ledger.empty]

/-- **When every body makes at most `c` calls, lookups are at most `1 + c` per miss.** -/
theorem fill_lookups_le (key : X → K) (D : X → Prop) (closed : ∀ x, D x → ∀ y, R.CallsAt x y → D y)
    (sound : SoundKey (fun y : Subtype D => key y.1) (fun y => R.eval y.1)) {x : X} (hx : D x) (c : ℕ)
    (bounded : ∀ y, (R.body y).AtMost c) :
    (R.fill key x Ledger.empty).2.lookups ≤ 1 + c * (R.fill key x Ledger.empty).2.missed.length := by
  rw [R.fill_lookups_eq key D closed sound hx]
  have each : ∀ n ∈ (R.fill key x Ledger.empty).2.missed.map R.callCount, n ≤ c := by
    intro n member
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp member
    exact (bounded y).length_trace_le _
  have := List.sum_le_length_nsmul _ c each
  simp only [List.length_map, smul_eq_mul] at this
  rw [Nat.mul_comm]
  omega

/-! ## Without repeats a table only adds work -/

/-- **The call tree of the recursion without a table**, in the order its bodies are evaluated (with
multiplicity). Its length is the number of body evaluations of the plain recursion. -/
noncomputable def callList : X → List X :=
  R.wf.fix fun x rec =>
    x :: ((R.body x).thread (R.below · x) (fun y hy acc => (R.eval y, acc ++ rec y hy)) (R.decreasing x) []).2

theorem callList_eq (x : X) : R.callList x = x :: ((R.body x).trace R.eval).flatMap R.callList := by
  unfold callList
  rw [WellFounded.fix_eq]
  have := Calls.thread_append (R.below · x) R.eval (R.wf.fix fun x rec =>
    x :: ((R.body x).thread (R.below · x) (fun y hy acc => (R.eval y, acc ++ rec y hy)) (R.decreasing x) []).2)
    (R.body x) (R.decreasing x) []
  simp only [List.nil_append] at this
  rw [this]

theorem mem_callList_self (x : X) : x ∈ R.callList x := by
  rw [callList_eq]; exact List.mem_cons_self

/-- The plain recursion evaluates its body once at the root and once for every node below each call. -/
theorem length_callList (x : X) :
    (R.callList x).length = 1 + (((R.body x).trace R.eval).map fun y => (R.callList y).length).sum := by
  rw [callList_eq, List.length_cons, List.length_flatMap, Nat.add_comm]

/-- Threading the memoized run through a program whose subtrees carry no repeated key. -/
theorem thread_no_repeats (key : X → K) {x : X}
    (ih : ∀ y, R.below y x → ∀ L : Ledger X K Obs, ((R.callList y).map key).Nodup →
      (∀ z ∈ R.callList y, L.table (key z) = none) →
      (R.fill key y L).1 = R.eval y ∧
        (∃ new, (R.fill key y L).2.missed = new ++ L.missed ∧ new.Perm (R.callList y)) ∧
        (R.fill key y L).2.lookups = L.lookups + (R.callList y).length ∧
        ∀ k, ((R.fill key y L).2.table k).isSome ↔ (L.table k).isSome ∨ k ∈ (R.callList y).map key) :
    ∀ (p : Calls X Obs Obs) (hp : p.Within (R.below · x)) (L : Ledger X K Obs),
      (((p.trace R.eval).flatMap R.callList).map key).Nodup →
      (∀ z ∈ (p.trace R.eval).flatMap R.callList, L.table (key z) = none) →
      (p.thread (R.below · x) (fun y _ => R.fill key y) hp L).1 = p.run R.eval ∧
        (∃ new, (p.thread (R.below · x) (fun y _ => R.fill key y) hp L).2.missed = new ++ L.missed ∧
          new.Perm ((p.trace R.eval).flatMap R.callList)) ∧
        (p.thread (R.below · x) (fun y _ => R.fill key y) hp L).2.lookups =
          L.lookups + ((p.trace R.eval).flatMap R.callList).length ∧
        ∀ k, ((p.thread (R.below · x) (fun y _ => R.fill key y) hp L).2.table k).isSome ↔
          (L.table k).isSome ∨ k ∈ ((p.trace R.eval).flatMap R.callList).map key := by
  intro p
  induction p with
  | pure a =>
      intro _ L _ _
      refine ⟨rfl, ⟨[], by simp [Calls.thread], by simp [Calls.trace]⟩, by simp [Calls.thread, Calls.trace], ?_⟩
      intro k; simp [Calls.thread, Calls.trace]
  | call y next ihp =>
      intro hp L nodup absent
      have split : ((Calls.call y next).trace R.eval).flatMap R.callList =
          R.callList y ++ ((next (R.eval y)).trace R.eval).flatMap R.callList := by
        simp [Calls.trace]
      rw [split] at nodup absent ⊢
      rw [List.map_append] at nodup
      obtain ⟨nodupHead, nodupRest, disjoint⟩ := List.nodup_append.mp nodup
      obtain ⟨value, ⟨new₁, missed₁, perm₁⟩, lookups₁, table₁⟩ :=
        ih y hp.head L nodupHead fun z member => absent z (List.mem_append_left _ member)
      have absentRest : ∀ z ∈ ((next (R.eval y)).trace R.eval).flatMap R.callList,
          (R.fill key y L).2.table (key z) = none := by
        intro z member
        cases found : (R.fill key y L).2.table (key z) with
        | none => rfl
        | some o =>
            have present := (table₁ (key z)).mp (by simp [found])
            rcases present with present | present
            · rw [absent z (List.mem_append_right _ member)] at present; cases present
            · exact absurd rfl (disjoint (key z) present (key z) (List.mem_map_of_mem member))
      obtain ⟨result, ⟨new₂, missed₂, perm₂⟩, lookups₂, table₂⟩ :=
        ihp (R.eval y) (hp.tail _) (R.fill key y L).2 nodupRest absentRest
      have unfold : (Calls.call y next).thread (R.below · x) (fun y _ => R.fill key y) hp L =
          (next (R.fill key y L).1).thread (R.below · x) (fun y _ => R.fill key y) (hp.tail _)
            (R.fill key y L).2 := rfl
      rw [value] at unfold
      rw [unfold]
      refine ⟨result, ⟨new₂ ++ new₁, by rw [missed₂, missed₁, List.append_assoc], ?_⟩, ?_, ?_⟩
      · exact (List.perm_append_comm.trans (List.Perm.append perm₁ perm₂))
      · rw [lookups₂, lookups₁, List.length_append]; omega
      · intro k
        rw [table₂, table₁, List.map_append, List.mem_append]
        tauto

/-- **Without repeated keys every lookup misses**: from a table without the keys of the call tree, the memoized
run evaluates the body at exactly the nodes of the call tree and looks up once per node. -/
theorem fill_no_repeats (key : X → K) :
    ∀ x (L : Ledger X K Obs), ((R.callList x).map key).Nodup → (∀ z ∈ R.callList x, L.table (key z) = none) →
      (R.fill key x L).1 = R.eval x ∧
        (∃ new, (R.fill key x L).2.missed = new ++ L.missed ∧ new.Perm (R.callList x)) ∧
        (R.fill key x L).2.lookups = L.lookups + (R.callList x).length ∧
        ∀ k, ((R.fill key x L).2.table k).isSome ↔ (L.table k).isSome ∨ k ∈ (R.callList x).map key := by
  intro x
  refine R.wf.induction (C := fun x => ∀ (L : Ledger X K Obs), ((R.callList x).map key).Nodup →
      (∀ z ∈ R.callList x, L.table (key z) = none) →
      (R.fill key x L).1 = R.eval x ∧
        (∃ new, (R.fill key x L).2.missed = new ++ L.missed ∧ new.Perm (R.callList x)) ∧
        (R.fill key x L).2.lookups = L.lookups + (R.callList x).length ∧
        ∀ k, ((R.fill key x L).2.table k).isSome ↔ (L.table k).isSome ∨ k ∈ (R.callList x).map key) x ?_
  intro x ih L nodup absent
  have found : L.table (key x) = none := absent x (R.mem_callList_self x)
  rw [R.callList_eq x] at nodup absent ⊢
  rw [List.map_cons, List.nodup_cons] at nodup
  obtain ⟨fresh, nodupRest⟩ := nodup
  rw [R.fill_miss key found]
  let L₀ : Ledger X K Obs := { L with lookups := L.lookups + 1 }
  obtain ⟨result, ⟨new, missed, perm⟩, lookups, table⟩ :=
    R.thread_no_repeats key (fun y below L nodup absent => ih y below L nodup absent) (R.body x)
      (R.decreasing x) L₀ nodupRest (fun z member => absent z (List.mem_cons_of_mem _ member))
  refine ⟨by rw [result, ← R.eval_eq], ⟨x :: new, ?_, List.Perm.cons x perm⟩, ?_, ?_⟩
  · show x :: _ = x :: new ++ L.missed
    rw [missed]; rfl
  · show _ = L.lookups + (x :: _).length
    rw [lookups, List.length_cons]
    simp only [L₀]
    omega
  · intro k
    show (insertEntry _ (key x) _ k).isSome ↔ _
    by_cases same : k = key x
    · subst same; simp [insertEntry]
    · simp only [insertEntry, same, ite_false, List.map_cons, List.mem_cons, false_or]
      exact table k

/-- **Without repeated keys a table only adds work.** From the empty ledger, the memoized run evaluates the body
once per node of the call tree, as the plain recursion does, makes no hit, and pays one lookup and one insertion
per node on top: its cost exceeds the plain recursion's by `(lookup + insert)` per node. -/
theorem fill_cost_no_repeats (key : X → K) (x : X) (nodup : ((R.callList x).map key).Nodup)
    (bodyCost lookupCost insertCost : ℕ) :
    (R.fill key x Ledger.empty).2.missed.length = (R.callList x).length ∧
      (R.fill key x Ledger.empty).2.lookups = (R.fill key x Ledger.empty).2.missed.length ∧
      (R.fill key x Ledger.empty).2.missed.length * bodyCost +
          (R.fill key x Ledger.empty).2.lookups * lookupCost +
          (R.fill key x Ledger.empty).2.missed.length * insertCost =
        (R.callList x).length * bodyCost + (R.callList x).length * (lookupCost + insertCost) := by
  obtain ⟨-, ⟨new, missed, perm⟩, lookups, -⟩ :=
    R.fill_no_repeats key x Ledger.empty nodup fun _ _ => rfl
  have count : (R.fill key x Ledger.empty).2.missed.length = (R.callList x).length := by
    rw [missed]; simp [Ledger.empty, perm.length_eq]
  have lookups' : (R.fill key x Ledger.empty).2.lookups = (R.callList x).length := by
    rw [lookups]; simp [Ledger.empty]
  refine ⟨count, by rw [lookups', count], ?_⟩
  rw [count, lookups']
  ring

end Recursion

/-! ## Fix-style recursions -/

/-- **A recursion whose body is any function of the recursive call**, as `WellFounded.fix` takes it. -/
structure FixRecursion (X : Type u) (Obs : Type v) where
  below : X → X → Prop
  wf : WellFounded below
  body : (x : X) → ((y : X) → below y x → Obs) → Obs

namespace FixRecursion

variable {X : Type u} {Obs : Type v} (R : FixRecursion X Obs) {K : Type uK}

/-- Its value. -/
noncomputable def eval : X → Obs := R.wf.fix R.body

/-- Its value with an oracle table. -/
noncomputable def evalWith (key : X → K) (table : Table K Obs) : X → Obs :=
  R.wf.fix fun x rec => (table (key x)).getD (R.body x rec)

/-- **A coherent table changes no result of a fix-style recursion.** -/
theorem evalWith_eq {key : X → K} {table : Table K Obs} (coherent : Coherent key R.eval table) :
    R.evalWith key table = R.eval := by
  funext x
  refine R.wf.induction (C := fun x => R.evalWith key table x = R.eval x) x ?_
  intro x ih
  unfold evalWith eval
  rw [WellFounded.fix_eq, WellFounded.fix_eq]
  cases found : table (key x) with
  | some o =>
      rw [Option.getD_some]
      have := coherent (key x) o found x rfl
      unfold eval at this
      rw [WellFounded.fix_eq] at this
      exact this.symm
  | none =>
      rw [Option.getD_none]
      congr 1
      funext y below
      exact ih y below

end FixRecursion

namespace Recursion

variable {X : Type u} {Obs : Type v} (R : Recursion X Obs) {K : Type uK}

/-- **A call-tree recursion as a fix-style one**: its body is the run of the call tree. -/
def toFix : FixRecursion X Obs where
  below := R.below
  wf := R.wf
  body x rec := (R.body x).runOn (R.below · x) rec (R.decreasing x)

/-- The fix-style value is the call-tree value. -/
theorem toFix_eval : R.toFix.eval = R.eval := rfl

/-- The fix-style oracle table is the call-tree oracle table. -/
theorem toFix_evalWith (key : X → K) (table : Table K Obs) : R.toFix.evalWith key table = R.evalWith key table :=
  rfl

end Recursion

#print axioms Recursion.eval_unique
#print axioms Recursion.evalWith_eq_on
#print axioms Recursion.evalWith_eq_of_subtable
#print axioms Recursion.evalWith_forgetful
#print axioms Recursion.fill_spec
#print axioms Recursion.fill_misses_le
#print axioms Recursion.fill_lookups_le
#print axioms Recursion.fill_no_repeats
#print axioms Recursion.fill_cost_no_repeats
#print axioms FixRecursion.evalWith_eq

end Mettapedia.GSLT.Memo
