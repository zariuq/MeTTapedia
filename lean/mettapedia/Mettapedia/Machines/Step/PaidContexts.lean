module

public import Mathlib.Data.Multiset.AddSub
public import Mettapedia.GSLT.Compilation.Hosting.Soup.BagCongruence
public import Mettapedia.GSLT.LanguageDef.LayeredDefinition

/-!
# Unchanged bag members beside a paid step

Work at the boundary between selection and firing. A *ground instance*
has selected its members, produced new members, and has an ordered list
of step conditions. It contains the bindings used for its price. Local
answers, including any freshness conditions, are part of the choice of
instance. The surrounding multiset is outside that choice.

There are two ways to put an instance into a bag. An explicit congruence
may be used repeatedly, in any subproof as well as at the root. A direct
reader instead picks an arbitrary remainder at each instance and passes
it on. The removed congruence is a real firing in the first presentation.
We compare the actual `Pays` relation of the two trees, including their
conditions in order. The trees, their sizes and their multiplicities of
derivations need not agree.

The result is for the semantics on multisets of members. The hypotheses
on the surface language (in particular, a flattening bag with a unit
and a remainder invisible to the action) justify using this presentation.
A rule that tests or spends the remainder does not have this form.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Step.PaidContexts

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.GSLT.LanguageDef.RewriteFirings
open Mettapedia.GSLT.LanguageDef.LayeredDefinition
open Mettapedia.GSLT.Compilation.Hosting.Soup.LanguageSteps (Congruence)

variable {α : Type}

/-- Each side is a multiset. Equal members can participate separately. -/
structure Change (α : Type) where
  prior : Multiset α
  next : Multiset α

def Change.among (d : Change α) (rest : Multiset α) : Change α :=
  ⟨d.prior + rest, d.next + rest⟩

@[simp] theorem Change.empty (d : Change α) : d.among 0 = d := by
  simp [among]

theorem Change.join (d : Change α) (r s : Multiset α) :
    (d.among r).among s = d.among (r + s) := by
  simp [among, add_assoc]

/-- The selected instance. The context around it is not an argument. -/
structure Instance (α : Type) where
  rule : RewriteRule
  env : Bindings
  change : Change α
  calls : List (Change α)

/-- Names of the three distinct positions of the congruence. -/
structure Names where
  label : String
  source : String
  target : String
  tail : String
  different : source ≠ target
  left : source ≠ tail
  right : target ≠ tail

def Names.rule (n : Names) : RewriteRule where
  name := n.label
  typeContext := []
  premises := [.congruence (.fvar n.source) (.fvar n.target)]
  left := .collection .hashBag [.fvar n.source] (some n.tail)
  right := .collection .hashBag [.fvar n.target] (some n.tail)

theorem Names.recognized (n : Names) : Congruence n.rule :=
  ⟨n.source, n.target, n.tail, n.different, n.left, n.right, rfl, rfl, rfl⟩

structure Book (α : Type) where
  language : Instance α → Prop
  names : Names
  present : Multiset α → Pattern

def Book.wrap (b : Book α) (d : Change α) (r : Multiset α) (f : Firing) : Firing :=
  .of b.names.rule [(b.names.source, b.present d.prior), (b.names.target, b.present d.next),
    (b.names.tail, b.present r)] [f]

mutual
  /-- The presentation with the congruence as a separate inference. -/
  inductive Written (b : Book α) : Change α → Firing → Prop
    | action {i : Instance α} {fs : List Firing} (admit : b.language i)
        (inside : WrittenCalls b i.calls fs) : Written b i.change (.of i.rule i.env fs)
    | frame {d : Change α} {f : Firing} (inner : Written b d f) (rest : Multiset α) :
        Written b (d.among rest) (b.wrap d rest f)

  inductive WrittenCalls (b : Book α) : List (Change α) → List Firing → Prop
    | nil : WrittenCalls b [] []
    | cons {d : Change α} {ds : List (Change α)} {f : Firing} {fs : List Firing}
        (head : Written b d f) (tail : WrittenCalls b ds fs) : WrittenCalls b (d :: ds) (f :: fs)
end

mutual
  /-- Select once, leaving the same members on the two sides. -/
  inductive Selected (b : Book α) : Change α → Firing → Prop
    | action {i : Instance α} {fs : List Firing} (admit : b.language i)
        (inside : SelectedCalls b i.calls fs) (rest : Multiset α) :
        Selected b (i.change.among rest) (.of i.rule i.env fs)

  inductive SelectedCalls (b : Book α) : List (Change α) → List Firing → Prop
    | nil : SelectedCalls b [] []
    | cons {d : Change α} {ds : List (Change α)} {f : Firing} {fs : List Firing}
        (head : Selected b d f) (tail : SelectedCalls b ds fs) : SelectedCalls b (d :: ds) (f :: fs)
end

variable {b : Book α} {d : Change α} {ds : List (Change α)} {f : Firing} {fs : List Firing}
  {base : BasePremiseEvaluator} {w : Purse} {toll : RewriteRule → Toll}

theorem Selected.extend (step : Selected b d f) (r : Multiset α) :
    Selected b (d.among r) f := by
  cases step with
  | action admit inside rest =>
    rw [Change.join]
    exact .action admit inside (rest + r)

/-- A silent frame is invisible even when a nested call changes its purse. -/
theorem pay_frame (free : toll b.names.rule = { takes := .hole }) (r : Multiset α)
    (before after : Pattern) :
    Pays base w toll (b.wrap d r f) before after ↔ Pays base w toll f before after := by
  simp [Book.wrap, Pays, PayInTurn, free, Granted, OneHoleContext.instantiate]

def Costs (base : BasePremiseEvaluator) (w : Purse) (toll : RewriteRule → Toll) (f g : Firing) : Prop :=
  ∀ u v, Pays base w toll f u v ↔ Pays base w toll g u v

def SequenceCosts (base : BasePremiseEvaluator) (w : Purse) (toll : RewriteRule → Toll)
    (fs gs : List Firing) : Prop :=
  ∀ u v, PayInTurn base w toll fs u v ↔ PayInTurn base w toll gs u v

theorem SequenceCosts.action {gs : List Firing} (h : SequenceCosts base w toll fs gs)
    (rule : RewriteRule) (env : Bindings) :
    Costs base w toll (.of rule env fs) (.of rule env gs) := by
  intro u v
  simp only [Pays, h _ _]

theorem SequenceCosts.cons {g : Firing} {gs : List Firing} (h : SequenceCosts base w toll fs gs)
    (first : Costs base w toll f g) : SequenceCosts base w toll (f :: fs) (g :: gs) := by
  intro u v
  simp only [PayInTurn, h _ _, first _ _]

mutual
  theorem Written.select {d : Change α} {f : Firing}
      (free : toll b.names.rule = { takes := .hole })
      (trace : Written b d f) : ∃ g, Selected b d g ∧ Costs base w toll f g := by
    cases trace with
    | action admit inside =>
      obtain ⟨gs, allSelected, prices⟩ := WrittenCalls.select free inside
      exact ⟨_, by simpa only [Change.empty] using Selected.action admit allSelected 0, prices.action _ _⟩
    | frame inner rest =>
      obtain ⟨g, selected, prices⟩ := Written.select free inner
      exact ⟨g, selected.extend rest, fun u v => (pay_frame free rest u v).trans (prices u v)⟩

  theorem WrittenCalls.select {ds : List (Change α)} {fs : List Firing}
      (free : toll b.names.rule = { takes := .hole })
      (trace : WrittenCalls b ds fs) : ∃ gs, SelectedCalls b ds gs ∧ SequenceCosts base w toll fs gs := by
    cases trace with
    | nil => exact ⟨[], .nil, fun _ _ => Iff.rfl⟩
    | cons head tail =>
      obtain ⟨g, selected, price⟩ := Written.select free head
      obtain ⟨gs, allSelected, prices⟩ := WrittenCalls.select free tail
      exact ⟨_, .cons selected allSelected, prices.cons price⟩
end

mutual
  theorem Selected.expand {d : Change α} {f : Firing}
      (free : toll b.names.rule = { takes := .hole })
      (trace : Selected b d f) : ∃ g, Written b d g ∧ Costs base w toll f g := by
    cases trace with
    | action admit inside rest =>
      obtain ⟨gs, allWritten, prices⟩ := SelectedCalls.expand free inside
      exact ⟨_, .frame (.action admit allWritten) rest,
        fun u v => (prices.action _ _ u v).trans (pay_frame free rest u v).symm⟩

  theorem SelectedCalls.expand {ds : List (Change α)} {fs : List Firing}
      (free : toll b.names.rule = { takes := .hole })
      (trace : SelectedCalls b ds fs) : ∃ gs, WrittenCalls b ds gs ∧ SequenceCosts base w toll fs gs := by
    cases trace with
    | nil => exact ⟨[], .nil, fun _ _ => Iff.rfl⟩
    | cons head tail =>
      obtain ⟨g, written, price⟩ := Selected.expand free head
      obtain ⟨gs, allWritten, prices⟩ := SelectedCalls.expand free tail
      exact ⟨_, .cons written allWritten, prices.cons price⟩
end

/-- All input and output purses, in both directions. -/
theorem paid_iff (free : toll b.names.rule = { takes := .hole }) (u v : Pattern) :
    (∃ f, Written b d f ∧ Pays base w toll f u v) ↔
      ∃ g, Selected b d g ∧ Pays base w toll g u v := by
  constructor
  · rintro ⟨_, trace, paid⟩
    obtain ⟨g, step, cost⟩ := trace.select (base := base) (w := w) free
    exact ⟨g, step, (cost u v).mp paid⟩
  · rintro ⟨_, step, paid⟩
    obtain ⟨f, trace, cost⟩ := step.expand (base := base) (w := w) free
    exact ⟨f, trace, (cost u v).mp paid⟩

/-- A fixed selection determines the untouched multiplicities even when
the source has several indistinguishable copies. -/
theorem remainder_unique {x y : Change α} {r s : Multiset α}
    (given : x.prior = y.prior) (same : x.prior + r = y.prior + s) : r = s :=
  add_left_cancel (by simpa only [given] using same : y.prior + r = y.prior + s)

/-- Selecting one copy changes only that copy. -/
theorem among_twins {x y : α} {i : Instance α} (member : b.language i)
    (pair : i.change = ⟨{x}, {y}⟩) (closed : i.calls = []) :
    Selected b ⟨{x} + {x}, {y} + {x}⟩ (.of i.rule i.env []) := by
  have inside : SelectedCalls b i.calls [] := by rw [closed]; exact .nil
  simpa only [pair, Change.among] using Selected.action member inside {x}

/-- A price on the congruence invalidates even the local cost equivalence.
The leaf alone can run with an empty purse. The same leaf inside a
one-token frame cannot. -/
theorem visible_frame (rule : RewriteRule) (bindings : Bindings) (rest : Multiset α)
    (leaf : toll rule = { takes := .hole })
    (charged : toll b.names.rule = .price "coin" [.apply "token" []]) :
    Pays base w toll (.of rule bindings []) (.apply "empty" []) (.apply "empty" []) ∧
      ¬ Pays base w toll (b.wrap d rest (.of rule bindings [])) (.apply "empty" []) (.apply "empty" []) := by
  constructor
  · simp [leaf, Pays, PayInTurn, Granted, OneHoleContext.instantiate]
  · simp [Book.wrap, Pays, charged, Toll.price_takes, stack]

/-- If the untouched part is inspected, selecting a local redex before
adding it is unsound. A negative premise forbids this extra occurrence. -/
theorem absence_not_local (x : α) (test : Multiset α → Prop)
    (absence : ∀ bag, test bag ↔ x ∉ bag) :
    test 0 ∧ ¬ test ((0 : Multiset α) + {x}) := by
  simp [absence]

end Mettapedia.Machines.Step.PaidContexts
