module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmission
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Quantifying over the live occurrences of a rule

A query is evaluated at a solution of a particular firing. Its domain consists
of present occurrences, including the rows about to be consumed. Two rows
with equal labels still have two summands. Selection of a best *firing*
is independent of the operation used to summarize rows inside its guard.

The general grading may replace checks. The refinements here can instead
require all the written checks and exact collect claims before comparison.
This distinction matters even with constant weights.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmission

open Interface (Frames)
open Interface.Frames (Solution)

universe uO uT uH uE uOcc uSite uQ uV uP uW uF

/-- Aggregate expressions. The symbols for predicates and measurements
are supplied by a rule language. A sum may live in a different type from
the truth degrees. -/
inductive Aggregate (Pred : Type uP) (Weight : Type uW) (V : Type uV) where
  | literal (v : V)
  | count (test : Pred)
  | sum (test : Pred) (measure : Weight)
  | best (test : Pred) (measure : Weight)
  | plus (x y : Aggregate Pred Weight V)

variable {Pred : Type uP} {Weight : Type uW} {V : Type uV} {O : Type uOcc}

/-- Tests and weights are evaluated on a row in the same environment.
The meaning of the symbols can depend on the solution and the firing. -/
structure Reading (O : Type uOcc) (Pred : Type uP) (Weight : Type uW) (V : Type uV) where
  test : Pred → O → Bool
  measure : Weight → O → V

namespace Reading

variable (R : Reading O Pred Weight V) (live : Finset O)

def rows (p : Pred) := live.filter (fun i => R.test p i = true)

theorem mem_rows (p : Pred) (i : O) :
    i ∈ R.rows live p ↔ i ∈ live ∧ R.test p i = true := Finset.mem_filter

variable [AddCommMonoidWithOne V] [SemilatticeSup V] [OrderBot V]

def eval : Aggregate Pred Weight V → V
  | .literal v => v
  | .count p => ((R.rows live p).card : V)
  | .sum p w => ∑ i ∈ R.rows live p, R.measure w i
  | .best p w => (R.rows live p).sup (R.measure w)
  | .plus x y => eval x + eval y

/-- An empty join has the bottom value. To require an actual witness,
combine a join test with nonemptiness, or use a strict cutoff. -/
theorem best_le (p : Pred) (w : Weight) (v : V) :
    R.eval live (.best p w) ≤ v ↔ ∀ i ∈ live, R.test p i = true → R.measure w i ≤ v := by
  simp only [eval, Finset.sup_le_iff, mem_rows, and_imp]

/-- Equality of the predicate and weight readings on the live rows
suffices to reuse every aggregate. -/
theorem eval_local (S : Reading O Pred Weight V)
    (test : ∀ p i, i ∈ live → R.test p i = S.test p i)
    (value : ∀ w i, i ∈ live → R.measure w i = S.measure w i)
    (e : Aggregate Pred Weight V) : R.eval live e = S.eval live e := by
  have same (p : Pred) : R.rows live p = S.rows live p := by
    ext i
    rw [mem_rows, mem_rows]
    exact and_congr_right fun hi => by rw [test p i hi]
  induction e with
  | literal => rfl
  | count p => simp only [eval, same]
  | sum p w =>
    rw [eval, eval, same]
    exact Finset.sum_congr rfl fun i h => value w i ((S.mem_rows live p i).mp h).1
  | best p w =>
    rw [eval, eval, same]
    exact Finset.sup_congr rfl fun i h => value w i ((S.mem_rows live p i).mp h).1
  | plus x y hx hy => rw [eval, eval, hx, hy]

end Reading

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  [DecidableEq O] {E : Extensions.{uO, uH, uE} Hom} {P : Program.{uO, uT, uSite} Tm}
  {Q : Type uQ} (X : Frames Tm Hom)

/-- The input alphabet of probes can come from the generated logic.
A local parameter used by a probe must be one of the rule's terms, so its
opening is covered by the same freshness law as the rest of the rule. -/
structure Vocabulary (Tm : Obj → Type uT) (Pred : Type uP) (Weight : Type uW) (V : Type uV) where
  test : (b : Obj) → Pred → List (Tm b) → Tm b → Bool
  measure : (b : Obj) → Weight → List (Tm b) → Tm b → V

def Vocabulary.atSolution (v : Vocabulary Tm Pred Weight V)
    (s : State Tm O) (f : Firing O E P s.frame) {b : Obj} (σ : Hom (E.target f.ext) b) :
    Reading O Pred Weight V :=
  let args := f.rule.terms.map fun t => X.act σ (X.act f.opening t)
  let row := fun o => X.act σ (f.row X s o)
  ⟨fun p o => v.test b p args (row o), fun w o => v.measure b w args (row o)⟩

/-- Evaluate a rule-site expression on one solution. An explicit readout
keeps the additive scale separate from the scale of admission. -/
def aggregateGuard [AddCommMonoidWithOne V] [SemilatticeSup V] [OrderBot V]
    (v : Vocabulary Tm Pred Weight V) (expr : P.Site → Aggregate Pred Weight V)
    (readout : P.Site → V → Q) (s : State Tm O) (f : Firing O E P s.frame)
    (b : Obj) (σ : Hom (E.target f.ext) b) : Q :=
  readout f.site ((v.atSolution X s f σ).eval s.present (expr f.site))

section Filter

variable [CompleteLattice Q] {F : Type uF}

open Classical in
noncomputable def eligible (valid : F → Prop) (d : F → Q) (f : F) : Q :=
  if valid f then d f else ⊥

theorem eligible_best (valid : F → Prop) (d : F → Q) (f : F) :
    best (eligible valid d) f ↔
      valid f ∧ d f ≠ ⊥ ∧ ∀ g, valid g → ¬ d f < d g := by
  classical
  by_cases ok : valid f
  · simp only [best, eligible, ok, true_and]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro g
    by_cases vg : valid g <;> simp [vg]
  · simp [best, eligible, ok]

end Filter

variable [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- A mandatory check and a claim about a collect are required at every
solution of nonzero support. Unsupported instantiations have no veto. -/
def Required (κ : Sameness Tm Q) (s : State Tm O) (f : Firing O E P s.frame) : Prop :=
  ∀ (b : Obj) (σ : Hom (E.target f.ext) b),
    storeDegree X κ σ (f.information X s) ≠ ⊥ → f.Holds X s σ

/-- Restrict candidates before resolving. Even a high-scoring invalid
candidate cannot veto a lower-scoring valid firing under best. -/
noncomputable def Grading.requireChecks (G : Grading O E P Q) : Grading O E P Q :=
  {G with resolve := fun s scores f =>
    Required X G.same s f ∧ scores f ≠ ⊥ ∧
      G.resolve s (eligible (Required X G.same s) scores) f}

omit [IsQuantale Q] in
theorem Grading.required (G : Grading O E P Q) {s : State Tm O} {f : Firing O E P s.frame}
    (h : (G.requireChecks X).Admits X s f) : Required X G.same s f := h.2.2.1

omit [DecidableEq O] in
theorem required_crisp (proper : (1 : Q) ≠ ⊥) (s : State Tm O) (f : Firing O E P s.frame) :
    Required X (crisp (Q := Q) X) s f ↔
      X.Entails (f.information X s) (fun _ σ => f.Holds X s σ) := by
  constructor
  · intro h b σ sol
    apply h b σ
    rw [storeDegree_crisp, indicator_true sol]
    exact proper
  · intro h b σ pos
    apply h b σ
    by_contra no
    exact pos ((storeDegree_crisp X σ _).trans (indicator_false no))

/-- Priorities over the exact rule language. -/
noncomputable def priority (weight : (s : State Tm O) → Firing O E P s.frame → Q) :
    Grading O E P Q :=
  Grading.requireChecks X ⟨crisp X, fun s f _ _ => weight s f, fun _ => best⟩

theorem unprepared_bottom {s : State Tm O} (f : Firing O E P s.frame)
    (guard : (b : Obj) → Hom (E.target f.ext) b → Q)
    (h : ¬ (step X O E P).Prepares f) : degree X (crisp X) s f guard = ⊥ := by
  unfold degree
  split
  · rename_i ok
    rw [solvableDegree_crisp, indicator_false (show ¬ X.Solvable (f.information X s) from
      fun ready => h ⟨ok.1, ok.2, ready⟩), Quantale.bot_mul]
  · rfl

theorem priority_iff (proper : (1 : Q) ≠ ⊥)
    (weight : (s : State Tm O) → Firing O E P s.frame → Q)
    (s : State Tm O) (f : Firing O E P s.frame) :
    (priority X weight).Admits X s f ↔ f.Admits X s ∧ weight s f ≠ ⊥ ∧
      ∀ g : Firing O E P s.frame, g.Admits X s → ¬ weight s f < weight s g := by
  let d := fun g : Firing O E P s.frame => degree X (crisp X) s g (fun _ _ => weight s g)
  let req : Firing O E P s.frame → Prop := Required X (crisp (Q := Q) X) s
  have yes (g : Firing O E P s.frame) (adm : g.Admits X s) : d g = weight s g :=
    degree_weight X s g ⟨adm.1, adm.2.1, adm.2.2.1⟩ _
  have check (g : Firing O E P s.frame) (ok : req g) (pos : d g ≠ ⊥) : g.Admits X s := by
    by_cases ready : (step X O E P).Prepares g
    · exact ⟨ready.1, ready.2.1, ready.2.2, (required_crisp X proper s g).mp ok⟩
    exact (pos (unprepared_bottom X g _ ready)).elim
  change _ ∧ _ ∧ req f ∧ d f ≠ ⊥ ∧ best (eligible req d) f ↔ _
  rw [eligible_best]
  constructor
  · rintro ⟨_, _, ok, pos, _, _, maximal⟩
    have adm := check f ok pos
    refine ⟨adm, (yes f adm) ▸ pos, fun g hg => ?_⟩
    rw [← yes f adm, ← yes g hg]
    exact maximal g ((required_crisp X proper s g).mpr hg.2.2.2)
  · rintro ⟨adm, positive, greatest⟩
    have ok := (required_crisp X proper s f).mpr adm.2.2.2
    have pos : d f ≠ ⊥ := (yes f adm).symm ▸ positive
    refine ⟨adm.1, adm.2.1, ok, pos, ok, pos, fun g hg up => ?_⟩
    have bg := check g hg (ne_bot_of_gt up)
    rw [yes f adm, yes g bg] at up
    exact greatest g bg up

/-- Add a score to the declared checks of a rule. The resolver compares
scores only after the mandatory checks have been applied. -/
noncomputable def addThreshold
    (score : (s : State Tm O) → (f : Firing O E P s.frame) → (b : Obj) → Hom (E.target f.ext) b → Q)
    (θ : Q) : Grading O E P Q :=
  Grading.requireChecks X ⟨crisp X, score, fun _ => threshold θ⟩

/-- An aggregate guard refines the existing step. The same candidate
must meet its threshold at every solution, even if different rows
supply the score at different solutions. -/
theorem addThreshold_iff (proper : (1 : Q) ≠ ⊥)
    (score : (s : State Tm O) → (f : Firing O E P s.frame) → (b : Obj) → Hom (E.target f.ext) b → Q)
    {θ : Q} (positive : ¬ θ ≤ ⊥) (s : State Tm O) (f : Firing O E P s.frame) :
    (addThreshold X score θ).Admits X s f ↔ f.Admits X s ∧
      ∀ (b : Obj) (σ : Hom (E.target f.ext) b),
        X.Models σ (f.information X s) → θ ≤ score s f b σ := by
  classical
  let d := fun g : Firing O E P s.frame => degree X (crisp X) s g (score s g)
  let req : Firing O E P s.frame → Prop := Required X (crisp (Q := Q) X) s
  change _ ∧ _ ∧ req f ∧ d f ≠ ⊥ ∧ θ ≤ eligible req d f ↔ _
  constructor
  · rintro ⟨_, _, ok, pos, high⟩
    have ready : (step X O E P).Prepares f := by
      by_contra notReady
      exact pos (unprepared_bottom X f _ notReady)
    rw [eligible, ite_eq_left ok] at high
    have h : θ ≤ degree X (crisp X) s f (score s f) := high
    rw [degree_of_prepared X s f ready, le_iInf_iff] at h
    exact ⟨⟨ready.1, ready.2.1, ready.2.2, (required_crisp X proper s f).mp ok⟩,
      fun b σ sol => (le_iInf_iff.mp (h ⟨b, σ⟩)) sol⟩
  · rintro ⟨adm, high⟩
    have ok : req f := (required_crisp X proper s f).mpr adm.2.2.2
    have h : θ ≤ d f := by
      unfold d
      rw [degree_of_prepared X s f ⟨adm.1,adm.2.1,adm.2.2.1⟩]
      exact le_iInf₂ fun σ sol => high σ.1 σ.2 sol
    refine ⟨adm.1, adm.2.1, ok, fun eq => positive (h.trans eq.le), ?_⟩
    rwa [eligible, ite_eq_left ok]

section Best

variable {F : Type uF} (offered : F → Prop) (value : F → Q)

omit [CommMonoid Q] [IsQuantale Q] in
/-- The extra premise needed to retain a winner when the candidate
set grows. Ties and incomparable scores remain admissible. -/
theorem best_after_growth {larger : F → Prop} (inc : ∀ i, offered i → larger i)
    {f : F} (won : best (eligible offered value) f) :
    best (eligible larger value) f ↔
      ∀ i, larger i → ¬ offered i → ¬ value f < value i := by
  rw [eligible_best] at won ⊢
  constructor
  · exact fun choice i live _ => choice.2.2 i live
  · intro new
    refine ⟨inc _ won.1, won.2.1, fun i live => ?_⟩
    by_cases old : offered i
    · exact won.2.2 i old
    · exact new i live old

end Best

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedAdmission
