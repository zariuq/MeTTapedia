module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Regions
public import Mathlib.Order.FixedPoints

/-!
# Unfolded equations in a changing file

A private plan captures its own declaration and the calls inlined into
it. A call left in the code goes through the current dispatch table.
For each equation the host can use the private plan or read the current
body. This decision can change between questions.

The proof covers repeated unfolding, recursive equations, dependent
continuations and both answer observations. Only captured declarations
need revalidation. Equality is required on code, never on final answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile

universe u v
variable {Q : Type u} {V : Type v}

/-- All call sites, even those under continuations. A quoted name
is data and does not by itself create a dispatch dependency. -/
def calls (q : Q) : Code Q V → Prop
  | .empty | .quote _ => False
  | .call i => q = i
  | .superpose l r => calls q l ∨ calls q r
  | .letE a k => calls q a ∨ ∃ x, calls q (k x)
  | .once a => calls q a
  | .collapse a k => calls q a ∨ ∃ b, calls q (k b)

theorem subst_on {f g : Q → Code Q V} {c : Code Q V}
    (same : ∀ q, calls q c → f q = g q) : c.subst f = c.subst g := by
  induction c with
  | empty | quote => rfl
  | call q => exact same q rfl
  | superpose a b left right =>
    rw [Code.subst,Code.subst,left (fun i h => same i (.inl h)),right (fun i h => same i (.inr h))]
  | once _ ih => rw [Code.subst,Code.subst,ih same]
  | letE _ _ producer body | collapse _ _ producer body =>
    rw [Code.subst,Code.subst,producer (fun i h => same i (.inl h))]
    congr 1
    exact funext fun x => body x fun i h => same i (.inr ⟨x,h⟩)

abbrev Pass (Q : Type u) := Q → Q → Bool

/-- The head of the list is the outermost pass. -/
def prepare (P : Equations Q V) : List (Pass Q) → Equations Q V
  | [] => P
  | choose :: rest => (prepare P rest).inlineProgram choose

/-- Which source rows were copied into the prepared row of q.
The test for the last pass examines the residual it was run on. -/
def needs (P : Equations Q V) : List (Pass Q) → Q → Q → Prop
  | [], q, j => q = j
  | choose :: rest, q, j =>
    needs P rest q j ∨
      ∃ i, calls i (prepare P rest q) ∧ choose q i = true ∧ needs P rest i j

theorem needs_self (P : Equations Q V) (passes : List (Pass Q)) (q : Q) :
    needs P passes q q := by
  induction passes with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

theorem captured {old current : Equations Q V} {passes : List (Pass Q)} {q : Q}
    (intact : ∀ i, needs old passes q i → old i = current i) :
    prepare old passes q = prepare current passes q := by
  induction passes generalizing q with
  | nil => exact intact q rfl
  | cons choose rest ih =>
    have here := ih (q := q) fun j h => intact j (.inl h)
    rw [prepare,prepare,Equations.inlineProgram,Equations.inlineProgram,← here]
    apply subst_on
    intro i hit
    unfold Equations.inlineCall
    split
    · rename_i selected
      exact ih fun j h => intact j (.inr ⟨i,hit,selected,h⟩)
    · rfl

/-- The decision is per row. Declining to use a cached row dispatches
to the current equation, even if its caller was unfolded. -/
def plan (old current : Equations Q V) (passes : List (Pass Q)) (reuse : Q → Bool) :
    Equations Q V :=
  fun q => if reuse q then prepare old passes q else current q

def Valid (old current : Equations Q V) (passes : List (Pass Q)) (reuse : Q → Bool) :=
  ∀ q, reuse q = true → ∀ i, needs old passes q i → old i = current i

open Equations (runs step)

variable {old current : Equations Q V} {passes : List (Pass Q)} {reuse : Q → Bool}

theorem Valid.fresh (ok : Valid old current passes reuse) :
    plan old current passes reuse = plan current current passes reuse := by
  funext q
  unfold plan
  split
  · exact captured (ok q ‹_›)
  · rfl

theorem all_unfolded (P : Equations Q V) (o : Order) (passes : List (Pass Q)) :
    runs (prepare P passes) o = runs P o := by
  induction passes with
  | nil => rfl
  | cons choose rest ih => rw [prepare,Equations.inline_correct,ih]

/-- Every post-fixed approximation is enlarged by replacing calls
with the bodies that justify them, also after several passes. -/
private theorem enlarges (P : Equations Q V) (o : Order) (passes : List (Pass Q))
    {ρ : Replies Q V} (post : ρ ≤ step P o ρ) :
    step P o ρ ≤ step (prepare P passes) o ρ := by
  induction passes with
  | nil => exact le_rfl
  | cons choose rest ih =>
    refine le_trans ih ?_
    intro q
    rw [prepare,step,step,Equations.inlineProgram,Code.eval_subst]
    refine Code.eval_mono _ _ ?_
    intro i
    dsimp only [Equations.inlineCall]
    split
    · exact (post.trans ih) i
    · exact fun _ => Or.inr

/-- Selective fallback need not use the same pass on all rows.
Intersect the evaluator step with the mixed program's observations
until the intersection is a post-fixed approximation. Enlargement
then shows that the intersection is already closed under the evaluator. -/
theorem plan_current (P : Equations Q V) (passes : List (Pass Q)) (reuse : Q → Bool) (o : Order) :
    runs (plan P P passes reuse) o = runs P o := by
  let G := plan P P passes reuse
  apply le_antisymm
  · refine Equations.least G o (ρ := runs P o) (fun q => .stop q) ?_
    intro q
    change Code.eval o _ (if reuse q then _ else _) ≤ _
    split
    · rw [← all_unfolded P o passes]
      exact le_of_eq (Equations.unfold_at _ _ _).symm
    · exact le_of_eq (Equations.unfold_at _ _ _).symm
  · let T : Replies Q V →o Replies Q V := {
      toFun := fun ρ => runs G o ⊓ step P o ρ
      monotone' := fun _ _ h => inf_le_inf le_rfl (Equations.step_mono _ _ h) }
    let X := T.lfp
    have eq : runs G o ⊓ step P o X = X := OrderHom.map_lfp T
    have left : X ≤ runs G o := le_trans eq.ge inf_le_left
    have right : X ≤ step P o X := le_trans eq.ge inf_le_right
    have more := enlarges P o passes right
    have below : step P o X ≤ step G o X := by
      intro q
      change _ ≤ Code.eval o X (if reuse q then _ else _)
      split
      · exact more q
      · exact le_rfl
    have closed : step P o X ≤ X := by
      refine le_trans (b := runs G o ⊓ step P o X) (le_inf ?_ le_rfl) eq.le
      exact below.trans ((Equations.step_mono G o left).trans (Equations.fixed G o).le)
    exact le_trans (Equations.least P o (fun q => closed q _ (Code.stoppable ..)) closed) left

/-- No termination assumption. All finite prefixes, including an
interrupted search with no answers, are preserved. -/
theorem Valid.reports (ok : Valid old current passes reuse) (o : Order) :
    runs (plan old current passes reuse) o = runs current o := by
  rw [ok.fresh,plan_current]

theorem Valid.returns (ok : Valid old current passes reuse) (o : Order) (q : Q)
    (b : Multiset V) :
    (plan old current passes reuse).Returns o q b ↔ current.Returns o q b := by
  rw [Equations.Returns,Equations.Returns,ok.reports]

end Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile
