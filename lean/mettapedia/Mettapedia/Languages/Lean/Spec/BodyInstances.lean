module

public import Mettapedia.Machines.StatementKeys
public import Mettapedia.Languages.Lean.Spec.LevelImages
public import Mettapedia.Languages.Lean.Spec.ExpressionSupport

/-!
# A prepared body is shared, its arguments are supplied at the call

A text number in a fixed store identifies the body. Map numbers
identify tuples of universes. A specialization contains the body
at the requested universes and still has its ordinary arguments.
The map component of its lookup key can disappear when the body
depends on no parameters. The ordinary arguments may vary freely
between calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.BodyInstances

open Lean4Lean LevelImages
open Mettapedia.Machines.StatementKeys

/-- False positives in the summary cost room in the table. -/
def Covers (term : Expr) (tracks : Bool) : Prop :=
  ∀ i ∈ slots term, tracks = true

def key (tracks : Bool) (map arity : Nat) : Request :=
  .instanceOf (if tracks then map else 0) arity

theorem admissible (tracks : Bool) (map arity : Nat) :
    (key tracks map arity).fits = true ↔ (tracks = true → map < 2^24) ∧ arity < 64 := by
  cases tracks <;> simp [key, Request.fits]

/-- Even two different summaries may share the same row. The arguments
are about to be supplied by the new caller, after the lookup. -/
theorem hit {term : Expr} {p q : Bool} {i j a b : Nat}
    (mode : Policy) (maps : Nat → List VLevel)
    (left : Covers term p) (right : Covers term q)
    (fits : (key p i a).fits = true) (asked : (key q j b).fits = true)
    (found : (key p i a).word = (key q j b).word) :
    a = b ∧ decorate (mode.act (maps i)) term = decorate (mode.act (maps j)) term := by
  obtain ⟨index, arity⟩ := Request.instanceOf.inj ((Request.exact fits asked).mp found)
  refine ⟨arity, reuse mode term ?_⟩
  intro l used
  simp only [left l used, right l used, ite_true] at index
  rw [index]

/-- The same row can be used with a different environment, but a
previous *result* is reusable exactly on the support of the instance.
We state the condition after specialization to cover all three policies. -/
theorem result_iff {term : Expr} {p q : Bool} {i j a b : Nat}
    (mode : Policy) (maps : Nat → List VLevel)
    (left : Covers term p) (right : Covers term q)
    (fits : (key p i a).fits = true) (asked : (key q j b).fits = true)
    (found : (key p i a).word = (key q j b).word)
    {xs ys : List Expr} (len : xs.length = ys.length) (n k : Nat) :
    (decorate (mode.act (maps i)) term).substAll xs n k =
      (decorate (mode.act (maps j)) term).substAll ys n k ↔
      (decorate (mode.act (maps j)) term).AgreeOn k xs ys := by
  rw [(hit mode maps left right fits asked found).2, Expr.substAll_eq_iff len]

/-- For any used parameter there are assignments that give it distinct
images. Thus structural specialization can ignore all map identities
exactly on bodies with no parameter occurrence. -/
theorem omit_iff (term : Expr) :
    (∀ ls rs, term.instL ls = term.instL rs) ↔ Covers term false := by
  constructor
  · intro always i used
    have same := (exact_slots [] (List.replicate (i+1) (.succ .zero)) term).mp
      (always _ _) i used
    simp [List.getD] at same
  · intro empty ls rs
    apply (exact_slots _ _ _).mpr
    intro i used
    exact False.elim (Bool.false_ne_true (empty i used))

namespace Controls

theorem large_unused :
    (key false 16777219 7).fits = true ∧ key false 16777219 7 = key false 0 7 ∧
    (key true 16777219 7).fits = false := by decide

theorem under_binder :
    ¬ Covers (.lam (.sort .zero) (.sort (.param 2))) false := by
  intro h
  exact Bool.false_ne_true (h 2 (by simp [slots, roots, uses]))

theorem arguments_matter :
    ¬ Expr.AgreeOn (.bvar 0) 0 [.sort .zero] [.sort (.succ .zero)] := by
  intro h
  have wrong := h 0 (by decide)
  contradiction

end Controls

end Mettapedia.Languages.Lean.Spec.BodyInstances
