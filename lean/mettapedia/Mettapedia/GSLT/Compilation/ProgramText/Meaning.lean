module

public import Mettapedia.GSLT.Compilation.ProgramText.Scoped

/-!
# Reading a transform after substitution

Applying a function variable uses the native contextual substitution.
Constructor cancellations take place on its result. Equality at an open
frame means equality at every closed assignment of the frame. It is
therefore stable under every further contextual substitution.

An order or disequality check asks that its Boolean answer agree with
truth at every closed assignment consistent with the firing. It adds
nothing to the information of the firing.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Contextual (Terms)
open RuleSyntax.Reflection.Acting.HigherOrder (atom)
open Interface (Frames)
open Interface.Frames (Frame contextual)

abbrev closedSig := signature sig (frame []).arity

mutual
  def project {Γ : Ctx sig} {s : sig.Srt} : Term closedSig Γ s → Term sig Γ s
    | .var x => .var x
    | .op (.inl op) args => .op op (projectArgs args)
    | .op (.inr (.mk i)) _ => nomatch i

  def projectArgs {Γ : Ctx sig} {args} : Args closedSig args Γ → Args sig args Γ
    | .nil => .nil
    | .cons x xs => .cons (project x) (projectArgs xs)
end

mutual
  theorem project_rigid {Γ : Ctx sig} {s : sig.Srt} :
      ∀ tree : Term sig Γ s, project (Rigid.includeTerm (frame []).arity tree) = tree
    | .var _ => rfl
    | .op op args => congrArg (Term.op op) (projectArgs_rigid args)

  theorem projectArgs_rigid {Γ : Ctx sig} {args} :
      ∀ xs : Args sig args Γ, projectArgs (Rigid.includeArgs (frame []).arity xs) = xs
    | .nil => rfl
    | .cons x xs => congrArg₂ Args.cons (project_rigid x) (projectArgs_rigid xs)
end

def closed (form : Form) := (elaborate [] [] form).map project

def number : Form → Option Int
  | .literal (.int n) => some n
  | .list [.sym "+",x,y] => do return (← number x) + (← number y)
  | _ => none

def Comparison.holds : Comparison → Form → Form → Prop
  | .apart, x, y => x ≠ y
  | .less, x, y => ∃ a b, number x = some a ∧ number y = some b ∧ a < b
  | .atMost, x, y => ∃ a b, number x = some a ∧ number y = some b ∧ a ≤ b

open scoped Classical in
noncomputable def compareValues (op : Comparison) (x y : Form) :=
  Form.literal (.bool (decide (op.holds x y)))

noncomputable def meaning {Γ : Ctx sig} {s : sig.Srt} : Term sig Γ s → Form :=
  view compareValues

variable {a b : Frame sig}

/-- An observation retains the full context of its term. -/
noncomputable def image (x : Terms sig (frame [])) : Ctx sig × Form :=
  (x.1, meaning (project x.2.2))

theorem image_rigid (x : Term sig [] ()) :
    image (atom x (frame [])) = ([],meaning x) := by
  change ([], meaning (project (Rigid.includeTerm (frame []).arity x))) = _
  erw [project_rigid]

/-- Every variable, including a variable taking parameters, can be
assigned a constant. This supplies a point at every frame. -/
def point (a : Frame sig) : Assignment a.arity (frame []).arity :=
  fun _ => .op (.inl (.symbol "unit")) .nil

def equal (x y : Terms sig a) : Prop :=
  ∀ σ : Assignment a.arity (frame []).arity,
    image (instantiateObservation σ x) = image (instantiateObservation σ y)

def action : Frames (Terms sig) (fun a b => Assignment a.arity b.arity) where
  E := equal
  equivalence _ := ⟨fun _ _ => rfl, fun h σ => (h σ).symm, fun h k σ => (h σ).trans (k σ)⟩
  act := instantiateObservation
  id a := generator a.arity
  comp := Assignment.compose
  act_id := instantiateObservation_identity
  act_comp := fun g f t => (instantiateObservation_comp f g t).symm
  preserves := by
    intro a b f x y h σ
    rw [instantiateObservation_comp, instantiateObservation_comp]
    exact h (Assignment.compose σ f)

theorem closed_image (x : Term sig [] ()) (σ : Assignment a.arity (frame []).arity) :
    image (instantiateObservation σ (atom x a)) = ([],meaning x) := by
  have stable : instantiateObservation σ (atom x a) = atom x (frame []) :=
    congrArg observe (Rigid.instantiate_include σ x)
  rw [stable,image_rigid]

theorem closed_equal (x y : Term sig [] ()) (a : Frame sig) :
    action.E (atom x a) (atom y a) ↔ meaning x = meaning y := by
  change equal _ _ ↔ _
  constructor
  · intro h
    have test := h (point a)
    rw [closed_image, closed_image] at test
    exact (Prod.mk.inj test).2
  · intro same σ
    rw [closed_image, closed_image, same]

abbrev ObjTerm (a : Frame sig) := Term (signature sig a.arity) [] ()

def predicate (op : Comparison) (x y : ObjTerm a) : Check (Terms sig a) :=
  .equal (observe (.op (.inl (.test op)) (.cons x (.cons y .nil)) : ObjTerm a))
    (observe (.op (.inl (.literal (.bool true))) .nil : ObjTerm a))

/-- The order check is an ask, including when a later choice is still
needed to determine the values of its arguments. -/
theorem predicate_iff (op : Comparison) (x y : ObjTerm a) (ρ : Assignment a.arity b.arity)
    {O : Type} (rows : O → Terms sig a) (present : Finset O) :
    RuleSyntax.checkHolds action ρ rows present (predicate op x y) ↔
      ∀ σ : Assignment b.arity (frame []).arity, op.holds
        (meaning (project (instantiate σ (instantiate ρ x))))
        (meaning (project (instantiate σ (instantiate ρ y)))) := by
  classical
  apply forall_congr' (p := fun σ : Assignment b.arity (frame []).arity =>
    (([] : Ctx sig), Form.literal (.bool (decide (op.holds
        (meaning (project (instantiate σ (instantiate ρ x))))
        (meaning (project (instantiate σ (instantiate ρ y)))))))) =
      ([], Form.literal (.bool true)))
  intro σ
  simp

end Mettapedia.GSLT.Compilation.ProgramText.Scoped
