module

public import Mettapedia.GSLT.Compilation.ProgramText.Cancellation

/-!
# Why an inverse operator cannot be a data head

Consider a pattern with two independent fields. Adding a requirement
that the first field equal a particular symbol can restrict solutions.
If that symbol could also denote an inverse constructor, substitution
would insert a solution on every subject, even on a number. This would
contradict structural matching before the requirement was added.

The two fields below are contextual variables of arity Γ. An assignment
can supply an arbitrary open term for each, and a substitution keeps all
of the binders in these terms.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped.HeadMatching

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {a b : Frame sig} {Γ : Ctx sig}

abbrev fields (Γ : Ctx sig) : Frame sig := ⟨Bool,fun _ => (Γ,())⟩
abbrev Values (a : Frame sig) (Γ : Ctx sig) := Assignment (fields Γ).arity a.arity

def head (Γ : Ctx sig) : Under (fields Γ) Γ := generator (fields Γ).arity false
def arg (Γ : Ctx sig) : Under (fields Γ) Γ := generator (fields Γ).arity true
def pattern (Γ : Ctx sig) := pair (head Γ) (arg Γ)

def supply (h x : Under a Γ) : Values a Γ
  | false => h
  | true => x

theorem substituted (σ : Values a Γ) :
    instantiate σ (pattern Γ) = pair (σ false) (σ true) := by
  unfold pattern head arg
  rw [pair_instance]
  exact congrArg₂ pair (instantiate_generator σ false) (instantiate_generator σ true)

/-- The solutions of an ordinary variable-head match. -/
def solutions (t : Under a Γ) : Set (Values a Γ) :=
  {σ | action.E (observe (instantiate σ (pattern Γ))) (observe t)}

/-- Any additional positive condition, including reading a fact naming
the head, narrows the solution set. -/
def requiring (t : Under a Γ) (condition : Values a Γ → Prop) : Set (Values a Γ) :=
  {σ ∈ solutions t | condition σ}

theorem narrows (t : Under a Γ) (condition : Values a Γ → Prop) :
    requiring t condition ⊆ solutions t := fun _ h => h.1

def names (h : String) (σ : Values a Γ) : Prop :=
  action.E (observe (instantiate σ (unary "op" (head Γ))))
    (observe (unary "op" (symbol h) : Under a Γ))

theorem nominates (h : String) (x : Under a Γ) : names h (supply (symbol h) x) := by
  have eq : instantiate (supply (symbol h) x) (head Γ) = symbol h :=
    instantiate_generator (supply (symbol h) x) false
  change action.E (observe (unary "op" (instantiate (supply (symbol h) x) (head Γ)))) _
  rw [eq]
  exact (action.equivalence _).refl _

/-- No matcher can support all three operations if ordinary application
of the nominated symbol has a right inverse. The argument works for
either inverse direction and for any non-pair rejected by the matcher. -/
theorem ordinary_head_no_go (tag : String) (cancel : Under a Γ → Under a Γ)
    (t : Under a Γ) (denotes : Under a Γ → Under a Γ → Prop)
    (ordinary nominated : Set (Values a Γ))
    (narrows : nominated ⊆ ordinary)
    (substitution : ∀ σ, names tag σ → denotes (instantiate σ (pattern Γ)) t → σ ∈ nominated)
    (inverse : ∀ p, denotes (unary tag (cancel p)) p)
    (rejects : ordinary = ∅) : False := by
  let σ := supply (symbol tag) (cancel t)
  have built : denotes (instantiate σ (pattern Γ)) t := by
    rw [substituted]
    exact inverse t
  have found := narrows (substitution σ (nominates _ _) built)
  rw [rejects] at found
  exact found.elim

theorem assignment_iff (σ : Values a Γ) (h x : Under a Γ) :
    σ ∈ solutions (pair h x) ↔
      action.E (observe (σ false)) (observe h) ∧ action.E (observe (σ true)) (observe x) := by
  change action.E (observe (instantiate σ (pattern Γ))) _ ↔ _
  rw [substituted]
  exact pair_equal _ _ _ _

/-- An ordinary head match exists precisely on an actual pair, up to
the declared equations. -/
theorem match_iff_pair (t : Under a Γ) :
    (solutions t).Nonempty ↔ ∃ h x : Under a Γ, action.E (observe t) (observe (pair h x)) := by
  constructor
  · rintro ⟨σ,found⟩
    refine ⟨σ false,σ true,(action.equivalence _).symm ?_⟩
    change action.E (observe (instantiate σ (pattern Γ))) (observe t) at found
    rwa [substituted] at found
  · rintro ⟨h,x,eq⟩
    refine ⟨supply h x,?_⟩
    change action.E (observe (instantiate (supply h x) (pattern Γ))) (observe t)
    rw [substituted]
    exact (action.equivalence _).symm eq

theorem rejects_nonpair (t : Under a Γ) (σ : Assignment a.arity (frame []).arity)
    (separate : ∀ h x, atPoint σ t ≠ .list [h,x]) :
    solutions t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro values found
  obtain ⟨h,x,eq⟩ := (match_iff_pair t).mp ⟨values,found⟩
  have bad := (equal_iff _ _).mp eq σ
  rw [pair_at] at bad
  exact separate _ _ bad

def seven : Under a Γ := .op (.inl (.literal (.int 7))) .nil
def cup : Under a Γ := unary "cup" (symbol "a")

theorem seven_rejected : solutions (seven (a := a) (Γ := Γ)) = ∅ := by
  apply rejects_nonpair _ (point _)
  intro h x
  change Form.literal (.int 7) ≠ Form.list [h,x]
  exact nofun

theorem quote_rejected : solutions (quotation (cup (a := a) (Γ := Γ))) = ∅ := by
  apply rejects_nonpair _ (point _)
  intro h x
  change Form.quote (.list [.sym "cup",.sym "a"]) ≠ Form.list [h,x]
  exact nofun

/-- A structural symbol in head position does not act as an inverse. -/
theorem data_head (x : Under a Γ) :
    action.E (observe (instantiate (supply (symbol "@") x) (pattern Γ)))
      (observe (unary "@" x)) ∧
    action.E (observe (instantiate (supply (symbol "*") x) (pattern Γ)))
      (observe (unary "*" x)) := by
  rw [substituted,substituted]
  exact ⟨(action.equivalence _).refl _,(action.equivalence _).refl _⟩

theorem sees_cup (σ : Values a Γ) :
    action.E (observe (instantiate σ (quotation (pattern Γ)))) (observe (quotation (cup (Γ := Γ)))) ↔
      action.E (observe (σ false)) (observe (symbol "cup" : Under a Γ)) ∧
      action.E (observe (σ true)) (observe (symbol "a" : Under a Γ)) := by
  change action.E (observe (quotation (instantiate σ (pattern Γ)))) _ ↔ _
  rw [match_inverse]
  have expose := activation_after_substitution (cup (a := a) (Γ := Γ))
  have eq := action.equivalence a
  exact (show action.E (observe (instantiate σ (pattern Γ))) (observe (activation (quotation (cup (Γ := Γ))))) ↔
      σ ∈ solutions cup from ⟨fun h => eq.trans h expose,fun h => eq.trans h (eq.symm expose)⟩).trans
    (assignment_iff σ (symbol "cup") (symbol "a"))

theorem extraction (p : Under a Γ) :
    action.E (observe (quotation p)) (observe (seven (a := a) (Γ := Γ))) ↔
      action.E (observe p) (observe (activation (seven (Γ := Γ)))) :=
  match_inverse p seven

end Mettapedia.GSLT.Compilation.ProgramText.Scoped.HeadMatching
