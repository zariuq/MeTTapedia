module

public import Mettapedia.GSLT.Compilation.ProgramText.Meaning

/-!
# Quotation, activation and structural application

Quotation and activation each have one field. An ordinary pair has
two fields, even when the first one is a variable assigned the symbol
`@` or `*`. All the equations below hold for contextual assignments
at any depth and for arbitrary binding terms.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Scoped

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

/-- No adjacent inverse constructors remain at any depth. -/
inductive Settled : Form → Prop where
  | sym (x : String) : Settled (.sym x)
  | literal (v) : Settled (.literal v)
  | bound (i : Nat) : Settled (.bound i)
  | lam {x} (inner : Settled x) : Settled (.lam x)
  | quote {x} (inner : Settled x) (stable : quoteForm x = .quote x) : Settled (.quote x)
  | drop {x} (inner : Settled x) (stable : dropForm x = .drop x) : Settled (.drop x)
  | list {xs} (inner : ∀ x ∈ xs, Settled x) : Settled (.list xs)

theorem Settled.quoted {x} (inner : Settled x) : Settled (quoteForm x) := by
  cases x <;> try exact .quote inner rfl
  cases inner with
  | drop h _ => exact h

theorem Settled.dropped {x} (inner : Settled x) : Settled (dropForm x) := by
  cases x <;> try exact .drop inner rfl
  cases inner with
  | quote h _ => exact h

mutual
  theorem settled {Γ : Ctx sig} {s : sig.Srt} : ∀ x : Term sig Γ s, Settled (meaning x)
    | .var x => .bound (index x)
    | .op (.symbol x) _ => .sym x
    | .op (.literal v) _ => .literal v
    | .op .lambda (.cons x _) => .lam (settled x)
    | .op .quote (.cons x _) => .quoted (settled x)
    | .op .drop (.cons x _) => .dropped (settled x)
    | .op (.tuple _) args => .list (settled_args args)
    | .op (.test _) (.cons _ (.cons _ _)) => .literal _

  theorem settled_args {Γ : Ctx sig} {arities} :
      ∀ args : Args sig arities Γ, ∀ x ∈ views compareValues args, Settled x
    | .nil, _, h => nomatch h
    | .cons t ts, x, h =>
      (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ settled t) (settled_args ts x)
end

theorem quote_drop {x} (normal : Settled x) : quoteForm (dropForm x) = x := by
  cases normal with
  | quote _ stable => exact stable
  | _ => rfl

theorem drop_quote {x} (normal : Settled x) : dropForm (quoteForm x) = x := by
  cases normal with
  | drop _ stable => exact stable
  | _ => rfl

variable {a b : Frame sig} {Γ : Ctx sig}
abbrev Under (a : Frame sig) (Γ : Ctx sig) := Term (signature sig a.arity) Γ ()

def quotation (x : Under a Γ) : Under a Γ :=
  .op (.inl .quote) (.cons x .nil)

def activation (x : Under a Γ) : Under a Γ :=
  .op (.inl .drop) (.cons x .nil)

def symbol (h : String) : Under a Γ := .op (.inl (.symbol h)) .nil

def pair (h x : Under a Γ) : Under a Γ :=
  .op (.inl (.tuple 2)) (.cons h (.cons x .nil))

def unary (op : String) (x : Under a Γ) : Under a Γ := pair (symbol op) x

noncomputable def atPoint (σ : Assignment a.arity (frame []).arity) (x : Under a Γ) : Form :=
  meaning (project (instantiate σ x))

theorem equal_iff (x y : Under a Γ) :
    action.E (observe x) (observe y) ↔ ∀ σ, atPoint σ x = atPoint σ y :=
  ⟨fun h σ => (Prod.mk.inj (h σ)).2,fun h σ => congrArg (Prod.mk Γ) (h σ)⟩

theorem quotation_after_substitution (x : Under a Γ) :
    action.E (observe (quotation (activation x))) (observe x) :=
  (equal_iff _ _).mpr fun σ => quote_drop (settled (project (instantiate σ x)))

theorem activation_after_substitution (x : Under a Γ) :
    action.E (observe (activation (quotation x))) (observe x) :=
  (equal_iff _ _).mpr fun σ => drop_quote (settled (project (instantiate σ x)))

theorem quotation_congr {x y : Under a Γ} (eq : action.E (observe x) (observe y)) :
    action.E (observe (quotation x)) (observe (quotation y)) :=
  (equal_iff _ _).mpr fun σ => congrArg quoteForm ((equal_iff _ _).mp eq σ)

theorem activation_congr {x y : Under a Γ} (eq : action.E (observe x) (observe y)) :
    action.E (observe (activation x)) (observe (activation y)) :=
  (equal_iff _ _).mpr fun σ => congrArg dropForm ((equal_iff _ _).mp eq σ)

theorem match_inverse (p n : Under a Γ) :
    action.E (observe (quotation p)) (observe n) ↔
      action.E (observe p) (observe (activation n)) := by
  constructor
  · intro h
    exact (action.equivalence _).trans ((action.equivalence _).symm (activation_after_substitution p))
      (activation_congr h)
  · intro h
    exact (action.equivalence _).trans (quotation_congr h) (quotation_after_substitution n)

theorem match_activation (n p : Under a Γ) :
    action.E (observe (activation n)) (observe p) ↔
      action.E (observe n) (observe (quotation p)) := by
  constructor
  · intro h
    exact (action.equivalence _).trans ((action.equivalence _).symm (quotation_after_substitution n))
      (quotation_congr h)
  · intro h
    exact (action.equivalence _).trans (activation_congr h) (activation_after_substitution p)

/-- Existence and uniqueness are at the declared term equality.
Raw representatives may contain any number of cancelling pairs. -/
theorem unique_preimages (target : Under a Γ) :
    (∃ p : Under a Γ, action.E (observe (quotation p)) (observe target) ∧
      ∀ q : Under a Γ, action.E (observe (quotation q)) (observe target) →
        action.E (observe q) (observe p)) ∧
    (∃ p : Under a Γ, action.E (observe (activation p)) (observe target) ∧
      ∀ q : Under a Γ, action.E (observe (activation q)) (observe target) →
        action.E (observe q) (observe p)) :=
  ⟨⟨activation target, quotation_after_substitution target,fun q => (match_inverse q target).mp⟩,
    ⟨quotation target, activation_after_substitution target,fun q => (match_activation q target).mp⟩⟩

/-- Substitution acts on the two fields of a pair independently. It
can never turn a pair into a quotation or activation. -/
theorem pair_instance (σ : Assignment a.arity b.arity) (h x : Under a Γ) :
    instantiate σ (pair h x) = pair (instantiate σ h) (instantiate σ x) := rfl

theorem pair_at (σ : Assignment a.arity (frame []).arity) (h x : Under a Γ) :
    atPoint σ (pair h x) = .list [atPoint σ h,atPoint σ x] := rfl

theorem pair_equal (h x g y : Under a Γ) :
    action.E (observe (pair h x)) (observe (pair g y)) ↔
      action.E (observe h) (observe g) ∧ action.E (observe x) (observe y) := by
  simp only [equal_iff, pair_at, Form.list.injEq, List.cons.injEq, and_true, forall_and]

/-- At every higher-order assignment, the subject must actually be
the pair of the two assigned fields. -/
theorem pair_match (σ : Assignment a.arity b.arity) (h x : Under a Γ) (value : Under b Γ) :
    action.E (instantiateObservation σ (observe (pair h x))) (observe value) ↔
      ∃ (g y : Under b Γ), action.E (observe value) (observe (pair g y)) ∧
        action.E (instantiateObservation σ (observe h)) (observe g) ∧
        action.E (instantiateObservation σ (observe x)) (observe y) := by
  constructor
  · intro eq
    exact ⟨instantiate σ h,instantiate σ x,(action.equivalence _).symm eq,
      (action.equivalence _).refl _,(action.equivalence _).refl _⟩
  · rintro ⟨g,y,visible,head,tail⟩
    exact (action.equivalence _).trans ((pair_equal _ _ g y).mpr ⟨head,tail⟩)
      ((action.equivalence _).symm visible)

end Mettapedia.GSLT.Compilation.ProgramText.Scoped
