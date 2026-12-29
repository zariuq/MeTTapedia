module

public import Mathlib.Logic.Relation

/-!
# Joining name spaces along partial identifications

A vertex is a name together with its issuing space. The edges record
identifications justified by an export or a prior common origin. A name
with no export need not have an image in a neighbour. Unlike the total
changes of view in `Holonomy`, these edges can be partial.

The quotient by paths is the most discriminating shared name space.
It preserves local equality tests exactly when no path collapses two
different names of one space. Every other interpretation of the edges
factors uniquely through this quotient. Pairwise injectivity alone does
not suffice, even for three spaces with two names apiece.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.NameGluing

open Relation

universe u v w
variable {I : Type u} {Name : I → Type v} {Value : Type w}

/-- Each space retains its own type of names. -/
abbrev Handle (Name : I → Type v) := Sigma Name

variable (E : Handle Name → Handle Name → Prop)

abbrev Joined := Quotient (EqvGen.setoid E)

def project : Handle Name → Joined E := Quotient.mk _

def respects (f : Handle Name → Value) : Prop := ∀ a b, E a b → f a = f b

def faithful (f : Handle Name → Value) : Prop :=
  ∀ i, Function.Injective fun x : Name i => f ⟨i, x⟩

def consistent : Prop :=
  ∀ (i : I) (x y : Name i), EqvGen E ⟨i, x⟩ ⟨i, y⟩ → x = y

theorem project_eq_iff (a b : Handle Name) :
    project E a = project E b ↔ EqvGen E a b :=
  ⟨Quotient.exact, fun path => Quotient.sound (s := EqvGen.setoid E) path⟩

theorem project_respects : respects E (project E) :=
  fun a b h => (project_eq_iff E a b).mpr (.rel a b h)

theorem respects.paths {f : Handle Name → Value} (h : respects E f)
    {a b : Handle Name} (path : EqvGen E a b) : f a = f b := by
  induction path with
  | rel a b e => exact h a b e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem factors {f : Handle Name → Value} (h : respects E f) :
    ∃ g : Joined E → Value, (∀ a, g (project E a) = f a) ∧
      ∀ k : Joined E → Value, (∀ a, k (project E a) = f a) → k = g := by
  refine ⟨Quotient.lift f (fun _ _ path => respects.paths E h path), fun _ => rfl, ?_⟩
  intro g hg
  funext q
  exact Quotient.inductionOn q hg

theorem faithful_iff : faithful (project E) ↔ consistent E := by
  constructor
  · intro h i x y path
    exact h i ((project_eq_iff E _ _).mpr path)
  · intro h i x y eq
    exact h i x y ((project_eq_iff E _ _).mp eq)

theorem exists_iff :
    (∃ (Global : Type (max u v)) (f : Handle Name → Global), respects E f ∧ faithful f) ↔
      consistent E := by
  constructor
  · rintro ⟨_, f, h, inj⟩ i x y path
    exact inj i (respects.paths E h path)
  · intro h
    exact ⟨Joined E, project E, project_respects E, (faithful_iff E).mpr h⟩

/-- A new agreement can only identify more handles. Any inconsistency
already exhibited by a finite path survives an extension. -/
theorem restrict {F : Handle Name → Handle Name → Prop} (sub : E ≤ F) (h : consistent F) :
    consistent E := fun i x y path => h i x y (EqvGen.mono sub _ _ path)

/-- An unexported name remains distinct from every other handle. -/
theorem private_name (a : Handle Name) (noOut : ∀ b, ¬ E a b) (noIn : ∀ b, ¬ E b a)
    (b : Handle Name) (eq : project E a = project E b) : a = b := by
  classical
  have h : respects E (fun x => a = x) := by
    intro x y e
    apply propext
    exact ⟨fun ax => False.elim (noOut y (ax.symm ▸ e)), fun ay => False.elim (noIn x (ay.symm ▸ e))⟩
  exact (respects.paths E h ((project_eq_iff E a b).mp eq)).mp rfl

namespace Controls

abbrev Two := Handle (fun _ : Fin 3 => Bool)

def chain (a b : Two) : Prop :=
  (a = ⟨0, false⟩ ∧ b = ⟨1, false⟩) ∨ (a = ⟨1, false⟩ ∧ b = ⟨2, false⟩)

def triangle (a b : Two) : Prop := chain a b ∨ (a = ⟨2, false⟩ ∧ b = ⟨0, true⟩)

theorem chain_preserves_names : consistent chain := by
  have h : respects chain (fun x => x.2) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  exact fun _ _ _ path => respects.paths chain h path

theorem triangle_collapses : ¬ consistent triangle := by
  intro h
  have first : EqvGen triangle ⟨0, false⟩ ⟨1, false⟩ := .rel _ _ (.inl (.inl ⟨rfl, rfl⟩))
  have second : EqvGen triangle ⟨1, false⟩ ⟨2, false⟩ := .rel _ _ (.inl (.inr ⟨rfl, rfl⟩))
  have last : EqvGen triangle ⟨2, false⟩ ⟨0, true⟩ := .rel _ _ (.inr ⟨rfl, rfl⟩)
  exact Bool.false_ne_true (h 0 false true (.trans _ _ _ first (.trans _ _ _ second last)))

end Controls
end Mettapedia.GSLT.Scope.NameGluing
