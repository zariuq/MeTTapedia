module

public import Mettapedia.GSLT.Core.OperationalPathFibration

/-!
# Interpreting a directed step by a path

A witness for each generator extends to a map of paths by concatenation.
Equations and proper reductions remain visible as separate edge labels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Ultrainfinite.Route

universe u v s t

variable {A : Type u} {B : Type v} {R : A → A → Type s} {S : B → B → Type t}

/-- Replace each edge of a route by a route with the mapped endpoints. -/
def interpret (objects : A → B)
    (edges : ∀ {a b}, R a b → Route S (objects a) (objects b)) :
    ∀ {a b}, Route R a b → Route S (objects a) (objects b)
  | _, _, .refl a => .refl (objects a)
  | _, _, .cons edge rest => (edges edge).append (interpret objects edges rest)

theorem interpret_append (objects : A → B)
    (edges : ∀ {a b}, R a b → Route S (objects a) (objects b))
    {a b c : A} (first : Route R a b) (second : Route R b c) :
    interpret objects edges (first.append second) =
      (interpret objects edges first).append (interpret objects edges second) := by
  induction first with
  | refl => rfl
  | cons edge rest ih =>
      simp [append, interpret, ih, append_assoc]

/-- The extension is determined by the images of the individual edges. -/
theorem interpret_unique (objects : A → B)
    (edges : ∀ {a b}, R a b → Route S (objects a) (objects b))
    (candidate : ∀ {a b}, Route R a b → Route S (objects a) (objects b))
    (identity : ∀ a, candidate (.refl a) = .refl (objects a))
    (generator : ∀ {a b} (e : R a b), candidate (.cons e (.refl b)) = edges e)
    (compose : ∀ {a b c} (p : Route R a b) (q : Route R b c),
      candidate (p.append q) = (candidate p).append (candidate q))
    {a b : A} (path : Route R a b) :
    candidate path = interpret objects edges path := by
  induction path with
  | refl a => exact identity a
  | @cons a b c e rest ih =>
      change candidate ((Route.cons e (.refl b)).append rest) = _
      rw [compose, generator, ih]
      rfl

end Mettapedia.GSLT.Ultrainfinite.Route

namespace Mettapedia.GSLT.IndexedOperational

open Mettapedia.GSLT.Ultrainfinite

universe u v w

/-- The two kinds of evidence that a path of reductions modulo equations
can retain. -/
abbrev PathEdge (theory : GSLT.{u}) (a b : theory.Term) :=
  PLift (theory.Equiv a b) ⊕ PLift (theory.Step a b)

abbrev EquationalPath (theory : GSLT.{u}) (a b : theory.Term) :=
  Route (PathEdge theory) a b

/-- Forgetting the displayed representatives and the equation segments
gives exactly reachability in the equation-quotiented theory. -/
theorem equationalPath_iff_semantic_multiStep {theory : GSLT.{u}} {a b : theory.Term} :
    Nonempty (EquationalPath theory a b) ↔
      (semanticTheory theory).MultiStep (Quotient.mk theory.equations a)
        (Quotient.mk theory.equations b) := by
  constructor
  · rintro ⟨path⟩
    induction path with
    | refl a => exact .refl _
    | cons edge rest ih =>
        cases edge with
        | inl equation =>
            rw [Quotient.sound equation.down]
            exact ih
        | inr step => exact .step (semanticStep_mk step.down) ih
  · intro reached
    refine (GSLT.MultiStep.rec (S := semanticTheory theory)
      (motive := fun first last _ =>
        ∀ x y : theory.Term, Quotient.mk theory.equations x = first →
          Quotient.mk theory.equations y = last → Nonempty (EquationalPath theory x y))
      ?_ ?_ reached) a b rfl rfl
    · intro state x y first last
      exact ⟨.cons (.inl ⟨Quotient.exact (first.trans last.symm)⟩) (.refl y)⟩
    · intro first intermediate last move rest ih x y firstClass lastClass
      obtain ⟨redex, contractum, redexClass, reduction, contractumClass⟩ := move
      obtain ⟨tail⟩ := ih contractum y contractumClass lastClass
      exact ⟨.cons (.inl ⟨Quotient.exact (firstClass.trans redexClass.symm)⟩)
        (.cons (.inr ⟨reduction⟩) tail)⟩

/-- An interpretation by paths may expand a proper step or map it to an
empty path. Equations are carried to equations. -/
structure PathInterpretation (source : GSLT.{u}) (target : GSLT.{v}) where
  mapTerm : source.Term → target.Term
  mapEquiv : ∀ {a b}, source.Equiv a b → target.Equiv (mapTerm a) (mapTerm b)
  mapStep : ∀ {a b}, source.Step a b → EquationalPath target (mapTerm a) (mapTerm b)

namespace PathInterpretation

variable {source : GSLT.{u}} {middle : GSLT.{v}} {target : GSLT.{w}}

def mapEdge (f : PathInterpretation source middle) {a b : source.Term} :
    PathEdge source a b → EquationalPath middle (f.mapTerm a) (f.mapTerm b)
  | .inl equation => .cons (.inl ⟨f.mapEquiv equation.down⟩) (.refl _)
  | .inr step => f.mapStep step.down

def mapPath (f : PathInterpretation source middle) {a b : source.Term}
    (path : EquationalPath source a b) : EquationalPath middle (f.mapTerm a) (f.mapTerm b) :=
  Route.interpret f.mapTerm f.mapEdge path

theorem mapPath_append (f : PathInterpretation source middle) {a b c : source.Term}
    (first : EquationalPath source a b) (second : EquationalPath source b c) :
    f.mapPath (first.append second) = (f.mapPath first).append (f.mapPath second) :=
  Route.interpret_append f.mapTerm f.mapEdge first second

def comp (first : PathInterpretation source middle) (second : PathInterpretation middle target) :
    PathInterpretation source target where
  mapTerm a := second.mapTerm (first.mapTerm a)
  mapEquiv equation := second.mapEquiv (first.mapEquiv equation)
  mapStep step := second.mapPath (first.mapStep step)

theorem mapPath_comp (first : PathInterpretation source middle) (second : PathInterpretation middle target)
    {a b : source.Term} (path : EquationalPath source a b) :
    (first.comp second).mapPath path = second.mapPath (first.mapPath path) := by
  induction path with
  | refl => rfl
  | cons edge rest ih =>
      change ((first.comp second).mapEdge edge).append ((first.comp second).mapPath rest) =
        second.mapPath ((first.mapEdge edge).append (first.mapPath rest))
      rw [mapPath_append, ih]
      cases edge <;> rfl

def ofOperationalTranslation (f : OperationalTranslation source middle) :
    PathInterpretation source middle where
  mapTerm := f.mapTerm
  mapEquiv := f.mapEquiv
  mapStep step := .cons (.inr ⟨f.mapStep step⟩) (.refl _)

end PathInterpretation

namespace PathInterpretation.Controls

abbrev counter : GSLT where
  Term := Nat
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites a b := b = a + 1
  rewrites_resp_left := by
    intro a a' b same step
    cases same
    exact ⟨b, step, rfl⟩
  rewrites_resp_right := by
    intro a b b' step same
    cases same
    exact step

def double : PathInterpretation counter counter where
  mapTerm n := 2 * (n : Nat)
  mapEquiv equal := congrArg (fun n : Nat => 2 * n) equal
  mapStep {a b} step := by
    change (b : Nat) = (a : Nat) + 1 at step
    subst b
    refine .cons (middle := 2 * (a : Nat) + 1) (.inr ⟨rfl⟩) (.cons (.inr ⟨?finish⟩) (.refl _))
    · change 2 * ((a : Nat) + 1) = 2 * (a : Nat) + 1 + 1
      simpa [Nat.add_assoc] using (Nat.mul_succ 2 (a : Nat))

theorem one_counter_step_has_two_steps_as_its_image :
    (double.mapPath (.cons (.inr ⟨(rfl : counter.Step 0 1)⟩) (.refl 1))).length = 2 :=
  rfl

theorem two_counter_steps_cannot_be_a_single_step :
    ¬ counter.Step (double.mapTerm 0) (double.mapTerm 1) := by
  change ¬ (2 = 1)
  decide

#print axioms one_counter_step_has_two_steps_as_its_image
#print axioms two_counter_steps_cannot_be_a_single_step

end PathInterpretation.Controls

#print axioms Route.interpret_unique
#print axioms equationalPath_iff_semantic_multiStep
#print axioms PathInterpretation.mapPath_comp

end Mettapedia.GSLT.IndexedOperational
