module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement

/-!
# Linking higher-order interfaces of simultaneous participants

An interface is a span of names carrying contextual arities. Its public
names are available at declared roles only. Every private name belongs
to one role, regardless of its spelling. The assembled declaration family
represents precisely the compatible tuples of assignments, naturally in
the future declaration family. This includes terms under binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily

structure Ports (S : Signature) where
  Role : Type
  Name : Type
  Private : Role → Type
  exports : Role → Name → Prop
  origin : ∀ p, {i // exports i p}
  publicArity : Name → MetaArity S
  privateArity : ∀ i, Private i → MetaArity S

namespace Ports

variable {S : Signature} (u : Ports S) {W B : Type} {next : W → MetaArity S} {future : B → MetaArity S}

abbrev Variables (i : u.Role) := {p // u.exports i p} ⊕ u.Private i
abbrev Names := u.Name ⊕ ((i : u.Role) × u.Private i)

def declaration (i : u.Role) : u.Variables i → MetaArity S
  | .inl p => u.publicArity p.val
  | .inr a => u.privateArity i a

def combined : u.Names → MetaArity S
  | .inl p => u.publicArity p
  | .inr ⟨i,a⟩ => u.privateArity i a

def opening (i : u.Role) : Assignment (u.declaration i) u.combined
  | .inl p => generator u.combined (.inl p.val)
  | .inr a => generator u.combined (.inr ⟨i,a⟩)

abbrev Family (target : W → MetaArity S) := ∀ i, Assignment (u.declaration i) target

def Compatible (f : u.Family next) : Prop :=
  ∀ i j p (a : u.exports i p) (b : u.exports j p),
    f i (.inl ⟨p,a⟩) = f j (.inl ⟨p,b⟩)

def glue (f : u.Family next) : Assignment u.combined next
  | .inl p => f (u.origin p).val (.inl ⟨p,(u.origin p).property⟩)
  | .inr ⟨i,a⟩ => f i (.inr a)

def restrict (g : Assignment u.combined next) : u.Family next :=
  fun i => Assignment.compose g (u.opening i)

theorem at_public (g : Assignment u.combined next) (i p) (h : u.exports i p) :
    u.restrict g i (.inl ⟨p,h⟩) = g (.inl p) :=
  instantiate_generator g (.inl p)

theorem at_private (g : Assignment u.combined next) (i a) :
    u.restrict g i (.inr a) = g (.inr ⟨i,a⟩) :=
  instantiate_generator g (.inr ⟨i,a⟩)

theorem compatible (g : Assignment u.combined next) : u.Compatible (u.restrict g) := by
  intro i j p a b
  rw [at_public, at_public]

theorem restrict_glue {f : u.Family next} (agree : u.Compatible f) :
    u.restrict (u.glue f) = f := by
  funext i name
  cases name with
  | inl p =>
    rcases p with ⟨p,h⟩
    rw [at_public]
    exact agree _ _ _ (u.origin p).property h
  | inr a => exact u.at_private _ i a

theorem glue_restrict (g : Assignment u.combined next) :
    u.glue (u.restrict g) = g := by
  funext name
  cases name with
  | inl p => exact u.at_public g _ _ (u.origin p).property
  | inr key =>
    rcases key with ⟨i,a⟩
    exact u.at_private g i a

def matchingFamilies (target : W → MetaArity S) :
    Assignment u.combined target ≃ {f : u.Family target // u.Compatible f} where
  toFun g := ⟨u.restrict g, u.compatible g⟩
  invFun f := u.glue f.val
  left_inv := u.glue_restrict
  right_inv f := Subtype.ext (u.restrict_glue f.property)

theorem natural (g : Assignment u.combined next) (change : Assignment next future) :
    u.restrict (Assignment.compose change g) =
      fun i => Assignment.compose change (u.restrict g i) := by
  funext i name
  exact (Assignment.instantiate_compose change g (u.opening i name))

theorem open_term {f : u.Family next} (agree : u.Compatible f) (i : u.Role)
    (x : Observation S (u.declaration i)) :
    instantiateObservation (u.glue f) (instantiateObservation (u.opening i) x) =
      instantiateObservation (f i) x := by
  rw [instantiateObservation_comp]
  change instantiateObservation (u.restrict (u.glue f) i) x = _
  rw [restrict_glue u agree]

open ContextualResidual ContextualFrameWorklist ContextualAnswerRefinement

def equations (order : List u.Role) (parts : ∀ i, Problem (u.declaration i)) :
    Problem u.combined :=
  order.flatMap fun i => mapProblem (u.opening i) (parts i)

theorem models_iff (order : List u.Role) (parts : ∀ i, Problem (u.declaration i))
    (g : Assignment u.combined next) :
    Models g (u.equations order parts) ↔ ∀ i ∈ order, Models (u.restrict g i) (parts i) := by
  constructor
  · intro h i member
    apply (models_mapProblem _ _ _).mp
    exact fun eq present => h _ (List.mem_flatMap.mpr ⟨i,member,present⟩)
  · intro h eq present
    obtain ⟨i,member,inside⟩ := List.mem_flatMap.mp present
    exact (models_mapProblem (u.opening i) g (parts i)).mpr (h i member) eq inside

/-- A family offered by the participants is still represented by the
actual residual solver frame exactly when its shared declarations agree
and its members meet their own conditions. In particular a nonempty
residual queue is not an inconsistent team. -/
theorem recover_iff (order : List u.Role) (parts : ∀ i, Problem (u.declaration i))
    (result : Result (u.equations order parts)) (f : u.Family next) :
    (∃ g, Recovered result g ∧ u.restrict g = f) ↔
      u.Compatible f ∧ ∀ i ∈ order, Models (f i) (parts i) := by
  constructor
  · rintro ⟨g, h, rfl⟩
    exact ⟨u.compatible g, (u.models_iff ..).mp ((recovered_iff _ _).mp h)⟩
  · rintro ⟨agree, localModels⟩
    refine ⟨u.glue f, (recovered_iff _ _).mpr ?_, u.restrict_glue agree⟩
    rwa [u.models_iff, u.restrict_glue agree]

/-- Earlier work on some roles can be retained when more roles arrive,
including any restrictions concerning two or more of their shared names. -/
theorem add_roles [DecidableEq S.Srt] [∀ sort, DecidableEq (S.Op sort)]
    (earlier later : List u.Role) (parts : ∀ i, Problem (u.declaration i))
    (result : Result (u.equations earlier parts)) (fuel : ℕ) (g : Assignment u.combined next) :
    Recovered (result.resume fuel (u.equations later parts)) g ↔
      ∀ i ∈ earlier ++ later, Models (u.restrict g i) (parts i) := by
  rw [resume_iff, recovered_iff, models_iff, models_iff, List.forall_mem_append]

end Ports

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings
