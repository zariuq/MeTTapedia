module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseContinuation

/-!
# A finite ordered family of supplied premises

Distinct positions of the list carry distinct evidence, even when their
judgments are equal. The continuation receives that evidence back in
order. It can then make one conclusion from the entire family.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation

universe c j u v
variable {F : Judgments.{c, j, u}} {A : Type v}

structure Request (F : Judgments.{c, j, u}) where
  scope : Scope F.Context
  claim : F.Claim scope.telescope

def Request.indexed (r : Request F) : (Γ : F.Context) × F.Claim Γ :=
  ⟨r.scope.telescope, r.claim⟩

inductive Supplied (F : Judgments.{c, j, u}) : List (Request F) → Type (max c j u) where
  | nil : Supplied F []
  | cons {target : Request F} {rest : List (Request F)}
      (witness : F.Witness target.claim) (more : Supplied F rest) :
      Supplied F (target :: rest)

def Agenda.useAll : {targets : List (Request F)} → Supplied F targets →
    (Supplied F targets → Agenda F A) → Agenda F A
  | _, .nil, next => next .nil
  | _, .cons (target := target) evidence rest, next =>
    .use target.scope.owner evidence (fun chosen =>
      useAll rest (fun others => next (.cons chosen others)))
termination_by structural _ supplied _ => supplied

theorem Agenda.useAll_requests {targets : List (Request F)} (supplied : Supplied F targets)
    (next : Supplied F targets → Agenda F A) :
    (useAll supplied next).requests = targets.map Request.indexed ++ (next supplied).requests := by
  induction supplied with
  | nil => rfl
  | cons evidence rest ih =>
    simp only [useAll, requests, List.map_cons, Request.indexed, List.cons_append]
    rw [ih]

theorem Agenda.useAll_openings {targets : List (Request F)} (supplied : Supplied F targets)
    (next : Supplied F targets → Agenda F A) :
    (useAll supplied next).openings = targets.map Request.scope ++ (next supplied).openings := by
  induction supplied with
  | nil => rfl
  | cons evidence rest ih =>
    simp only [useAll, openings, List.map_cons, List.cons_append]
    rw [ih]

theorem Agenda.useAll_conclusion {targets : List (Request F)} (supplied : Supplied F targets)
    (next : Supplied F targets → Agenda F A) :
    (useAll supplied next).conclusion = (next supplied).conclusion := by
  induction supplied with
  | nil => rfl
  | cons evidence rest ih =>
    exact ih _

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
