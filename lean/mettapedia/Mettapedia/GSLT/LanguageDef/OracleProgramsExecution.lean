module

public import Mettapedia.GSLT.LanguageDef.OraclePrograms

/-! # Executing an oracle program and replaying its transcript

The stateful fold reaches exactly the corresponding completed program path.
Program acceptance and world replay can then be checked independently.
For an underspecified effect contract a deterministic implementation may
choose one of several admissible replies.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.OraclePrograms
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open OracleExtension OracleRealization OracleTraces

universe u v w
variable {L : LanguageDef} {lib : AdmittedLibrary L} {A : Type u} {W : Type w}

@[elab_as_elim] theorem program_induction {motive : Program lib A → Prop}
    (ret : ∀ a, motive (pure a))
    (request : ∀ q (k : Pattern → Program lib A), (∀ r, motive (k r)) → motive (perform q k))
    (p : Program lib A) : motive p := by
  induction p with
  | mk shape k ih =>
    cases shape with
    | inl a =>
      have empty : k = PEmpty.elim := by funext i; exact i.elim
      subst k; exact ret a
    | inr q => exact request q k ih

@[simp] theorem observe_return (a : A) : observe (lib := lib) (pure a) = .returned a := rfl
@[simp] theorem observe_request (q : Request lib) (k : Pattern → Program lib A) :
    observe (perform q k) = .request q k := rfl

theorem returned_iff (p : Program lib A) (a : A) : observe p = .returned a ↔ p = pure a := by
  constructor
  · intro h
    induction p using program_induction with
    | ret b => obtain rfl := View.returned.inj h; rfl
    | request => contradiction
  · rintro rfl; rfl

def graph (h : Handler lib W) : Behavior lib W :=
  fun w e next => h e.declaration e.arguments w = some (e.result,next)

private theorem agree_at_step (h : Handler lib W)
    {x y : (system (observe (lib := lib) (A := A)) (graph h)).Term}
    (step : (system observe (graph h)).Step x y) : execute h x.1 x.2 = execute h y.1 y.2 := by
  obtain ⟨p,w,log⟩ := x
  obtain ⟨d,v,log'⟩ := y
  obtain ⟨e,progress,legal,posted⟩ := step
  change log' = e :: log at posted
  subst log'
  change advance observe p e = some d at progress
  change h e.declaration e.arguments w = some (e.result,v) at legal
  induction p using program_induction with
  | ret => simp [advance] at progress
  | request q k _ =>
    by_cases same : q = requestOf e
    · subst q
      simp [advance] at progress
      subst d
      change invoke h (requestOf e) (fun r => execute h (k r)) (w,log) = _
      simp [invoke,requestOf,legal,Request.record]
    · simp [advance,same] at progress

private theorem agree_on_path (h : Handler lib W)
    {x y : (system (observe (lib := lib) (A := A)) (graph h)).Term}
    (path : (system observe (graph h)).MultiStep x y) : execute h x.1 x.2 = execute h y.1 y.2 := by
  induction path with
  | refl => rfl
  | step edge _ ih => exact (agree_at_step h edge).trans ih

/-- Agreement with operational semantics for the actual folded handler,
including its return, final world, and all emitted receipts. -/
theorem execute_reaches_iff (h : Handler lib W) (p : Program lib A) (a : A)
    (w v : W) (log log' : List (Receipt lib)) :
    execute h p (w,log) = some (a,(v,log')) ↔
      (system observe (graph h)).MultiStep (p,w,log) (pure a,v,log') := by
  constructor
  · intro ok
    induction p using program_induction generalizing w log with
    | ret b =>
      change some (b,(w,log)) = some (a,(v,log')) at ok
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok) |>.imp_right Prod.mk.inj
      exact .refl _
    | request q k ih =>
      change invoke h q (fun r => execute h (k r)) (w,log) = _ at ok
      cases reply : h q.op q.args w with
      | none => simp [invoke,reply] at ok
      | some answer =>
        obtain ⟨r,next⟩ := answer
        refine @GSLT.MultiStep.step (system observe (graph h)) _
          (k r,next,q.record r :: log) _ ⟨q.record r,?_,reply,rfl⟩ ?_
        · change (if q = requestOf (q.record r) then some (k r) else none) = _
          exact ite_eq_left rfl
        · exact ih r next _ (by simpa [invoke,reply] using ok)
  · exact fun path => agree_on_path h path

theorem execute_iff_replay (h : Handler lib W) (p : Program lib A) (a : A)
    (w v : W) (events : List (Receipt lib)) :
    execute h p (w,[]) = some (a,(v,events.reverse)) ↔
      result observe p events = some a ∧ OracleTraces.replay h w events = some v := by
  rw [execute_reaches_iff]
  refine Iff.trans ?_ (completed_iff_replay (allows := graph h) observe (fun _ _ _ => Iff.rfl) p a w v events)
  constructor
  · intro path; exact ⟨pure a,rfl,path⟩
  · rintro ⟨d,done,path⟩
    exact (returned_iff d a).mp done ▸ path

/-- Every successful execution obeys a sound, possibly nondeterministic
contract. Completeness requires a handler that realizes all its permitted replies. -/
theorem execute_sound (h : Handler lib W) {allows : Behavior lib W}
    (sound : ∀ w e next, h e.declaration e.arguments w = some (e.result,next) → allows w e next)
    (p : Program lib A) (a : A) (w v : W) (events : List (Receipt lib))
    (ran : execute h p (w,[]) = some (a,(v,events.reverse))) :
    (system observe allows).MultiStep (p,w,[]) (pure a,v,events.reverse) := by
  have ⟨accepted,replayed⟩ := (execute_iff_replay h p a w v events).mp ran
  obtain ⟨d,done,path⟩ := (completed_iff (allows := allows) observe p a w v events).mpr
    ⟨accepted,by simpa using OracleTraces.trace_as_path (OracleTraces.replay_sound sound replayed) []⟩
  exact (returned_iff d a).mp done ▸ path

/-- Even with nondeterministic replies, a W-program has no infinite call
branch. Refusal by the environment can leave an unfinished call stuck. -/
theorem accessible (allows : Behavior lib W) (p : Program lib A) (w : W) (log : List (Receipt lib)) :
    Acc (fun y x => (system observe allows).Step x y) (p,w,log) := by
  induction p using program_induction generalizing w log with
  | ret a =>
    constructor
    intro y edge
    obtain ⟨e,progress,_,_⟩ := edge
    change advance observe (pure a) e = some y.1 at progress
    simp [advance] at progress
  | request q k ih =>
    constructor
    rintro ⟨d,u,lg⟩ ⟨e,progress,_,_⟩
    change advance observe (perform q k) e = some d at progress
    by_cases same : q = requestOf e
    · simp [advance,same] at progress
      subst d; exact ih _ u lg
    · simp [advance,same] at progress

variable {C : Type v}

/-- A finite observation budget of a recursive control returns its actual
unconsumed control state on exhaustion. -/
def slice (see : C → Observation lib A C) (fuel : Nat) (c : C) := unfold see fuel c

theorem split_budget (h : Handler lib W) (see : C → Observation lib A C) (first later : Nat) (c : C)
    (st : W × List (Receipt lib)) :
    execute h (slice see (first+later) c) st = (execute h (slice see first c) st).bind
      (fun (partialResult,after) => execute h (resume see later partialResult) after) := by
  rw [slice,unfold_add,execute_bind]
  rfl

end Mettapedia.GSLT.LanguageDef.OraclePrograms
