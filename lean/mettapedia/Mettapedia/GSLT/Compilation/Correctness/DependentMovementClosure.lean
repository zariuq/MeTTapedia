module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementRules

/-!
# Simultaneous closure of equations, paths and judgments

A step has one source instance up to conversion on either side. A
path is a finite sequence of these steps. Every condition of every
instance belongs to the same least relation. In particular a circular
precondition does not justify itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open Hosting.Premises CallReturn
open _root_.Relation (EqvGen ReflTransGen)

variable (T : Theory)


def Changes (D : Query T → Prop) (x y : Point T.judgments) :=
  ∃ a b, EqvGen (PathConversion.equation observe D) x a ∧
    PathPremises.Edge observe (InstanceAt T D) a b ∧
    EqvGen (PathConversion.equation observe D) b y

def Advance (D : Query T → Prop) (q : Query T) : Prop :=
  match observe q with
  | .step x y => Changes T D x y
  | .path x y => ReflTransGen (PathPremises.Edge observe D) x y
  | _ => Direct T D q

def Derives (q : Query T) :=
  ∀ D : Query T → Prop, (∀ a, Advance T D a → D a) → D q

def machine := PathPremises.program observe (PathConversion.program observe (direct T))

variable (D : Query T → Prop)

theorem no_transport {q : Query T} (other : PathPremises.step observe q = none) :
    (PathConversion.program observe (direct T)).consequence (fun q _ => D q) q () ↔
      Direct T D q := by
  rw [← direct_iff]
  constructor
  · rintro ⟨_,b,entry,enabled⟩
    cases entry with
    | source started => exact ⟨_,_,started,enabled⟩
    | via linked _ => simp [PathConversion.aligned,other] at linked
  · rintro ⟨i,b,started,enabled⟩
    exact ⟨_,_,.source started,enabled⟩

theorem central (x y : Point T.judgments) :
    PathPremises.Edge observe (fun r => (direct T).consequence (fun q _ => D q) r ()) x y ↔
      PathPremises.Edge observe (InstanceAt T D) x y := by
  apply exists_congr
  intro r
  apply and_congr_right
  intro h
  have arrow : observe r = .step x y := by
    unfold PathPremises.step at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      assumption
    · contradiction
  exact (direct_iff T D r).trans (step_at T D arrow)

theorem advance_iff (q : Query T) :
    (machine T).consequence (fun q _ => D q) q () ↔ Advance T D q := by
  rw [machine,PathPremises.consequence]
  cases kind : observe q with
  | ordinary | equation =>
    simp only [Advance,PathPremises.path,kind]
    exact no_transport T D (by simp [PathPremises.step,kind])
  | path => simp [Advance,PathPremises.path,kind]
  | step =>
    simp only [Advance,PathPremises.path,kind,Changes]
    rw [PathConversion.step_iff observe (direct T) D kind]
    simp only [central]

theorem answer_iff (q : Query T) :
    (machine T).leastModel q () ↔ Derives T q := by
  constructor
  · intro h d closed
    apply (machine T).leastModel_le (answers := fun a _ => d a) _ q () h
    exact fun a ⟨⟩ enabled => closed a ((advance_iff T d a).mp enabled)
  · intro h
    apply h (fun a => (machine T).leastModel a ())
    intro a enabled
    have result := (advance_iff T (fun r => (machine T).leastModel r ()) a).mpr enabled
    have same : (fun r (_ : Unit) => (machine T).leastModel r ()) = (machine T).leastModel := by
      funext r v
      cases v
      rfl
    rwa [same,Program.consequence_leastModel] at result

theorem unfold_at (q : Query T) : Derives T q ↔ Advance T (Derives T) q := by
  rw [← answer_iff,← advance_iff]
  have same : (fun a (_ : Unit) => Derives T a) = (machine T).leastModel := by
    funext a v
    cases v
    exact propext (answer_iff T a).symm
  rw [same,Program.consequence_leastModel]

theorem progress {q : Query T} {x y} (step : observe q = .step x y) :
    Derives T q ↔ Changes T (Derives T) x y := by
  rw [unfold_at,Advance,step]

theorem path {q : Query T} {x y} (reading : observe q = .path x y) :
    Derives T q ↔ ReflTransGen (PathPremises.Edge observe (Derives T)) x y := by
  rw [unfold_at,Advance,reading]

theorem execution_iff (q : Query T) :
    (∃ h, replay T.entry (T.declarations ++ q.requirements) h ∧
      ∃ tr, Evaluation (machine T) (.call q) () tr) ↔
      T.Formed ∧ Valid T.entry q.requirements ∧ Derives T q := by
  have append (a b : List Check) : Valid T.entry (a ++ b) ↔ Valid T.entry a ∧ Valid T.entry b := by
    simp only [Valid,List.mem_append,or_imp,forall_and]
  rw [exists_and_right,replay_iff,append,T.declared,and_assoc,← answer_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ((machine T).leastModel_iff_derivable q ()).symm

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.execution_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.progress
