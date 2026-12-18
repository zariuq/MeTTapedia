module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementFormation
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReplay

/-!
# Typing at all nodes of a movement derivation

The public reader checks the declaration family and the question.
An instance checks the full requirements of each child. A path
checks its intermediate points by the types of its steps. An equation
chain gets the types of its intermediate points from the equations.

Thus requiring a typing judgment at every node of the source proof
and checking the factored evidence on the machine have exactly the
same positive answers. An empty path in particular requires the
formation of its single endpoint.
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


variable {q : Query T} {x y : Point T.judgments}

def Typed (q : Query T) := Valid T.entry q.requirements

def AtPoint (x : Point T.judgments) :=
  Valid T.entry (x.assumptions.flatMap (Call.requirements x.context) ++
    x.endpoint.requirements x.context)

theorem direct_typed {D} (yes : Direct T D q) : Typed T q := by
  cases yes with
  | source inst => exact (opened_children T _ inst).1
  | assumption _ _ _ _ formed | structural _ _ formed | conversion _ _ _ _ _ formed _ => exact formed

theorem equation_typed (appears : observe q = .equation x y) (yes : Derives T q) : Typed T q := by
  rw [unfold_at,Advance,appears] at yes
  exact direct_typed T yes

theorem equation_points (appears : observe q = .equation x y) (typed : Typed T q) :
    AtPoint T x ∧ AtPoint T y := by
  rcases q with ⟨_,Γ,hs,g⟩
  cases g with
  | equation =>
    obtain ⟨rfl,rfl⟩ := Shape.equation.inj appears
    simp only [AtPoint,Typed,Sequent.requirements,Goal.requirements,Endpoint.requirements,Valid,
      List.mem_append,List.mem_cons,or_imp,forall_and] at typed ⊢
    tauto
  | _ => cases appears

theorem step_points (appears : observe q = .step x y) :
    Typed T q ↔ AtPoint T x ∧ AtPoint T y := by
  rcases q with ⟨_,Γ,hs,g⟩
  cases g with
  | step =>
    obtain ⟨rfl,rfl⟩ := Shape.step.inj appears
    simp only [AtPoint,Typed,Sequent.requirements,Goal.requirements,Valid,List.mem_append,
      or_imp,forall_and]
    tauto
  | _ => cases appears

theorem point_formation (conversion : EqvGen (PathConversion.equation observe (Derives T)) x y) :
    AtPoint T x ↔ AtPoint T y := by
  induction conversion with
  | rel a b h =>
    obtain ⟨r,view,holds⟩ := h
    obtain ⟨left,right⟩ := equation_points T view (equation_typed T view holds)
    exact ⟨fun _ => right,fun _ => left⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem step_typed (appears : observe q = .step x y) (yes : Derives T q) : Typed T q := by
  obtain ⟨a,b,left,⟨r,edge,site⟩,right⟩ := (progress T appears).mp yes
  have observed : observe r = .step a b := by
    unfold PathPremises.step at edge
    split at edge
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj edge)
      assumption
    · contradiction
  obtain ⟨src,dst⟩ := (step_points T observed).mp (opened_children T _ site).1
  exact (step_points T appears).mpr
    ⟨(point_formation T left).mpr src,(point_formation T right).mp dst⟩

variable {D E : Query T → Prop}

theorem subproofs (ok : ∀ a, E a → Typed T a → D a)
    (activated : InstanceAt T E q) : InstanceAt T D q :=
  instance_mono T (fun r h => ok r h.2 h.1) (opened_children T E activated).2

theorem typed_conversion (ok : ∀ a, E a → Derives T a ∧ (Typed T a → D a))
    (chain : EqvGen (PathConversion.equation observe E) x y) :
    EqvGen (PathConversion.equation observe D) x y := by
  induction chain with
  | rel a b h =>
    obtain ⟨r,view,proof⟩ := h
    exact .rel a b ⟨r,view,(ok r proof).2 (equation_typed T view (ok r proof).1)⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem typed_direct (ok : ∀ a, E a → Derives T a ∧ (Typed T a → D a))
    (h : Direct T E q) : Direct T D q := by
  cases h with
  | source use => exact .source (subproofs T (fun a h => (ok a h).2) use)
  | assumption Γ hs x mem valid => exact .assumption Γ hs x mem valid
  | structural _ different valid => exact .structural _ different valid
  | conversion Γ hs a l r valid eq => exact .conversion Γ hs a l r valid (typed_conversion T ok eq)

theorem typed_advance (ok : ∀ a, E a → Derives T a ∧ (Typed T a → D a))
    (h : Advance T E q) : Advance T D q := by
  unfold Advance at h ⊢
  cases view : observe q with
  | ordinary | equation =>
    rw [view] at h
    exact typed_direct T ok h
  | step =>
    rw [view] at h
    obtain ⟨a,b,xs,⟨r,edge,site⟩,ys⟩ := h
    exact ⟨a,b,typed_conversion T ok xs,⟨r,edge,subproofs T (fun a h => (ok a h).2) site⟩,
      typed_conversion T ok ys⟩
  | path x y =>
    rw [view] at h
    change ReflTransGen (PathPremises.Edge observe E) x y at h
    refine ReflTransGen.mono ?_ _ _ h
    ·
      rintro a b ⟨r,edge,proved⟩
      have observed : observe r = .step a b := by
        unfold PathPremises.step at edge
        split at edge
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj edge)
          assumption
        · contradiction
      exact ⟨r,edge,(ok r proved).2 (step_typed T observed (ok r proved).1)⟩

def TypedDerives (q : Query T) :=
  ∀ D : Query T → Prop, (∀ a, Typed T a → Advance T D a → D a) → D q

theorem typed_iff (q : Query T) : TypedDerives T q ↔ Typed T q ∧ Derives T q := by
  constructor
  · intro h
    apply h (fun a => Typed T a ∧ Derives T a)
    exact fun a typed step => ⟨typed,(unfold_at T a).mpr
      (advance_mono T (fun _ x => x.2) step)⟩
  · rintro ⟨typed,run⟩ d closed
    have retained := run (fun a => Derives T a ∧ (Typed T a → d a)) (by
      intro r step
      exact ⟨(unfold_at T r).mpr (advance_mono T (fun _ h => h.1) step),
        fun valid => closed r valid (typed_advance T (fun _ h => h) step)⟩)
    exact retained.2 typed

theorem replay_typed (q : Query T) :
    (∃ h log, accept T q h log) ↔ T.Formed ∧ TypedDerives T q := by
  rw [accept_iff,typed_iff]
  rfl

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.typed_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.replay_typed
