module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathSearch
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadAction
public import Mettapedia.GSLT.Compilation.Correctness.RuleImageConditions

/-!
# Positive transport through a map that identifies constructors

An interpretation may identify two names. Then it need not send every
structural inequality to a true inequality. Such tests are still checked
where a rule uses them. An image of a rule gets the true source guards
and the images of its positive premises. A target guard requires a fresh
justification at the actual substitution.

A query, including its local assumptions and changing endpoint types,
is transported by the open action computed from the declarations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments
open IndCompiler.Contextual
open Motion (observe Query InstanceAt Advance)
open Program (Reads Reading)
open Relation (EqvGen ReflTransGen)

variable {A B : Program} {a : ActionOf A B} {R : Reading B}

def positive (P : Program) (q : P.Claim) : Bool := !Motion.structural q.val.goal

theorem positive_observed {q : A.Claim} (seen : observe q.val ≠ .ordinary) : positive A q := by
  rcases q with ⟨⟨n,Γ,hs,g⟩,_⟩
  cases g <;> first | rfl | exact absurd rfl seen

theorem positive_image (a : ActionOf A B) (q : A.Claim) :
    positive B (a.claim q) = positive A q := by
  rcases q with ⟨⟨n,Γ,hs,g⟩,_⟩
  cases g <;> rfl

/-- The induction hypothesis supplies no negative information at the
receiver. The source premise itself remains available. -/
def Supplied (a : ActionOf A B) (R : Reading B) (q : A.Claim) : Prop :=
  A.closed q ∧ (positive A q → Reads R (a.claim q))

def Known (a : ActionOf A B) (R : Reading B) (x : Query A.root) : Prop :=
  ∃ ok, Supplied a R ⟨x,ok⟩

/-- The local obligations range over declarations and permissions,
independently of how proofs are combined. -/
structure PositiveImages (a : ActionOf A B) (R : Reading B) : Prop where
  site : ∀ i : A.root.Index, ∀ {n} (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment (A.root.atIndex i).size n),
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Motion.Tasks.Holds A.root.entry (Known a R) f.obligations →
    ∀ ok, Reads R (a.claim ⟨f.result,ok⟩)
  extra : ∀ (q : A.Claim) use, A.grants q use →
    (∀ p ∈ A.premises use, Supplied a R p) → positive A q → Reads R (a.claim q)

namespace PositiveImages

def Receives (a : ActionOf A B) (R : Reading B) (D : Query A.root → Prop) : Prop :=
  ∀ q, D q → ∃ ok, positive A ⟨q,ok⟩ → Reads R (a.claim ⟨q,ok⟩)

theorem received : Receives a R (Known a R) :=
  fun _ ⟨ok,_,give⟩ => ⟨ok,give⟩

theorem equations_of {D : Query A.root → Prop} (move : Receives a R D) {x y : Motion.Point A.root.judgments}
    (chain : EqvGen (PathConversion.equation observe D) x y) :
    (Motion.AtPoint A.root x ↔ Motion.AtPoint A.root y) ∧ ∀ hx hy,
      B.sourceGraph.Equiv (a.state ⟨x,hx⟩) (a.state ⟨y,hy⟩) := by
  induction chain with
  | rel l r h =>
    obtain ⟨q,seen,known⟩ := h
    obtain ⟨ok,ready⟩ := move q known
    obtain ⟨left,right⟩ := Motion.equation_points A.root seen ok
    refine ⟨iff_of_true left right,fun hl hr => (Reads.equation_iff ?_).mp
      (ready (positive_observed (by rw [show (⟨q,ok⟩ : A.Claim).val = q from rfl,seen]; nofun)))⟩
    rw [ActionOf.shape]
    change (observe q).map _ = _
    rw [seen]
    rfl
  | refl => exact ⟨Iff.rfl,fun _ _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun ha hb => .symm _ _ (ih.2 hb ha)⟩
  | trans _ _ _ _ _ first last => exact ⟨first.1.trans last.1,
      fun ha hc => .trans _ _ _ (first.2 ha (first.1.mp ha)) (last.2 (first.1.mp ha) hc)⟩

theorem equations {x y : Motion.Point A.root.judgments}
    (chain : EqvGen (PathConversion.equation observe (Known a R)) x y) :
    (Motion.AtPoint A.root x ↔ Motion.AtPoint A.root y) ∧ ∀ hx hy,
      B.sourceGraph.Equiv (a.state ⟨x,hx⟩) (a.state ⟨y,hy⟩) :=
  equations_of received chain

private theorem chain {D : Query A.root → Prop} (move : Receives a R D) {x y : Motion.Point A.root.judgments}
    (go : ReflTransGen (PathPremises.Edge observe D) x y) (hx hy) :
    B.Reaches (a.state ⟨x,hx⟩) (a.state ⟨y,hy⟩) := by
  induction go with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨q,seen,known⟩ := edge
    obtain ⟨ok,ready⟩ := move q known
    have arrow := Motion.observed_step.mp seen
    obtain ⟨left,_⟩ := (Motion.step_points A.root arrow).mp ok
    refine ReflTransGen.trans (ih left) (R.path ((Reads.step_iff ?_).mp
      (ready (positive_observed (by change observe q ≠ _; rw [arrow]; nofun)))))
    rw [ActionOf.shape]
    change (observe q).map _ = _
    rw [arrow]
    rfl

/-- The structural closure is independent of which hypotheses a
derivation uses. Only earlier positive answers need an image. -/
theorem advance {D : Query A.root → Prop} (move : Receives a R D)
    (instance_image : ∀ {q : A.Claim}, InstanceAt A.root D q.val → Reads R (a.claim q))
    (p : A.Claim) (go : Advance A.root D p.val) (positiveHere : positive A p) :
    Reads R (a.claim p) := by
  have straight (direct : Motion.Direct A.root D p.val) : Reads R (a.claim p) := by
    rcases p with ⟨v,ok⟩
    cases direct with
    | source inst => exact instance_image inst
    | assumption Γ hs x mem _ =>
      exact .proved (Program.closed_by_rule (.assumption _ _ _
        (List.mem_map_of_mem mem) (a.property.sequent ok)))
    | structural _ different _ =>
      rcases v with ⟨n,Γ,hs,g⟩
      cases g <;> first | cases different | cases positiveHere
    | conversion Γ hs ty x y _ equal =>
      obtain ⟨left,right⟩ := Motion.equation_points A.root
        (q := ⟨_,Γ,hs,.equation ty x y⟩) rfl ok
      exact (Reads.equation_iff rfl).mpr ((equations_of move equal).2 left right)
  cases seen : observe p.val with
  | ordinary | equation =>
    unfold Advance at go
    rw [seen] at go
    exact straight go
  | path x y =>
    unfold Advance at go
    rw [seen] at go
    obtain ⟨left,right⟩ := (Motion.path_points seen).mp p.property
    exact .path (x := a.state ⟨x,left⟩) (y := a.state ⟨y,right⟩)
      (by rw [ActionOf.shape,seen]; rfl) (chain move go left right)
  | step x y =>
    unfold Advance at go
    rw [seen] at go
    obtain ⟨left,right⟩ := (Motion.step_points A.root seen).mp p.property
    obtain ⟨u,v,before,⟨t,edge,inst⟩,after⟩ := go
    have arrow := Motion.observed_step.mp edge
    have ok := (Motion.opened_children A.root _ inst).1
    obtain ⟨start,finish⟩ := (Motion.step_points A.root arrow).mp ok
    refine .step (x := a.state ⟨x,left⟩) (y := a.state ⟨y,right⟩)
      (by rw [ActionOf.shape,seen]; rfl) (R.around ((equations_of move before).2 left start)
        ((Reads.step_iff ?_).mp (instance_image (q := ⟨t,ok⟩) inst))
        ((equations_of move after).2 finish right))
    rw [ActionOf.shape]
    change (observe t).map _ = _
    rw [arrow]
    rfl

variable (h : PositiveImages a R)

include h

theorem declared {q : A.Claim} (use : InstanceAt A.root (Known a R) q.val) :
    Reads R (a.claim q) := by
  rcases q with ⟨q,ok⟩
  obtain ⟨i,n,Γ,hs,σ,rfl,ready⟩ := use
  exact h.site i Γ hs σ ready ok

theorem reads {q : A.Claim} (proof : A.closed q) (pos : positive A q) :
    Reads R (a.claim q) := by
  refine Program.closed_induction (M := fun p => positive A p → Reads R (a.claim p))
    ?_ (fun p u seen each => h.extra p u seen each) proof pos
  intro p go positiveHere
  exact advance received (fun inst => h.declared inst) p go positiveHere

theorem path {x y : A.State} (go : A.Reaches x y) :
    B.Reaches (a.state x) (a.state y) := by
  refine ReflTransGen.lift' a.state (fun u v ⟨q,seen,proof⟩ => ?_) _ _ go
  refine (Reads.path_iff ?_).mp (h.reads proof (positive_observed (by rw [seen]; nofun)))
  rw [ActionOf.shape,seen]
  rfl

theorem carry {q : A.Claim} (pos : positive A q) (read : Reads (.any A) q) :
    Reads (.any B) (a.claim q) := by
  cases read with
  | @step x y seen go =>
    exact .step (x := a.state x) (y := a.state y) (by rw [ActionOf.shape,seen]; rfl) (h.path go)
  | @path x y seen go =>
    exact .path (x := a.state x) (y := a.state y) (by rw [ActionOf.shape,seen]; rfl) (h.path go)
  | proved done =>
    cases h.reads done pos with
    | step seen go => exact .step seen (R.path go)
    | path seen go => exact .path seen go
    | proved done => exact .proved done

end PositiveImages

#print axioms PositiveImages.reads
#print axioms PositiveImages.carry

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
