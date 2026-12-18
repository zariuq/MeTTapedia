module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceRequests

/-!
# Execution of a conditional indexed presentation

A step uses one of the checked occurrences, with equation chains
before and after it. Chains compare both the term and its display.
An equation uses its written orientation. Either direction is available
when forming chains. A path is a finite sequence of steps. A conditional
step can only use premises in the same least relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Hosting.Premises CallReturn
open _root_.Relation (EqvGen ReflTransGen)

variable {n : Nat} (p : IndexedSource.Program) (Γ : Tower.Ctx n)

def Instance (D : Query n → Prop) (q : Query n) :=
  ∃ c : Citation p n, q = c.result ∧ c.Legal Γ ∧ ∀ r ∈ c.children, D r

def Changes (D : Query n → Prop) (x y : Point n) :=
  ∃ a b, EqvGen (fun u v => D (.law u v)) x a ∧
    Instance p Γ D (.step a b) ∧ EqvGen (fun u v => D (.law u v)) b y

def Advance (D : Query n → Prop) : Query n → Prop
  | .step x y => Changes p Γ D x y
  | .law x y => Instance p Γ D (.law x y)
  | .path x y => ReflTransGen (fun u v => D (.step u v)) x y

def Derives (q : Query n) :=
  ∀ D : Query n → Prop, (∀ a, Advance p Γ D a → D a) → D q

structure Ticket where
  citation : Citation p n
  evidence : citation.Receipts

def execute (c : Citation p n) (h : c.Receipts) : CallReturn.Body (Query n) Unit (Ticket p (n := n)) :=
  .check ⟨c,h⟩ (PathPremises.sequence c.children)

def direct : CallReturn.Program (Query n) Unit (Ticket p (n := n)) (Citation p n) where
  entry q c b := q = c.result ∧ ∃ h, b = execute p c h
  holds t := t.citation.verify Γ t.evidence

theorem direct_iff (D : Query n → Prop) (q : Query n) :
    (direct p Γ).consequence (fun q _ => D q) q () ↔ Instance p Γ D q := by
  have test (c : Citation p n) :
      (∃ h, ((direct p Γ).scopedBody (execute p c h)).holdsIn (direct p Γ).holds
        (fun q _ => D q) ()) ↔ c.Legal Γ ∧ ∀ r ∈ c.children, D r := by
    simp only [direct,execute,CallReturn.Program.scopedBody,
      Bool.false_eq_true,↓reduceIte,withoutFresh,PathPremises.explicit,CallReturn.Body.holdsIn,
      PathPremises.sequence_iff,exists_and_right,c.verify_iff]
  constructor
  · rintro ⟨c,_,⟨rfl,h,rfl⟩,done⟩
    exact ⟨c,rfl,(test c).mp ⟨h,done⟩⟩
  · rintro ⟨c,rfl,good⟩
    obtain ⟨h,done⟩ := (test c).mpr good
    exact ⟨c,_,⟨rfl,h,rfl⟩,done⟩

def machine := PathPremises.program observe (PathConversion.program observe (direct p Γ))

variable (D : Query n → Prop)

theorem equation (x y : Point n) :
    PathConversion.equation observe D x y ↔ D (.law x y) := by
  constructor
  · rintro ⟨q,h,d⟩
    cases q <;> simp [observe] at h
    obtain ⟨rfl,rfl⟩ := h
    exact d
  · exact fun d => ⟨.law x y,rfl,d⟩

theorem step (x y : Point n) :
    PathPremises.Edge observe D x y ↔ D (.step x y) := by
  constructor
  · rintro ⟨q,h,d⟩
    cases q <;> simp [observe,PathPremises.step] at h
    obtain ⟨rfl,rfl⟩ := h
    exact d
  · exact fun d => ⟨.step x y,rfl,d⟩

theorem advance_iff (q : Query n) :
    (machine p Γ).consequence (fun q _ => D q) q () ↔ Advance p Γ D q := by
  rw [machine,PathPremises.consequence]
  cases q with
  | path x y =>
    have same : PathPremises.Edge observe D = fun u v => D (.step u v) :=
      funext fun a => funext fun b => propext (step D a b)
    simp only [PathPremises.path,observe,same,Advance]
  | law x y =>
    simp only [PathPremises.path,observe,Advance]
    rw [← direct_iff]
    constructor
    · rintro ⟨_,b,entry,enabled⟩
      cases entry with
      | source original => exact ⟨_,_,original,enabled⟩
      | via linked _ => simp [PathConversion.aligned,PathPremises.step,observe] at linked
    · rintro ⟨i,b,started,enabled⟩
      exact ⟨_,_,.source started,enabled⟩
  | step x y =>
    have same : PathConversion.equation observe D = fun u v => D (.law u v) :=
      funext fun a => funext fun b => propext (equation D a b)
    simp only [PathPremises.path,observe,Advance,Changes]
    rw [PathConversion.step_iff observe (direct p Γ) D
      (show observe (.step x y) = .step x y from rfl)]
    simp only [same,step,direct_iff]

theorem answer_iff (q : Query n) :
    (machine p Γ).leastModel q () ↔ Derives p Γ q := by
  constructor
  · intro h d closed
    apply (machine p Γ).leastModel_le (answers := fun a _ => d a) _ q () h
    exact fun a ⟨⟩ enabled => closed a ((advance_iff p Γ d a).mp enabled)
  · intro h
    apply h (fun a => (machine p Γ).leastModel a ())
    intro a enabled
    have result := (advance_iff p Γ (fun r => (machine p Γ).leastModel r ()) a).mpr enabled
    have same : (fun r (_ : Unit) => (machine p Γ).leastModel r ()) = (machine p Γ).leastModel :=
      funext fun _ => funext fun ⟨⟩ => rfl
    rwa [same,CallReturn.Program.consequence_leastModel] at result

theorem unfold_at (q : Query n) :
    Derives p Γ q ↔ Advance p Γ (Derives p Γ) q := by
  rw [← answer_iff,← advance_iff]
  have same : (fun a (_ : Unit) => Derives p Γ a) = (machine p Γ).leastModel :=
    funext fun a => funext fun ⟨⟩ => propext (answer_iff p Γ a).symm
  rw [same,CallReturn.Program.consequence_leastModel]

theorem execution_iff (q : Query n) :
    (∃ log, Evaluation (machine p Γ) (.call q) () log) ↔ Derives p Γ q :=
  ((machine p Γ).leastModel_iff_derivable q ()).symm.trans (answer_iff p Γ q)

theorem typed_instance {q : Query n} (h : Instance p Γ D q) : q.Typed p.entry Γ := by
  obtain ⟨c,rfl,legal,_⟩ := h
  exact c.result_typed Γ legal

theorem law {a b : Point n} (h : Derives p Γ (.law a b)) :
    a.Typed p.entry Γ ∧ b.Typed p.entry Γ ∧ a.type = b.type := by
  have active : Instance p Γ (Derives p Γ) (.law a b) := (unfold_at p Γ _).mp h
  obtain ⟨left,right⟩ := typed_instance p Γ _ active
  refine ⟨left,right,?_⟩
  obtain ⟨⟨kind,i,args⟩,same,_,_⟩ := active
  cases kind with
  | step => cases same
  | equation =>
    simp only [Citation.result,Edge.demand,Query.law.injEq] at same
    rw [same.1,same.2]
    exact Edge.equation _

theorem conversion {a b : Point n}
    (same : EqvGen (fun u v => Derives p Γ (.law u v)) a b) :
    (a.Typed p.entry Γ ↔ b.Typed p.entry Γ) ∧ a.type = b.type := by
  induction same with
  | refl => exact ⟨Iff.rfl,rfl⟩
  | rel _ _ h =>
    obtain ⟨left,right,eq⟩ := law p Γ h
    exact ⟨⟨fun _ => right,fun _ => left⟩,eq⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ ab bc => exact ⟨ab.1.trans bc.1,ab.2.trans bc.2⟩

theorem step_typed {a b : Point n} (h : Derives p Γ (.step a b)) :
    a.Typed p.entry Γ ∧ b.Typed p.entry Γ := by
  obtain ⟨x,y,before,atSite,after⟩ : Changes p Γ (Derives p Γ) a b := (unfold_at p Γ _).mp h
  obtain ⟨left,right⟩ := typed_instance p Γ _ atSite
  exact ⟨(conversion p Γ before).1.mpr left,(conversion p Γ after).1.mp right⟩

#print axioms execution_iff
#print axioms law
#print axioms step_typed

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution
