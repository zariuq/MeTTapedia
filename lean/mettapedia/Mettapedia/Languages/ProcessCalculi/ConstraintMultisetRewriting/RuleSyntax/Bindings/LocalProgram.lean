module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Access

/-!
# Publication by a local adaptive program

A site receives its argument in the current frame. The only route from
live state into code is an explicit answered request. A held-rule
interpreter, for example, obtains the rule by a slot lookup before it can
run it. A pure service can be partial and relational. It has no argument
for the enclosing snapshot.

Publication requires a derivation, a legal occurrence edit, and the
declared condition on the updated knowledge. Ordinary equation stores
require solvability. Graded stores can require a nonempty cut. Eligibility
is decided before preference. Weight along an execution is a product of
the annotations of its actual responses, in order, and the stored weight.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LocalProgram

open Interface (Frames Execution)
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Adaptive (History admits)

universe uO uOp uSite uArg
variable {Obj : Type uO} {O Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Local : Obj → Type → Type → Type uOp}

abbrev Questions (Tm : Obj → Type) (O Q : Type) (Local : Obj → Type → Type → Type uOp)
    (a : Obj) := Access.Op (Tm a) O Q (Local a)

abbrev Policy (Tm : Obj → Type) (Q : Type) :=
  ∀ a, Access.Store (Tm a) Q → Prop

def consistent (X : Frames Tm Hom) : Policy Tm Q :=
  fun _ facts => X.Solvable (facts.map Prod.fst)

def cut [CommMonoid Q] [CompleteLattice Q] (X : Frames Tm Hom)
    (κ : GradedAdmission.Sameness Tm Q) (annotation : Q → Q) (threshold : Q) : Policy Tm Q :=
  fun a facts => ∃ (b : Obj) (σ : Hom a b),
    threshold ≤ (facts.map (fun entry => annotation entry.2)).prod *
      GradedAdmission.storeDegree X κ σ (facts.map Prod.fst)

theorem measured [CommMonoid Q] [CompleteLattice Q] (X : Frames Tm Hom)
    (κ : GradedAdmission.Sameness Tm Q) (θ : Q) (s : Snapshot Tm O Q) :
    cut X κ id θ s.frame s.facts ↔
      ∃ (b : Obj) (σ : Hom s.frame b), θ ≤ Weights.assess X s κ σ := by
  simp only [cut,id,Weights.separate,Snapshot.erase]

theorem cut_at_one [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (X : Frames Tm Hom) (κ : GradedAdmission.Sameness Tm Q)
    (unit : (1 : Q) = ⊤) (reflects : ∀ a x y, κ a x y = 1 ↔ X.E x y) :
    cut X κ (fun _ => 1) 1 = consistent X := by
  funext a facts
  simp [cut, consistent, Frames.Solvable, Admission.cut_exact X κ unit reflects]

structure System (Local : Obj → Type → Type → Type uOp)
    (Tm : Obj → Type) (Hom : Obj → Obj → Type) (O Q : Type) where
  Site : Obj → Type uSite
  Input : Obj → Type uArg
  service : ∀ a, Meaning (Local a)
  code : ∀ a, Site a → Input a →
    Adaptive.Program (Questions Tm O Q Local a) (Change Tm Hom O Q a)
  prior : ∀ a, Site a → Q

variable (X : Frames Tm Hom) (P : Policy Tm Q)
  (L : System Local Tm Hom O Q) (s : Snapshot Tm O Q)

variable [DecidableEq O]

def issued (site : L.Site s.frame) (input : L.Input s.frame)
    (log : History (Questions Tm O Q Local s.frame))
    (result : Change Tm Hom O Q s.frame) :=
  Authorized (admits (Access.meaning (L.service s.frame) (Access.atCut s)))
    (L.code s.frame site input) log result

structure Event (L : System Local Tm Hom O Q) (s : Snapshot Tm O Q) where
  site : L.Site s.frame
  input : L.Input s.frame
  log : History (Questions Tm O Q Local s.frame)
  change : Change Tm Hom O Q s.frame
  proof : issued L s site input log change

def execute : Execution X O (Snapshot Tm O Q) (Event L) where
  frame x := x.frame
  knowledge x := x.erase.knowledge
  present x := x.present
  select e := e.change.selection
  allows {x} e := e.change.Legal x ∧ P e.change.target (e.change.facts X x)
  enabled _ h := Change.resources _ h.1
  result {x} e _ := publish X x e.change
  effect _ _ := rfl
  along e _ := e.change.along

theorem produces (t : Snapshot Tm O Q) :
    (execute X P L).Moves s t ↔
      ∃ i x log p, issued L s i x log p ∧ p.Legal s ∧
        P p.target (p.facts X s) ∧ publish X s p = t := by
  constructor
  · rintro ⟨⟨i,x,log,p,pr⟩,⟨ok,law⟩,rfl⟩
    exact ⟨i,x,log,p,pr,ok,law,rfl⟩
  · rintro ⟨i,x,log,p,pr,ok,law,rfl⟩
    exact ⟨⟨i,x,log,p,pr⟩,⟨ok,law⟩,rfl⟩

theorem policy_after {t : Snapshot Tm O Q} (step : (execute X P L).Moves s t) :
    P t.frame t.facts := by
  obtain ⟨e,ok,rfl⟩ := step
  exact ok.2

theorem solvable {t : Snapshot Tm O Q} (step : (execute X (consistent X) L).Moves s t) :
    X.Solvable t.erase.knowledge :=
  policy_after X (consistent X) L s step

variable {V : Type} [Monoid V]

/-- The prior belongs to the stored rule. Every visited occurrence can
also contribute its own coefficient. Neither can override a refusal. -/
structure Pricing (L : System Local Tm Hom O Q) (V : Type) where
  start : Q → V
  answer : ∀ a (q : Adaptive.Request (Questions Tm O Q Local a)), q.Reply → V

def evaluate (W : Pricing L V) (e : Event L s) : V :=
  W.start (L.prior s.frame e.site) * score (W.answer s.frame) e.log

def best [Preorder V] (W : Pricing L V)
    (rival : (x : Snapshot Tm O Q) → Event L x → Event L x → Prop) :=
  Admission.prefer (execute X P L) rival (fun x => evaluate L x W)

theorem best_iff [Preorder V] (W : Pricing L V)
    (rival : (x : Snapshot Tm O Q) → Event L x → Event L x → Prop) (e : Event L s) :
    (best X P L W rival).allows e ↔
      e.change.Legal s ∧ P e.change.target (e.change.facts X s) ∧
      ∀ f : Event L s, f.change.Legal s → P f.change.target (f.change.facts X s) →
        rival s e f → ¬ evaluate L s W e < evaluate L s W f := by
  change ((_ ∧ _) ∧ ∀ f : Event L s, (_ ∧ _) → _) ↔ _
  simp only [and_imp, and_assoc]

section Inspectable

variable {Obj O Q A : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Local : Obj → Type → Type → Type 1}

/-- An authored family in the inspectable region. State-dependent lookup
belongs in its code, so changing a dormant slot cannot change the site. -/
structure Family (Local : Obj → Type → Type → Type 1)
    (Tm : Obj → Type) (Hom : Obj → Obj → Type) (O Q A : Type) where
  Site : Obj → Type 1
  service : ∀ a, Meaning (Local a)
  lookup : ∀ a, Site a →
    Closure (Questions Tm O Q Local a) A (Change Tm Hom O Q a) Q

def Family.compile (F : Family Local Tm Hom O Q A) : System Local Tm Hom O Q where
  Site := F.Site
  Input _ := A
  service := F.service
  code a site x :=
    let r := F.lookup a site
    Adaptive.compile r.code (r.capture,x)
  prior a i := (F.lookup a i).weight

variable (X : Frames Tm Hom) (P : Policy Tm Q) (s : Snapshot Tm O Q) [DecidableEq O]

def Family.language (F : Family Local Tm Hom O Q A) :
    Language (Questions Tm O Q Local) Tm Hom O Q A where
  Site x := F.Site x.frame
  lookup x := F.lookup x.frame
  meaning x := Access.meaning (F.service x.frame) (Access.atCut x)

/-- Neither the site nor the derivation is re-selected at publication. -/
theorem compiled (F : Family Local Tm Hom O Q A) (t : Snapshot Tm O Q) :
    (execute X P F.compile).Moves s t ↔
      (F.language.execution X).Moves s t ∧ P t.frame t.facts := by
  rw [produces,moves]
  constructor
  · rintro ⟨i,x,log,p,pr,ok,law,rfl⟩
    exact ⟨⟨i,x,p,(Adaptive.yields ..).mpr ⟨log,pr⟩,ok,rfl⟩,law⟩
  · rintro ⟨⟨i,x,p,y,ok,rfl⟩,law⟩
    obtain ⟨log,pr⟩ := (Adaptive.yields ..).mp y
    exact ⟨i,x,log,p,pr,ok,law,rfl⟩

end Inspectable
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LocalProgram
