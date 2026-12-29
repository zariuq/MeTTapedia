module

public import Mettapedia.OSLF.Syntax.QuotientCandidates
public import Mettapedia.OSLF.Syntax.GSLTBridge
public import Mettapedia.GSLT.Logic.HennessyMilnerReplies

/-!
# Modal semantics of instruments at any scope

A label selects a rule and a question about a single joint firing.
Actions on representatives are defined by actual raw occurrences, with
equations at both endpoints. On classes they are precisely the instruments
of QuotientInstruments. Each question may inspect a different rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.QuotientMatching

open BindingSubstitutionAlgebra BindingEquationQuotientSubstitution

variable {S : Signature} {M K : List (MetaArity S)}
  {Γ Δ Θ : Ctx S} {s b : S.Srt}
  {P : UnpositionedRewrite (withMetas S M)} {E : List (EqAxiom S K)}

open Mettapedia.GSLT HennessyMilner

universe a l

structure Questions (E : List (EqAxiom S K)) (M : List (MetaArity S))
    (Γ : Ctx S) (s : S.Srt) where
  Atom : Type a
  Label : Type l
  observes : Atom → TermQ E Γ s → Prop
  rule : Label → UnpositionedRewrite (withMetas S M)
  test : (i : Label) → Firing E (rule i) Γ s → Prop

namespace Questions

variable (Q : Questions.{a,l} E M Γ s)

def act (i : Q.Label) (x y : Term S Γ s) : Prop :=
  ∃ e : Firing.Raw (Q.rule i) Γ s,
    EqClosure E e.source x ∧ Q.test i (Firing.project E e) ∧ EqClosure E e.target y

theorem act_iff (i : Q.Label) (x y : Term S Γ s) :
    Q.act i x y ↔ Firing.Reads (Q.test i) (Quotient.mk _ x) (Quotient.mk _ y) := by
  rw [Firing.reads_iff]
  constructor
  · rintro ⟨e, hs, ht, hu⟩
    exact ⟨e, Quotient.sound hs, ht, Quotient.sound hu⟩
  · rintro ⟨e, hs, ht, hu⟩
    exact ⟨e, Quotient.exact hs, ht, Quotient.exact hu⟩

theorem act_resp {i : Q.Label} {x y t u : Term S Γ s}
    (h : Q.act i x y) (hx : EqClosure E x t) (hy : EqClosure E y u) :
    Q.act i t u := by
  obtain ⟨e, hs, ht, hu⟩ := h
  exact ⟨e, hs.trans hx, ht, hu.trans hy⟩

def theory : GSLT where
  Term := Term S Γ s
  equations := eqSetoid E Γ s
  rewrites x y := ∃ i, Q.act i x y
  rewrites_resp_left := by
    rintro x y u h ⟨i, hi⟩
    exact ⟨u, ⟨i, Q.act_resp hi h (.refl _)⟩, EqClosure.refl _⟩
  rewrites_resp_right := by
    rintro x y u ⟨i, hi⟩ h
    exact ⟨i, Q.act_resp hi (.refl _) h⟩

def system : System Q.theory where
  Atom := Q.Atom
  Label := Q.Label
  observes r x := Q.observes r (Quotient.mk _ x)
  observes_resp := fun r _ _ eq => iff_of_eq (congrArg (Q.observes r) (Quotient.sound eq))
  act := Q.act
  act_resp_left := fun h step => ⟨_, Q.act_resp step h (.refl _), EqClosure.refl _⟩
  act_resp_right := fun step h => Q.act_resp step (.refl _) h

theorem class_action (i : Q.Label) (x y : TermQ E Γ s) :
    Q.system.classes.act i x y ↔ Firing.Reads (Q.test i) x y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Q.act_iff _ _ _

/-- Assemble a complete evaluator from the raw joint-label enumeration. -/
def evaluator (atom : Q.Atom → Term S Γ s → Bool)
    (observed : ∀ z x, atom z x = true ↔ Q.observes z (Quotient.mk _ x))
    (eq : Term S Γ s → Term S Γ s → Bool)
    (correct : ∀ x y, eq x y = true ↔ EqClosure E x y)
    (box : (i : Q.Label) → Term S Γ s → Candidates.Box (Q.rule i) Γ s)
    (covers : ∀ i x, (box i x).Covers (Quotient.mk (eqSetoid E Γ s) x))
    (check : (i : Q.Label) → Firing.Raw (Q.rule i) Γ s → Bool)
    (valid : ∀ i p, check i p = true ↔ Q.test i (Firing.project E p)) :
    Replies Q.system :=
  Replies.ofModulo atom (fun i x =>
    (((box i x).find eq x).filter (check i)).map ContextualLocatedEvents.Instance.target)
    observed (by
      intro i x y
      change Q.act i x y ↔ ∃ z ∈ _, EqClosure E z y
      refine ((Q.act_iff i x y).trans
        ((box i x).reads_iff correct x (covers i x) (Q.test i) (Quotient.mk _ y))).trans ?_
      constructor
      · rintro ⟨e, he, ht, hu⟩
        exact ⟨_, List.mem_map.mpr ⟨e, List.mem_filter.mpr
          ⟨he, (valid i e).mpr ht⟩, rfl⟩, Quotient.exact hu⟩
      · rintro ⟨z, hz, eq⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        exact ⟨e, he, (valid i e).mp ht, Quotient.sound eq⟩)

end Questions

/-- The earlier rule-indexed bridge is the special observation that retains
the rule index and forgets the frame and assignments after each firing. -/
theorem presentation_action (R : Presentation S) (A : Type a)
    (obs : A → Term S [] s → Prop)
    (invariant : ∀ z {x y}, EqClosure R.eqs x y → (obs z x ↔ obs z y))
    (i : Fin R.rules.length) (x y : TermQ R.eqs [] s) :
    (R.toHMSystem s A obs invariant).classes.act i x y ↔
      ∃ p : Firing R.eqs (R.rules.get i).unpositioned [] s,
        p.source = x ∧ p.target = y := by
  rw [← Firing.stepQ_iff]
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rfl

end Mettapedia.OSLF.Binding.QuotientMatching

