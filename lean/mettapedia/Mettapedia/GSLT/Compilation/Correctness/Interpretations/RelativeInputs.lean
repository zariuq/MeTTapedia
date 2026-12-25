module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictRules
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequenceDisplays

/-!
# Using a local rule with premises proved in a later language

The premises of a rule may become available only after a change of
language. A derivation from such premises cannot be replaced by a
closed proof at the source. It suffices to supply actual proofs of
their images at the receiver. Negative tests are computed in their
own scopes. They may never enter the diagram as new positive facts.

A step used in a derivation can stand for a segment if the chosen
interpretation allows that. At the interface between stages only
judgments, equations and whole paths are asserted as facts.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Reads Produced)

variable {A B : Program} {a : ActionOf A B} {q : A.Claim}

def Plain (A : Program) (q : A.Claim) :=
  positive A q ∧ ∀ x y, observe q.val ≠ .step x y

theorem plain_image (a : ActionOf A B) (q : A.Claim) : Plain B (a.claim q) ↔ Plain A q := by
  obtain ⟨⟨n,Γ,hs,g⟩,_⟩ := q
  rw [Plain,Plain,positive_image,ActionOf.shape]
  apply and_congr_right
  intro _
  cases g <;> simp [Motion.observe,PathPremises.Shape.map]

/-- Support of a rule at a receiving stage. Every occurrence in the
list of premises may be used there. -/
def Supports (a : ActionOf A B) : Prop :=
  ∀ (ps : List A.Claim) (x : A.Claim),
    (∀ p ∈ ps, Plain A p) → Plain A x → A.system.Derives (· ∈ ps) x →
    (∀ p ∈ ps, B.closed (a.claim p)) → B.closed (a.claim x)

theorem OpenInterpretation.supports (act : OpenInterpretation a) : Supports a := by
  intro ps x _ _ proof ready D _ rules permit
  apply (B.derives_iff _ _).mp (act ps x proof) D _ rules permit
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact ready p hp D nofun rules permit

/-- Only the result assigned to a positive premise varies with the
scale of observation. A structural test still needs its source proof. -/
def Relative (a : ActionOf A B) (result : B.Claim → Prop) (q : A.Claim) :=
  (Motion.structural q.val.goal → A.closed q) ∧ (positive A q → result (a.claim q))

def Available (a : ActionOf A B) (result : B.Claim → Prop) (q : Query A.root) :=
  ∃ ok, Relative a result ⟨q,ok⟩

namespace Relative

variable {result : B.Claim → Prop}

theorem derive (ps : List A.Claim) (proof : A.system.Derives (· ∈ ps) q)
    (given : ∀ p ∈ ps, Relative a result p)
    (step : ∀ x : A.Claim, Motion.Advance A.root (Available a result) x.val →
      positive A x → result (a.claim x))
    (use : ∀ (x : A.Claim) u, A.grants x u →
      (∀ y ∈ A.premises u, Relative a result y) → positive A x → result (a.claim x)) :
    Relative a result q := by
  have reached : Available a result q.val := by
    refine (A.derives_iff _ q).mp proof _ (fun x mem => ⟨x.property,given x mem⟩) ?_ ?_
    · intro x typed go
      refine ⟨typed,fun structural => Program.closed_of_separated ?_,step ⟨x,typed⟩ go⟩
      exact Program.structural_advance (P := A) go structural
    · intro x u grant ready
      refine ⟨x.property,fun test => ?_,use x u grant fun y mem => (ready y mem).choose_spec⟩
      obtain ⟨_,r,rfl,shown,structural⟩ := Program.structural_grant test grant
      exact Program.closed_of_shows shown
        ((ready r List.mem_cons_self).choose_spec.1 structural)
  exact reached.choose_spec

theorem supports
    (start : ∀ x, B.closed x → result x)
    (finish : ∀ x, Plain B x → result x → B.closed x)
    (step : ∀ x : A.Claim, Motion.Advance A.root (Available a result) x.val →
      positive A x → result (a.claim x))
    (use : ∀ (x : A.Claim) u, A.grants x u →
      (∀ y ∈ A.premises u, Relative a result y) → positive A x → result (a.claim x)) :
    Supports a := by
  intro ps x facts plain proof ready
  have given (p : A.Claim) (mem : p ∈ ps) : Relative a result p := by
    have pos := (facts p mem).1
    exact ⟨fun h => False.elim (by simp [positive,h] at pos),
      fun _ => start _ (ready p mem)⟩
  exact finish _ ((plain_image a x).mpr plain) ((derive ps proof given step use).2 plain.1)

theorem equation {s t} (seen : observe q.val = .equation s t)
    (read : Relative a (Produced B) q) : B.closed (a.claim q) :=
  (read.2 (positive_observed (by rw [seen]; nofun))).answer
    (by intro x y; rw [ActionOf.shape,seen]; nofun)

end Relative

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
