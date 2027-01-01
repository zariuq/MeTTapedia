module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureScope
public import Mettapedia.Languages.Lean.Spec.PermissionCosts

/-!
# Access to a submitted name in a growing theory

The bound on the sources of names follows from admission history.
A successful access test means exactly that every mentioned constant
can stand at the head of some judgment at the chosen universe count.
This says nothing about whether those constants were combined correctly.

A recorded conflict rules out even a conversion through intermediate
terms, also after further admitted declarations. A missing constant
alone cannot supply the same evidence for future libraries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SourceAccess

open Mettapedia.Languages.Lean.Spec
open Source.Permission
open Revision (Theory)
open TypeFormation (Protected)
open ReadbackTerms (Entered)
open _root_.Lean (Name Declaration)

variable {p : AxiomPolicy} {t u : Theory} {U k : Nat} {us : List Name}
  {x y T : Expr} {P : Name → Prop} {Γ : List LocalDecl} {source : _root_.Lean.Expr}

theorem exactly (run : Revision.History p t) (ok : Protected t)
    (ctx : Entered .introduced U P t .safe Γ) (xs : List Name) :
    resolve t.visible .safe xs = .ready ↔
      ∀ n ∈ xs, ∃ ls y T, Revision.Derives t U .safe Γ (.const n ls) y T := by
  rw [granted,bound_iff]
  simp only [NameCoverage.occurrence run ok ctx, lookup_iff, NameCoverage.Active, NameAvailable]

theorem excluded_later (run : Revision.History p u) (ok : Protected u)
    (ctx : Entered .introduced U P u .safe Γ)
    (readable : Source.read us k source = some x)
    (no : resolve t.visible .safe (Source.Permission.names x) = .blocked)
    (more : Revision.Grows t u) : ¬ Revision.Derives u U .safe Γ x y T := by
  intro proof
  exact persistent_refusal readable no more.visible (NameCoverage.history run ok)
    (NameCoverage.context run ok ctx) (proof.forget (fun _ => run.valid.hidden))

/-- The permission filter preserves every successful submission, at
every search depth, for the common checker used to build the history. -/
theorem precheck {eqL : List Equation} {d : Declaration} {D : Check.Decl} {fuel grade : Nat}
    (run : Revision.History p t) (ok : Protected t)
    (rules : ∀ df ∈ eqL, t.equations df) (someFields : ordinary t.visible d = some grade)
    (no : 0 < grade) :
    Source.submit false t.guard p t.visible eqL [] fuel d ≠ .admitted D :=
  not_admitted (NameCoverage.history run ok) rules (fun _ _ h => nomatch h) someFields no

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SourceAccess
