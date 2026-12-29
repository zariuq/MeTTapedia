module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications

/-!
# Structural consequences for the published natural family

The comparison at changed levels and at changed numerical arguments
uses only the issued declarations. For the converse on arbitrary
names it is enough to invert conversions of sorts and products.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean.Spec
open ReadbackTerms (Entered)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open GuardedPremises (Facts)
open Articles (Judged)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base Host)
open NaturalEquations (library theory)
open MixedAnswers (Spelled)
open UnseenValues (convert)
open Files (Issued)
open NatLitArith (litE natE)

namespace NaturalNames

noncomputable section

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {env : Scope Base Ω} {Γ : List LocalDecl} {f x y z T : Expr} {i j : Nat}

theorem regular : TypeGeneration.Regular theory .safe :=
  .of_history history inactive (.of_history rfl history)

variable (path : Extension (vocabulary U) env hs Γ) (ctx : Entered .introduced U active theory .safe Γ)
include ctx

theorem no_universe_omitted : ¬ Revision.Derives theory U .safe Γ (.const recName []) y T := by
  intro typed
  have length := (regular.constant ctx (recursor_site U).seen typed).2.2.2.1
  exact Nat.zero_ne_one length

theorem no_fields {name : _root_.Lean.Name} :
    ¬ Revision.Derives theory U .safe Γ (.proj name i x) y T :=
  regular.no_projection ctx

include path

theorem levels (same : EqUpToLevels x y) (scope : y.LevelWF U)
    (typed : Revision.Derives theory U .safe Γ x x T) :
    Spelled env x y T (fun a b w => ∀ F : Host, ContextualAnswer.Selected F (Issued library)
      ⟨Ω,hs,convert a b w⟩) :=
  every path (regular.variant ctx same scope typed)

theorem operands (first : Revision.Derives theory U .safe Γ x (litE i) natE)
    (second : Revision.Derives theory U .safe Γ y (litE j) natE)
    (call : Revision.Derives theory U .safe Γ (f.appN [litE i,litE j]) z T) :
    Spelled env (f.appN [x,y]) z T (fun a b w => ∀ F : Host, ContextualAnswer.Selected F (Issued library)
      ⟨Ω,hs,convert a b w⟩) :=
  every path (regular.argument ctx first second call)

variable (inv : TypeGeneration.Inversion theory U .safe active) (F : Host)
include inv F

theorem comparison :
    (∃ a b w, Reads U active env a x ∧ Reads U active env b y ∧ Reads U active env w T ∧
      ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,convert a b w⟩) ↔
      Revision.Derives theory U .safe Γ x y T :=
  named_query (fun _ issued => regular.unique inv issued) F path ctx

theorem reject_missing_level :
    ¬ ∃ a b w, Reads U active env a (.const recName []) ∧ Reads U active env b y ∧ Reads U active env w T ∧
      ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,convert a b w⟩ :=
  fun found => no_universe_omitted ctx ((comparison path ctx inv F).mp found)

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
