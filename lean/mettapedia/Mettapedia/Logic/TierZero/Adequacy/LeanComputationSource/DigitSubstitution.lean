module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DigitInterpretation
import all Init.Data.Repr
import all Lean.Level

/-!
# Arithmetic values under expression substitution

A substitution of an expression may pass beneath many expression
binders. It never replaces a digit variable by a sequence of digits.
A residual term therefore remains residual. The numerical reading
commutes with every such substitution whenever the two valuations
agree on the transported residual terms.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open FamilyFormation
open FamilyFormation.WrittenOut (T)
open Articles (Terms)
open UnseenValues (expr)
open CodedDerivations (Places)
open Files (Names)
open RecursorSubstitution (Map apply)
open Arithmetic (Rest Digits digits numeral zeroTerm evenTerm oddTerm)
open DigitInterpretation (Atoms evaluate parse parse_spelled canonical)
open ParametricSource (ParameterTerms)
open SelectedSpine (TermAt)

namespace DigitSubstitution

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {σ : Map (Names N) Γ Δ}

def Preserves (σ : Map (Names N) Γ Δ) :=
  ∀ x : Var Γ digits, ∃ y : Var Δ digits, σ digits x = .var y

theorem Preserves.rename (ρ : Ren (ParameterTerms Terms (Names N)) Γ Δ) :
    Preserves (fun _ x => .var (ρ _ x)) := fun x => ⟨ρ _ x,rfl⟩

theorem prior {s t : Ty H Empty} (ne : s ≠ t) (v : Var (s::Γ) t) :
    ∃ x : Var Γ t, v = .succ x := by
  cases v with
  | zero => exact (ne rfl).elim
  | succ x => exact ⟨x,rfl⟩

theorem Preserves.open (v : TermAt N Γ) :
    Preserves (extend (S := ParameterTerms Terms (Names N)) v) := by
  intro x
  obtain ⟨y,rfl⟩ := prior (by decide +kernel) x
  exact ⟨y,rfl⟩

theorem Preserves.push (ok : Preserves σ) : Preserves (RecursorSubstitution.push σ) := by
  intro x
  obtain ⟨z,rfl⟩ := prior (by decide +kernel) x
  obtain ⟨y,eq⟩ := ok z
  exact ⟨.succ y,congrArg Elimination.under eq⟩

private theorem shape {S : Signature} {Ω : Ctx S} {s : S.Srt} (t : Term S Ω s) :
    (∃ x, t = .var x) ∨ ∃ o args, t = .op o args := by
  cases t with
  | var x => exact .inl ⟨_,rfl⟩
  | op o args => exact .inr ⟨_,_,rfl⟩

private theorem nullary {S : Signature} {Ω : Ctx S} (args : Args S [] Ω) : args = .nil := by
  cases args; rfl

private theorem unary {S : Signature} {Ω : Ctx S} {s : S.Srt}
    (args : Args S [([],s)] Ω) : ∃ t, args = .cons t .nil := by
  cases args with
  | cons a rest => cases rest; exact ⟨a,rfl⟩

theorem residual (ok : Preserves σ) (r : Atoms N Γ) :
    ∃ t : Atoms N Δ, apply σ r.term = t.term := by
  obtain ⟨term,zero,even,odd⟩ := r
  change Term (ParameterTerms Terms (Names N)) Γ digits at term
  refine ⟨⟨apply σ term,?_,?_,?_⟩,rfl⟩
  · intro eq
    rcases shape term with ⟨x,rfl⟩ | ⟨op,args,rfl⟩
    · obtain ⟨_,h⟩ := ok x; exact (by cases h.symm.trans eq)
    · obtain rfl := (Term.op.inj eq).1
      obtain rfl := nullary args
      exact zero rfl
  · intro n eq
    rcases shape term with ⟨x,rfl⟩ | ⟨op,args,rfl⟩
    · obtain ⟨_,h⟩ := ok x; exact (by cases h.symm.trans eq)
    · obtain rfl := (Term.op.inj eq).1
      obtain ⟨a,rfl⟩ := unary args
      exact even a rfl
  · intro n eq
    rcases shape term with ⟨x,rfl⟩ | ⟨op,args,rfl⟩
    · obtain ⟨_,h⟩ := ok x; exact (by cases h.symm.trans eq)
    · obtain rfl := (Term.op.inj eq).1
      obtain ⟨a,rfl⟩ := unary args
      exact odd a rfl

variable (M : Places N) (ρ : Atoms N Γ → Nat) (τ : Atoms N Δ → Nat)

theorem even (d : T (Names N) Γ digits) :
    evaluate M ρ (evenTerm d) = 2 * evaluate M ρ d := by
  rw [← DigitInterpretation.spell M d]
  exact (congrArg (Digits.value ρ) (parse_spelled M (.even (parse M d)))).trans
    (congrArg (2 * ·) (congrArg (Digits.value ρ) (parse_spelled M (parse M d))).symm)

theorem odd (d : T (Names N) Γ digits) :
    evaluate M ρ (oddTerm d) = 2 * evaluate M ρ d + 1 := by
  rw [← DigitInterpretation.spell M d]
  exact (congrArg (Digits.value ρ) (parse_spelled M (.odd (parse M d)))).trans
    (congrArg (fun n => 2 * n + 1) (congrArg (Digits.value ρ) (parse_spelled M (parse M d))).symm)

theorem transport (ok : Preserves σ)
    (same : ∀ r t, apply σ (Arithmetic.Rest.term r) = Arithmetic.Rest.term t → ρ r = τ t)
    (d : T (Names N) Γ digits) : evaluate M τ (apply σ d) = evaluate M ρ d := by
  obtain ⟨x,rfl⟩ := Arithmetic.exists_spelled noParameters M d
  induction x with
  | zero =>
    exact ((DigitInterpretation.valuation_iff M).mp Arithmetic.Written.zero τ).trans
      ((DigitInterpretation.valuation_iff M).mp Arithmetic.Written.zero ρ).symm
  | other r =>
    obtain ⟨t,eq⟩ := residual ok r
    change evaluate M τ (apply σ r.term) = evaluate M ρ r.term
    rw [eq,DigitInterpretation.atom,DigitInterpretation.atom,same r t eq]
  | even x ih =>
    change evaluate M τ (evenTerm (apply σ x.spelled)) = evaluate M ρ (evenTerm x.spelled)
    rw [even,even,ih]
  | odd x ih =>
    change evaluate M τ (oddTerm (apply σ x.spelled)) = evaluate M ρ (oddTerm x.spelled)
    rw [odd,odd,ih]

/-- Every residual value gives a model. No choice is needed for a
concrete numeral, with or without leading zeroes. -/
def number (M : Places N) (other : Nat) (d : T (Names N) Γ digits) :=
  evaluate M (fun _ => other) d

theorem stable (other : Nat) (ok : Preserves σ) (d : T (Names N) Γ digits) :
    number M other (apply σ d) = number M other d :=
  transport M _ _ ok (fun _ _ _ => rfl) d

theorem definite (other : Nat) {d : T (Names N) Γ digits} {n : Nat} (h : Arithmetic.Written d n) :
    number M other d = n := (DigitInterpretation.valuation_iff M).mp h _

theorem printed (other n : Nat) :
    number M other (numeral n : T (Names N) Γ digits) = n := canonical M _ _

end
end DigitSubstitution
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
