module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConditionalResults
public import Mettapedia.Machines.DecisionInsertion

/-!
# Interleaving proof checks and independent witness comparisons

The question is whether this witness has this type. A positive
answer gives a typing up to conversion. A mismatch compares its
necessary type to the request. A disproof instead supplies a term
that would turn any proof of the claim into a proof of False.

Inserting a mismatch search preserves earlier verdicts even when
the hypotheses are inconsistent. Permuting all answers, including
disproofs, requires consistency. The two conditions differ already
in a context of one variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.WitnessVerdicts

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (DefinitionSafety Name)
open ReadbackTerms (Entered)
open TypeGeneration
open Mettapedia.Machines.DecisionOrder
open Rounds (Query schedule)

inductive Finding (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (v A : Expr) where
  | typed (B : Expr) (proof : Revision.Derives t U s Γ v v B) (change : Path t U s Γ B A)
  | mismatch (B : Expr) (primary : Principal t U s Γ v B) (apart : ¬ Path t U s Γ B A)
  | disproof (f : Expr) (term : Revision.Derives t U s Γ f f (.forallE A falseExpr))

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {v A B : Expr} {P : Name → Prop}

local notation "J" => Revision.Derives t U s

def Finding.accepted : Finding t U s Γ v A → Bool
  | .typed .. => true
  | _ => false

def Finding.comparison : Finding t U s Γ v A → Bool
  | .mismatch .. => true
  | _ => false

theorem Finding.accepts (a : Finding t U s Γ v A) (yes : a.accepted) : J Γ v v A := by
  cases a with
  | typed B proof change => exact change.cast proof
  | mismatch | disproof => contradiction

theorem Finding.incompatible (a : Finding t U s Γ v A) (compared : a.comparison) :
    ¬ J Γ v v A := by
  cases a with
  | mismatch B primary apart => exact fun valid => apart (primary valid)
  | typed | disproof => contradiction

def compare (ok : Generation t s) (inv : Inversion t U s P)
    (ctx : Entered .introduced U P t s Γ) (read : Required t U s Γ v B)
    (different : ¬ Path t U s Γ B A) : Finding t U s Γ v A :=
  .mismatch B (read.principal ok inv ctx) different

def Consistent (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :=
  ¬ ∃ term, Revision.Derives t U s Γ term term falseExpr

theorem Finding.classify (free : Consistent t U s Γ) (a : Finding t U s Γ v A) :
    a.accepted ↔ J Γ v v A := by
  refine ⟨a.accepts,?_⟩
  intro valid
  cases a with
  | typed => rfl
  | mismatch _ primary apart => exact (apart (primary valid)).elim
  | disproof f term => exact (free ⟨.app f v, .appDF term valid⟩).elim

theorem absurd_type (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :
    Revision.Derives t U s Γ falseExpr falseExpr (.sort .zero) :=
  .defeqDF (.sortDF (l := .imax (.succ .zero) .zero) (l' := .zero)
    (by simp [Lean4Lean.VLevel.WF]) trivial Lean4Lean.VLevel.imax_zero)
    (.forallEDF (.sortDF trivial trivial rfl) (.bvar .zeroC))

def identity (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (x : Expr) :
    Finding t U s Γ x falseExpr :=
  .disproof (.lam falseExpr (.bvar 0)) (.lamDF (absurd_type t U s Γ) (.bvar .zeroC))

/-- The converse uses the identity on the impredicative empty type. -/
theorem agreement_iff :
    (∀ x T, ∀ a b : Finding t U s Γ x T, a.accepted = b.accepted) ↔ Consistent t U s Γ := by
  constructor
  · rintro all ⟨x,yes⟩
    exact Bool.false_ne_true (all x falseExpr (.typed falseExpr yes .same) (identity ..)).symm
  · intro ok x T a b
    exact Bool.eq_iff_iff.mpr ((a.classify ok).trans (b.classify ok).symm)

variable (poll : Query → Option (Finding t U s Γ v A))

/-- The new attempts only search for a witness mismatch. Existing
searches keep their relative order. This step requires neither
consistency nor normalization. -/
theorem insert_comparisons (start finish : List Query) (first last : Nat)
    (kind : ∀ ⦃n a⦄, poll (.witness n) = some a → a.comparison) :
    preserves (schedule false start finish first last) (schedule true start finish first last)
      poll Finding.accepted := by
  apply Rounds.with_witnesses
  intro n _ q a b _ extra
  have wrong := b.incompatible (kind extra)
  have no (x : Finding t U s Γ v A) : x.accepted = false :=
    Bool.eq_false_iff.mpr fun h => wrong (x.accepts h)
  exact (no a).trans (no b).symm

/-- A negative verdict and an unanswered question are different
even when every successful answer has the same polarity. -/
theorem rejected_iff (ok : Consistent t U s Γ) (order : List Query) :
    (order.findSome? poll).map Finding.accepted = some false ↔
      (∃ q ∈ order, (poll q).isSome) ∧ ¬ J Γ v v A := by
  rw [← List.findSome?_isSome_iff]
  cases order.findSome? poll with
  | none => simp
  | some a => simp [← a.classify ok]

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.WitnessVerdicts
