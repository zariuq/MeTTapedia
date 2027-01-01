module

public import Mettapedia.GSLT.Compilation.OpenSortChecking

/-! # Replacing individual clause calls with a checked decision

A partial checker can answer true or false, or defer. Reductions of the
remaining clauses use the same body and substitution. Correctness of each
decided ground call suffices for equality of the entire positive program's
derived answers, including recursive clients of the optimized predicate.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.CertifiedCallChecking

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (inst)
open RuleSyntax.ComputedConditions (Relations)
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation

abbrev Checker := Nat → Expr → Expr → Option Bool

def Correct (R : Relations) (program : List Clause) (check : Checker) :=
  ∀ r x y b, check r x y = some b → (b = true ↔ Derives R program r x y)

def withChecksAt (R : Relations) (program : List Clause) (check : Checker) :
    Nat → Nat → Expr → Expr → Prop
  | 0, r, x, y => check r x y = some true
  | n+1, r, x, y =>
    match check r x y with
    | some b => b = true
    | none => ∃ c ∈ program, c.relation = r ∧ ∃ θ,
        inst θ c.input = x ∧ inst θ c.output = y ∧ ∀ g ∈ c.body, goalHolds R (withChecksAt R program check n) θ g

theorem sound {R program check} (certified : Correct R program check) (n r x y)
    (accepted : withChecksAt R program check n r x y) : Derives R program r x y := by
  induction n generalizing r x y with
  | zero => exact (certified _ _ _ true accepted).mp rfl
  | succ n ih =>
    cases h : check r x y with
    | some b => exact (certified _ _ _ _ h).mp (by simpa [withChecksAt,h] using accepted)
    | none =>
      simp only [withChecksAt,h] at accepted
      obtain ⟨c, member, rfl, θ, rfl, rfl, goals⟩ := accepted
      exact derives_of_clause member θ (fun g inside => goalHolds_mono ih (goals g inside))

theorem complete {R program check} (certified : Correct R program check) (n r x y)
    (derived : DerivesAt R program n r x y) : withChecksAt R program check n r x y := by
  induction n generalizing r x y with
  | zero => exact derived.elim
  | succ n ih =>
    cases h : check r x y with
    | some b =>
      simp only [withChecksAt,h]
      exact (certified _ _ _ _ h).mpr ⟨_,derived⟩
    | none =>
      simp only [withChecksAt,h]
      obtain ⟨c, member, rfl, θ, rfl, rfl, goals⟩ := derived
      exact ⟨c,member,rfl,θ,rfl,rfl,fun g inside => goalHolds_mono ih (goals g inside)⟩

theorem answers_iff {R program check} (certified : Correct R program check) (r x y) :
    (∃ n, withChecksAt R program check n r x y) ↔ Derives R program r x y :=
  ⟨fun ⟨n,proof⟩ => sound certified n r x y proof, fun ⟨n,proof⟩ => ⟨n,complete certified n r x y proof⟩⟩

open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.Uniform.TypingClauses
open RootRewritesOnTheStep (encode)

structure SortCall where
  bound : List TypeExpr
  term : Pattern
  expected : TypeExpr

def SortCall.input (c : SortCall) : Expr :=
  .app (contextRow c.bound) (.app (encode c.term) (typeRow c.expected))

/-- A decoder or the caller can propose the structured query. Matching its
encoding to the actual call keeps a mistaken or partial proposal harmless. -/
def openChecker (L : LanguageDef.Source) (propose : Expr → Option SortCall) : Checker :=
  fun r x y => do
    guard (r == typedRelation && y == .sym 0)
    let c ← propose x
    guard (c.input == x && isObjectPattern c.term && c.term.hasCanonicalBinderMetadata)
    return OpenSortChecking.accepts L c.bound c.term c.expected

theorem openChecker_correct {L R program} (compiled : TypedProgram L R program)
    (propose : Expr → Option SortCall) : Correct R program (openChecker L propose) := by
  intro r x y b response
  by_cases head : r = typedRelation ∧ y = .sym 0
  · obtain ⟨rfl,rfl⟩ := head
    cases guessed : propose x with
    | none => simp [openChecker, guessed] at response
    | some c =>
      by_cases usable : (c.input = x ∧ isObjectPattern c.term = true) ∧ c.term.hasCanonicalBinderMetadata = true
      · obtain ⟨⟨rfl, object⟩, canonical⟩ := usable
        simp [openChecker, guessed, object, canonical] at response
        rw [←response]
        simpa [SortCall.input, Pattern.eraseBinderMetadata_eq_self_of_canonical canonical] using
          OpenSortChecking.open_iff_compiled compiled c.bound c.term c.expected object
      · simp [openChecker, guessed, usable] at response
  · have rejected : (r == typedRelation && y == Expr.sym 0) = false := by
      apply Bool.eq_false_of_not_eq_true
      simpa using head
    simp [openChecker, rejected] at response

theorem openCheck_all_answers {L R program} (compiled : TypedProgram L R program)
    (propose : Expr → Option SortCall) (r x y) :
    (∃ depth, withChecksAt R program (openChecker L propose) depth r x y) ↔ Derives R program r x y :=
  answers_iff (openChecker_correct compiled propose) r x y

end Mettapedia.GSLT.Compilation.CertifiedCallChecking
