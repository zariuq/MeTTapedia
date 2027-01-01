module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LambdaDomainReuse
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAcceptance

/-!
# Domain checks at a declaration in a mixed article

A definition or opaque value requires a type, a theorem a proposition.
In either case expansion of the typing question leaves all earlier and
later questions in their original theories. The body is tested under
the domains of the statement. A domain comparison that found no answer
does not satisfy the hypotheses for replacing the question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open Articles (Policy publishing)
open OriginalArticle (Steps)
open MixedArticleAgreement (Action publications)
open Execution (Checks)
open SelectedSpine (Host)
open TypeGeneration (Generation Splits)
open ReadbackTerms (Entered)
open PublicArticle (Tests Satisfied)

namespace TypeGeneration.Domains

/-- Only the question asked about the statement differs between
a theorem and a safe definition or opaque declaration. -/
def statement (proof : Bool) (U : Nat) (T : Expr) : PublicArticle.Test :=
  if proof then .term (.typing U T (.sort .zero)) else .term (.formation U T)

def questions (t : Theory) (proof : Bool) (U : Nat) (pairs : List Pair) (x C : Expr) : Tests :=
  let ty := Expr.forallTel (pairs.map Prod.fst) C
  [(t,statement proof U ty),(t,.term (.typing U (.lamTel (pairs.map Prod.snd) x) ty))]

theorem ordinary (t : Theory) (policy : AxiomPolicy) (name : Name) (U : Nat)
    (pairs : List Pair) (x C : Expr) :
    let ty := Expr.forallTel (pairs.map Prod.fst) C
    let body := Expr.lamTel (pairs.map Prod.snd) x
    let tests := fun info => (PublicArticle.ordinary policy (.constant info)).map (t,·)
    tests (.defnInfo name U ty body .safe) = questions t false U pairs x C ∧
    tests (.opaqueInfo name U ty body false) = questions t false U pairs x C ∧
    tests (.thmInfo name U ty body) = questions t true U pairs x C :=
  ⟨rfl,rfl,rfl⟩

variable {t : Theory} {U : Nat} {P : Name → Prop} {hit agree : Test}
    {proof : Bool} {x C : Expr} {pairs : List Pair}

def remaining (t : Theory) (proof : Bool) (U : Nat) (hit : Test)
    (pairs : List Pair) (x C : Expr) :=
  (statement proof U (Expr.forallTel (pairs.map Prod.fst) C)).holds t ∧
  visit (fun Δ a b => ¬ hit Δ a b → RevisionProducts.Formed t .safe U Δ b) [] pairs ∧
  Revision.Derives t U .safe (inside [] pairs) x x C

variable (ok : Generation t .safe)
    (products : ∀ ⦃Δ⦄, Entered .introduced U P t .safe Δ → Splits t U .safe Δ)
    (strong : Borrows t U .safe hit) (weak : OnTypes t U .safe agree)
    (responses : visit (fun Δ a b => hit Δ a b ∨ agree Δ a b) [] pairs)
include ok products strong weak responses

theorem expand :
    Satisfied (questions t proof U pairs x C) ↔ remaining t proof U hit pairs x C := by
  dsimp only [questions]
  rw [Satisfied,List.forall_mem_cons,List.forall_mem_singleton,remaining]
  apply and_congr_right
  intro first
  have ty : RevisionProducts.Formed t .safe U [] (Expr.forallTel (pairs.map Prod.fst) C) := by
    cases proof
    · exact first
    · exact ⟨.zero,first⟩
  exact obligations ok products .initial pairs ty strong weak responses

/-- The transformation preserves both acceptance and exclusion at the
chosen declaration for every host of the selected calculus. -/
theorem in_file {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N}
    {refer : N → Name} {α : AxiomPolicy} {p : Policy} {ss : Steps N p}
    {xs : List Action} {before after : Tests}
    (pinned : α.allowUnsafe = false)
    (file : PublicArticle.File M f refer α p [] .empty ss xs
      (before ++ questions t proof U pairs x C ++ after))
    (free : RawPublications.Fits .empty xs)
    (projections : ProjectionUniverses.checked .empty (publications xs) = true)
    (host : Host N) :
    Checks host p [] ss ↔ (publishing N p).Scoped [] ss ∧
      (Satisfied before ∧ remaining t proof U hit pairs x C) ∧ Satisfied after := by
  rw [file.selected pinned free projections host]
  apply and_congr_right
  intro _
  rw [← expand ok products strong weak responses]
  simp only [Satisfied,List.forall_mem_append]

end TypeGeneration.Domains

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
