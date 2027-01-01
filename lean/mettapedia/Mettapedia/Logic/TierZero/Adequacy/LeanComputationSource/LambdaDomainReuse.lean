module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LambdaDomains
public import Mettapedia.Languages.Lean.Spec.SortedUniverses

/-!
# Where an annotation can borrow its domain

An exact lookup and a comparison on typed expressions have different
contracts. A row of positive responses does not by itself distinguish
the two. For a dependent telescope, this file identifies exactly the
remaining formation questions after such a row of responses.

The key used here reads the levels mentioned in the text and the
values of the live variables, in order. Even the source expressions
and the unused slots of their environments can differ.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (DefinitionSafety Name)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A B C x : Expr} {P : Name → Prop}

abbrev Test := List LocalDecl → Expr → Expr → Prop

/-- A positive comparison is authoritative in the presence of
two independent formation judgments. -/
def OnTypes (t : Theory) (U : Nat) (s : DefinitionSafety) (agree : Test) :=
  ∀ ⦃Δ a b⦄, RevisionProducts.Formed t s U Δ a → RevisionProducts.Formed t s U Δ b →
    agree Δ a b → Path t U s Δ a b

/-- The expected domain is known to be a type. The observation
justifies the change of domain without inspecting the annotation. -/
def Borrows (t : Theory) (U : Nat) (s : DefinitionSafety) (hit : Test) :=
  ∀ ⦃Δ a b⦄, RevisionProducts.Formed t s U Δ a → hit Δ a b → Path t U s Δ a b

variable {hit agree : Test}

theorem literal (key : ∀ ⦃Δ a b⦄, hit Δ a b → a = b) : Borrows t U s hit := by
  intro Δ a b _ h
  rw [key h]
  exact .same

theorem on_response (strong : Borrows t U s hit) (weak : OnTypes t U s agree)
    (dom : RevisionProducts.Formed t s U Γ A) (answer : hit Γ A B ∨ agree Γ A B) :
    Path t U s Γ A B ↔ (¬ hit Γ A B → RevisionProducts.Formed t s U Γ B) := by
  refine ⟨fun path _ => path.formation dom,?_⟩
  intro check
  by_cases used : hit Γ A B
  · exact strong dom used
  · exact weak dom (check used) (answer.resolve_left used)

/-- A missing comparison leaves the question open. With a positive
response at every position the remaining tests are necessary as
well as sufficient. -/
theorem obligations (ok : Generation t s)
    (products : ∀ ⦃Δ⦄, Entered .introduced U P t s Δ → Splits t U s Δ)
    (ctx : Entered .introduced U P t s Γ) (pairs : List Pair)
    (expected : RevisionProducts.Formed t s U Γ (.forallTel (pairs.map Prod.fst) C))
    (strong : Borrows t U s hit) (weak : OnTypes t U s agree)
    (answers : visit (fun Δ a b => hit Δ a b ∨ agree Δ a b) Γ pairs) :
    Revision.Derives t U s Γ (.lamTel (pairs.map Prod.snd) x) (.lamTel (pairs.map Prod.snd) x)
        (.forallTel (pairs.map Prod.fst) C) ↔
      visit (fun Δ a b => ¬ hit Δ a b → RevisionProducts.Formed t s U Δ b) Γ pairs ∧
        Revision.Derives t U s (inside Γ pairs) x x C := by
  rw [telescope ok products ctx pairs expected]
  apply and_congr_left
  intro body
  clear body
  induction pairs generalizing Γ with
  | nil => exact Iff.rfl
  | cons pair pairs ih =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨⟨l,dom⟩,tail⟩ := TypeFormation.product ok.closed ok.types
      (TypeFormation.entered ok.closed ok.types ctx) expected
    exact and_congr (on_response strong weak ⟨l,dom⟩ answers.1)
      (ih (.formed ctx dom) tail answers.2)

open Closures Closures.Sorted NatWeakHead
open Lean4Lean (VLevel)

/-- With a common representative, matching every relevant level
and every captured value is exactly matching the substituted domains.
No injectivity of the underlying storage addresses is required. -/
theorem key_iff {e f : Expr} {V : Type} (same : code e = code f)
    (l r : VLevel → VLevel) (read : V → Expr) (left right : Nat → V) :
    esubst (read ∘ left) (LevelImages.decorate l e) =
      esubst (read ∘ right) (LevelImages.decorate r f) ↔
    (∀ u ∈ LevelImages.roots e, l u = r u) ∧
      (∀ i ∈ ascending e, read (left i) = read (right (transfer e f i))) := by
  have law := exact_reuse same l r read left right Subst.id Subst.id
  rwa [read_text same,read_text (e := f) rfl] at law

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains
