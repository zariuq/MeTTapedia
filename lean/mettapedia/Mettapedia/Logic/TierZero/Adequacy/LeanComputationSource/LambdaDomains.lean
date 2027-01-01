module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingPrincipal

/-!
# Checking a lambda against a supplied dependent product

The type expected by the caller is formed. A lambda's own annotation
is still an input. An exact match licenses reuse of formation. Any
other comparison that assumes two types as inputs must obtain the
missing formation first.

The generated type of the lambda can differ from the expected product
by a path through several universes. Only splitting such products
is required for the converse. No choice of a principal body type or
of a common universe along the path is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (DefinitionSafety Name)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A B C x y : Expr} {P : Name → Prop}

local notation "J" => Revision.Derives t U s

theorem Path.formation (p : Path t U s Γ A B) (left : RevisionProducts.Formed t s U Γ A) :
    RevisionProducts.Formed t s U Γ B := by
  cases p with
  | same => exact left
  | next _ step => exact ⟨_,step.symm.trans step⟩

section
variable (closed : EnvClosed t.visible t.equations)
include closed

theorem Path.in_body (p : Path t U s Γ A B)
    (body : J (.cdecl A :: Γ) x y C) : J (.cdecl B :: Γ) x y C := by
  induction p with
  | same => exact body
  | next _ step prior => exact RevisionProducts.change closed step prior

theorem Path.change_domain (p : Path t U s Γ A B)
    (tail : RevisionProducts.Formed t s U (.cdecl A :: Γ) C) :
    Path t U s Γ (.forallE A C) (.forallE B C) := by
  obtain ⟨_,typed⟩ := tail
  induction p with
  | same => exact .same
  | next before step prior =>
    exact .next prior (.forallEDF step (before.in_body closed typed))

/-- The expected domain stays on the left. The term on the right
uses the annotation written in the input. -/
theorem Path.annotate (p : Path t U s Γ A B) (dom : RevisionProducts.Formed t s U Γ A)
    (tail : RevisionProducts.Formed t s U (.cdecl A :: Γ) C) (body : J (.cdecl A :: Γ) x x C) :
    J Γ (.lam A x) (.lam B x) (.forallE A C) := by
  induction p with
  | same =>
    obtain ⟨_,formed⟩ := dom
    exact .lamDF formed body
  | next before step prior =>
    exact prior.trans ((before.change_domain closed tail).symm.cast
      (.lamDF step (before.in_body closed body)))

end

theorem Generation.lambda_iff (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
    (products : Splits t U s Γ) (expected : RevisionProducts.Formed t s U Γ (.forallE A C)) :
    J Γ (.lam B x) (.lam B x) (.forallE A C) ↔
      Path t U s Γ A B ∧ J (.cdecl A :: Γ) x x C := by
  constructor
  · intro h
    obtain ⟨_,shape,conversion⟩ := (ok.recover ctx h).1
    cases shape with
    | lambda _ body =>
      obtain ⟨change,tail⟩ := products conversion
      exact ⟨change.symm,change.in_body ok.closed (tail.cast body)⟩
  · rintro ⟨p,body⟩
    obtain ⟨dom,tail⟩ := TypeFormation.product ok.closed ok.types
      (TypeFormation.entered ok.closed ok.types ctx) expected
    have row := p.annotate ok.closed dom tail body
    exact row.symm.trans row

/-- This covers an omitted proof, an implied type, and any other
shortcut that is sound on two formed inputs. On success, formation
of the written domain is the exact remaining obligation. -/
theorem answered_domain (expected : RevisionProducts.Formed t s U Γ A)
    {compare : Expr → Expr → Prop}
    (law : ∀ ⦃a b⦄, RevisionProducts.Formed t s U Γ a → RevisionProducts.Formed t s U Γ b → compare a b → Path t U s Γ a b)
    (yes : compare A B) : Path t U s Γ A B ↔ RevisionProducts.Formed t s U Γ B :=
  ⟨fun path => path.formation expected,fun typed => law expected typed yes⟩

namespace Domains

abbrev Pair := Expr × Expr

/-- Pairs list the expected domain first. Only expected domains
are entered into the environment while visiting the body. -/
def visit (test : List LocalDecl → Expr → Expr → Prop) :
    List LocalDecl → List Pair → Prop
  | _, [] => True
  | Δ, (a,b) :: more => test Δ a b ∧ visit test (.cdecl a :: Δ) more

def inside (Γ : List LocalDecl) (pairs : List Pair) :=
  pairs.foldl (fun Δ p => .cdecl p.1 :: Δ) Γ

/-- A whole block of lambdas has exactly the obligations exposed
by walking the supplied type. A header may be dependent on any
earlier variable. -/
theorem telescope (ok : Generation t s)
    (products : ∀ ⦃Δ⦄, Entered .introduced U P t s Δ → Splits t U s Δ)
    (ctx : Entered .introduced U P t s Γ) (pairs : List Pair)
    (expected : RevisionProducts.Formed t s U Γ (.forallTel (pairs.map Prod.fst) C)) :
    J Γ (.lamTel (pairs.map Prod.snd) x) (.lamTel (pairs.map Prod.snd) x)
        (.forallTel (pairs.map Prod.fst) C) ↔
      visit (Path t U s) Γ pairs ∧ J (inside Γ pairs) x x C := by
  induction pairs generalizing Γ with
  | nil => simp [visit,inside]
  | cons pair pairs ih =>
    obtain ⟨a,b⟩ := pair
    simp only [List.map_cons,Expr.forallTel_cons,Expr.lamTel_cons,visit] at expected ⊢
    obtain ⟨⟨_,dom⟩,tail⟩ := TypeFormation.product ok.closed ok.types
      (TypeFormation.entered ok.closed ok.types ctx) expected
    exact (ok.lambda_iff ctx (products ctx) expected).trans
      ((and_congr_right (fun _ => ih (.formed ctx dom) tail)).trans and_assoc.symm)

end Domains

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration
