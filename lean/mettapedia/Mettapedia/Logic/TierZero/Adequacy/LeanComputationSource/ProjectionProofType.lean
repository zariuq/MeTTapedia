module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OpenContributions

/-!
# Proof-valued projections through conversion

If a field is known to be a proposition before a type conversion,
proof irrelevance can still compare any two inhabitants at the new
type. The comparison moves back along the conversion and then forward.
This needs no inference of a principal type for either endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr convert zeroAt)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open LogicRange (Judged)
open DeclarationOrder (Library)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Spelled)
open ContextualAssumptions (letFacts)
open SelectedSpine (TermAt Host)
open _root_.Lean (Name)

namespace ProofFields

noncomputable section

def Other (x : Expr) := (∀ i, x ≠ .bvar i) ∧ (∀ n i a, x ≠ .proj n i a)

/-- Keep track of a variable because substitution can turn it into
a projection. Other outer constructors retain their head. -/
inductive Origin {N : Type} (old : Library N) {Ω : List (Ty H Empty)} (env : Scope (Names N) Ω)
    (hs : Facts Judged (Names N) Ω) (Γ : List LocalDecl) : Expr → Expr → Prop where
  | variableAt {i A} : LocalTyLookup Γ i A → Origin old env hs Γ (.bvar i) A
  | projection {n i x A} : Compared old env hs A A (.sort .zero) → Origin old env hs Γ (.proj n i x) A
  | other {x A} : Other x → Origin old env hs Γ x A
  | cast {x A B u} : Origin old env hs Γ x A → Compared old env hs A B (.sort u) → Origin old env hs Γ x B

variable {N : Type} {Ω : List (Ty H Empty)} {old : Library N}
    {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {next : Facts Judged (Names N) (expr :: Ω)} {Γ : List LocalDecl}
    {x y z A B C v : Expr} {d : LocalDecl} {u : VLevel}

theorem Origin.irrelevant {n : Name} {i : Nat}
    (marked : Origin old env hs Γ (.proj n i x) A)
    (zero : env.universeAt .zero = zeroAt noSorts)
    (left : Compared old env hs y y A) (right : Compared old env hs z z A) :
    Compared old env hs y z A := by
  generalize eq : Expr.proj n i x = e at marked
  induction marked with
  | variableAt => cases eq
  | other absent => exact (absent.2 _ _ _ eq.symm).elim
  | projection proof => exact Compared.proofIrrel zero proof left right
  | cast _ changed ih =>
    have reverse := MixedTransport.symmetric changed
    exact changed.change (ih (reverse.change left) (reverse.change right) eq)

theorem Other.lift (shape : Other x) : Other x.lift := by
  cases x with
  | bvar => exact (shape.1 _ rfl).elim
  | proj => exact (shape.2 _ _ _ rfl).elim
  | _ => exact ⟨by nofun,by nofun⟩

theorem Other.inst (shape : Other x) (v : Expr) : Other (x.inst v) := by
  cases x with
  | bvar => exact (shape.1 _ rfl).elim
  | proj => exact (shape.2 _ _ _ rfl).elim
  | _ => exact ⟨by nofun,by nofun⟩

theorem Origin.weaken (marked : Origin old env hs Γ x A)
    (keep : FamilyFormation.below expr hs ⊆ next) (d : LocalDecl) :
    Origin old env.push next (d :: Γ) x.lift A.lift := by
  induction marked with
  | variableAt position =>
    rw [Expr.lift,Expr.lift_bvar]
    exact .variableAt (.succ position)
  | projection proof => exact .projection (MixedTransport.insert proof keep)
  | other shape => exact .other shape.lift
  | cast _ changed ih => exact .cast ih (MixedTransport.insert changed keep)

def Values (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) :=
  ∀ i x A, LocalValLookup Γ i x A → Origin old env hs Γ x A

theorem initial : Values old env hs [] := by intro _ _ _ bad; cases bad

theorem Values.extend (known : Values old env hs Γ)
    (keep : FamilyFormation.below expr hs ⊆ next) (d : LocalDecl)
    (value : ∀ A v, d = .ldecl A v → Origin old env hs Γ v A) :
    Values old env.push next (d :: Γ) := by
  intro i x A found
  cases found with
  | zero => exact (value _ _ rfl).weaken keep _
  | succ prior => exact (known _ _ _ prior).weaken keep _

end
end ProofFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
