module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionProofRecords

/-!
# Local contexts for proof-valued projections

Only actual local definitions can supply a value. A context records
their origins together with the original declaration telescope and
the introduction of each local in the reference theory.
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

open Revision (Theory)
open ReadbackTerms (Entered)
open ProjectionLibrary (Tested)
open RecordEta (typeOf)
open ConversionLibrary (Entries)

variable {N : Type} {Ω : List (Ty H Empty)} {old : Library N}
    {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {next : Facts Judged (Names N) (expr :: Ω)} {Γ : List LocalDecl}
    {x y z A B C v : Expr} {d : LocalDecl} {u : VLevel}
variable {M : Places N} {U : Nat} {t : Theory} {root : Scope (Names N) (params U)}
    {P : Name → Prop} {owner ctor : Name} {ls : List VLevel}
    {ps is : List Expr} {i : Nat}

structure Context (root : Scope (Names N) (params U)) (old : Library N)
    (t : Theory) (P : Name → Prop) (env : Scope (Names N) Ω)
    (hs : Facts Judged (Names N) Ω) (Γ : List LocalDecl) : Prop where
  path : Extension root env hs Γ
  typed : Entered .introduced U P t .safe Γ
  values : Values old env hs Γ

variable (ctx : Context root old t P env hs Γ)
include ctx

theorem Context.bind {a : TermAt N Ω} (word : env.write A = some a)
    (typed : Entered .introduced U P t .safe (.cdecl A :: Γ)) :
    Context root old t P env.push (inside hs a) (.cdecl A :: Γ) :=
  ⟨ctx.path.next word,typed,ctx.values.extend (fun _ m => .tail _ m) _ (by nofun)⟩

theorem Context.letE {a w : TermAt N Ω} (typeAt : env.write A = some a) (read : env.write v = some w)
    (value : Revision.Derives t U .safe Γ v v A) (tag : Origin old env hs Γ v A) :
    Context root old t P env.push (letFacts hs a w) (.ldecl A v :: Γ) :=
  ⟨ctx.path.letE typeAt read,.defined ctx.typed value,
    ctx.values.extend (fun _ m => .tail _ (.tail _ m)) _ (by intro _ _ eq; cases eq; exact tag)⟩

theorem Context.generic {a : TermAt N Ω} (word : env.write A = some a)
    (typed : Revision.Derives t U .safe Γ x x A) :
    Context root old t P env.push.push (inside (inside hs a) (under a)) (GenericPair.context Γ A) := by
  have first := ctx.bind word (.inhabited ctx.typed typed)
  exact first.bind (ArithmeticContext.lift word) (.inhabited first.typed (.bvar .zeroC))

omit ctx

theorem ComparedAt.reverse (proof : ComparedAt old env hs Γ x y A) : ComparedAt old env hs Γ y x A :=
  ⟨MixedTransport.symmetric proof.answer,proof.right,proof.left⟩

theorem ComparedAt.chain (left : ComparedAt old env hs Γ x y A) (right : ComparedAt old env hs Γ y z A) :
    ComparedAt old env hs Γ x z A :=
  ⟨MixedTransport.transitive left.answer right.answer,left.left,right.right⟩

theorem ComparedAt.change (types : ComparedAt old env hs Γ A B (.sort u))
    (terms : ComparedAt old env hs Γ x y A) : ComparedAt old env hs Γ x y B :=
  ⟨types.answer.change terms.answer,terms.left.cast types.answer,terms.right.cast types.answer⟩

end
end ProofFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
