module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionProofConversion

/-!
# Open questions in a library with proof-valued fields

Any introduced telescope gives the required origins for its own
local definitions. The caller therefore supplies no extra hypotheses
about how a field is evaluated at a converted type.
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

variable (book : LibraryData M old t U root) (path : Extension root env hs Γ)
    (typed : Entered .introduced U P t .safe Γ)
include book path typed

theorem contextual : Context root old t P env hs Γ := by
  induction path with
  | start empty => exact ⟨.start empty,typed,initial⟩
  | @next _ _ _ _ A _ prior word ih =>
    have before := ReadbackContexts.suffix (Δ := [.cdecl A]) typed
    exact (ih before).bind word typed
  | letE _ word given ih =>
    obtain ⟨before,term⟩ := typed.value
    have previous := ih before
    exact previous.letE word given term (conversion book term previous).left

theorem selected (proof : Revision.Derives t U .safe Γ x y A) :
    Spelled env x y A (fun l r w => ∀ F : Host N,
      ContextualAnswer.Selected F (Issued old) ⟨Ω,hs,convert l r w⟩) := by
  obtain ⟨a,b,w,first,second,domain,answer⟩ := (conversion book proof (contextual book path typed)).answer
  exact ⟨a,b,w,first,second,domain,fun F => ContextualAnswer.run M F answer⟩

theorem projection {n : Name} (field : Revision.Derives t U .safe Γ (.proj n i x) (.proj n i x) A)
    (other : Revision.Derives t U .safe Γ y y A) :
    Compared old env hs (.proj n i x) y A := by
  have ctx := contextual book path typed
  exact (computed book path (conversion book field ctx) (conversion book other ctx)).answer

end
end ProofFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
