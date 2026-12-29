module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueSubstitution
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Comparing expressions with intermediate numerals read by value

Source premises under a binder may contain digits that no expression
prints. A path records how each declaration is read, and a distinct
directory identifies the variables and names. When the original
question uses printed expressions, the answer interprets precisely
those expressions even if intermediate terms have other spellings.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

namespace ValueWords

noncomputable section

variable {N : Type} {M : Places N} {U other : Nat} {P : Name → Prop}

inductive Route (M : Places N) (other U : Nat) (P : Name → Prop) (root : Scope (Names N) (params U)) :
    {Ω : List (Ty H Empty)} → Scope (Names N) Ω → Facts Judged (Names N) Ω → List LocalDecl → Prop where
  | start : Encoding root → (∀ i, root.localAt i = none) → Route M other U P root root (context N U) []
  | next {Ω} {env : Scope (Names N) Ω} {hs Γ a A} :
      Route M other U P root env hs Γ → Word M other U P env a A →
      Route M other U P root env.push (inside hs a) (.cdecl A :: Γ)
  | assign {Ω} {env : Scope (Names N) Ω} {hs Γ a A v} :
      Route M other U P root env hs Γ → Word M other U P env a A →
      Route M other U P root env.push (inside hs a) (.ldecl A v :: Γ)
  | guarded {Ω} {env : Scope (Names N) Ω} {hs Γ a A v x y w} :
      Route M other U P root env hs Γ → Word M other U P env a A →
      Route M other U P root env.push (convert x y w :: inside hs a) (.ldecl A v :: Γ)
  | guardedBinder {Ω} {env : Scope (Names N) Ω} {hs Γ a A x y w} :
      Route M other U P root env hs Γ → Word M other U P env a A →
      Route M other U P root env.push (convert x y w :: inside hs a) (.cdecl A :: Γ)
  | letE {Ω} {env : Scope (Names N) Ω} {hs Γ a b A x} :
      Route M other U P root env hs Γ → Word M other U P env a A → Word M other U P env b x →
      Route M other U P root env.push (letFacts hs a b) (.ldecl A x :: Γ)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {Γ : List LocalDecl}
    {root : Scope (Names N) (params U)} {hs : Facts Judged (Names N) Ω}
    {x y A : Expr} {a b w : TermAt N Ω}

theorem Route.codec (path : Route M other U P root env hs Γ) : Encoding env := by
  induction path with
  | start ok _ => exact ok
  | next _ _ ih | assign _ _ ih | guarded _ _ ih | guardedBinder _ _ ih | letE _ _ _ ih => exact ih.push

theorem Route.slots (path : Route M other U P root env hs Γ) : Slots env := by
  induction path with
  | start _ empty => intro i w seen; rw [empty] at seen; cases seen
  | next _ _ ih | assign _ _ ih | guarded _ _ ih | guardedBinder _ _ ih | letE _ _ _ ih => exact ih.bind

def reader (M : Places N) (other U : Nat) (P : Name → Prop) : ReadbackScope.Reader N U P where
  term := Word M other U P
  path := fun root env hs Γ => Route M other U P root env hs Γ
  accepts := fun path slots => canonical M other slots path.codec
  unique := Word.unique
  index := by
    intro Ω env a i slots seen
    cases seen with
    | slot => exact ⟨_,rfl⟩
  fresh _ := .slot rfl
  sort := Word.sortLevel
  atSort := by
    intro Ω env l A slots seen
    cases seen with
    | sortLevel wf eq => exact ⟨_,rfl,wf,eq⟩
  app := Word.app
  lam := Word.abstraction
  product := Word.product
  atProduct := by
    intro Ω env a c A slots seen
    cases seen with
    | product left right => exact ⟨_,_,rfl,left,right⟩
  shared := Word.shared
  lift := Word.lift
  plug := Word.plug
  next := Route.next
  letE := Route.letE

theorem Route.state (path : Route M other U P root env hs Γ)
    (levels : root.universeAt = LevelFacts.read M U) (separate : Separates U P P root root) :
    ReadbackScope.State M U P env hs Γ (reader M other U P) := by
  induction path with
  | start => exact .start levels separate
  | next _ ty ih => exact ih.bind ty
  | assign _ ty ih => exact ih.assign ty _
  | guarded _ ty ih => exact (ih.assign ty _).guard _ _ _
  | guardedBinder _ ty ih => exact (ih.bind ty).guard _ _ _
  | letE _ ty val ih => exact ih.letE ty val

theorem route_of_extension (M : Places N) (other : Nat) (code : Encoding root) (path : Extension root env hs Γ)
    (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d) (names : Spec.ContextNamesIn P Γ) :
    Route M other U P root env hs Γ := by
  induction path with
  | start empty => exact .start code empty
  | next _ ty ih =>
    have prior := ih (fun d h => scope d (.tail _ h)) names.1
    exact prior.next (canonical M other prior.slots prior.codec ⟨scope _ List.mem_cons_self,names.2,ty⟩)
  | letE _ ty val ih =>
    have prior := ih (fun d h => scope d (.tail _ h)) names.1
    have here := scope _ List.mem_cons_self
    exact prior.letE (canonical M other prior.slots prior.codec ⟨here.1,names.2.1,ty⟩)
      (canonical M other prior.slots prior.codec ⟨here.2,names.2.2,val⟩)

abbrev reading (R : Book N U) (other : Nat) := reader R.places other U R.names

variable {R : Book N U} {C : GuardedPremises.Interpretation (Names N)}
    (entries : ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root)
    (records : ProjectionLibrary.Covers R.places R.old R.theory U R.safety R.root)
    (registered : R.Steps C CoreReadback.primitives (reading R other))
    (levels : R.root.universeAt = LevelFacts.read R.places U)
    (separate : Separates U R.names R.names R.root R.root)
    (code : Encoding R.root) (path : Extension R.root env hs Γ)
    (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d) (names : Spec.ContextNamesIn R.names Γ)
    (entered : ReadbackTerms.Entered R.rule U R.names R.theory R.safety Γ)

include registered levels separate code path scope names entered in
theorem recover (seen : From (Issued R.old) ⟨Ω,hs,convert a b w⟩) :
    ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w (reading R other) := by
  have route := route_of_extension R.places other code path scope names
  exact R.recover C registered route ⟨route.state levels separate,entered,.plain path⟩ seen

include entries records registered levels separate code path scope names entered

theorem named (left : Reads U R.names env a x) (right : Reads U R.names env b y)
    (ty : Reads U R.names env w A) :
    From (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔ Revision.Derives R.theory U R.safety Γ x y A := by
  have route := route_of_extension R.places other code path scope names
  have state := route.state levels separate
  refine ⟨fun h => ?_,fun d => ReadbackAgreement.issue R entries records path ⟨_,_,_,left,right,ty,d⟩⟩
  exact ReadbackTerms.interpret state (R.recover C registered route ⟨state,entered,.plain path⟩ h)
    (canonical _ _ route.slots route.codec left) (canonical _ _ route.slots route.codec right)
    (canonical _ _ route.slots route.codec ty)

theorem expressions (wx : x.LevelWF U) (wy : y.LevelWF U) (wa : A.LevelWF U)
    (nx : x.NamesIn R.names) (ny : y.NamesIn R.names) (na : A.NamesIn R.names) :
    Compared R.old env hs x y A ↔ Revision.Derives R.theory U R.safety Γ x y A := by
  refine ⟨?_,fun d => ReferenceConversion.compared entries records d path⟩
  rintro ⟨_,_,_,l,r,t,p⟩
  exact (named entries records registered levels separate code path scope names entered
    ⟨wx,nx,l⟩ ⟨wy,ny,r⟩ ⟨wa,na,t⟩).mp p

variable (ordered : (R.old.map Prod.fst).Nodup)
include ordered

theorem selected (F : Host N) (left : Reads U R.names env a x) (right : Reads U R.names env b y)
    (ty : Reads U R.names env w A) :
    ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,convert a b w⟩ ↔
      Revision.Derives R.theory U R.safety Γ x y A :=
  (ContextualAssumptions.comparison R.places _ _ _ (Files.declaresOnce R.places ordered)
    ((route_of_extension R.places other code path scope names).state levels separate).locals F).trans
    (named entries records registered levels separate code path scope names entered left right ty)

theorem sublibrary (left : Reads U R.names env a x) (right : Reads U R.names env b y)
    (ty : Reads U R.names env w A) :
    Answer R.old hs a b w ↔ Revision.Derives R.theory U R.safety Γ x y A :=
  (Answer.iff_derived R.places ((route_of_extension R.places other code path scope names).state levels separate).locals
    ordered).trans (named entries records registered levels separate code path scope names entered left right ty)

end
end ValueWords
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
