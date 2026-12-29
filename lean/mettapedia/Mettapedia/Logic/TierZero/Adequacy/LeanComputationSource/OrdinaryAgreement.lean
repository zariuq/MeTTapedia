module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackOrdinary
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Open conversion over ordinary declarations

Two finite-library checks suffice for all universe instances. Every
issued line must describe a visible constant, and every usable constant
must have such a line. No premise concerns the answer to an equality
query. A caller may use just an ordered sublibrary or the full program.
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

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Restriction header)

open ReadbackOrigins (Accounted Lifted Path Ends)
open ReadbackGuards (Without Avoids)
open ReadbackOwnerGuards (Requires primitive)

open HeadLevels (fromOutside spine)
open HeadInstantiation (Opens)
open ReadbackCapabilities (Plain)
open LevelTransport (publish)

open LevelTransport (assignment)
open RecursorSubstitution (Map apply under_apply)
open ScopeSubstitution (Carries)
open FamilyControls (Directory environment)

open Spec (ConstInfo)
open ReadbackEntries (Opening)
open IndependentWitnesses (Entry)
open UnseenValues (Unseen defined)

open ReadbackOrdinary (Link Supplied)
open SelectedSpine (Answer Host)
open MixedAnswers (Compared Imported observe)

namespace OrdinaryAgreement

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {M : Places N} {P : Name → Prop} {Γ : List LocalDecl}
    {env : Scope (Names N) Ω} {a : N} {ls ms : List VLevel}
    {R : Book N U} {d : Directory N} {S : Files.Says N} {c : Name} {ci : ConstInfo}
    {x y A : Expr} {i j w : TermAt N Ω}

theorem same (M : Places N) (here : (a,S) ∈ old) (left : ∀ l ∈ ls, l.WF U)
    (right : ∀ l ∈ ms, l.WF U) (rel : List.Forall₂ (· ≈ ·) ls ms) :
    From (Issued old) ⟨params U,context N U,sameHead (fromOutside (LevelFacts.read M U) a ls)
      (fromOutside (LevelFacts.read M U) a ms)⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  induction rel with
  | nil => exact (HeadIntroductions.seen here).1
  | cons h _ ih =>
    exact HeadLevels.sufficient (.step
      (ih (fun u hit => left _ (.tail _ hit)) (fun u hit => right _ (.tail _ hit)))
      ((LevelFacts.levels M C old (left _ List.mem_cons_self) (right _ List.mem_cons_self)).mpr h))

/-- The receiving directory can resolve a direct name even when
the other symbols in its declared type refer to generated heads.
Specialization is checked on the actual directory at both arities. -/
structure Specializes (R : Book N U) (n : Name) (a : N) (k : Nat)
    (source : Scope (Names N) (params k)) : Prop where
  clear : ∀ i, R.root.localAt i = none
  levels : R.root.universeAt = LevelFacts.read R.places U
  head : ∀ us, R.root.constantAt n us = spine R.root.universeAt a us
  use : ∀ us : List VLevel, us.length = k →
    ReadbackSpecialization.Agrees (assignment R.root.universeAt us k) us source R.root

theorem Specializes.ordinary (layout : R.root = environment R.places d U)
    (name : d.names c = a) (k : Nat) :
    Specializes R c a k (environment R.places d k) where
  clear := by rw [layout]; intro _; rfl
  levels := by rw [layout]; rfl
  head := by rw [layout,← name]; intro _; rfl
  use := by rw [layout]; exact fun _ size => ReadbackSpecialization.ordinary R.places d U size

variable {source : Scope (Names N) (params ci.uvars)}

theorem signature (layout : Specializes R c a ci.uvars source) (ordered : (R.old.map Prod.fst).Nodup)
    (here : (a,S) ∈ R.old) (link : Link R d a S c ci source)
    (entry : Entry R.theory U R.safety c ls ms ci) :
    Imported R.old R.root (context N U) c ls ms (ci.type.instL ls) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨t,V,rfl,word,_⟩ := link.printed
  have read := (layout.use ls entry.arity).specialize (.start layout.clear) word link.names entry.left
  have line := TelescopePublication.at_arguments C R.places _ here ls entry.arity entry.left
  have heads := same R.places here
    (ls := ls.reverse) (ms := ms.reverse)
    (fun u hit => entry.left _ (List.mem_reverse.mp hit))
    (fun u hit => entry.right _ (List.mem_reverse.mp hit))
    (List.forall₂_reverse_iff.mpr entry.same)
  refine ⟨_,apply (assignment R.root.universeAt ls ci.uvars) V,read.word,?_,?_⟩
  · apply observe R.places ordered (fun _ h => h)
    rw [layout.head,layout.levels]
    exact line
  · apply observe R.places ordered (fun _ h => h)
    rw [layout.head,layout.head,layout.levels]
    exact heads

theorem unfolding (layout : Specializes R c a ci.uvars source) (ordered : (R.old.map Prod.fst).Nodup)
    (here : (a,S) ∈ R.old) (link : Link R d a S c ci source)
    (entry : Entry R.theory U R.safety c ls ls ci) (visible : ci.deltaValue? = some x) :
    MixedTransport.Body R.old R.root (context N U) c ls (x.instL ls) (ci.type.instL ls) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨t,V,rfl,word,content⟩ := link.printed
  cases content with
  | sealed no _ => rw [no] at visible; cases visible
  | transparent body _ active val =>
    cases Option.some.inj (visible.symm.trans body)
    have agree := layout.use ls entry.arity
    have read := agree.specialize (.start layout.clear) word link.names entry.left
    have value := agree.specialize (.start layout.clear) val active entry.left
    have line := TelescopePublication.at_arguments C R.places _ here ls entry.arity entry.left
    refine ⟨_,_,value.word,read.word,observe R.places ordered (fun _ h => h) ?_⟩
    rw [layout.head,layout.levels]
    exact line

structure Distinct (d : Directory N) (P : Name → Prop) : Prop where
  name : ∀ a b, P a → P b → d.names a = d.names b → a = b
  field : ∀ a b, P a → P b → d.fields a = d.fields b → a = b

theorem Distinct.separates (ok : Distinct d P) (M : Places N) (U : Nat) :
    Separates U P P (environment M d U) (environment M d U) where
  left _ _ h := by cases h
  right _ _ h := by cases h
  slot _ _ _ h := by cases h
  level _ _ x y eq := HeadDirectory.levels M x y eq
  name a b _ _ ha hb x y eq := by
    obtain ⟨symbol,args⟩ := HeadDirectory.arguments M (a := d.names a) (b := d.names b) x y eq
    exact ⟨ok.name a b ha hb symbol,args⟩
  record a b ha hb eq := ok.field a b ha hb
    (Prod.ext (HeadDirectory.symbol (N := N) (Ω := params U) (congrArg Prod.fst eq))
      (ProjectionTrace.positions (B := Names N) (Γ := params U) (congrArg Prod.snd eq)))
  data _ _ eq := PublicDirectory.literal (N := N) (Ω := params U) eq

/-- The extra restrictions on the reference theory exclude the
four sources of primitive computation that are unavailable here. -/
structure Exact (R : Book N U) (d : Directory N) extends Supplied R d where
  ordered : (R.old.map Prod.fst).Nodup
  distinct : Distinct d R.names
  represents : ∀ ⦃c ci⦄, R.theory.visible.lookup c = some ci → Spec.constAllowed R.safety ci →
    ci.type.LevelWF ci.uvars → ∃ a S, (a,S) ∈ R.old ∧ Link R d a S c ci
  laws : ∀ df, ¬ R.theory.equations df
  fields : ∀ n, R.theory.allow Spec.Features.projections n = false ∧ R.theory.allow Spec.Features.eta n = false
  numbers : R.theory.visible.lookup Spec.natName ≠ some Spec.natInductInfo
  strings : R.theory.revision = .v436 → ∀ ci, R.theory.visible.lookup Spec.stringName = some ci →
    ¬ Spec.constAllowed R.safety ci

theorem Exact.entries (exactBook : Exact R d) :
    ConversionLibrary.Entries R.places R.old R.theory U R.safety R.root where
  levels := by rw [exactBook.vocabulary]; rfl
  signatures := by
    intro c ls ms ci entry
    obtain ⟨_,_,here,link⟩ := exactBook.represents entry.seen entry.safe entry.levels
    exact signature (.ordinary exactBook.vocabulary link.label _) exactBook.ordered here link entry
  bodies := by
    intro c ls ci x entry visible _
    obtain ⟨_,_,here,link⟩ := exactBook.represents entry.seen entry.safe entry.levels
    exact unfolding (.ordinary exactBook.vocabulary link.label _) exactBook.ordered here link entry visible
  equations := by intro df _ h; exact (exactBook.laws df h).elim
  numbers := fun h => (exactBook.numbers h).elim
  earlier := by
    rintro rev ⟨ci,visible,safe⟩
    exact (exactBook.strings rev ci visible safe).elim

variable (all : Exact R d) (path : Extension R.root env hs Γ)
    (valid : ∀ l ∈ Γ, LocalDecl.LevelWF U l) (names : Spec.ContextNamesIn R.names Γ)

include all path valid names

theorem Exact.state : R.Context env hs Γ :=
  ⟨ReadbackAgreement.telescope all.entries.levels
    (by rw [all.vocabulary]; exact all.distinct.separates _ _) path valid names,
    .external all.contexts valid names,.plain path⟩

theorem Exact.raw :
    From (Issued R.old) ⟨Ω,hs,convert i j w⟩ ↔ ReadbackTerms.Pair U R.names R.theory R.safety env Γ i j w := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact ReadbackAgreement.raw R C all.entries (ProjectionLibrary.disabled all.fields)
    (all.toSupplied.steps C) path (all.state path valid names)

theorem Exact.selected (F : Host N) :
    ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,convert i j w⟩ ↔
      ReadbackTerms.Pair U R.names R.theory R.safety env Γ i j w :=
  (ContextualAssumptions.comparison R.places _ _ _ (Files.declaresOnce R.places all.ordered)
    (all.state path valid names).locals F).trans (all.raw path valid names)

theorem Exact.sublibrary :
    Answer R.old hs i j w ↔ ReadbackTerms.Pair U R.names R.theory R.safety env Γ i j w :=
  (Answer.iff_derived R.places (all.state path valid names).locals all.ordered).trans (all.raw path valid names)

theorem Exact.expressions (wx : x.LevelWF U) (wy : y.LevelWF U) (wa : A.LevelWF U)
    (nx : x.NamesIn R.names) (ny : y.NamesIn R.names) (na : A.NamesIn R.names) :
    Compared R.old env hs x y A ↔ Revision.Derives R.theory U R.safety Γ x y A := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact ReadbackAgreement.expressions R C all.entries (ProjectionLibrary.disabled all.fields)
    (all.toSupplied.steps C) path (all.state path valid names) wx wy wa nx ny na

end
end OrdinaryAgreement
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
