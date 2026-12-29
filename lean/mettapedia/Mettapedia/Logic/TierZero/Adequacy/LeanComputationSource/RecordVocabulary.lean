module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RenderedProjection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Agreement of the declaration and calling directories

The authored representation of binary numbers and UTF-8 bytes
is stable when the level telescope is opened. Public names outside
the declared group receive exactly the supplied level arguments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace RecordVocabulary

open Lean4Lean (VLevel)
open HeadLevels (origin instanceAt fromOutside)
open LevelAgreement (context)
open Files (Names)
open PublicPage (Page)
open Spec (Revision InductiveType)
open Spec.Revision
open NamedContainer (TermAt)
open FieldIndices.Scope (position)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations
open RecursorSubstitution (Map apply)
open LevelTransport (assignment)
open UnseenValues (head declared atLevel)
open Arithmetic (Digits digits numeral oddTerm evenTerm)
open FamilyControls (Directory environment)
open LiteralSyntax (encode bytes prepend number written)

variable {N : Type} {Γ Ω : List (Ty H Empty)} (σ : Map (Names N) Γ Ω)

theorem numeral_fixed (n : Nat) :
    apply σ (numeral n) = numeral n := by
  unfold numeral
  induction n using Digits.cases_digits with
  | zero => rw [Digits.number_zero]; rfl
  | even n h ih =>
    rw [Digits.number_even h]
    exact congrArg evenTerm ih
  | odd n ih =>
    rw [Digits.number_odd]
    exact congrArg oddTerm ih

theorem bytes_fixed (bs : List UInt8) :
    apply σ (bytes bs) = bytes bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    exact congrArg₂ prepend (numeral_fixed σ b.toNat) ih

theorem literal (a b : N) (l : Lean.Literal) :
    apply σ (encode (declared (constant a)) (declared (constant b)) l) =
      encode (declared (constant a)) (declared (constant b)) l := by
  cases l with
  | natVal n => exact congrArg (number (declared (constant a))) (numeral_fixed σ n)
  | strVal s => exact congrArg (written (declared (constant b))) (bytes_fixed σ _)

variable (M : Places N) (Δ : List (Ty H Empty)) {U n : Nat} {ls : List VLevel}
    {r : Revision.Layout.Request} {t : Revision.Theory} {rev : Revision}
    {page : Page M t rev r} {src : Scope (Names N) (context Δ U)}

theorem specialize (size : ls.length = n) (a : N) (us : List VLevel) :
    apply (assignment (origin M Δ U) ls n) (fromOutside (LevelFacts.read M n) a us) =
      fromOutside (origin M Δ U) a (us.map (VLevel.inst ls)) := by
  induction us with
  | nil => rfl
  | cons u us ih => exact congrArg₂ atLevel ih (PageLevels.specialized M Δ U size u)

/-- A name is stable outside the group. Inside the group, the calling
scope can give it the member, constructor or recursor head of the new
declaration. Local hypotheses do not enter the agreement. -/
theorem vocabulary (lib : Directory N) (source : page.src = environment M lib r.d.uvars)
    (size : ls.length = r.d.uvars)
    (levels : src.universeAt = origin M Δ U)
    (external : ∀ a us, BlockNames.find a (PublishedNames.entries r.d) = none →
      src.constantAt a us = instanceAt M Δ U (lib.names a) us)
    (rows : ∀ a, src.recordAt a = (constant (lib.fields a).1,position (lib.fields a).2))
    (literals : ∀ l, src.literalAt l =
      encode (declared (constant lib.numbers)) (declared (constant lib.texts)) l) :
    RenderedProjection.Vocabulary M Δ page src ls where
  levels := levels
  symbol := by
    intro a us ok
    rw [source,external a _ (PublishedNames.reserved _ _ ok)]
    change apply _ (HeadLevels.spine (LevelFacts.read M r.d.uvars) (lib.names a) us) =
      HeadLevels.spine _ _ _
    rw [HeadLevels.spine,HeadLevels.spine,specialize M Δ size,List.map_reverse]
  record := by
    intro a
    rw [rows,source]
    exact congrArg (fun k => (constant (lib.fields a).1,k)) (RecursorSubstitution.position _ _)
  literal := by
    intro l
    rw [source,literals]
    exact literal _ _ _ _


open InductiveAdmission (memberAt)
open CopiedConstructors (nameAt)
open Spec (InductDecl)

variable (lib : Directory N) (group : N) (d : InductDecl)
    (locals : Nat → Option (TermAt N Δ U expr))
    (recurs : Nat → List VLevel → TermAt N Δ U head)

/-- Interpret public members and constructors at the caller's levels.
The interpretation of a recursor is independent of the selection of
a field. It can use the separate motive argument of a large eliminator. -/
noncomputable def target : Scope (Names N) (context Δ U) where
  localAt := locals
  universeAt := origin M Δ U
  constantAt a us :=
    match BlockNames.find a (PublishedNames.entries d) with
    | none => instanceAt M Δ U (lib.names a) us
    | some (.member j) => memberAt noSorts (instanceAt M Δ U group us) (position j)
    | some (.ctor j k) => nameAt noSorts (instanceAt M Δ U group us) (position j) (position k)
    | some (.recursor j) => recurs j us
  recordAt a := (constant (lib.fields a).1,position (lib.fields a).2)
  literalAt := encode (declared (constant lib.numbers)) (declared (constant lib.texts))

theorem shared (source : page.src = environment M lib r.d.uvars) (size : ls.length = r.d.uvars) :
    RenderedProjection.Vocabulary M Δ page (target M Δ lib group r.d locals recurs) ls := by
  refine vocabulary M Δ lib source size rfl ?_ (fun _ => rfl) (fun _ => rfl)
  intro a us absent
  simp only [target,absent]

variable (p : Page M t rev r) (us : List VLevel)

include p

theorem distinct : (PublishedNames.names r.d).Nodup := by
  rw [PublishedNames.records p.input.shape]
  exact p.input.distinct

theorem named :
    RecordAssignment.Named r.d (target M Δ lib group r.d locals recurs) (instanceAt M Δ U group us) us := by
  intro i seen bare
  have found := PublishedNames.type_at (distinct M p)
    (PublishedNames.partition p.input.header) seen bare
  simp only [target,found]

theorem constructor {j i : Nat} {c : Spec.Constructor} (bare : r.d.containerOf j = none)
    (slot : (⟨j,i,c⟩ : Spec.ConstructorOrder.Slot) ∈ Spec.ConstructorOrder.table r.d) :
    (target M Δ lib group r.d locals recurs).constantAt c.name us =
      nameAt noSorts (instanceAt M Δ U group us) (position j) (position i) := by
  have found := PublishedNames.constructor_at (distinct M p)
    (PublishedNames.partition p.input.header) slot bare
  simp only [target,found]

end RecordVocabulary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
