module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SlotDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalConversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueNumbers
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A separated public vocabulary for the natural family

The natural type, its two constructors and its recursor share a
single issued block. Their public names also have distinct fallback
addresses for malformed level vectors and record labels.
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
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Mettapedia.Languages.Lean
open CodedDerivations
open Spec Spec.Revision
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base)
open NaturalEquations (page library theory)
open Lean4Lean (VLevel)

open NaturalSession (routing refer index)
open NaturalConversion (recInfo)
open NumeralHeader (named)
open QuotientMembers (member constructorOf recursor)
open ConstructorLookup (first following)
open IssuedVocabulary (Visible Generated)
open GeneratedHeads (Maps Designator)
open ScopeReflection (Separates)

namespace NaturalNames

noncomputable section

def active := DeclaringNames.Assigned routing.raw (refer .large)
abbrev vocabulary (U : Nat) := (IssuedDirectory.book (index .large) routing).scope M U
abbrev root := vocabulary 0
abbrev recName := natDecl.recNameOf 0

def book (U : Nat) : CoreReadback.Book Symbol U := ⟨M,active,theory,.safe,vocabulary U,library,.introduced⟩

theorem separate (U : Nat) : Separates U active active (vocabulary U) (vocabulary U) :=
  (IssuedDirectory.share (index .large) routing routing).separates M U

theorem layout (U : Nat) : NumeralHeader.Layout 0 (vocabulary U) :=
  (NaturalSession.owns .large).layout M U

theorem natural : active natName := by
  change refer .large (routing.raw natName) = natName
  rfl

theorem zero : active natZeroName := by
  change refer .large (routing.raw natZeroName) = natZeroName
  rfl

theorem succ : active natSuccName := by
  change refer .large (routing.raw natSuccName) = natSuccName
  rfl

theorem recursor_name : active recName := by
  change refer .large (routing.raw recName) = recName
  rfl

theorem numbers (U : Nat) : ValueNumbers.Family (book U) 0 :=
  ⟨NumericOwner.large_installed,natural,zero,succ,layout U,ValueNumbers.issued⟩

abbrev natKey : Designator Symbol := .family (.named 0) 0

theorem recursor_at (U : Nat) (u : VLevel) :
    (vocabulary U).constantAt recName [u] = recursor (member (named 0) first) ((vocabulary U).universeAt u) := by
  have place : routing.locate recName = 0 := by decide +kernel
  have slot : (index .large (routing.locate recName)).select recName = some (.part (.recursor 0)) := by
    rw [(NaturalSession.owns .large).find place]
    exact Option.map_eq_some_iff.mpr ⟨_,PublishedNames.recursor_at NumericOwner.distinct
      (j := 0) (by decide +kernel),rfl⟩
  apply IssuedDirectory.read (index .large) routing M U [u] slot
  rw [place]
  exact IssuedDirectory.family NumericOwner.distinct (NaturalSession.recursor .large)
    M U 0 [] u (.recursor 0)

theorem maps_type (U : Nat) : Maps U (vocabulary U) natName 0 natKey := by
  intro ls h wf size spelling
  obtain rfl := List.length_eq_zero_iff.mp size
  cases spelling with
  | family _ word => cases word; exact (layout U).typeOf

theorem maps_zero (U : Nat) : Maps U (vocabulary U) natZeroName 0 (.ctor natKey 0) := by
  intro ls h wf size spelling
  obtain rfl := List.length_eq_zero_iff.mp size
  cases spelling with
  | ctor _ prior =>
    cases prior with
    | family _ word => cases word; exact (layout U).zero

theorem maps_succ (U : Nat) : Maps U (vocabulary U) natSuccName 0 (.ctor natKey 1) := by
  intro ls h wf size spelling
  obtain rfl := List.length_eq_zero_iff.mp size
  cases spelling with
  | ctor _ prior =>
    cases prior with
    | family _ word => cases word; exact (layout U).succ

theorem maps_rec (U : Nat) : Maps U (vocabulary U) recName 1 (.leading natKey) := by
  intro ls h wf size spelling
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp size
  cases spelling with
  | leading _ prior =>
    cases prior with
    | family _ word => cases word; exact recursor_at U u

theorem type_site (U : Nat) : Visible (book U) natKey natName natInductInfo :=
  ⟨natural,NumericOwner.large_installed.family,⟨by nofun,by nofun⟩,by trivial,by trivial,maps_type U⟩

theorem zero_site (U : Nat) : Visible (book U) (.ctor natKey 0) natZeroName natZeroInfo :=
  ⟨zero,NumericOwner.large_installed.zero,⟨by nofun,by nofun⟩,by trivial,natural,maps_zero U⟩

theorem succ_site (U : Nat) : Visible (book U) (.ctor natKey 1) natSuccName natSuccInfo :=
  ⟨succ,NumericOwner.large_installed.successor,⟨by nofun,by nofun⟩,
    by constructor <;> trivial,⟨natural,natural⟩,maps_succ U⟩

theorem recursor_site (U : Nat) : Visible (book U) (.leading natKey) recName recInfo := by
  have entry := RecursorImport.entry page (i := 0) (u := .zero) (w := .zero)
    (RecursorDeployment.installed page NaturalEquations.release) (by decide +kernel)
    trivial trivial (fun _ => rfl)
  refine ⟨recursor_name,entry.seen,entry.safe,entry.levels,?_,maps_rec U⟩
  change recInfo.type.NamesIn active
  repeat' first | exact natural | exact zero | exact succ | constructor

theorem family_at (U : Nat) {Ω : List (Ty H Empty)} (env : Scope Base Ω) :
    Generated (book U) env (member (named 0) first) :=
  .visible (type_site U) (.family 0 (.named 0 [])) (by simp) rfl

theorem zero_at (U : Nat) {Ω : List (Ty H Empty)} (env : Scope Base Ω) :
    Generated (book U) env (constructorOf (member (named 0) first) first) :=
  .visible (zero_site U) (.ctor 0 (.family 0 (.named 0 []))) (by simp) rfl

theorem succ_at (U : Nat) {Ω : List (Ty H Empty)} (env : Scope Base Ω) :
    Generated (book U) env (constructorOf (member (named 0) first) (following first)) :=
  .visible (succ_site U) (.ctor 1 (.family 0 (.named 0 []))) (by simp) rfl

theorem elimination_at (U : Nat) {Ω : List (Ty H Empty)} (env : Scope Base Ω) (u : VLevel) (wf : u.WF U) :
    Generated (book U) env (recursor (member (named 0) first) (env.universeAt u)) :=
  .visible (recursor_site U) (.leading u (.family 0 (.named 0 []))) (List.forall_mem_singleton.mpr wf) rfl

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
