module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumeralHeader
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IssuedDirectory
public import Mettapedia.Languages.Lean.Spec.Versions.LiteralAuthorizations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two constructor roles behind a number

A routing decision identifies the owner of the exported name. The owner itself must resolve the constructor at its right position. This supplies the data premise for conversion while leaving recursor permissions separate.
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

namespace NumericOwner

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open IssuedDirectory (Owner Registry Routing book)
open _root_.Lean (Name)
open Spec (Revision natDecl natName natZeroName natSuccName)
open Spec Spec.Revision
open NumericImport (Family Installed)
open NumeralHeader (Layout named)
open QuotientMembers (member constructorOf)

variable {N : Type} {refer : N → Name} {c : Name}
    {old : Library N} {U : Nat} {i : N}

theorem distinct : (PublishedNames.names natDecl).Nodup := Spec.nat_names_nodup

/-- All three roles belong to the same block. In particular
the constructor ordinal is local to this block. -/
theorem roles (policy : Recursors.Policy) :
    let owner := Owner.family natDecl distinct policy
    owner.select natName = some (.part (.member 0)) ∧
    owner.select natZeroName = some (.part (.ctor 0 0)) ∧
    owner.select natSuccName = some (.part (.ctor 0 1)) := by
  intro owner
  refine ⟨?_,?_,?_⟩
  · exact Option.map_eq_some_iff.mpr ⟨_,(PublishedNames.find_iff distinct).mpr List.mem_cons_self,rfl⟩
  · exact Option.map_eq_some_iff.mpr ⟨_,(PublishedNames.find_iff distinct).mpr
      (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩
  · exact Option.map_eq_some_iff.mpr ⟨_,(PublishedNames.find_iff distinct).mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),rfl⟩

/-- A registry gives the primary name and its owner together. -/
structure At (R : Registry refer) (D : Routing N) (i : N) (p : Recursors.Policy) : Prop where
  entry : (⟨refer i,R i⟩ : Sigma Owner) = ⟨natDecl.typeName 0,Owner.family natDecl distinct p⟩
  digits : D.numbers = i
  typeOf : D.locate natName = i
  zero : D.locate natZeroName = i
  succ : D.locate natSuccName = i

variable {R : Registry refer} {D : Routing N} {p : Recursors.Policy}

theorem At.find (ok : At R D i p) (whereAt : D.locate c = i) :
    (R (D.locate c)).select c = (Owner.family natDecl distinct p).select c := by
  rw [whereAt]
  exact congrArg (fun e : Sigma Owner => e.2.select c) ok.entry

theorem At.layout (ok : At R D i p) (M : Places N) (U : Nat) :
    Layout i ((book R D).scope M U) := by
  obtain ⟨a,b,c⟩ := roles p
  constructor
  · apply IssuedDirectory.read R D M U [] ((ok.find ok.typeOf).trans a)
    rw [ok.typeOf]
    rfl
  · apply IssuedDirectory.read R D M U [] ((ok.find ok.zero).trans b)
    rw [ok.zero]
    rfl
  · apply IssuedDirectory.read R D M U [] ((ok.find ok.succ).trans c)
    rw [ok.succ]
    rfl
  · intro k
    rw [← ok.digits]
    rfl

theorem At.separates (ok : At R D i p) (M : Places N) (U : Nat) :
    ((book R D).scope M U).constantAt natZeroName [] ≠
      ((book R D).scope M U).constantAt natSuccName [] := by
  have layout := ok.layout M U
  rw [layout.zero,layout.succ]
  nofun

theorem At.numerals (ok : At R D i p) (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    {e : T (Names N) [] EquationPermission.elimination}
    (present : (i,NumeralHeader.formAt noSorts e) ∈ old) {hs : Facts Judged (Names N) (params U)} :
    Family old ((book R D).scope M U) hs (named i) :=
  NumeralHeader.from_library M (ok.layout M U) ordered present

open Spec.Revision.HistoryControls (admitted largeNat)
open Spec.Revision.Controls (natSmall)

private theorem prepared {r : Revision.Layout.Request} {n : Name} {ci : Spec.ConstInfo}
    (seen : Spec.Check.foundB
      ((r.records.foldl Spec.Check.extendN Spec.Env.empty).hideProofs.lookup n) ci) :
    (admitted r).visible.lookup n = some ci := by
  rw [Spec.Check.extendN_eq] at seen
  exact Spec.Check.foundB_iff.mp seen

theorem large_installed : Installed (admitted largeNat) where
  closed := (Spec.Revision.HistoryControls.first Spec.Revision.HistoryControls.natural.1).valid.hidden
  family := prepared (by decide +kernel)
  zero := prepared (by decide +kernel)
  successor := prepared (by decide +kernel)

theorem small_installed : Installed (admitted natSmall) where
  closed := (Spec.Revision.HistoryControls.first Spec.Revision.HistoryControls.natural.2).valid.hidden
  family := prepared (by decide +kernel)
  zero := prepared (by decide +kernel)
  successor := prepared (by decide +kernel)

/-- Having literals at every index does not grant an equation to a
small recursor. -/
theorem small_separates (U : Nat) (s : _root_.Lean.DefinitionSafety) (Γ : List Spec.LocalDecl) :
    (∀ n, Revision.Derives (admitted natSmall) U s Γ (Spec.NatLitArith.litE n)
      (Spec.natLitToConstructor n) Spec.NatLitArith.natE) ∧
    (¬ ∃ df, (admitted natSmall).equations df) :=
  ⟨small_installed.basis.constructor,Spec.Revision.HistoryControls.small_stuck.2⟩

end NumericOwner
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
