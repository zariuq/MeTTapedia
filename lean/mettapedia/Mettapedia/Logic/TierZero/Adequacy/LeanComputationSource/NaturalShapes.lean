module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NoRecordRows
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The public slots of the natural family

The one family has two constructors and a single recursor.
Its row is neither marked nor a singleton. The exclusion of a
record projection follows from the actual row, even though the
ordinary instance and numeral rules are available.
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
open Articles (Judged)
open UnseenValues (expr head sortAt)
open Mettapedia.Languages.Lean
open GuardedPremises (Facts)
open CodedDerivations
open Spec Spec.Revision
open ThreeFamilies (Symbol Base)
open NaturalPublication (line)
open NaturalEquations (library)

open NumeralHeader (named)
open QuotientMembers (member)
open ConstructorLookup (first)

namespace NaturalNames

noncomputable section

open Mettapedia.GSLT.LanguageDef
open ReadbackOrigins (Path Ends Restriction)
open NaturalPublication (mode)
open ConstructorLookup (Row tableOfRows)
open Elimination (oneAt closedAt block under)
open UnseenValues (const)
open AppliedFamily (field)
open ContextualAssumptions (Locals)
open RecursorRanges (Block)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {h : T Base Ω head} {S : T Base Ω Articles.scheme} {D : ReadbackScope.Reader Symbol U (book U).names}

abbrev contents : T Base Ω block :=
  closedAt noSorts (sortAt noSorts (oneAt noSorts)) (NumeralHeader.pairAt noSorts)

abbrev natType : T Base Ω expr := const (member (named 0) first)
abbrev typeRow : Row Base Ω := ⟨none,[natType,field natType (under natType)]⟩

theorem opened :
    RecordOpening.Opens (named 0) (const (.var .zero)) first (contents (Ω := Ω)) (tableOfRows [typeRow]) :=
  .family .finish

theorem slots : MemberBounds.Slots Symbol (named 0) (const (.var .zero)) (contents (Ω := Ω)) 1 [2] :=
  .opened (ts := [sortAt noSorts (oneAt noSorts)]) (rs := [typeRow]) (.next .finish) opened

theorem bounds : Block [2] 0 (contents (Ω := Ω)) :=
  .family (by decide) (.finish (.ordinary (m := 2) rfl (by decide)
    (.ordinary (m := 2) rfl (by decide) (.boundary rfl .finish))))

theorem isolated (path : Path library hs h S) :
    h = named 0 ∧ S = NumeralHeader.formAt noSorts (mode .large) := by
  induction path with
  | start present =>
    rw [NaturalEquations.same_library] at present
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
    exact ⟨rfl,rfl⟩
  | step _ _ ih => cases ih.2

theorem no_records : NoRecordRows.Available library := by
  intro Ω h hs l e r b line
  obtain ⟨rfl,eq⟩ := isolated line
  cases eq
  refine .opened (rs := [typeRow]) opened ?_
  intro row here
  obtain rfl := List.mem_singleton.mp here
  exact ⟨rfl,by change 2 ≠ 1; decide⟩

theorem fields : ReadbackRecords.Directory (book U) D := NoRecordRows.Available.directory no_records

def familyCode : Nat := operationNames.idxOf "Inductive"

theorem ends : Ends familyCode (line .large) :=
  .terminal (by decide +kernel) (by intro Δ σ; rfl)

theorem one_line {a : Symbol} {s : Files.Says Symbol} (present : (a,s) ∈ library) :
    a = 0 ∧ s = line .large := by
  rw [NaturalEquations.same_library] at present
  exact Prod.mk.inj (List.mem_singleton.mp present)

theorem lines (U : Nat) : IssuedVocabulary.Lines (book U) := by
  intro a s there
  obtain ⟨_,rfl⟩ := one_line there
  exact .header (by decide +kernel : familyCode ≠ UnseenValues.saysOperation) ends

theorem no_text : Restriction ReadbackOwnerGuards.strings library := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro a s there
  obtain ⟨_,rfl⟩ := one_line there
  exact ⟨familyCode,by decide +kernel,ends⟩

theorem no_classes : MixedDirectory.Classes (book U) D := by
  intro Ω env hs Γ h e l ed path ctx line
  cases (isolated line).2

theorem fresh {N : Type} {hs : Facts Judged (Files.Names N) Ω}
    (locals : Locals hs) : RecursorOpening.Fresh hs := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hit
    cases locals _ hit <;> constructor <;> nofun
  · intro j hit
    cases locals _ hit <;> exact ⟨(by nofun),(by nofun),.other (by nofun)⟩
  · intro j hit
    cases locals _ hit <;> exact ⟨by nofun,by nofun⟩

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
