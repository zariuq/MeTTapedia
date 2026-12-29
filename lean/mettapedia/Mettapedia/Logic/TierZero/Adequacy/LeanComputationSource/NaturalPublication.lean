module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumeralHeader
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardFormation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A numeral family with two constructors

The reference block has a direct recursive field. Its method and the large and small elimination choices are checked separately from the literal representation.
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

namespace NaturalPublication

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert sortAt sameLevel)
open Files (Names Issued)
open Ordinary (From params)
open InductiveFiles (Family body)
open FormationSpine (Header enter)
open ThreeFamilies (Symbol M Base Host env)
open Spec (Revision natDecl)
open Spec.Revision
open Elimination (oneAt)
open EquationPermission (elimination)
open DeclaredFeatures (recurs)
open StandardFormation (D closed sort_valid)
open BlockEnvironment (source)
open Lean4Lean (VLevel)

noncomputable section

/-- All three releases agree on the literals. The elimination
mode of the resulting inductive is a separate choice. -/
inductive Mode
  | inferred
  | large
  | small

def mode {Ω : List (Ty H Empty)} : Mode → T Base Ω elimination
  | .inferred => EquationPermission.inferred EquationPermission.large
  | .large => EquationPermission.large
  | .small => EquationPermission.small

abbrev oneLevel {Ω} : T Base Ω level := oneAt noSorts
abbrev header : Header Base (params 0) [expr] :=
  .former (sortAt noSorts oneLevel) .stop

def family : Family Base [expr] :=
  ⟨.zero,none,[.result [],.add (.var .zero) (.result [])]⟩

abbrev line (v : Mode) : Files.Says Symbol := NumeralHeader.formAt noSorts (mode v)

theorem spelled (v : Mode) :
    HeaderArticle.block oneLevel (mode v) recurs header [family] = line v := by
  rw [HeaderArticle.block,PropextAdmission.publish_zero_eq_self]
  rfl

theorem scope : natDecl.Scoped := by
  constructor
  · trivial
  · intro a h; obtain rfl := List.mem_singleton.mp h; trivial
  · intro t h; obtain rfl := List.mem_singleton.mp h; trivial
  · intro t h; obtain rfl := List.mem_singleton.mp h; nofun
  · intro c h _
    rcases List.mem_cons.mp h with rfl|m
    · decide +kernel
    · obtain rfl := List.mem_singleton.mp m; decide +kernel
  · intro c h
    rcases List.mem_cons.mp h with rfl|m
    · trivial
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨⟨by decide +kernel,by
        intro xs j is found
        cases found
        exact ⟨by decide +kernel,trivial,by nofun⟩⟩,trivial⟩
  · intro c h
    rcases List.mem_cons.mp h with rfl|m
    · nofun
    · obtain rfl := List.mem_singleton.mp m; nofun

theorem data : PublicOpening.Data (BlockNames.names natDecl) (fun _ => none) natDecl := by
  have ext := FamilyControls.nat_names
  refine ⟨rfl,ext.parameters,ext.indices,⟨?_,ext.field,ext.returns⟩,?_⟩
  · intro c h
    rcases List.mem_cons.mp h with rfl|m
    · rfl
    · obtain rfl := List.mem_singleton.mp m; rfl
  · intro _ _ _ _; nofun

theorem layout :
    let src := source natDecl (env 0)
    PublicHeader.render src natDecl = some ⟨_,header⟩ ∧
    MemberRendering.rows (HeaderScope.push header src) (HeaderScope.owners header)
      (fun _ => none) natDecl = some [family] := by
  exact ⟨rfl,rfl⟩

variable {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}

theorem one : D ⟨Ω,hs,sameLevel oneLevel oneLevel⟩ := by
  obtain ⟨Δ,rfl⟩ : ∃ Δ, Ω = LevelAgreement.context Δ 0 :=
    ⟨Ω,by simp [LevelAgreement.context]⟩
  exact FieldSorting.same_level (B := Base) noParameters M Δ closed (U := 0)
    (hs := hs) (by intro j h; cases h)
    (Spec.LevelInferences.equal_iff.mpr ⟨show (VLevel.succ .zero).WF 0 from trivial,
      show (VLevel.succ .zero).WF 0 from trivial,rfl⟩)

theorem maximum : D ⟨Ω,hs,sameLevel (FieldLevels.sup oneLevel oneLevel) oneLevel⟩ := by
  obtain ⟨Δ,rfl⟩ : ∃ Δ, Ω = LevelAgreement.context Δ 0 :=
    ⟨Ω,by simp [LevelAgreement.context]⟩
  exact FieldSorting.same_level (B := Base) noParameters M Δ closed (U := 0)
    (hs := hs) (by intro j h; cases h)
    (Spec.LevelInferences.equal_iff.mpr
      ⟨show (VLevel.max (.succ .zero) (.succ .zero)).WF 0 from by decide,
        show (VLevel.succ .zero).WF 0 from trivial,VLevel.equiv_def.mpr (fun _ => rfl)⟩)

theorem ready : FormationSpine.Ready (Issued []) header (Ordinary.context Symbol 0) oneLevel :=
  ⟨⟨_,sort_valid one⟩,(FieldFormation.introduces closed).sort one,trivial⟩

theorem fields (v : Mode) :
    family.Checks (Issued []) (enter header (Ordinary.context Symbol 0))
      oneLevel (FormationSpine.lift header (mode v)) := by
  refine ⟨by nofun,?_⟩
  intro fields member
  rcases List.mem_cons.mp member with rfl|rest
  · exact ⟨List.mem_cons_self,LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · obtain rfl := List.mem_singleton.mp rest
    refine ⟨List.mem_cons_self,⟨oneLevel,?_,FieldLevels.introduces closed (.lower maximum)⟩,?_⟩
    · exact LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem method : InductiveAdmission.Method (From (Issued [])) (Ordinary.context Symbol 0)
    recurs (body header [family]) := by
  exact StandardMethods.method (d := natDecl) (src := env 0) rfl Spec.nat_names_nodup scope
    (by decide +kernel) data layout.1 layout.2

theorem checks (v : Mode) : InductiveFiles.Checks [] oneLevel (mode v) recurs header [family] := by
  refine ⟨ready,?_,one,?_,method⟩
  · intro f m; obtain rfl := List.mem_singleton.mp m; exact fields v
  · apply Elimination.introduces closed
    cases v with
    | inferred => exact .high true maximum
    | large => exact .high false maximum
    | small => exact .low false

theorem publishes (v : Mode) (F : Host) (name : Symbol) :
    Execution.Checks F .sealed [] [.publish name (line v)] := by
  rw [← spelled]
  apply StandardFormation.one F name (checks v)
  intro x _
  cases v <;> rfl

end

end NaturalPublication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
