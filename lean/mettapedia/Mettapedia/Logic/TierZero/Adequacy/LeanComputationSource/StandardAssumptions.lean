module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardMembers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SelectedSpine
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Formation of standard assumptions under the open policy

An assumed sentence has to be a type. The independent permission question for each standard role further restricts the particular sentence and the earlier library.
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

namespace StandardAssumptions

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table equality
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head declared atLevel headSays const sameHead sameLevel convert sortAt prop zeroAt)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open AppliedFamily (field appAt)
open QuotientAdmission (u0 nameConst)
open QuotientMembers (member constructorOf classType quotType quotHead classHead eqHead quotientScheme)
open ThreeFamilies (Symbol M Base Host modeAt equality existence equivalence equalityFlags)
open StandardQuestions (groups quotient propext sound choose beforeSound beforeChoice)
open DeclaredFeatures (simpleAt)
open Spec (Revision)
open Spec.Revision.Controls (dataRecord propOnly)
open InductiveAdmission (declaration)
open Elimination (inside)
open FieldSorting (riseAt)
open ProjectionInputs (productAt)
open scoped UnseenValues


open StandardMembers (FromLib named called seen_eq seen_iff seen_nonempty seen_quot)
open UnseenValues (saying assumed forAll)
open Lean4Lean (VLevel)

noncomputable section

abbrev zero {Ω} : T Base Ω level := zeroAt noSorts
abbrev one {Ω} : T Base Ω level := Elimination.oneAt noSorts
abbrev raised {Ω} (u : T Base Ω level) := riseAt noSorts u
abbrev imp {Ω} (u v : T Base Ω level) := ProjectionInputs.productAt noSorts u v

variable {old : Library Symbol} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {mode : T Base [] EquationPermission.elimination} {recursion : T Base [] DeclaredFeatures.recTy}
    {v : Revision} {l : T Base Ω level} {i : Symbol}

theorem closed (old : Library Symbol) :
    (pageOf logicText).Closed Base (FromLib old) := (pageOf logicText).derivesBy_closed

abbrev Checks (old : Library Symbol) (hs : Facts Judged Base Ω)
    (x t : T Base Ω expr) := FromLib old ⟨Ω,hs,convert x x t⟩

theorem level_one : FromLib old ⟨Ω,hs,sameLevel one one⟩ := by
  obtain ⟨Δ,rfl⟩ : ∃ Δ, Ω = LevelAgreement.context Δ 0 :=
    ⟨Ω,by simp [LevelAgreement.context]⟩
  exact FieldSorting.same_level (B := Base) noParameters M Δ (closed old) (U := 0)
    (hs := hs) (by intro j h; cases h)
    (Spec.LevelInferences.equal_iff.mpr ⟨show (VLevel.succ .zero).WF 0 from trivial,
      show (VLevel.succ .zero).WF 0 from trivial,rfl⟩)

theorem sort_valid (wf : FromLib old ⟨Ω,hs,sameLevel l l⟩) :
    Checks old hs (sortAt noSorts l) (sortAt noSorts (raised l)) := by
  obtain ⟨C⟩ := exists_interpretation Base
  exact (FieldSorting.sort_use hs noSorts (two (kernel! l) (kernel! l))).mp
    ((FieldSorting.rules (closed old) C).1 _ _ _ hs) wf

theorem proposition (old : Library Symbol) (hs : Facts Judged Base Ω) :
    Checks old hs prop (sortAt noSorts one) :=
  SelectedSpine.reuse (small := []) (fun _ m => nomatch m)
    (StandardFormation.sort_valid StandardFormation.level_zero)

theorem formation (F : Host) {n : Nat} {t : T Base (params n) expr}
    {l : T Base (params n) level}
    (well : Checks old (Ordinary.context Symbol n) t (sortAt noSorts l)) :
    Execution.Uses F .open old (forAll n (saying t assumed)) := by
  obtain ⟨C⟩ := exists_interpretation Base
  exact ProgramSelection.uses M C F ((Ordinary.open_formation C).mpr
    ⟨l,(Ordinary.from_iff C _).mp well⟩)

theorem choice_valid (contains : (2,existence v) ∈ old) :
    Checks old (Ordinary.context Symbol 1) (ChoiceAdmission.choiceType (called 2 u0) u0)
      (sortAt noSorts (imp (raised u0) (imp zero u0))) := by
  refine ProductJudgment.derive (closed old) (u := raised u0) (v := imp zero u0)
    (sort_valid ((closed old).hypothesis List.mem_cons_self)) ?_
  refine ProductJudgment.derive (closed old) (u := zero) (v := under u0) ?_ ?_
  · have wf : FromLib old ⟨_,inside (Ordinary.context Symbol 1) (sortAt noSorts u0),
        sameLevel (under u0) (under u0)⟩ :=
      (closed old).hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ApplicationJudgment.derive (closed old) (seen_nonempty contains wf)
      (LocalBinding.lookup List.mem_cons_self)
  · exact LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self)

theorem choice_open (F : Host) (contains : (2,existence v) ∈ old) :
    Execution.Uses F .open old choose := by
  rw [choose,QuotientAdmission.publish_one_eq_forLevels]
  exact formation F (choice_valid contains)

theorem propext_valid (eq : (0,equality v) ∈ old) (iff : (1,equivalence v) ∈ old) :
    Checks old (Ordinary.context Symbol 0)
      (PropextAdmission.propextType (named 1) (called 0 one))
      (sortAt noSorts (imp one (imp one (imp zero zero)))) := by
  refine ProductJudgment.derive (closed old) (u := one) (v := imp one (imp zero zero))
    (proposition _ _) ?_
  refine ProductJudgment.derive (closed old) (u := one) (v := imp zero zero)
    (proposition _ _) ?_
  refine ProductJudgment.derive (closed old) (u := zero) (v := zero) ?_ ?_
  · have pair := seen_iff (inside (inside (Ordinary.context Symbol 0) prop) prop) iff
    have left := ApplicationJudgment.derive (closed old) pair
      (LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ApplicationJudgment.derive (closed old) left (LocalBinding.lookup List.mem_cons_self)
  · let facts := inside (inside (Ordinary.context Symbol 0) prop) prop
    let pred := appAt noSorts (appAt noSorts (const (member (named 1) first))
      (.var (.succ .zero) : T Base [expr,expr] expr)) (.var .zero)
    let extra := inside facts pred
    have equality := seen_eq (hs := extra) eq level_one
    have family := ApplicationJudgment.derive (closed old) equality (proposition _ _)
    have left := ApplicationJudgment.derive (closed old) family
      (LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    exact ApplicationJudgment.derive (closed old) left
      (LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self))

theorem propext_open (F : Host) (eq : (0,equality v) ∈ old) (iff : (1,equivalence v) ∈ old) :
    Execution.Uses F .open old StandardQuestions.propext := by
  rw [StandardQuestions.propext,PropextAdmission.publish_zero_eq_self]
  exact formation F (propext_valid eq iff)

open QuotientMembers (relType appExpr underN)
open QuotientAgreement (answer)

abbrev sourceCtx := Ordinary.context Symbol 1
abbrev carrierCtx := inside sourceCtx (sortAt noSorts u0)
abbrev relationCtx := inside carrierCtx relType
abbrev leftCtx := inside relationCtx (.var (.succ .zero))
abbrev rightCtx := inside leftCtx (.var (.succ (.succ .zero)))
abbrev related : T Base (expr :: expr :: expr :: expr :: params 1) expr :=
  appExpr (appExpr (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero)
abbrev resultCtx := inside rightCtx related
abbrev boundSorts : List (Ty H Empty) := [expr,expr,expr,expr,expr]
abbrev underFive := LevelAgreement.context boundSorts 1
abbrev u5 : T Base underFive level := underN 5 u0
abbrev A5 : T Base underFive expr := .var (.succ (.succ (.succ (.succ .zero))))
abbrev R5 : T Base underFive expr := .var (.succ (.succ (.succ .zero)))
abbrev a5 : T Base underFive expr := .var (.succ (.succ .zero))
abbrev b5 : T Base underFive expr := .var (.succ .zero)
abbrev quotientAt : T Base underFive expr :=
  appExpr (appExpr (const (quotHead (called 3 u5))) A5) R5
abbrev classAt (a : T Base underFive expr) : T Base underFive expr :=
  appExpr (appExpr (appExpr (const (classHead (called 3 u5))) A5) R5) a
abbrev conclusion (v : Revision) : T Base underFive expr :=
  appExpr (appExpr (appExpr (const (eqHead (named 0) (answer v u5))) quotientAt)
    (classAt a5)) (classAt b5)

theorem at_parameter : LevelAgreement.parameters (B := Base) noParameters M boundSorts 1 0 = u5 :=
  (coding (A := Base) LogicRange.numbers noParameters M).tree_injective
    (LevelAgreement.code_parameter _ _ _ _ _)

theorem supported : LevelAgreement.hypotheses noParameters M boundSorts 1 ⊆ resultCtx := by
  intro j hit
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (List.mem_range.mp mem))
  rw [at_parameter]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem at_answer (v : Revision) :
    FieldLevels.origin (B := Base) noParameters M boundSorts 1 (v.quotSort (.param 0)) = answer v u5 := by
  cases v
  · exact at_parameter
  · exact congrArg (FieldLevels.sup (Elimination.oneAt noSorts)) at_parameter

theorem class_level (v : Revision) : FromLib old ⟨underFive,resultCtx,sameLevel (answer v u5) (answer v u5)⟩ := by
  have wf : (v.quotSort (.param 0)).WF 1 := by cases v <;> decide +kernel
  rw [← at_answer]
  exact FieldSorting.same_level (B := Base) noParameters M boundSorts (closed old) supported
    (Spec.LevelInferences.equal_iff.mpr ⟨wf,wf,rfl⟩)

theorem quotient_at (present : (3,quotient v) ∈ old) :
    Checks old resultCtx quotientAt (sortAt noSorts (answer v u5)) ∧
    Checks old resultCtx (classAt a5) quotientAt ∧ Checks old resultCtx (classAt b5) quotientAt := by
  have wf : FromLib old ⟨underFive,resultCtx,sameLevel u5 u5⟩ := class_level .v436
  obtain ⟨family,maker⟩ := seen_quot present wf
  have carrier : Checks old resultCtx A5 (sortAt noSorts u5) :=
    LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have relation : Checks old resultCtx R5 (field A5 (field (under A5) prop)) :=
    LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have left : Checks old resultCtx a5 A5 :=
    LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have right : Checks old resultCtx b5 A5 :=
    LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self)
  have built := ApplicationJudgment.derive (closed old)
    (ApplicationJudgment.derive (closed old) maker carrier) relation
  refine ⟨?_,ApplicationJudgment.derive (closed old) built left,
    ApplicationJudgment.derive (closed old) built right⟩
  cases v <;> exact ApplicationJudgment.derive (closed old)
    (ApplicationJudgment.derive (closed old) family carrier) relation

theorem equality_at_scheme (eq : (0,QuotientAdmission.eqScheme mode recursion) ∈ old) (present : (3,quotient v) ∈ old) :
    Checks old resultCtx (conclusion v) prop := by
  obtain ⟨type,a,b⟩ := quotient_at present
  have cmp := StandardMembers.seen_eq_scheme eq (class_level v)
  have q := ApplicationJudgment.derive (closed old) cmp type
  exact ApplicationJudgment.derive (closed old) (ApplicationJudgment.derive (closed old) q a) b

theorem equality_at (eq : (0,equality v) ∈ old) (present : (3,quotient v) ∈ old) :
    Checks old resultCtx (conclusion v) prop := by
  rw [StandardQuestions.eq_line] at eq
  exact equality_at_scheme eq present

abbrev relations := imp (u0 (N := Symbol)) (imp u0 one)
abbrev endpoints := imp (u0 (N := Symbol)) (imp u0 (imp zero zero))
abbrev outermost := imp (raised u0) (imp relations endpoints)

theorem relation_valid (old : Library Symbol) :
    Checks old carrierCtx relType (sortAt noSorts (under relations)) := by
  refine ProductJudgment.derive (closed old) (u := under u0) (v := under (imp u0 one)) ?_ ?_
  · exact LocalBinding.lookup List.mem_cons_self
  · exact ProductJudgment.derive (closed old) (u := under (under u0)) (v := one)
      (LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self)) (proposition _ _)

theorem related_valid (old : Library Symbol) : Checks old rightCtx related prop := by
  have relation : Checks old rightCtx (.var (.succ (.succ .zero)))
      (field (.var (.succ (.succ (.succ .zero)))) (field (.var (.succ (.succ (.succ (.succ .zero))))) prop)) :=
    LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have start := ApplicationJudgment.derive (closed old) relation
    (LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ApplicationJudgment.derive (closed old) start (LocalBinding.lookup List.mem_cons_self)

abbrev body (v : Revision) :=
  field (.var (.succ .zero)) (field (.var (.succ (.succ .zero))) (field related (conclusion v)))

theorem sound_form (v : Revision) :
    QuotientMembers.soundType (called 3 u0) (named 0) u0 (answer v u0) =
      field (sortAt noSorts u0) (field relType (body v)) := by
  cases v <;> kernel_rfl

theorem endpoints_at_scheme (eq : (0,QuotientAdmission.eqScheme mode recursion) ∈ old) (present : (3,quotient v) ∈ old) :
    Checks old relationCtx (body v) (sortAt noSorts (under (under endpoints))) := by
  have final := ProductJudgment.derive (closed old) (u := zero) (v := zero)
    (related_valid old) (equality_at_scheme eq present)
  have right : Checks old leftCtx (.var (.succ (.succ .zero)))
      (sortAt noSorts (underN 3 u0)) :=
    LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have left : Checks old relationCtx (.var (.succ .zero)) (sortAt noSorts (underN 2 u0)) :=
    LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self)
  have atRight := ProductJudgment.derive (closed old) (v := imp zero zero) right final
  exact ProductJudgment.derive (closed old) (v := underN 2 (imp u0 (imp zero zero))) left atRight

theorem endpoints_valid (eq : (0,equality v) ∈ old) (present : (3,quotient v) ∈ old) :
    Checks old relationCtx (body v) (sortAt noSorts (under (under endpoints))) := by
  rw [StandardQuestions.eq_line] at eq
  exact endpoints_at_scheme eq present

theorem sound_at_scheme (eq : (0,QuotientAdmission.eqScheme mode recursion) ∈ old) (present : (3,quotient v) ∈ old) :
    Checks old sourceCtx (QuotientMembers.soundType (called 3 u0) (named 0) u0 (answer v u0))
      (sortAt noSorts outermost) := by
  rw [sound_form]
  have atRelation := ProductJudgment.derive (closed old) (v := under endpoints)
    (relation_valid old) (endpoints_at_scheme eq present)
  exact ProductJudgment.derive (closed old) (u := raised u0) (v := imp relations endpoints)
    (sort_valid ((closed old).hypothesis List.mem_cons_self)) atRelation

theorem sound_valid (eq : (0,equality v) ∈ old) (present : (3,quotient v) ∈ old) :
    Checks old sourceCtx (QuotientMembers.soundType (called 3 u0) (named 0) u0 (answer v u0))
      (sortAt noSorts outermost) := by
  rw [StandardQuestions.eq_line] at eq
  exact sound_at_scheme eq present

theorem sound_open_at_scheme (F : Host) (eq : (0,QuotientAdmission.eqScheme mode recursion) ∈ old) (present : (3,quotient v) ∈ old) :
    Execution.Uses F .open old (sound (answer v u0)) := by
  rw [sound,QuotientAdmission.publish_one_eq_forLevels]
  exact formation F (sound_at_scheme eq present)

theorem sound_open (F : Host) (eq : (0,equality v) ∈ old) (present : (3,quotient v) ∈ old) :
    Execution.Uses F .open old (sound (answer v u0)) := by
  rw [StandardQuestions.eq_line] at eq
  exact sound_open_at_scheme F eq present

end

end StandardAssumptions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
