module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleIdentity
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadInstantiation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldSorting
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A sealed article with a shared dependency

The second declaration and the intervening claim both use the
first. The example builds the premises from the logic itself.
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

namespace ArticleControls

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Articles (Policy publishing issued)
open Files (Names Issued)
open Ordinary (From from_iff)
open OriginalArticle (Steps)
open DeclarationOrder (Library Allows)
open UnseenValues (zeroAt prop const declared convert sameLevel saying defined hidden)
open scoped UnseenValues
open Lean4Lean (VLevel)

noncomputable section

abbrev Label := Fin 2
abbrev E := Names Label
abbrev term := T E [] expr
abbrev lvl := T E [] level
abbrev declarations := Library Label
abbrev number := Places.fin 2
abbrev z : lvl := zeroAt noSorts
abbrev rise (l : lvl) : lvl := FieldSorting.riseAt noSorts l
abbrev universeOne : term := Ordinary.sort (rise z)
abbrev ref (n : Label) : term := const (declared (constant n))

/-- The first definition names Prop. The second refers to that
definition and keeps its own body opaque. -/
abbrev firstLine : Files.Says Label := saying universeOne (defined prop)
abbrev secondLine : Files.Says Label := saying universeOne (hidden (ref 0))
abbrev required : Files.Says Label := saying universeOne (defined (ref 0))

def program : Steps Label .sealed :=
  [.publish 0 firstLine, .require required, .publish 1 secondLine]

variable {old : declarations}

theorem sort_self (l : lvl) (eq : From (Issued old) ⟨[],[],sameLevel l l⟩) :
    From (Issued old) ⟨[],[],convert (Ordinary.sort l) (Ordinary.sort l) (Ordinary.sort (rise l))⟩ := by
  obtain ⟨I⟩ := exists_interpretation E
  have closed : (pageOf logicText).Closed E (From (Issued old)) := (pageOf logicText).derivesBy_closed
  exact (FieldSorting.sort_use [] noSorts (two (kernel! l) (kernel! l))).mp
    ((FieldSorting.rules closed I).1 _ _ _ []) eq

theorem level_self {u : VLevel} (good : u.WF 0) :
    From (Issued old) ⟨[],[],sameLevel (FieldLevels.origin noParameters number [] 0 u)
      (FieldLevels.origin noParameters number [] 0 u)⟩ :=
  FieldSorting.same_level (B := E) noParameters number [] (pageOf logicText).derivesBy_closed
    (hs := []) (U := 0) (by intro j h; cases h)
    (Spec.LevelInferences.equal_iff.mpr ⟨good,good,VLevel.equiv_def.mpr (fun _ => rfl)⟩)

theorem higher : From (Issued old) ⟨[],[],convert universeOne universeOne (Ordinary.sort (rise (rise z)))⟩ :=
  sort_self _ (level_self (u := .succ .zero) trivial)

theorem first_body : From (Issued old) ⟨[],[],convert prop prop universeOne⟩ :=
  sort_self z (level_self (u := .zero) trivial)

theorem cited (seen : ((0 : Label),firstLine) ∈ old) :
    From (Issued old) ⟨[],[],convert (ref 0) (ref 0) universeOne⟩ := by
  have fact : From (Issued old) ⟨[],[],issued (constant 0) firstLine⟩ := by
    exact HeadLevels.line (B := E) (A := Issued old) (Ω := []) (hs := []) (j := issued (constant 0) firstLine) ⟨_,seen,rfl⟩
  exact HeadInstantiation.constant_step (v := defined prop)
    (HeadInstantiation.sufficient (.start fact)) (HeadLevels.sufficient (.start fact))


variable (C : GuardedPremises.Interpretation E)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices E))

theorem ready : DeclarationOrder.Ready C .sealed (DeclarationOrder.tasks [] program) := by
  let before := [((0 : Label),firstLine)]
  have first : Allows C .sealed [] firstLine :=
    (from_iff C _).mp (Ordinary.from_needs (.define higher first_body))
  have occurrence : From (Issued before) ⟨[],[],convert (ref 0) (ref 0) universeOne⟩ :=
    cited List.mem_cons_self
  have req : Allows C .sealed before required :=
    (from_iff C _).mp (Ordinary.from_needs (.define higher occurrence))
  have final : Allows C .sealed before secondLine :=
    (from_iff C _).mp (Ordinary.from_needs (.opaqueBody higher occurrence))
  simp only [program,DeclarationOrder.Ready,DeclarationOrder.tasks,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨first,req,final⟩

theorem scope : (publishing Label .sealed).Scoped [] program := by
  refine ⟨⟨by decide,?_⟩,?_,⟨by decide,?_⟩,trivial⟩
  · intro _ _; rfl
  · intro c h
    fin_cases c
    · exact (h List.mem_cons_self).elim
    · rfl
  · intro c h
    fin_cases c
    · exact (h List.mem_cons_self).elim
    · rfl

theorem ordinary : OriginalArticle.Ordinary number program := by
  refine ⟨?_,?_,?_,trivial⟩ <;> exact ArticleIdentity.disjoint 0 _ _

theorem runs : Execution.Checks F .sealed [] program := by
  obtain ⟨I⟩ := exists_interpretation E
  exact (ProgramSelection.original_iff number I F).mpr ⟨scope,ready I⟩


open Spec (ConstInfo AxiomPolicy Revision)
open _root_.Lean (Name)

def refer (i : Label) : Name := .num `Library i.val

theorem distinct : Function.Injective refer := by
  intro i j h
  exact Fin.ext (Name.num.inj h).2

theorem unreserved : ∀ c ∈ OriginalArticle.published program, Spec.isQuotFamily (refer c) = false := by
  intro c _
  simp [refer,Spec.isQuotFamily,Spec.quotName,Spec.quotMkName,Spec.quotLiftName,Spec.quotIndName]

abbrev T₁ : Spec.Expr := .sort (.succ .zero)
abbrev one : ConstInfo := .defnInfo (refer 0) 0 T₁ (.sort .zero) .safe
abbrev two : ConstInfo := .opaqueInfo (refer 1) 0 T₁ (.const (refer 0) []) false
abbrev afterOne := ConstantTable.extend ConstantTable.start (number.number 0) (Publication.entry one)

theorem one_read :
    OrdinaryLine.Spelling ConstantTable.start (refer 0) (FirstFamily.code number firstLine) one :=
  .definition (U := 0) (D := ConstantTable.start) (name := refer 0) (.sort (l := .succ .zero) trivial) (.sort (l := .zero) trivial)

theorem two_read :
    OrdinaryLine.Spelling afterOne (refer 1) (FirstFamily.code number secondLine) two :=
  .opaqueValue (U := 0) (name := refer 1) (.sort (l := .succ .zero) trivial)
    (.constant (ls := []) (Publication.here ConstantTable.start (number.number 0) one) (fun _ h => nomatch h))

theorem exact_result {t : Revision.Theory} {α : AxiomPolicy} {cs : List ConstInfo} {D : ConstantTable.Table}
    (copy : OriginalArticle.Copies number refer α .sealed ConstantTable.start t program cs D) :
    cs = [one,two] := by
  cases copy with
  | publish start _ _ _ tail =>
    cases ArticleIdentity.unique one_read start
    cases tail with
    | require _ more =>
      cases more with
      | publish last _ _ _ done =>
        cases ArticleIdentity.unique two_read last
        cases done
        rfl

theorem revised :
    Revision.History .standard (Revision.Theory.empty.append [one,two]) := by
  obtain ⟨I⟩ := exists_interpretation (movedFrame logic.withSplices E)
  obtain ⟨cs,_,copy,_,history,_⟩ :=
    OriginalArticle.revised (ss := program) (policy := .standard) .empty distinct (fun _ => rfl)
      (fun h => nomatch h) unreserved ordinary (runs I)
  rwa [exact_result copy] at history

theorem earlier (pg : Spec.ProjGuardPolicy) :
    Spec.TypedEnvExt true pg .standard (.empty, fun _ => False)
      (((Spec.Env.empty.extend one).extend two), fun _ => False) := by
  obtain ⟨I⟩ := exists_interpretation (movedFrame logic.withSplices E)
  obtain ⟨cs,_,copy,_,history,_⟩ :=
    OriginalArticle.earlier (E := .empty) (ss := program) (policy := .standard) pg (fun _ => False)
      distinct (fun _ => rfl) (fun h => nomatch h) unreserved ordinary (runs I)
  rw [exact_result copy] at history
  exact history


/-- The order check applies even to raw individual requests, where the
article's syntactic scope check is absent. -/
theorem first_available : OrdinaryLibrary.Supplies number afterOne [(0,firstLine)] := by
  intro c s h
  cases List.mem_singleton.mp h
  exact Publication.issued rfl one_read (FirstFamily.supported number firstLine)

/-- Revising the reference from the existing declaration to the
next name makes the check impossible. -/
theorem future_name :
    ¬ Execution.Uses F .sealed [(0,firstLine)] (saying universeOne (defined (ref 1))) := by
  intro run
  obtain ⟨I⟩ := exists_interpretation E
  have allowed := (ProgramSelection.admission_iff number I F (by simp)).mp run
  have body := ((Ordinary.definition_body I (n := 0)).mp allowed).2
  obtain ⟨e,_,read,_,_⟩ := OrdinaryLibrary.type_of number I first_available body
  change LocalSyntax.Reads afterOne 0 0 (constTree (LocalSyntax.head 0 (number.number 1) [])) e at read
  generalize eq : LocalSyntax.head 0 (number.number 1) [] = x at read
  cases read with
  | constant hit _ =>
    obtain ⟨same,_⟩ := LocalSyntax.head_unique eq
    rw [← same] at hit
    have absent : afterOne (number.number 1) = none := by kernel_rfl
    rw [absent] at hit
    cases hit

/-- An equal result after reduction does not allow the earlier
declaration to be substituted for the actual body of the second. -/
theorem changed_body (base : Revision.Theory) (α : AxiomPolicy) (D : ConstantTable.Table) :
    ¬ OriginalArticle.Copies number refer α .sealed ConstantTable.start base program
      [one,.opaqueInfo (refer 1) 0 T₁ (.sort .zero) false] D := by
  intro bad
  cases exact_result bad

theorem wrong_policy :
    ¬ Execution.Uses F .sealed [] (saying universeOne UnseenValues.assumed) := by
  intro run
  obtain ⟨I⟩ := exists_interpretation E
  exact Ordinary.no_sealed_assumption I (n := 0) (a := universeOne)
    ((ProgramSelection.admission_iff number I F (old := []) List.nodup_nil).mp run)


theorem open_accepted :
    Execution.Uses F .open [] (saying universeOne UnseenValues.assumed) := by
  obtain ⟨I⟩ := exists_interpretation E
  exact ProgramSelection.uses number I F
    ((from_iff I _).mp (Ordinary.from_needs (.assume higher)))

end
end ArticleControls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
