module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.WrittenReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionInstances
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationReadings
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Projection and restoration of a literal

An earlier representation supplies the entire value. A revised representation supplies its data field through the registered structure. Its use as the entire value requires a separate eta permission.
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

namespace LiteralRestoration

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open Introductions (Predicate)
open UnseenValues (head convert convertAt headSays saysAt)
open Articles (name)
open QuotientAgreement (edition tag)
open ConstructorLookup (eta)
open ContainerInstance (beneath)
open ProjectionInputs (structureAt projectAt project record)
open WrittenReading (representationAt revisedAt)
open Elimination (expandAt)
open AppliedFamily (field)
open InductiveAdmission (firstAt)
open Arithmetic (digits numeral)
open AppliedFamily (appAt)
open NumericReading (numeralAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def availableAt (τ : Parameter [] → Ty H V) (ed : T B Ω edition) (K : T B Ω expr) : J B Ω :=
  ⟨⟨.inl (judgment% "restorable"),τ⟩,.cons ed (.cons K .nil)⟩

def earlierAt (τ : Parameter [] → Ty H V) : T B Ω edition :=
  .op (.inl ⟨.declared ⟨.inl (operation% "FromShape"),τ⟩,rfl⟩) .nil

def sites : List Nat := evaluated% (["EarlierRepresentation","EtaRepresentation"].map names.idxOf)
def steps : List Nat := evaluated% (["LiteralValue","LiteralData"].map names.idxOf)

def earlier : ProjectionInputs.Rule sites :=
  let E := scope (names := [])
    [("K",expr)]
  let K : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] E ([],
    availableAt noSorts (earlierAt noSorts) K)

def etaCase : ProjectionInputs.Rule sites :=
  let E := scope (names := [])
    [("K",expr),("c",name),("k",pos),("b",expr),("C",expr)]
  let K : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 5))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (1 : Fin 5))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 5))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let C₀ : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (structureAt noSorts K c k (expandAt noSorts) b C₀)],
    availableAt noSorts (revisedAt noSorts) K)

def whole : ProjectionInputs.Rule steps :=
  let E := scope (names := [])
    [("ed",edition),("t",expr),("w",expr),("K",expr)]
  let ed : T (unknowns E) [] edition := .op (.inr (.mk (0 : Fin 4))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let w : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let K : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (representationAt noSorts t w K ed),
    premise [] (availableAt noSorts ed K)],
    convertAt noSorts t w K)

def dataField : ProjectionInputs.Rule steps :=
  let E := beneath (selection := ProjectionInputs.rulesAt steps) [("B",[expr])] <|
    scope (names := [])
    [("e",expr),("t",expr),("w",expr),("K",expr),("c",name),("k",pos),("z",eta),("b",expr),("A",expr),("B",.arrow expr expr)]
    [("B",1),("e",0),("t",0),("w",0),("K",0),("c",0),("k",0),("z",0),("b",0),("A",0),("B",0)]
  let e : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 10))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 10))) .nil
  let w : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 10))) .nil
  let K : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 10))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (4 : Fin 10))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (5 : Fin 10))) .nil
  let z : T (unknowns E) [] eta := .op (.inr (.mk (6 : Fin 10))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 10))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 10))) .nil
  let body : T (unknowns E) [expr] expr := .op (.inr (.mk (9 : Fin 10))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (convertAt noSorts e t K),
    premise [] (representationAt noSorts t w K (revisedAt noSorts)),
    premise [] (structureAt noSorts K c k z b (Returned.fieldAt noSorts A body))],
    convertAt noSorts (projectAt noSorts c k (firstAt noSorts) e)
      (projectAt noSorts c k (firstAt noSorts) w) A)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [earlier,etaCase] := by
  kernel_reflexivity

theorem read_steps :
    readings (withRules logicText (part logicText.rules steps)) = .ok [whole,dataField] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem earlier_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given earlier σ B Ω) :
    let K : T B Ω expr := kernel! θ (0 : Fin 1)
    Goes C D hs earlier σ θ ↔
      (D ⟨Ω,hs,availableAt noSorts (earlierAt noSorts) K⟩) := by
  intro K
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := availableAt (image σ) (earlierAt (image σ)) (written K))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem etaCase_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given etaCase σ B Ω) :
    let K : T B Ω expr := kernel! θ (0 : Fin 5)
    let c : T B Ω name := kernel! θ (1 : Fin 5)
    let k : T B Ω pos := kernel! θ (2 : Fin 5)
    let b : T B Ω expr := kernel! θ (3 : Fin 5)
    let C₀ : T B Ω expr := kernel! θ (4 : Fin 5)
    Goes C D hs etaCase σ θ ↔
      (D ⟨Ω,hs,structureAt noSorts K c k (expandAt noSorts) b C₀⟩ →
       D ⟨Ω,hs,availableAt noSorts (revisedAt noSorts) K⟩) := by
  intro K c k b C₀
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,structureAt (image σ) (written K) (written c) (written k) (expandAt (image σ)) (written b) (written C₀)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := availableAt (image σ) (revisedAt (image σ)) (written K))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem whole_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given whole σ B Ω) :
    let ed : T B Ω edition := kernel! θ (0 : Fin 4)
    let t : T B Ω expr := kernel! θ (1 : Fin 4)
    let w : T B Ω expr := kernel! θ (2 : Fin 4)
    let K : T B Ω expr := kernel! θ (3 : Fin 4)
    Goes C D hs whole σ θ ↔
      (D ⟨Ω,hs,representationAt noSorts t w K ed⟩ ∧
       D ⟨Ω,hs,availableAt noSorts ed K⟩ →
       D ⟨Ω,hs,convertAt noSorts t w K⟩) := by
  intro ed t w K
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,representationAt (image σ) (written t) (written w) (written K) (written ed)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,availableAt (image σ) (written ed) (written K)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := convertAt (image σ) (written t) (written w) (written K))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem dataField_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given dataField σ B Ω) :
    let e : T B Ω expr := kernel! θ (0 : Fin 10)
    let t : T B Ω expr := kernel! θ (1 : Fin 10)
    let w : T B Ω expr := kernel! θ (2 : Fin 10)
    let K : T B Ω expr := kernel! θ (3 : Fin 10)
    let c : T B Ω name := kernel! θ (4 : Fin 10)
    let k : T B Ω pos := kernel! θ (5 : Fin 10)
    let z : T B Ω eta := kernel! θ (6 : Fin 10)
    let b : T B Ω expr := kernel! θ (7 : Fin 10)
    let A : T B Ω expr := kernel! θ (8 : Fin 10)
    let body : T B (expr :: Ω) expr := kernel! θ (9 : Fin 10)
    Goes C D hs dataField σ θ ↔
      (D ⟨Ω,hs,convertAt noSorts e t K⟩ ∧
       D ⟨Ω,hs,representationAt noSorts t w K (revisedAt noSorts)⟩ ∧
       D ⟨Ω,hs,structureAt noSorts K c k z b (Returned.fieldAt noSorts A body)⟩ →
       D ⟨Ω,hs,convertAt noSorts (projectAt noSorts c k (firstAt noSorts) e)
      (projectAt noSorts c k (firstAt noSorts) w) A⟩) := by
  intro e t w K c k z b A body
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written e) (written t) (written K)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,representationAt (image σ) (written t) (written w) (written K) (revisedAt (image σ))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,structureAt (image σ) (written K) (written c) (written k) (written z) (written b) (Returned.fieldAt (image σ) (written A) (writtenAtVar body))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenAtVar_eq])
  · exact .trans (b := convertAt (image σ) (projectAt (image σ) (written c) (written k) (firstAt (image σ)) (written e))
      (projectAt (image σ) (written c) (written k) (firstAt (image σ)) (written w)) (written A))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

inductive CanRestore (D : Predicate B) : Predicate B
  | old {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (K : T B Ω expr) :
      CanRestore D ⟨Ω,hs,availableAt noSorts (earlierAt noSorts) K⟩
  | newer {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (K : T B Ω expr) (c : T B Ω name) (k : T B Ω pos) (b C : T B Ω expr) :
      D ⟨Ω,hs,record K c k (expandAt noSorts) b C⟩ →
      CanRestore D ⟨Ω,hs,availableAt noSorts (revisedAt noSorts) K⟩

theorem permissions : Introductions.ReadingOf (B := B) (judgment% "restorable") sites CanRestore where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ s
    cases s with
    | old => exact .old _
    | newer _ _ _ _ _ step => exact .newer _ _ _ _ _ (lift _ step)
  exactRead := by
    intro I D
    rw [Introductions.selected read (by kernel_reflexivity) I D]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨a,b⟩ _ step
      cases step with
      | @old Ω hs K => exact (earlier_use hs noSorts (one (kernel! K))).mp (a _ _ _ hs)
      | @newer Ω hs K c k v U ok =>
        exact (etaCase_use hs noSorts
          (Fin.cons (kernel! K) (four (kernel! c) (kernel! k) (kernel! v) (kernel! U)))).mp
          (b _ _ _ hs) ok
    · intro use
      exact ⟨fun _ σ θ hs => (earlier_use hs σ θ).mpr (use (.old _)),
        fun _ σ θ hs => (etaCase_use hs σ θ).mpr (fun proof => use (.newer _ _ _ _ _ proof))⟩

variable {L : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {K b U e t w A : T B Ω expr} {ed : T B Ω edition} {c : T B Ω name} {k : T B Ω pos}
    {z : T B Ω eta} {body : T B (expr :: Ω) expr}

theorem revised_iff (clean : ∀ j, L j → Introductions.Clear (judgment% "restorable") j)
    (quiet : ∀ j ∈ hs, Introductions.Clear (judgment% "restorable") j) :
    From L ⟨Ω,hs,availableAt noSorts (revisedAt noSorts) K⟩ ↔
      ∃ c k b U, From L ⟨Ω,hs,record K c k (expandAt noSorts) b U⟩ := by
  rw [permissions.recover clean quiet rfl]
  constructor
  · intro step
    cases step with
    | newer _ c k b U ok => exact ⟨c,k,b,U,ok⟩
  · rintro ⟨c,k,b,U,ok⟩
    exact .newer _ _ _ _ _ ok

theorem restore (representation : From L ⟨Ω,hs,representationAt noSorts t w K ed⟩)
    (permission : CanRestore (From L) ⟨Ω,hs,availableAt noSorts ed K⟩) :
    From L ⟨Ω,hs,convert t w K⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From L) read_steps (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I whole List.mem_cons_self
  exact (whole_use hs noSorts (four (kernel! ed) (kernel! t) (kernel! w) (kernel! K))).mp
    (hold _ _ _ hs) ⟨representation,permissions.generate (pageOf logicText).derivesBy_closed permission⟩

theorem data_only (same : From L ⟨Ω,hs,convert e t K⟩)
    (representation : From L ⟨Ω,hs,representationAt noSorts t w K (revisedAt noSorts)⟩)
    (structureAtHead : From L ⟨Ω,hs,record K c k z b (field A body)⟩) :
    From L ⟨Ω,hs,convert (project c k first e) (project c k first w) A⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From L) read_steps (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I dataField (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (dataField_use hs noSorts
    (Fin.cons (kernel! e) (Fin.cons (kernel! t)
          (Fin.cons (kernel! w) (Fin.cons (kernel! K)
            (Fin.cons (kernel! c) (Fin.cons (kernel! k)
            (four (kernel! z) (kernel! b) (kernel! A) (kernel! body))))))))).mp
    (hold _ _ _ hs) ⟨same,representation,structureAtHead⟩

end

end LiteralRestoration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
