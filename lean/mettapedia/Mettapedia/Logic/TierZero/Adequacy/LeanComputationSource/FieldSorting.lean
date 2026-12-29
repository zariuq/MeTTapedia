module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldIndices
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The sort of a proof field under binders

The parameter assumptions can appear anywhere among the local facts.
The original sort equality and conversion inferences suffice to type
a field at Prop when its declared universe is equal to zero.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace FieldSorting
open Elimination (inside under)
open UnseenValues (convert convertAt prop sortAt)
open LevelAgreement (parameters context hypotheses equation)
open FieldLevels (origin)
open Mettapedia.GSLT.LanguageDef
open LogicRange (numbers assumed)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  (X : Places V) (M : Places B.Names) (Δ : List (Ty H V)) {U : Nat}
  {hs : Facts Articles.Judged B (context Δ U)}

/-- Moving under one more term binder shifts all universe variables.
The numbering used to represent declarations stays fixed. -/
theorem push_parameter (U i : Nat) :
    under (parameters (B := B) X M Δ U i) = parameters X M (expr :: Δ) U i := by
  apply (coding numbers X M).tree_injective
  change LevelAgreement.tree X M (under (parameters (B := B) X M Δ U i)) =
    LevelAgreement.tree X M (parameters (B := B) X M (expr :: Δ) U i)
  refine Eq.trans ?_ (LevelAgreement.code_parameter (B := B) X M (expr :: Δ) U i).symm
  by_cases inRange : i < U
  · obtain ⟨x,idx⟩ := (coding numbers X M).exists_variable
      (Γ := context Δ U) (s := level) (i := Δ.length + i) (by
        rw [List.getElem?_map,context,List.getElem?_append_right (Nat.le_add_right _ _)]
        simp [inRange])
    have same : parameters (B := B) X M Δ U i = .var x := by
      apply (coding numbers X M).tree_injective
      exact (LevelAgreement.code_parameter X M Δ U i).trans (by
        rw [LevelAgreement.positions,ite_eq_left inRange]
        exact congrArg SignatureIndexedABT.Term.idx idx.symm)
    rw [same,LevelAgreement.positions,ite_eq_left inRange,List.length_cons]
    change SignatureIndexedABT.Term.idx (CommonABT.index (S := ParametricSource.ParameterTerms Articles.Terms B) x + 1) = _
    rw [idx,Nat.add_right_comm]
  · simp only [parameters,inRange,↓reduceDIte,LevelAgreement.positions,↓reduceIte]
    rfl

theorem push_support (present : hypotheses X M Δ U ⊆ hs) (a : T B (context Δ U) expr) :
    hypotheses X M (expr :: Δ) U ⊆ inside hs a := by
  intro j mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  let t := parameters (B := B) X M Δ U i
  have seen : LevelAgreement.equation t t ∈ hs := present (List.mem_map.mpr ⟨i,hi,rfl⟩)
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,seen,?_⟩)
  change LevelAgreement.equation (under t) (under t) = _
  rw [show under t = _ from push_parameter X M Δ U i]
  rfl

variable {D : Query Articles.Judged B → Prop}

theorem same_level (closed : (pageOf logicText).Closed B D)
    (present : hypotheses X M Δ U ⊆ hs) {u v : VLevel}
    (valid : LevelInferences.Equal U u v) :
    D ⟨context Δ U,hs,sameLevel (origin X M Δ U u) (origin X M Δ U v)⟩ := by
  apply (hasTree_iff (N := numbers) (X := X) (M := M) _).mp
  rw [show sameLevel (origin X M Δ U u) (origin X M Δ U v) =
    LevelAgreement.goal (B := B) X M Δ U u v from rfl,LevelAgreement.code_goal]
  refine (inNumbers_recorded (N := numbers) (X := X) (M := M) (D := D) (hs := hs) _).mp ?_
  refine derived_of_equal (LevelAgreement.cover.available X M closed)
    (assumed X M closed) LevelAgreement.known valid (fun i => ?_)
  refine ⟨(LevelAgreement.stands X M closed Δ U [] i).sorted,?_⟩
  intro Γ is
  by_cases inRange : i < U
  · refine assumed X M closed _ _ _ (List.mem_append_right _ (List.mem_map_of_mem ?_))
    have previous : _ ∈ LevelAgreement.written X M (hypotheses X M Δ U) :=
      (LevelAgreement.code_hypotheses X M Δ U).symm ▸
        List.mem_map_of_mem (List.mem_range.mpr inRange)
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp previous
    rw [← eq]
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    exact List.mem_map_of_mem (List.mem_map_of_mem (present hv))
  · simp only [LevelAgreement.positions,ite_eq_right inRange]
    exact LevelAgreement.zero_always X M closed _ _

def sites : List Nat := evaluated% (["SortEq","Conv"].map names.idxOf)
abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

noncomputable section

def riseAt (τ : Parameter [] → Ty H V) (l : T B Ω level) : T B Ω level :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:succ"), τ⟩, rfl⟩) (.cons l .nil)

abbrev sort (l : T B Ω level) := sortAt noSorts l

def sortRule : Rule :=
  let E := scope (names := []) [("l",level),("m",level)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let m : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (sameLevel l m)],convert (sort l) (sort m) (sort (riseAt noSorts l)))

def conversionRule : Rule :=
  let E := scope (names := []) [("A",expr),("B",expr),("u",level),("e",expr),("f",expr)]
  let a : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 5))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 5))) .nil
  let x : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (convert a b (sort u)),premise [] (convert x y a)],convert x y b)

abbrev both := [sortRule,conversionRule]
theorem read : readings (withRules logicText sourceRules) = .ok both := by kernel_reflexivity

theorem present : both = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))
end

private def five {P : Fin 5 → Type} (x : P 0) (y : P 1) (z : P 2) (u : P 3) (v : P 4) :
    ∀ i, P i := fun | 0 => x | 1 => y | 2 => z | 3 => u | 4 => v

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} 

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem sort_use (θ : Given sortRule σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 2)
    let m : T B Ω level := kernel! θ (1 : Fin 2)
    Goes C D hs sortRule σ θ ↔
      (D ⟨Ω,hs,sameLevel l m⟩ →
       D ⟨Ω,hs,convert (sort l) (sort m) (sort (riseAt noSorts l))⟩) := by
  intro l m
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,sameLevelAt (image σ) (written l) (written m)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := convertAt (image σ) (sortAt (image σ) (written l))
      (sortAt (image σ) (written m)) (sortAt (image σ) (riseAt (image σ) (written l))))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq])

theorem conversion_use (θ : Given conversionRule σ B Ω) :
    let a : T B Ω expr := kernel! θ (0 : Fin 5)
    let b : T B Ω expr := kernel! θ (1 : Fin 5)
    let u : T B Ω level := kernel! θ (2 : Fin 5)
    let x : T B Ω expr := kernel! θ (3 : Fin 5)
    let y : T B Ω expr := kernel! θ (4 : Fin 5)
    Goes C D hs conversionRule σ θ ↔
      (D ⟨Ω,hs,convert a b (sort u)⟩ ∧ D ⟨Ω,hs,convert x y a⟩ → D ⟨Ω,hs,convert x y b⟩) := by
  intro a b u x y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written a) (written b)
      (sortAt (image σ) (written u))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written x) (written y) (written a)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := convertAt (image σ) (written x) (written y) (written b))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq])
end

theorem rules (closed : (pageOf logicText).Closed B D) (I : GuardedPremises.Interpretation B) :
    sortRule.Holds B I D ∧ conversionRule.Holds B I D := by
  have all := ((closed_iff_readings (readings_found logic_coded.1) B I D).mp ((closedOf_split _ I
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B I D).mpr closed))).2
  have hit : ∀ r ∈ both, r.Holds B I D := by
    rw [present,List.forall_mem_map]
    exact fun r h => all r (mem_of_part h)
  exact ⟨hit _ List.mem_cons_self,hit _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem change_type (closed : (pageOf logicText).Closed B D) {ts : Facts Articles.Judged B Ω}
    {a b x y : T B Ω expr} {u : T B Ω level}
    (types : D ⟨Ω,ts,convert a b (sort u)⟩) (typed : D ⟨Ω,ts,convert x y a⟩) :
    D ⟨Ω,ts,convert x y b⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  exact (conversion_use ts noSorts (five (kernel! a) (kernel! b) (kernel! u) (kernel! x) (kernel! y))).mp
    ((rules closed I).2 _ _ _ ts) ⟨types,typed⟩

theorem change_level (closed : (pageOf logicText).Closed B D) {ts : Facts Articles.Judged B Ω}
    {l m : T B Ω level} {x y : T B Ω expr}
    (same : D ⟨Ω,ts,sameLevel l m⟩) (typed : D ⟨Ω,ts,convert x y (sort l)⟩) :
    D ⟨Ω,ts,convert x y (sort m)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  exact change_type closed
    ((sort_use ts noSorts (two (kernel! l) (kernel! m))).mp ((rules closed I).1 _ _ _ ts) same) typed

variable {A : ClosedJudgment Articles.Judged B → Prop}

theorem proof (present : hypotheses X M Δ U ⊆ hs) {u : VLevel}
    (wf : u.WF U) (low : u ≈ .zero) {a : T B (context Δ U) expr}
    (typed : From A ⟨context Δ U,hs,convert a a (sort (origin X M Δ U u))⟩) :
    From A ⟨context Δ U,hs,convert a a prop⟩ := by
  have closed : (pageOf logicText).Closed B (From A) := (pageOf logicText).derivesBy_closed
  have levels := same_level X M Δ closed present
    (LevelInferences.equal_iff.mpr ⟨wf,show VLevel.zero.WF U from trivial,low⟩)
  exact change_level closed levels typed

end FieldSorting
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
