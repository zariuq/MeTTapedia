module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalSubstitution
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Dependence
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Where a type-former marker can be used

A type former is introduced with two local facts, its type and its
membership in the new family. Membership matters to constructor
formation. Conversion depends on the type alone, even under further
binders, local definitions and conditional premises. The dependency
test is on the full authored inference list.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut (T)
open Articles (Terms Judged J)
open GuardedPremises (Query Facts unit empty)
open Ordinary (From)
open CodedDerivations
open LocalSubstitution (move stable)
open UnseenValues (expr convert)

namespace FormerFacts

def depends : List Nat := evaluated%
  (["admitted","checked","formed","constructors","among","fields","nested","copy","repeated"].map
    judgmentNames.idxOf)

def uses (i : Nat) := !(depends.contains i)

theorem dependencies :
    (codes.take firstOwn).all (InferenceCode.staysIn uses) = true := by
  kernel_reflexivity

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs small : Facts Judged B Γ}
    {j : J B Γ}

abbrev Needed (j : J B Γ) := uses (numberOf (k := logicText) LogicRange.logicFormers j) = true

abbrev Restricted (D : Query Judged B → Prop) (q : Query Judged B) :=
  Concerns (k := logicText) LogicRange.logicFormers uses q → D q

theorem beyond {i : Nat} (large : LogicRange.judgmentCount ≤ i) : uses i = true := by
  have inside : depends.all (Nat.blt · LogicRange.judgmentCount) = true := by kernel_reflexivity
  rw [uses,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
  intro mem
  exact Nat.not_lt_of_le large (Nat.blt_eq.mp (List.all_eq_true.mp inside i mem))

theorem goal (r : Reading logicText) (need : Needed r.body.2) :
    (codeLogic formers logic r).concludes uses = true := by
  match h : r.body.2.head.index with
  | .inl n =>
    rw [InferenceCode.concludes,LogicRange.number_of_conclusion r h]
    change uses (LogicRange.numbers.judgment r.body.2.head.index) = true at need
    rw [h] at need
    exact need
  | .inr claim =>
    have number : judgmentOf (codeLogic formers logic r).conclusion = some
        ((provedNumbers formers text.constructors text.judgments).judgment
          ((logic.declared.withTests (claims K)).judgment (carried logic.withSplices
            (both extends_logic (declared logicText.judgments) (claims H)) [] r.body.2)).head.index) :=
      judgmentOf_code _ _ _ _
    rw [InferenceCode.concludes,number]
    apply beyond
    revert h
    generalize r.body.2 = value
    obtain ⟨⟨i,σ⟩,xs⟩ := value
    rintro rfl
    have large : LogicRange.judgmentCount ≤ text.judgments.length := by decide +kernel
    exact Nat.le_trans large (Nat.le_add_right _ _)

theorem closed [DecidableEq V] (A : ClosedJudgment Judged B → Prop) :
    (pageOf logicText).Closed B (Restricted (From A)) := by
  obtain ⟨I⟩ := exists_interpretation B
  have base : (pageOf logicText).Closed B (From A) := (pageOf logicText).derivesBy_closed
  have all := ((closed_iff_readings (readings_found logic_coded.1) B I _).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) _).mp
      (((pageOf logicText).closed_logic B I _).mpr base))).2
  refine ((pageOf logicText).closed_logic B I _).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) _).mpr
      ((closed_iff_readings (readings_found logic_coded.1) B I _).mpr
        ⟨fun h _ => base.hypothesis h,?_⟩))
  intro r mem Ω σ θ hs premises here
  have used := goal r here
  have stays := List.all_eq_true.mp dependencies _ (logic_coded.2 ▸ List.mem_map_of_mem mem)
  rw [InferenceCode.staysIn,used,Bool.not_true,Bool.false_or] at stays
  refine all r mem Ω σ θ hs fun p member => ?_
  obtain ⟨q,rfl⟩ := claims_of_fitting (fitting_found fits_logic r mem) p member
  refine (requires_claim I σ θ (From A) hs q).mpr
    ((requires_claim I σ θ (Restricted (From A)) hs q).mp (premises _ member) ?_)
  change uses (LogicRange.numbers.judgment q.judgment.head.index) = true
  match h : q.judgment.head.index with
  | .inl n =>
    obtain ⟨a,atRow,key⟩ := logic_premise (F := formers) (E := logic) member h
    have passes := List.all_eq_true.mp stays a atRow
    rw [key] at passes
    exact passes
  | .inr c =>
    apply beyond
    rw [← UnseenValues.judgments_count]
    exact Nat.le_add_right _ _

theorem further (A : ClosedJudgment Judged B → Prop) : (LocalSubstitution.rules A).Holds (Restricted (From A)) := by
  intro ps goal law answers _
  refine (pageOf logicText).derivesBy_holds _ _ law ?_
  intro p mem
  rcases law with test | line
  · change (equality.instances (declared logicText.judgments)) ps goal at test
    obtain ⟨_,_⟩ := test
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    refine answers _ mem ?_
    apply beyond
    rw [← UnseenValues.judgments_count]
    exact Nat.le_add_right _ _
  · cases line
    exact (List.not_mem_nil mem).elim

theorem knows (A : ClosedJudgment Judged B → Prop) :
    Knows (fun hs j => Needed j → From A ⟨_,hs,j⟩) (Restricted (From A)) where
  assumed h _ := (pageOf logicText).derivesBy_closed.hypothesis h
  «below» := by
    intro Δ hs j bs more keep h needed
    refine Substitutive.more (move A) (Substitutive.weaken (move A) bs (h needed)) ?_
    intro _ mem
    obtain ⟨_,there,rfl⟩ := List.mem_map.mp mem
    exact keep _ there
  enough h := h

theorem retain [DecidableEq V] (proof : From A ⟨Γ,hs,j⟩) (used : Needed j)
    (keep : ∀ a ∈ hs, Needed a → a ∈ small) : From A ⟨Γ,small,j⟩ := by
  have placed := (pageOf logicText).closed_placed (knows A) (closed A)
  have read := proof _ placed ((stable A) _ _ (knows A) (further A)) Γ (unit B) small (by
    intro a mem needed
    rw [SuppliedJudgments.moved_unit]
    exact (pageOf logicText).derivesBy_closed.hypothesis (keep a mem needed))
  rw [SuppliedJudgments.moved_unit] at read
  exact read used

structure Keeps (hs small : Facts Judged B Γ) : Prop where
  subset : small ⊆ hs
  retain : ∀ a ∈ hs, Needed a → a ∈ small

theorem Keeps.refl (hs : Facts Judged B Γ) : Keeps hs hs :=
  ⟨List.Subset.refl _,fun _ mem _ => mem⟩

theorem Keeps.inside (keep : Keeps hs small) (a : T B Γ expr) :
    Keeps (Elimination.inside hs a) (Elimination.inside small a) := by
  constructor
  · intro j mem
    rcases List.mem_cons.mp mem with rfl | prior
    · exact List.mem_cons_self
    obtain ⟨_,there,rfl⟩ := List.mem_map.mp prior
    exact .tail _ (List.mem_map.mpr ⟨_,keep.subset there,rfl⟩)
  · intro j mem used
    rcases List.mem_cons.mp mem with rfl | prior
    · exact List.mem_cons_self
    obtain ⟨_,there,rfl⟩ := List.mem_map.mp prior
    exact .tail _ (List.mem_map.mpr ⟨_,keep.retain _ there used,rfl⟩)

theorem Keeps.former (keep : Keeps hs small) (a : T B Γ expr) :
    Keeps (BlockFormation.withFormer hs a) (Elimination.inside small a) := by
  have off : ¬ Needed (FieldFormation.among (B := B) (Ω := expr :: Γ) (.var .zero)) := by
    change ¬ uses LocalJudgments.memberAt = true
    decide +kernel
  exact ⟨fun _ h => .tail _ ((keep.inside a).subset h),fun j mem used =>
    (keep.inside a).retain j ((List.mem_cons.mp mem).resolve_left (fun eq => off (eq ▸ used))) used⟩

theorem Keeps.comparison [DecidableEq V] (keep : Keeps hs small) (x y t : T B Γ expr) :
    From A ⟨Γ,hs,convert x y t⟩ ↔ From A ⟨Γ,small,convert x y t⟩ :=
  ⟨fun proof => FormerFacts.retain proof (by change uses 0 = true; decide +kernel) keep.retain,
    fun proof => Substitutive.more (move A) proof (fun _ m => keep.subset m)⟩

end FormerFacts
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
