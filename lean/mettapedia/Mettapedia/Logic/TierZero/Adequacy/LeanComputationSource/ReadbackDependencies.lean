module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackGuards
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackGuards
import all Init.Data.Repr
import all Lean.Level

/-!
# Closure of the available primitive judgments

If a family of judgments can only be obtained from a smaller set
of initial authorizations, their absence follows by induction. The
lemma applies even when the rules referring to one another form a
cycle. Every guard is checked in the very context of the conclusion.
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
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

namespace ReadbackGuards

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {tags roots sites : List Nat}

def depends (tags roots sites : List Nat) :=
  (codes.take firstOwn).zipIdx.all fun c => !(judgmentOf c.1.conclusion).any tags.contains ||
    (judgmentOf c.1.conclusion).any roots.contains || sites.contains c.2

structure Chains (tags roots sites : List Nat) : Prop where
  cover : depends tags roots sites = true
  positions : sites.all (Nat.blt · logicText.rules.length) = true
  guarded : checks tags sites = true

theorem Chains.trace (chain : Chains tags roots sites) {r : Reading logicText}
    (mem : r ∈ found logicText) {n : Fin LogicRange.judgmentCount}
    (target : r.body.2.head.index = .inl n) (hit : n.val ∈ tags) :
    n.val ∈ roots ∨ needs tags r = true := by
  obtain ⟨i,there⟩ := List.getElem?_of_mem mem
  have code : (codes.take firstOwn)[i]? = some (codeLogic formers logic r) := by
    rw [← logic_coded.2,List.getElem?_map,there]
    rfl
  have claimed := List.all_eq_true.mp chain.cover (codeLogic formers logic r,i) (List.mem_zipIdx_iff_getElem?.mpr code)
  have has := List.contains_iff_mem.mpr hit
  rw [LogicRange.number_of_conclusion r target,Option.any_some,Option.any_some,has,Bool.not_true,
    Bool.false_or,Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem] at claimed
  exact claimed.imp_right fun h => at_sites chain.positions chain.guarded
    (List.mem_filterMap.mpr ⟨i,h,there⟩)

def Avoids (tags : List Nat) (q : Query Judged (Names N)) :=
  Locals q.hypotheses → ¬ Tagged tags q.conclusion

def internal (tags : List Nat) :=
  [0,1,2,3,LocalJudgments.memberAt].all fun n => !(tags.contains n)

theorem assumptions (away : internal tags = true) {j : J (Names N) Ω} (localFact : ContextualAssumptions.Local j) :
    ¬ Tagged tags j := by
  rintro ⟨n,eq,mem⟩
  have small : n.val ∈ [0,1,2,3,LocalJudgments.memberAt] := by
    cases localFact <;> cases eq <;> simp only [List.mem_cons,List.not_mem_nil] <;> tauto
  have free := List.all_eq_true.mp away _ small
  rw [List.contains_iff_mem.mpr mem] at free
  cases free

theorem Chains.closed (chain : Chains tags roots sites) (away : internal tags = true)
    (none : Without roots old) :
    (pageOf logicText).Closed (Names N) fun q => From (Issued old) q ∧ Avoids tags q := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have original : (pageOf logicText).Closed (Names N) (From (Issued old)) :=
    (pageOf logicText).derivesBy_closed
  refine ((pageOf logicText).closed_logic (Names N) I _).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) _).mpr
      ((closed_iff_readings (readings_found logic_coded.1) (Names N) I _).mpr
        ⟨fun h => ⟨original.hypothesis h,fun atH => assumptions away (atH _ h)⟩,?_⟩))
  intro r mem Γ σ θ facts ps
  have source := supported I mem Γ σ θ facts (project mem ps)
  refine ⟨source,?_⟩
  rintro localFacts ⟨n,eq,hit⟩
  rcases chain.trace mem eq hit with initial | guard
  · exact none localFacts source ⟨_,eq,initial⟩
  obtain ⟨j,h,tag⟩ := premise guard ps
  exact h.2 localFacts tag

theorem Chains.exclude (chain : Chains tags roots sites) (away : internal tags = true)
    (foreign : ∀ j, Issued old j → ¬ Tagged tags j) (none : Without roots old) :
    Without tags old := by
  intro Ω hs j locals seen
  refine (seen _ (chain.closed away none) ?_).2 locals
  intro ps goal law all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),?_⟩
  rintro _ ⟨i,eq,hit⟩
  rcases law with test | line
  · cases test; cases eq
  · cases line with
    | line _ present => exact foreign _ present ⟨i,eq,hit⟩

def guardedSites (tags roots : List Nat) :=
  ((codes.take firstOwn).zipIdx.filter fun c => (judgmentOf c.1.conclusion).any tags.contains &&
    !(judgmentOf c.1.conclusion).any roots.contains).map Prod.snd

def numberSource : List Nat := evaluated% [judgmentNames.idxOf "numerals"]
def instanceSource : List Nat := evaluated% [judgmentNames.idxOf "instance"]
def family : List Nat := evaluated%
  (["issued","says","instance","numerals","representation"].map judgmentNames.idxOf)
def numberSites : List Nat := evaluated% (guardedSites numeric numberSource)
def instanceSites : List Nat := evaluated% (guardedSites fields instanceSource)
def familySites : List Nat := evaluated% (guardedSites family [])

theorem numbers : Chains numeric numberSource numberSites :=
  ⟨by kernel_reflexivity,by kernel_reflexivity,by kernel_reflexivity⟩

theorem records_at : Chains fields instanceSource instanceSites :=
  ⟨by kernel_reflexivity,by kernel_reflexivity,by kernel_reflexivity⟩

theorem no_numbers (none : Without numberSource old) : Without numeric old :=
  numbers.exclude (by kernel_reflexivity)
    (by rintro _ ⟨_,_,rfl⟩ ⟨_,eq,hit⟩; cases eq; exact (by decide +kernel : 5 ∉ numeric) hit) none

theorem no_records (none : Without instanceSource old) : Without fields old :=
  records_at.exclude (by kernel_reflexivity)
    (by rintro _ ⟨_,_,rfl⟩ ⟨_,eq,hit⟩; cases eq; exact (by decide +kernel : 5 ∉ fields) hit) none

theorem empty : Chains family [] familySites :=
  ⟨by kernel_reflexivity,by kernel_reflexivity,by kernel_reflexivity⟩

theorem none : Without (N := N) family [] :=
  empty.exclude (by kernel_reflexivity) (by rintro _ ⟨_,h,_⟩; cases h)
    (by rintro _ _ _ _ _ ⟨_,_,h⟩; cases h)

theorem Without.restrict (absence : Without tags old) (small : roots ⊆ tags) :
    Without roots old := by
  rintro Ω hs j locals seen ⟨i,eq,h⟩
  exact absence locals seen ⟨i,eq,small h⟩

theorem initial (R : Book N U) {D : ReadbackScope.Reader N U R.names} (C : GuardedPremises.Interpretation (Names N)) (start : R.old = []) :
    R.Steps C CoreReadback.primitives D := by
  have quiet : Without family R.old := start.symm ▸ none
  have num : Without numberSource R.old := quiet.restrict (by decide +kernel)
  have recs : Without instanceSource R.old := quiet.restrict (by decide +kernel)
  refine R.append C (R.append C (R.append C (R.append C (R.append C ?_ ?_)
    (records R C (no_records recs))) ?_) (arithmetic R C (no_numbers num))) ?_
  all_goals exact excluded R C quiet (by kernel_reflexivity) (by kernel_reflexivity)

end
end ReadbackGuards
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
