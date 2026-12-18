module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveObservers
public import Mettapedia.GSLT.Dynamics.NamedMergeObservation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RequiredProperties

/-!
# Which program summaries survive import of a named strategy ledger?

Distinct occurrences may request the same function. A repeated import
of the very same occurrence is idempotent. Imports act on the ledger
before method selection, not on closures already captured.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveMerge

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open PolarizedNeedInferenceService (Reply)
open ScopedMotiveReview (State good bad revised)
open ReviewImplementation (World authority)
open DependentMotiveDemand (openMotive)
open MaterialMotiveReview (Host)
open ZFSetTypeExpressionInterpretation (Environment)
open Mettapedia.GSLT.Dynamics.NamedMergeObservation
open MenuIdentification (counts)
open LiveMotiveComparison (records)
open LiveMotiveHandoff
open Atlas.RequiredProperties

variable {ι A : Type} (choose : ι → Mode) (batch : A → Finset ι)

noncomputable def menu (S : Finset ι) := S.toList.map choose

def width (i : ι) : ℕ := (choices (choose i)).length

def work (i : ι) : ℕ := calls [choose i]

def countWork (i : ι) := (width choose i,work choose i)

theorem size (S : Finset ι) :
    (pairs (menu choose S)).length = score (width choose) S := by
  rw [pairs,menu,List.length_flatMap,List.map_map,Finset.sum_map_toList]
  rfl

theorem charges (S : Finset ι) :
    calls (menu choose S) = score (work choose) S := by
  rw [calls,menu,List.map_map,List.map_map,Finset.sum_map_toList]
  unfold score
  exact Finset.sum_congr rfl fun x _ => by cases h : choose x <;> simp [work,calls,h]

theorem totals (S : Finset ι) :
    score (countWork choose) S = ((pairs (menu choose S)).length,calls (menu choose S)) := by
  rw [size,charges,Prod.ext_iff,score,Prod.fst_sum,Prod.snd_sum]
  exact ⟨rfl,rfl⟩

theorem totals_iff (S T : Finset ι) :
    score (countWork choose) S = score (countWork choose) T ↔ (menu choose S).Perm (menu choose T) := by
  rw [totals,totals,Prod.mk.injEq,LiveMotiveHandoff.size,LiveMotiveHandoff.size,
    charges_eq,charges_eq,← MenuIdentification.menu_eq,Prod.ext_iff]
  omega

variable [DecidableEq ι]

theorem split_iff (S T : Finset ι) :
    (∀ plans, (menu choose (after batch plans S)).Perm (menu choose (after batch plans T))) ↔
      memory (countWork choose) batch S = memory (countWork choose) batch T := by
  rw [← exact_iff]
  exact forall_congr' fun _ => (totals_iff ..).symm

/-- Even the coarse observer of output count alone forces full
retention if any two independently remembered inputs must merge. -/
theorem faithful {V : Type} (record : Finset ι → V)
    (read : ∀ S T, record S = record T →
      (pairs (menu choose S)).length = (pairs (menu choose T)).length)
    (merge : MergesExactly (fun S T => S ∪ T) record) :
    Function.Injective record := by
  obtain ⟨combine,eq⟩ := merge
  apply independent (width choose) record
  · intro S T same
    simpa only [size] using read S T same
  · intro S T U same
    rw [eq,eq,same]
  intro i
  cases h : choose i <;> simp [width,h,choices]

theorem state_bound {V : Type} [Fintype V] [Fintype ι] (record : Finset ι → V)
    (read : ∀ S T, record S = record T →
      (pairs (menu choose S)).length = (pairs (menu choose T)).length)
    (merge : MergesExactly (fun S T => S ∪ T) record) :
    2 ^ Fintype.card ι ≤ Fintype.card V := by
  rw [← Fintype.card_finset]
  exact Fintype.card_le_of_injective record (faithful choose record read merge)

def readTags (ps : Menu) : Multiset (Bool × Bool) := pairs ps

theorem observer : CountsOccurrences readTags ∧ IgnoresOrder readTags := by
  constructor
  · intro a same
    have := (LiveMotiveObservers.pairs_iff _ _).mp same
    exact (by decide : 1 ≠ 2) this.length_eq
  exact fun _ _ perm => (LiveMotiveObservers.pairs_iff _ _).mpr perm

theorem code_and_behaviour :
    HyperintensionalCode readTags (fun ps => (pairs ps).length) :=
  ⟨[.share,.share],[.fresh],rfl,fun eq =>
    equal_sizes.2.2 (Multiset.coe_eq_coe.mp eq)⟩

theorem tags_cannot_merge :
    ¬ MergesExactly (fun S T : Finset Bool => S ∪ T)
      (fun S => readTags (menu (fun _ => .share) S)) := by
  intro allowed
  have inj := faithful (fun _ : Bool => .share)
    (fun S => readTags (menu (fun _ => .share) S))
    (fun _ _ h => by simpa [readTags] using congrArg Multiset.card h) allowed
  have eq : ({false} : Finset Bool) = {true} := inj (by simp [menu])
  simp at eq

open LiveMotiveObservers (reports field)
open LiveMotiveHandoff (calls)

universe u

variable (host : Host.{u}) (e : Environment.{u} 6)
    (ok : ZFSetOpenMotiveReplay.valid host.heads host.constants e)
    (c d : Reply) (old now : World)

omit [DecidableEq ι] in
theorem reached (S : Finset ι) :
    ∃ cut, ∀ n ≥ cut, let saved := startMenu (a := 6) (b := 6) ids old (menu choose S) n
      ∀ a b w, ∃ bound, ∀ k ≥ bound, ∃ ss : List (State 6),
        runLater openMotive a b (𝟙 _) w saved k = some ss ∧
        records openMotive (𝟙 _) a b w (menu choose S) ss ∧
        (ss.length,ScopedActionTrace.Handoff.charges ss) = score (countWork choose) S := by
  obtain ⟨cut,enough⟩ := LiveMotiveHandoff.reached openMotive (𝟙 _) old (menu choose S)
  refine ⟨cut,fun n le a b w => ?_⟩
  obtain ⟨bound,done⟩ := enough n le a b w
  refine ⟨bound,fun k later => ?_⟩
  obtain ⟨ss,ran,_,seen,cost⟩ := done k later
  have lengths := congrArg List.length seen
  simp only [List.length_map] at lengths
  exact ⟨ss,ran,seen,(Prod.ext lengths cost).trans (totals choose S).symm⟩

/-- The measured bag is read from the interpreter run with the two
supplied budgets. Failure to attach an argument is kept distinct from
an empty list of completed answers. -/
noncomputable def experiment (S : Finset ι) (n k : ℕ) :=
  let saved := startMenu (a := 6) (b := 6) ids old (menu choose S) n
  (runLater openMotive c d (𝟙 _) now saved k).map (reports host e)

def compareAt (S T : Finset ι) :=
  ∃ cut, ∀ n ≥ cut, ∃ bound, ∀ k ≥ bound,
    experiment choose host e c d old now S n k = experiment choose host e c d old now T n k

omit [DecidableEq ι] in
theorem comparison (S T : Finset ι) (condition : Prop)
    (test : ∀ ss ts : List (State 6),
      records openMotive (𝟙 _) c d now (menu choose S) ss →
      records openMotive (𝟙 _) c d now (menu choose T) ts →
      (reports host e ss = reports host e ts ↔ condition)) :
    compareAt choose host e c d old now S T ↔ condition := by
  obtain ⟨l,L⟩ := reached choose old S
  obtain ⟨r,R⟩ := reached choose old T
  have cmp (n) (hl : n ≥ l) (hr : n ≥ r) :
      ∃ bound, ∀ k ≥ bound,
        experiment choose host e c d old now S n k = experiment choose host e c d old now T n k ↔
        condition := by
    obtain ⟨u,left⟩ := L n hl c d now
    obtain ⟨v,right⟩ := R n hr c d now
    refine ⟨max u v,fun k le => ?_⟩
    obtain ⟨ss,ls,s,_⟩ := left k (le_trans (le_max_left ..) le)
    obtain ⟨ts,rs,t,_⟩ := right k (le_trans (le_max_right ..) le)
    dsimp only [experiment]
    erw [ls,rs,Option.map_some,Option.map_some,Option.some.injEq]
    exact test _ _ s t
  constructor
  · rintro ⟨j,h⟩
    let n := max j (max l r)
    obtain ⟨x,out⟩ := h n (le_max_left ..)
    obtain ⟨y,iff⟩ := cmp n (by unfold n; omega) (by unfold n; omega)
    exact (iff _ (le_max_right x y)).mp (out _ (le_max_left ..))
  intro ok
  refine ⟨max l r,fun n le => ?_⟩
  obtain ⟨u,iff⟩ := cmp n (by omega) (by omega)
  exact ⟨u,fun k hk => (iff k hk).mpr ok⟩

include ok

theorem after_revocation (S T : Finset ι) :
    (∀ plans, compareAt choose host e c d old revised (after batch plans S) (after batch plans T)) ↔
      memory (width choose) batch S = memory (width choose) batch T := by
  rw [← exact_iff]
  apply forall_congr'
  intro plans
  apply comparison
  intro ss ts left right
  simpa only [size] using LiveMotiveObservers.merged host e c d revised ok
    (LiveMotiveObservers.revoked host e c d) left right

theorem before_revocation (different : host.Separates) (S T : Finset ι) :
    (∀ plans, compareAt choose host e good bad old authority
        (after batch plans S) (after batch plans T)) ↔
      memory (countWork choose) batch S = memory (countWork choose) batch T := by
  rw [← split_iff]
  apply forall_congr'
  intro plans
  apply comparison
  intro ss ts left right
  exact LiveMotiveObservers.separates host e good bad authority ok
    (LiveMotiveObservers.visible host e different) left right

open scoped Classical

/-- Authority may be chosen independently after selecting the methods.
A single accessible distinguishing authority suffices to force the
finer record. The empty family is excluded. -/
theorem resolution (allowed : Set World) (possible : allowed.Nonempty) (S T : Finset ι) :
    (∀ w ∈ allowed, ∀ plans, compareAt choose host e c d old w
      (after batch plans S) (after batch plans T)) ↔
    if ∃ w ∈ allowed, field host e c d w false ≠ field host e c d w true then
      memory (countWork choose) batch S = memory (countWork choose) batch T
    else memory (width choose) batch S = memory (width choose) batch T := by
  classical
  have cmp (w : World) (U V : Finset ι) :
      compareAt choose host e c d old w U V ↔
        if field host e c d w false = field host e c d w true then
          score (width choose) U = score (width choose) V
        else (menu choose U).Perm (menu choose V) := by
    apply comparison
    intro ss ts left right
    split
    · rename_i same
      simpa only [size] using LiveMotiveObservers.merged host e c d w ok same left right
    · rename_i diff
      exact LiveMotiveObservers.separates host e c d w ok diff left right
  split
  · rename_i active
    obtain ⟨w,here,diff⟩ := active
    rw [← split_iff]
    constructor
    · intro same l
      simpa only [cmp,ite_eq_right diff] using same w here l
    intro h y _ l
    rw [cmp]
    split
    · have eq := (totals_iff ..).mpr (h l)
      rw [totals,totals,Prod.mk.injEq,size,size] at eq
      exact eq.1
    exact h l
  rename_i silent
  push Not at silent
  rw [← exact_iff]
  constructor
  · obtain ⟨w,here⟩ := possible
    intro h l
    simpa only [cmp,ite_eq_left (silent w here)] using h w here l
  intro same w here l
  rw [cmp,ite_eq_left (silent w here)]
  exact same l

namespace Controls

def mode (i : Fin 3) : Mode := if i.val < 2 then .share else .fresh
def whole (_ : Unit) : Finset (Fin 3) := Finset.univ
def first : Finset (Fin 3) := {0,1}
def second : Finset (Fin 3) := {2}

omit ok in
theorem hidden : agree (width mode) whole first second := by
  rintro (_|⟨a,as⟩)
  · decide
  simp [after,whole]

omit ok in
theorem exposed : ¬ agree (countWork mode) whole first second :=
  fun h => (by decide : score (countWork mode) first ≠ score (countWork mode) second) (h [])

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveMerge
