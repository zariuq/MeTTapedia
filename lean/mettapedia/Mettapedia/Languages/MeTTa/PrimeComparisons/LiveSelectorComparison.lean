module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveReadHandoff
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorReadStrategies

/-!
# The programmed world read, compared with typed demand and a staged query

Read the actual higher-order selector program, with arbitrary accompanying
equations satisfying its match condition. The comparison observes bags of
answers, not the intervening states, scope counter, or query costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveSelectorComparison

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision SourceLanguage.ExampleComposition
open Atlas.SelectorReadStrategies (selector_read_strategies)
open LiveReadHandoff (Holds Store)
open ScopedDemand (Theory pairs completed)
open IndexedDemand (Checker collect)
open ProviderSurface (mode)

variable {Q : Theory} (allocation : ℕ → MClosed) {xs : List MClosed} {spaces : Store}

def read (Q : Theory) (s : Strategy) (spaces : Store) :=
  SharedWorld.Outcomes D Q allocation
    ⟨⟨0,0,spaces⟩,{⟨[],.eval (.apply (call (mode s))),[],[]⟩}⟩

theorem diagonal (xs : List MClosed) : diagOf xs = diagBag xs := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    unfold diagOf at *
    rw [List.map_cons,List.sum_cons,diagBag,h]

theorem selected (h : SelectorProgram Q readOperand) (ind : Holds spaces xs) (s : Strategy) :
    read allocation Q s spaces = {pairs s xs} := by
  obtain ⟨need,val,name⟩ := selector_read_strategies (supply := allocation) h xs spaces ind
  rw [diagonal] at need val
  rw [prodOf_eq] at name
  cases s with
  | eager => exact val
  | lazy => exact need
  | resample => exact name

/-- A table compiled for a different version serves exactly when
that version has the same rows up to a permutation. -/
theorem reuse_iff (h : SelectorProgram Q readOperand) (ind : Holds spaces xs)
    (api : Checker 0) (s : Strategy) (ys : List MClosed) :
    ∃ cut, ∀ n ≥ cut, let out := completed api s ys n
      out.all NeedReference.isHalted = true ∧
        (read allocation Q s spaces = {(collect ys out).1} ↔ xs.Perm ys) := by
  obtain ⟨cut,run⟩ := ScopedDemand.executed (n := 0) (v := 0) (k := 0)
    api s ys Fin.elim0 Fin.elim0 Fin.elim0
  refine ⟨cut,fun n le => ⟨(run n le).1,?_⟩⟩
  rw [selected allocation h ind,Set.singleton_eq_singleton_iff,completed,(run n le).2]
  exact ScopedDemand.determined s

theorem compared (h : SelectorProgram Q readOperand) (ind : Holds spaces xs)
    (api : Checker 0) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, let out := completed api s xs n
      out.all NeedReference.isHalted = true ∧
      read allocation Q s spaces = {(collect xs out).1} := by
  obtain ⟨cut,run⟩ := reuse_iff allocation h ind api s xs
  exact ⟨cut,fun n le => ⟨(run n le).1,(run n le).2.mpr (.refl _)⟩⟩

def expansion (Q : Theory) (s : Strategy) (spaces : Store) :=
  let call := match s with
    | .eager | .lazy => readTwin
    | .resample => readProd
  SharedWorld.Outcomes D Q allocation ⟨⟨0,0,spaces⟩,{⟨[],.eval call,[],[]⟩}⟩

theorem agrees_with_expansion (h : SelectorProgram Q readOperand) (ind : Holds spaces xs)
    (s : Strategy) : read allocation Q s spaces = expansion allocation Q s spaces := by
  rw [selected allocation h ind]
  have twins := readTwin_outcomes (Q := Q) (supply := allocation) xs ⟨0,0,spaces⟩ ind
  have product := readProd_outcomes (Q := Q) (supply := allocation) xs ⟨0,0,spaces⟩ ind
  have diag := diagonal xs
  cases s with
  | eager | lazy =>
    change ({diagBag xs} : Set _) = _
    rw [← diag]
    exact twins.symm
  | resample =>
    change ({prodBag xs xs} : Set _) = _
    rw [← LiveReadHandoff.prod_as]
    exact product.symm

theorem as_bag (h : SelectorProgram Q readOperand) (ind : Holds spaces xs) (s : Strategy) :
    read allocation Q s spaces = SurfaceDemand.answers xs (mode s) := by
  rw [selected allocation h ind]
  cases s with
  | lazy => exact (share_bag _).symm
  | eager => exact (value_bag _).symm
  | resample => exact (fresh_bag _).symm

theorem choice_iff (h : SelectorProgram Q readOperand) (ind : Holds spaces xs) :
    read allocation Q .lazy spaces = read allocation Q .resample spaces ↔ xs.length ≤ 1 := by
  rw [as_bag allocation h ind,as_bag allocation h ind]
  exact SurfaceDemand.exact_bag _

theorem support_iff (h : SelectorProgram Q readOperand) (ind : Holds spaces xs) :
    SurfaceDemand.support '' read allocation Q .lazy spaces =
      SurfaceDemand.support '' read allocation Q .resample spaces ↔
      ∀ a ∈ xs, ∀ b ∈ xs, a = b := by
  rw [as_bag allocation h ind,as_bag allocation h ind]
  exact SurfaceDemand.same_support _

open LiveReadHandoff (gather waiting)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace.Handoff (continueWith)

/-- Compare the original reached expansion with an actual new selector
invocation at the revised table, without pretending that both executions
share branch names or allocate the same scopes. -/
theorem resumed_vs_fresh (h : SelectorProgram Q readOperand)
    (w : SourceLanguage.World mkeys [] ()) (ind : Holds w.spaces xs) :
    Runs D Q allocation (LiveReadHandoff.beginAt w) (waiting w xs w.spaces) ∧
    ∃ mark, ∀ n ≥ mark, ∀ (sp' : Store) (ys : List MClosed), Holds sp' ys →
      ∃ ss, LiveReadHandoff.next xs ys (gather xs n) = some ss ∧
        ∃ cut, ∀ m ≥ cut,
          let out := continueWith LiveArity.Nested.echo ss m
          let res := LiveReadHandoff.collect xs ys out
          SharedWorld.Outcomes D Q allocation (waiting w xs sp') = {res} ∧
          (read allocation Q .resample sp' = {res} ↔ ys = [] ∨ xs.Perm ys) := by
  obtain ⟨hit,bound,law⟩ := LiveReadHandoff.continued Q allocation xs w ind
  refine ⟨hit,bound,fun n le sp' ys edited => ?_⟩
  obtain ⟨tail,ready,_,_,cut,stable⟩ := (law n le).2.2 sp' ys edited
  refine ⟨tail,ready,cut,fun m enough => ⟨(stable m enough).2,?_⟩⟩
  have source := (stable m enough).2
  have held : (LiveReadHandoff.later w xs sp').spaces seenAddr =
      ((ys.map rowOfClosed : List _) : Multiset _) := edited
  rw [waiting, prodCut_edited xs ys _ _ _ held,LiveReadHandoff.prod_as] at source
  dsimp only
  rw [selected allocation h edited,← source,Set.singleton_eq_singleton_iff,eq_comm]
  exact LiveReadHandoff.product_eq xs ys ys

section Writing

abbrev SavedRows := List (Row mkeys [] ())

/-- The later program adds one occurrence to the retained population.
For admitted rows the lookup returns the same atom at every index. -/
def again (rs : SavedRows) : List MClosed := rs.map (fun _ => atomA) ++ [atomA]

theorem after_write (rs : SavedRows) :
    ((rs ++ [wrRow2]).map (fun _ => pairAA)).sum =
      prodBag (again rs) [atomA] := by
  rw [prodBag,prodBag,add_zero]
  induction rs with
  | nil => simp [again,rowBag,pairAA,pairOf]
  | cons r rs ih =>
    rw [List.cons_append,List.map_cons,List.sum_cons,ih]
    rfl

theorem write_read (rs : SavedRows) (all : ∀ r ∈ rs, AtomRow r)
    (S : Store) (seen : S seenAddr = (rs : Multiset _)) :
    SharedWorld.Outcomes D wrQ allocation ⟨⟨3,0,S⟩,{wrCut}⟩ =
      {prodBag (again rs) [atomA]} := by
  rw [wrCut_outcomes rs all S seen,after_write]

theorem dynamic :
    Runs D wrQ allocation (Config.initial sp twoCalls) ⟨⟨3,0,wrS1⟩,{wrCut}⟩ ∧
    ∃ mark, ∀ n ≥ mark, ∀ (rs : SavedRows), (∀ r ∈ rs, AtomRow r) →
      ∀ S : Store, S seenAddr = (rs : Multiset _) →
      ∃ ss, LiveReadHandoff.next [atomA] (again rs) (gather [atomA] n) = some ss ∧
        ∃ cut, ∀ m ≥ cut,
          let out := continueWith LiveArity.Nested.echo ss m
          out.all NeedReference.isHalted = true ∧ out.length = rs.length + 1 ∧
          SharedWorld.Outcomes D wrQ allocation ⟨⟨3,0,S⟩,{wrCut}⟩ =
            {LiveReadHandoff.collect [atomA] (again rs) out} := by
  obtain ⟨mark,law⟩ := LiveReadHandoff.staged [atomA]
  refine ⟨twoCalls_reaches_cut,mark,fun n le rs all S held => ?_⟩
  obtain ⟨ss,ready,_,_,cut,stable⟩ := (law n le).2.2 (again rs)
  refine ⟨ss,ready,cut,fun m enough => ?_⟩
  obtain ⟨halt,answers,_⟩ := stable m enough
  refine ⟨halt,?_,?_⟩
  · rw [LiveReadHandoff.width answers]
    simp [again]
  rw [write_read allocation rs all S held,LiveReadHandoff.decoded _ _ _ answers,
    LiveReadHandoff.prod_as]

theorem count_exact (rs ts : SavedRows) (r : ∀ a ∈ rs, AtomRow a)
    (t : ∀ a ∈ ts, AtomRow a) (S T : Store)
    (s : S seenAddr = (rs : Multiset _)) (u : T seenAddr = (ts : Multiset _)) :
    SharedWorld.Outcomes D wrQ allocation ⟨⟨3,0,S⟩,{wrCut}⟩ =
      SharedWorld.Outcomes D wrQ allocation ⟨⟨3,0,T⟩,{wrCut}⟩ ↔ rs.length = ts.length := by
  rw [wrCut_outcomes rs r S s,wrCut_outcomes ts t T u,Set.singleton_eq_singleton_iff]
  have size (xs : SavedRows) :
      Multiset.card (xs.map (fun _ => pairAA)).sum = xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,Multiset.card_add,ih]
      simp [pairAA, Nat.add_comm]
  constructor
  · intro eq
    have same := congrArg Multiset.card eq
    simpa only [size,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using same
  · intro eq
    simp [List.map_const',eq]

end Writing

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveSelectorComparison
