module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionHandoff
public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveArity
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedDemand

/-!
# Changing a space after the first read

The source reaches the open second query at a fresh name per
occurrence. The target runs two separately compiled stages; its first
cut is independent of every later table. Compare the resulting bags
of closed pairs, including duplicates and empty tables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveReadHandoff

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open PolarizedNeedMachine
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision SourceLanguage.ExampleComposition
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ScopedActionTrace
open IndexedDemand (token addresses lookup)
open LiveArity.Nested (echo api0 pick stop pick_typed)

abbrev State := Handoff.State Tower.Head Operation Event Empty Empty 0

def tag (_ : Operation) : Option Event := none
def select {n : ℕ} : List MClosed → ScopedComputation.Code Tower.Head Operation n
  | [] => .returnValue stop
  | _ :: xs => pick (addresses xs)

abbrev Ans := Reading Tower.Head Event 0
abbrev Script (n : ℕ) := ScopedComputation.Code Tower.Head Operation n

/-- A nonempty terminal marker is needed even for an empty query.
It denotes no binding and never causes an actual second scan. -/
def nextTable (xs ys : List MClosed) := if xs.isEmpty then [] else ys

def first (xs : List MClosed) : Closure Tower.Head Operation Event 0 :=
  ⟨0,0,0,compile tag (select xs),Fin.elim0,Fin.elim0,Fin.elim0⟩

def gather (xs : List MClosed) (fuel : ℕ) : List State := run api0 (first xs) fuel

def next (xs ys : List MClosed) (ss : List State) :=
  Handoff.transfer tag (n := 0) Fin.elim0 (v := 0) Fin.elim0 (k := 0) Fin.elim0
    (select (nextTable xs ys)) ss

def tokens : List MClosed → List (Tower.Tm 0)
  | [] => [stop]
  | _ :: xs => (0 :: addresses xs).map token

def values (xs ys : List MClosed) :=
  (tokens xs).flatMap fun x => (tokens (nextTable xs ys)).map (Tm.pair x)

theorem typed (xs : List MClosed) {n : ℕ} (Γ : Tower.Ctx n) :
    LiveArity.Nested.Typed Γ (select xs) := by
  cases xs
  · exact .returnValue (NativeWireData.encode_typing _ _)
  · exact pick_typed _ _

theorem has_type (xs ys : List MClosed) :
    ScopedComputation.Typing NativeWireData.rules signature .nil
      (.sequenceSigma (select xs) (select (nextTable xs ys)))
      (Tm.sigma NativeWireData.dataType NativeWireData.dataType) :=
  .sequenceSigma (.sigmaForm (NativeWireData.dataType_formed _) (.sort _)
    (NativeWireData.dataType_formed _) (.sort _) (.sorts ..)) (.sort _) (typed _ _) (typed _ _)

theorem result {n : ℕ} (σ : Sub Tower.Head n 0) (xs : List MClosed) :
    (plan tag echo σ (select xs)).readings.map Reading.answer = tokens xs ∧
    (plan tag echo σ (select xs)).cost = 0 := by
  cases xs with
  | nil => simp [select,plan,Plan.ret,tokens,stop]
  | cons _ xs => exact LiveArity.Nested.list_read σ 0 (addresses xs)

def initialPlan (xs : List MClosed) : Plan Tower.Head Event 0 :=
  plan tag echo Fin.elim0 (select (n := 0) xs)

def allResults (xs ys : List MClosed) :=
  (initialPlan xs).seq true
    (Handoff.continuation tag Fin.elim0 echo (select (n := 1) (nextTable xs ys)))

theorem computes (xs ys : List MClosed) :
    (allResults xs ys).readings.map Reading.answer = values xs ys ∧
    (allResults xs ys).cost = 0 := by
  have one : (initialPlan xs).readings.map Reading.answer = tokens xs ∧
      (initialPlan xs).cost = 0 := result (n := 0) Fin.elim0 xs
  constructor
  · rw [values,← one.1]
    simp only [allResults,Plan.seq,List.map_flatMap,List.flatMap_map]
    congr 1
    funext r
    unfold Handoff.continuation
    rw [← (result (consSub r.answer (n := 0) Fin.elim0) (nextTable xs ys)).1]
    simp only [List.map_map,Function.comp_def,Plan.combine,Plan.pairIf,ite_true]
  · have cost (x : Tower.Tm 0) :=
      (result (consSub x (n := 0) Fin.elim0) (nextTable xs ys)).2
    simp [allResults,Plan.seq,one.2,Handoff.continuation,cost]

def contents (ss : List State) := (ss.map inspect).map (Option.map Reading.answer)

open NeedReference

theorem contents_eq {ss : List State} {rs : List Ans}
    (seen : ss.map inspect = rs.map some) :
    contents ss = (rs.map Reading.answer).map some := by
  rw [contents,seen,List.map_map,List.map_map]
  rfl

theorem staged (xs : List MClosed) :
    ∃ mark, ∀ n ≥ mark, let before := gather xs n
    before.all isHalted = true ∧ contents before = (tokens xs).map some ∧
      ∀ ys, ∃ handoff, next xs ys before = some handoff ∧
        before.map Machine.world = handoff.map Machine.world ∧
        before.map Machine.work = handoff.map Machine.work ∧
        ∃ cut, ∀ m ≥ cut,
          let out := Handoff.continueWith echo handoff m
          out.all isHalted = true ∧ contents out = (values xs ys).map some ∧
          Handoff.charges out = 0 := by
  have runs : Realizes api0 (first xs) (initialPlan xs) :=
    realize_compile tag echo (select (n := 0) xs) Fin.elim0 (v := 0) Fin.elim0 (k := 0) Fin.elim0
  obtain ⟨mark,h⟩ := Handoff.stages runs
  refine ⟨mark,fun n le => ?_⟩
  obtain ⟨done,seen,_,rest⟩ := h n le
  have old := contents_eq seen
  have one : (initialPlan xs).readings.map Reading.answer = tokens xs :=
    (result (n := 0) Fin.elim0 xs).1
  rw [one] at old
  refine ⟨done,old,fun ys => ?_⟩
  obtain ⟨after,ready,same,work,cut,law⟩ :=
    rest (n := 0) (v := 0) (k := 0) tag Fin.elim0 Fin.elim0 Fin.elim0 echo
      (select (nextTable xs ys))
  refine ⟨after,ready,same,work,cut,fun m enough => ?_⟩
  obtain ⟨ok,rows,cost⟩ := law m enough
  obtain ⟨answers,price⟩ := computes xs ys
  exact ⟨ok,(contents_eq rows).trans (congrArg (List.map some) answers),cost.trans price⟩

def takePair (xs ys : List MClosed) : Option (Tower.Tm 0) → Option (Set MClosed)
  | some (.pair x y) => return pairOf (← lookup xs x) (← lookup ys y)
  | _ => none

def collect (xs ys : List MClosed) (ss : List State) : Multiset (Set MClosed) :=
  (contents ss).filterMap (takePair xs ys)

theorem read_one (x : MClosed) (xs : List MClosed) (a : Tower.Tm 0)
    (ok : a ∈ tokens (x::xs)) :
    lookup (x::xs) a = some (IndexedDemand.tag x xs a) :=
  IndexedDemand.lookup_ok x xs a ok

theorem tokens_exact (xs : List MClosed) :
    (tokens xs).filterMap (lookup xs) = xs := by
  cases xs with
  | nil => simp [tokens,stop,lookup]
  | cons x xs =>
    exact (List.filterMap_eq_map_iff_forall_eq_some.mpr (read_one x xs)).trans
      (IndexedDemand.read_all x xs)

theorem one_column (xs ys : List MClosed) (t : Tower.Tm 0) :
    (((tokens ys).map (Tm.pair t)).map some).filterMap (takePair xs ys) =
      match lookup xs t with
      | none => []
      | some x => ys.map (pairOf x) := by
  rw [List.filterMap_map,List.filterMap_map]
  cases h : lookup xs t with
  | none => simp [Function.comp_def,takePair,h]
  | some x =>
    change _ = ys.map (pairOf x)
    have eq := congrArg (List.map (pairOf x)) (tokens_exact ys)
    rw [List.map_filterMap] at eq
    refine Eq.trans (List.filterMap_congr ?_) eq
    intro i _
    simp [takePair,h]
    cases lookup ys i <;> rfl

theorem tables (xs ys : List MClosed) :
    ((values xs ys).map some).filterMap (takePair xs ys) =
      xs.flatMap (fun x => ys.map (pairOf x)) := by
  cases xs with
  | nil => simp [values,tokens,stop,nextTable,takePair,lookup]
  | cons x xs =>
    change (((tokens (x::xs)).flatMap fun a => (tokens ys).map (Tm.pair a)).map some).filterMap
      (takePair (x::xs) ys) = _
    rw [List.map_flatMap,List.filterMap_flatMap]
    simp only [one_column]
    have aux (ts : List (Tower.Tm 0)) :
        (ts.flatMap fun a => match lookup (x::xs) a with
          | none => [] | some b => ys.map (pairOf b)) =
        (ts.filterMap (lookup (x::xs))).flatMap (fun a => ys.map (pairOf a)) := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        rw [List.filterMap_cons,List.flatMap_cons,ih]
        cases lookup (x::xs) t <;> simp
    rw [aux,tokens_exact]

theorem prod_as (xs ys : List MClosed) :
    (xs.map (prodAnswer ys)).sum = prodBag ys xs := by
  have row (x : MClosed) : prodAnswer ys x = rowBag x ys := by
    induction ys with
    | nil => simp [prodAnswer,rowBag]
    | cons y ys ih =>
      unfold prodAnswer at *
      rw [List.map_cons,List.sum_cons,ih,rowBag]
      rfl
  induction xs with
  | nil => simp [prodBag]
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,row,prodBag]

theorem bag (xs ys : List MClosed) :
    ((xs.flatMap fun x => ys.map (pairOf x)) : Multiset (Set MClosed)) = prodBag ys xs := by
  have row (x : MClosed) : (ys.map (pairOf x) : Multiset (Set MClosed)) = rowBag x ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,← Multiset.cons_coe,rowBag,← ih,Multiset.singleton_add]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,← Multiset.coe_add,row,ih,prodBag]

variable (Q : SourceLanguage.Program mkeys [] () MTy) (allocation : ℕ → MClosed)

abbrev Store := MClosed → Multiset (Row mkeys [] ())

def Holds (spaces : Store) (xs : List MClosed) :=
  spaces seenAddr = ((xs.map rowOfClosed : List _) : Multiset _)

def later (w : SourceLanguage.World mkeys [] ()) (xs : List MClosed) (s : Store) :
    SourceLanguage.World mkeys [] () := ⟨w.scope + 1 + xs.length,w.handles,s⟩

def waiting (w : SourceLanguage.World mkeys [] ()) (xs : List MClosed) (s : Store) :
    Config mkeys [] () MTy :=
  ⟨later w xs s,prodCut w.scope (w.scope+1) xs⟩

def beginAt (w : SourceLanguage.World mkeys [] ()) : Config mkeys [] () MTy :=
  ⟨w,{⟨[],.eval readProd,[],[]⟩}⟩

theorem decoded (xs ys : List MClosed) (ss : List State)
    (read : contents ss = (values xs ys).map some) :
    collect xs ys ss = (xs.map (prodAnswer ys)).sum := by
  rw [collect,read,tables,bag,prod_as]

/-- The first cut is reached on both sides before choosing either
the edited space or its list presentation. -/
theorem continued (xs : List MClosed) (w : SourceLanguage.World mkeys [] ())
    (held : Holds w.spaces xs) :
    Runs D Q allocation (beginAt w) (waiting w xs w.spaces) ∧
    ∃ mark, ∀ n ≥ mark, let before := gather xs n
    before.all isHalted = true ∧ contents before = (tokens xs).map some ∧
      ∀ (spaces : Store) (ys : List MClosed), Holds spaces ys →
        ∃ handoff, next xs ys before = some handoff ∧
          before.map Machine.world = handoff.map Machine.world ∧
          before.map Machine.work = handoff.map Machine.work ∧
          ∃ cut, ∀ m ≥ cut, let out := Handoff.continueWith echo handoff m
          out.all isHalted = true ∧
          SharedWorld.Outcomes D Q allocation (waiting w xs spaces) = {collect xs ys out} := by
  obtain ⟨mark,ok⟩ := staged xs
  refine ⟨readProd_reaches_cut xs w held,mark,fun n le => ?_⟩
  obtain ⟨done,seen,nextFor⟩ := ok n le
  refine ⟨done,seen,fun spaces ys edit => ?_⟩
  obtain ⟨after,ready,same,work,endAt,law⟩ := nextFor ys
  refine ⟨after,ready,same,work,endAt,fun m enough => ?_⟩
  obtain ⟨halt,answers,_⟩ := law m enough
  refine ⟨halt,?_⟩
  rw [decoded _ _ _ answers]
  exact prodCut_edited xs ys _ _ _ edit

open Mettapedia.GSLT.Dynamics.DemandIdentification (count_pair)

theorem product_eq (xs zs ys : List MClosed) :
    prodBag ys xs = prodBag ys zs ↔ ys = [] ∨ xs.Perm zs := by
  classical
  rw [SurfaceDemand.independent,SurfaceDemand.independent,
    (Multiset.map_injective SurfaceDemand.encode_injective).eq_iff]
  cases ys with
  | nil => simp
  | cons y ys =>
    simp only [List.cons_ne_nil,false_or,← Multiset.coe_eq_coe]
    constructor
    · intro h
      have positive : 0 < (↑(y :: ys) : Multiset MClosed).count y :=
        Multiset.count_pos.mpr (by simp)
      apply Multiset.ext.mpr
      intro x
      apply Nat.eq_of_mul_eq_mul_right positive
      rw [← count_pair,← count_pair,h]
    · intro h; rw [h]

theorem restart_iff (xs ys : List MClosed) (w : SourceLanguage.World mkeys [] ())
    (spaces : Store) (edit : Holds spaces ys) :
    SharedWorld.Outcomes D Q allocation (waiting w xs spaces) =
      SharedWorld.Outcomes D Q allocation (beginAt (later w xs spaces)) ↔
      ys = [] ∨ xs.Perm ys := by
  have availability : (later w xs spaces).spaces seenAddr =
      ((ys.map rowOfClosed : List _) : Multiset _) := edit
  unfold waiting beginAt
  rw [prodCut_edited xs ys _ _ _ availability,readProd_outcomes ys _ availability,
    Set.singleton_eq_singleton_iff,prod_as,prod_as,product_eq]

theorem one_probe (ys : List MClosed) (nonempty : ys ≠ []) (xs zs : List MClosed) :
    prodBag ys xs = prodBag ys zs ↔ xs.Perm zs := by
  rw [product_eq, or_iff_right nonempty]

def members (xs : List MClosed) : Set MClosed := {x | x ∈ xs}

theorem mem_product {xs ys : List MClosed} {r : Set MClosed} :
    r ∈ prodBag ys xs ↔ ∃ x ∈ xs, ∃ y ∈ ys, pairOf x y = r := by
  rw [← bag]
  simp [List.mem_flatMap]

theorem support_eq (xs zs ys : List MClosed) :
    SurfaceDemand.support (prodBag ys xs) = SurfaceDemand.support (prodBag ys zs) ↔
      ys = [] ∨ members xs = members zs := by
  cases ys with
  | nil => simp [SurfaceDemand.support,Set.ext_iff,mem_product]
  | cons y ys =>
    simp only [List.cons_ne_nil,false_or]
    have project (us : List MClosed) (x : MClosed) :
        pairOf x y ∈ SurfaceDemand.support (prodBag (y::ys) us) ↔ x ∈ members us := by
      constructor
      · intro h
        obtain ⟨z,hz,_,_,eq⟩ := mem_product.mp h
        rwa [← (pairOf_inj eq).1]
      exact fun h => mem_product.mpr ⟨x,h,y,by simp,rfl⟩
    constructor
    · intro h
      exact Set.ext fun x => (project xs x).symm.trans ((Set.ext_iff.mp h _).trans (project zs x))
    intro h
    apply Set.ext
    intro r
    simp only [SurfaceDemand.support,Set.mem_ofPred,mem_product]
    change (∃ x ∈ members xs, _) ↔ (∃ x ∈ members zs, _)
    rw [h]

theorem width_formula (xs ys : List MClosed) :
    (values xs ys).length = if xs.isEmpty then 1 else xs.length * max 1 ys.length := by
  have count (us : List MClosed) : (tokens us).length = max 1 us.length := by
    cases us <;> simp [tokens,addresses]
  cases xs with
  | nil => simp [values,tokens,nextTable]
  | cons x xs =>
    change ((tokens (x::xs)).flatMap fun t => (tokens ys).map (Tm.pair t)).length =
      (x::xs).length * max 1 ys.length
    rw [List.length_flatMap,List.map_congr_left (g := fun _ => max 1 ys.length)
      (by intros; rw [List.length_map,count])]
    simp [count]

theorem width {xs ys : List MClosed} {out : List State}
    (seen : contents out = (values xs ys).map some) :
    out.length = if xs.isEmpty then 1 else xs.length * max 1 ys.length := by
  simpa only [contents,List.length_map,width_formula] using congrArg List.length seen

theorem same_size (x y : MClosed) (ne : x ≠ y) :
    (values [x] [y]).length = (values [y] [y]).length ∧
    prodBag [y] [x] ≠ prodBag [y] [y] := by
  refine ⟨rfl,fun equal => ?_⟩
  have same := (one_probe [y] (by simp) _ _).mp equal
  exact ne (List.cons.inj (List.perm_singleton.mp same)).1

theorem duplicate (x y : MClosed) :
    SurfaceDemand.support (prodBag [y] [x]) = SurfaceDemand.support (prodBag [y] [x,x]) ∧
    prodBag [y] [x] ≠ prodBag [y] [x,x] := by
  rw [support_eq,Ne,product_eq]
  simp [members]

theorem empty_later (xs ys : List MClosed) : prodBag [] xs = prodBag [] ys :=
  (product_eq ..).mpr (.inl rfl)

theorem permuted (x y : MClosed) :
    prodBag [y,x] [x,y] = prodBag [y,x] [y,x] :=
  (product_eq ..).mpr (.inr (List.Perm.swap ..))

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveReadHandoff
