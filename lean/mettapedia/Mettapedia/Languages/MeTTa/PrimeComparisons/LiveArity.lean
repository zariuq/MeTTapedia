module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionExecution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedAnswerSeries
public import Mettapedia.Languages.MeTTa.PrimeComparisons.RevisedDemand
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyNecessity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedDispatch
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedOpaqueAnswers

/-!
# A revision that changes the number of results

A one-answer service can change the native values returned by a
fixed pending frontier, not the number of occurrences. At a reached
second demand, resolve the exposed call to a typed choice instead.
Only the occurrence table belongs to the answer decoder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveArity

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.GSLT.Distinction.FrontierOccurrences
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open PolarizedNeed Strategies PolarizedNeedMachine
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision SourceLanguage.ExampleComposition
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderStrategies StrategyReadTimes NeedReference
open PolarizedNeedDispatch NeedAllocationBound

def sourceCut (x : MClosed) : Config mkeys [] () MTy :=
  ⟨⟨3,0,sp⟩,pausedFirst x ::ₘ deadPause (letOperand [x])⟩

def reports (x : MClosed) (ys zs : List MClosed) :=
  SharedWorld.Outcomes D (Pat (twoOperand ys zs)) supply (sourceCut x)

theorem reached (x : MClosed) (ys zs : List MClosed) :
    Runs D (Pat (letOperand [x])) supply (start "Fresh") (sourceCut x) ∧
      reports x ys zs = {rowBag x (twoValues ys zs)} :=
  name_revised_two_reached ..

/-- Allow both the native service and the decoder to know the revision.
There must be one observation per machine occurrence. -/
def Direct (ss : List State) (x : MClosed) (ys zs : List MClosed) : Prop :=
  ∃ (f : Service) (read : State → Set MClosed) (cut : ℕ), ∀ n ≥ cut,
    reports x ys zs = {((ProviderStrategies.run f n ss).map read : Multiset (Set MClosed))}

theorem same_width {ss : List State} {x : MClosed} {a b c d : List MClosed}
    (l : Direct ss x a b) (r : Direct ss x c d) :
    (twoValues a b).length = (twoValues c d).length := by
  obtain ⟨f,view,i,left⟩ := l
  obtain ⟨g,other,j,right⟩ := r
  rw [← Atlas.StrategyNecessity.card_rowBag x,← Atlas.StrategyNecessity.card_rowBag x (twoValues c d)]
  apply PolarizedNeedOpaqueAnswers.equal_cardinality f g ss view other
  · exact ⟨i,fun n le => Set.singleton_eq_singleton_iff.mp
      ((left n le).symm.trans (reached x a b).2)⟩
  · exact ⟨j,fun n le => Set.singleton_eq_singleton_iff.mp
      ((right n le).symm.trans (reached x c d).2)⟩

theorem no_answer_only (ss : List State) (x y z : MClosed) :
    ¬ (Direct ss x [y] [z] ∧ Direct ss x [y,y] [z]) := by
  rintro ⟨one,two⟩
  exact (by decide : (1:ℕ) ≠ 2) (same_width one two)

abbrev HeldWorld := NeedWorld Tower.Head Operation Event Empty Empty 0

def initialCall := initial (datum .resample)

def paused (x : Tower.Tm 0) := ProviderStrategies.run (RevisedDemand.service x) 17 [initialCall]

def saved (x : Tower.Tm 0) : State := (paused x).headD initialCall

def context (x : Tower.Tm 0) (w : HeldWorld) (work : Work) :=
  waitingAt .check (colour (n := 0)) Fin.elim0 (v := 0) (k := 0)
    Fin.elim0 Fin.elim0 w (.pair x .done) [] work

def visible (ss : List State) :=
  EffectOccurrences.visible (fun _ => true) ss

theorem paused_eq (x : Tower.Tm 0) :
    paused x = [context x (saved x).world (saved x).work] := by
  run_tac ProviderDeclaration.byConversion

theorem pending (x : Tower.Tm 0) :
    ((paused x).map isHalted,(paused x).map effects) =
      ([false],[[.selecting,.selecting]]) := by
  run_tac ProviderDeclaration.byConversion

theorem ready (x : Tower.Tm 0) : SlotBound (saved x).world := by
  have starts : SlotBound initialCall.world := SlotBound.of_empty _ rfl
  have ok := NeedLocalSteps.frontier_preserves_world (api (RevisedDemand.service x))
    slotBoundWorldInvariant 17 [initialCall] (by simpa using starts)
  change ∀ t ∈ paused x, _ at ok
  have member : saved x ∈ paused x := by
    unfold saved
    rw [paused_eq]
    exact List.mem_singleton_self _
  exact ok _ member

theorem valid (x : Tower.Tm 0) : RevisedDemand.logbook.Valid (paused x) := by
  have ok : RevisedDemand.logbook.Valid [initialCall] :=
    EffectOccurrences.initial_valid _ (s := initialCall)
      (by simp [initialCall,initial,initialWorld,ReceiptGraph.SerialBound,ReceiptGraph.empty])
  have endOk := Ledger.resume_valid (List.replicate 17 (RevisedDemand.pulse x)) ok
  unfold RevisedDemand.pulse at endOk
  rw [EffectOccurrences.resume_eq] at endOk
  exact endOk

namespace Nested

open NativeWireData (encode dataType_formed dataType application_typing cons_typing nil_typing)
open IndexedDemand (token addresses)
open ScopedComputation (Code Answers)
open ScopedActionTrace (Reading Plan plan)

abbrev Term (n : ℕ) := Tower.Tm n
abbrev Script (n : ℕ) := Code Tower.Head Operation n

variable {n : ℕ}

def make (i j : Term n) : Term n :=
  .app (.app (.const NativeWireData.applicationName) (encode (.symbol "Pair")))
    (.app (.app (.const NativeWireData.consName) i)
      (.app (.app (.const NativeWireData.consName) j) (.const NativeWireData.nilName)))

def pick (js : List ℕ) : Script n := Answers.listCode (token 0) (js.map token)

def join (is js : List ℕ) : Script 0 :=
  .sequence (pick is) (.sequence (pick js) (.returnValue (make (.var 1) (.var 0))))

def stop : Term n := encode (.symbol "end")

def planFor : List MClosed → List MClosed → Script 0
  | _ :: xs, _ :: ys => join (addresses xs) (addresses ys)
  | _, _ => .returnValue stop

def tag (_ : Operation) : Option Event := none

def body (xs ys : List MClosed) : Source :=
  ScopedActionTrace.compile tag (planFor xs ys)

def installed (xs ys : List MClosed) : Closure Tower.Head Operation Event 0 :=
  ⟨0,0,0,body xs ys,Fin.elim0,Fin.elim0,Fin.elim0⟩

def Typed (Γ : Tower.Ctx n) (p : Script n) :=
  ScopedComputation.Typing NativeWireData.rules signature Γ p NativeWireData.dataType

theorem pick_typed (Γ : Tower.Ctx n) (js : List ℕ) : Typed Γ (pick js) := by
  apply Answers.listCode_typed
  intro t ht
  rcases List.mem_cons.mp ht with rfl|mem
  · exact NativeWireData.encode_typing _ _
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact NativeWireData.encode_typing _ _

theorem seq_typed {Γ : Tower.Ctx n} {p : Script n} {q : Script (n+1)}
    (first : Typed Γ p) (later : Typed (.snoc Γ NativeWireData.dataType) q) :
    Typed Γ (.sequence p q) :=
  .sequence (dataType_formed Γ) (.sort _) (dataType_formed Γ) (.sort _) first later

theorem join_typed (is js : List ℕ) : Typed .nil (join is js) := by
  apply seq_typed (pick_typed _ _)
  apply seq_typed (pick_typed _ _)
  exact .returnValue (application_typing (NativeWireData.encode_typing _ (.symbol "Pair"))
    (cons_typing (.var 1) (cons_typing (.var 0) (nil_typing _))))

theorem plan_typed (xs ys : List MClosed) : Typed .nil (planFor xs ys) := by
  cases xs <;> cases ys <;> first | exact join_typed .. | exact .returnValue (NativeWireData.encode_typing _ _)

theorem body_typed (xs ys : List MClosed) : Has (body xs ys) StrategyReadTimes.dataType :=
  ScopedActionTrace.typed _ (plan_typed xs ys) _ _

def echo : Service := fun _ => id

def api0 : IndexedDemand.Checker 0 := ScopedActionTrace.implementation echo

def readback (σ : Sub Tower.Head n 0) (p : Script n) :=
  (plan tag echo σ p).readings.map Reading.answer

def fee (σ : Sub Tower.Head n 0) (p : Script n) := (plan tag echo σ p).cost

theorem seq_read (σ : Sub Tower.Head n 0) (p : Script n) (q : Script (n+1)) :
    readback σ (.sequence p q) = (readback σ p).flatMap fun x => readback (consSub x σ) q := by
  simp only [readback,plan,Plan.seq,List.map_flatMap,List.flatMap_map,List.map_map]
  rfl

theorem seq_fee (σ : Sub Tower.Head n 0) (p : Script n) (q : Script (n+1))
    (h : fee σ p = 0) (k : ∀ x, fee (consSub x σ) q = 0) :
    fee σ (.sequence p q) = 0 := by
  unfold fee at *
  simp [plan,Plan.seq,h,k]

theorem list_read (σ : Sub Tower.Head n 0) (x : ℕ) (js : List ℕ) :
    let p : Script n := Answers.listCode (token x) (js.map token)
    readback σ p = (x::js).map token ∧ fee σ p = 0 := by
  induction js generalizing x with
  | nil => simp [readback,fee,Answers.listCode,plan,Plan.ret,token]
  | cons y ys ih =>
    have tail := ih y
    dsimp only [readback,fee] at tail
    simp only [readback,fee,List.map_cons,Answers.listCode,plan,Plan.choice, Plan.ret,
      List.map_append,List.map_map,Function.comp_def,Plan.prefixWith,token,NativeWireData.subst_encode]
    exact ⟨congrArg (List.cons _) tail.1, by rw [Nat.zero_add]; exact tail.2⟩

def pairRows (is js : List ℕ) :=
  ((0::is).map (token (n := 0))).flatMap fun x => ((0::js).map token).map (make x)

theorem read_join (is js : List ℕ) :
    readback Fin.elim0 (join is js) = pairRows is js ∧ fee Fin.elim0 (join is js) = 0 := by
  constructor
  · rw [join,seq_read]
    unfold pick
    rw [(list_read Fin.elim0 0 is).1]
    unfold pairRows
    apply congrArg (fun g => ((0::is).map (token (n := 0))).flatMap g)
    funext x
    rw [seq_read,(list_read _ 0 js).1]
    simp only [readback,plan,Plan.ret,List.map_singleton]
    generalize (List.map token (0 :: js) : List (Term 0)) = inputs
    induction inputs with
    | nil => rfl
    | cons h t ih =>
      rw [List.flatMap_cons,ih]
      simp only [make,subst,NativeWireData.subst_encode]
      rfl
  · apply seq_fee _ _ _ (list_read ..).2
    intro x
    apply seq_fee _ _ _ (list_read ..).2
    exact fun _ => rfl

def results : List MClosed → List MClosed → List (Term 0)
  | _ :: xs, _ :: ys => pairRows (addresses xs) (addresses ys)
  | _, _ => [stop]

theorem plan_exact (xs ys : List MClosed) :
    readback Fin.elim0 (planFor xs ys) = results xs ys ∧ fee Fin.elim0 (planFor xs ys) = 0 := by
  cases xs <;> cases ys <;> first | exact read_join .. | simp [planFor,results,readback,fee,plan,Plan.ret,stop]

theorem produces (xs ys : List MClosed) :
    Settlement.Produces api0 (installed xs ys) (results xs ys) 0 := by
  obtain ⟨answers,cost⟩ := plan_exact xs ys
  have proof : Settlement.Produces api0 (installed xs ys)
      (readback Fin.elim0 (planFor xs ys)) (fee Fin.elim0 (planFor xs ys)) :=
    (ScopedActionTrace.realize_compile tag echo (planFor xs ys) Fin.elim0 Fin.elim0 Fin.elim0).produces
  rwa [answers,cost] at proof

def atPair (xs ys : List MClosed) (t : Term 0) : Option MClosed := do
  let .application "Pair" [.natural i,.natural j] ← NativeWireData.decode t | none
  return ctuple [csym "Pair",← xs[i]?,← ys[j]?]

def keys (xs : List MClosed) := (0 :: addresses xs).map (token (n := 0))

theorem at_make (x y : MClosed) (xs ys : List MClosed) (a b : Term 0)
    (ha : a ∈ keys xs) (hb : b ∈ keys ys) :
    atPair (x::xs) (y::ys) (make a b) =
      some (ctuple [csym "Pair",IndexedDemand.tag x xs a,IndexedDemand.tag y ys b]) := by
  have left := IndexedDemand.lookup_ok x xs a ha
  have right := IndexedDemand.lookup_ok y ys b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  have shape : make (token (n := 0) i) (token j) =
      encode (.application "Pair" [.natural i,.natural j]) := by
    simp [make,token,encode,NativeWireData.encodeList]
  simp only [IndexedDemand.lookup,token,NativeWireData.decode_encode] at left right
  rw [shape]
  change (x::xs)[i]? = some _ at left
  change (y::ys)[j]? = some _ at right
  simp [atPair,left,right,token]

theorem row (x y : MClosed) (xs ys : List MClosed) (a : Term 0) (ha : a ∈ keys xs) :
    ((keys ys).map (make a)).filterMap (atPair (x::xs) (y::ys)) =
      (y::ys).map (fun b => ctuple [csym "Pair",IndexedDemand.tag x xs a,b]) := by
  rw [List.filterMap_map]
  conv_rhs => rw [← IndexedDemand.read_all (m := 0) y ys,List.map_map]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  exact fun b h => at_make x y xs ys a b ha h

theorem rows (x y : MClosed) (xs ys : List MClosed) (as : List (Term 0))
    (ok : ∀ a ∈ as, a ∈ keys xs) :
    (as.flatMap (fun a => (keys ys).map (make a))).filterMap (atPair (x::xs) (y::ys)) =
      twoValues (as.map (IndexedDemand.tag x xs)) (y::ys) := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons,List.filterMap_append,row x y xs ys a (ok _ (by simp)),
      ih (fun z hz => ok _ (List.mem_cons_of_mem _ hz))]
    have inner (g : MClosed) (zs : List MClosed) :
        (zs.flatMap fun b => [ctuple [csym "Pair",g,b]]) =
          zs.map fun b => ctuple [csym "Pair",g,b] := by
      induction zs with
      | nil => rfl
      | cons z zs ht => rw [List.flatMap_cons,ht]; rfl
    simp only [twoValues,List.map_cons,List.flatMap_cons,inner]

theorem decode_results (xs ys : List MClosed) :
    (results xs ys).filterMap (atPair xs ys) = twoValues xs ys := by
  cases xs with
  | nil => simp [results,atPair,stop,twoValues]
  | cons x xs =>
    cases ys with
    | nil => simp [results,atPair,stop,twoValues]
    | cons y ys =>
      have law := rows x y xs ys (keys xs) (fun _ h => h)
      unfold keys at law
      rw [IndexedDemand.read_all] at law
      exact law

def resolve (xs ys : List MClosed) : Resolver Tower.Head Operation Event 0
  | .check, _ => some (installed xs ys)
  | _, _ => none

def resume (x : Tower.Tm 0) (xs ys : List MClosed) (fuel : ℕ) :=
  proceed api0 (resolve xs ys) fuel (paused x)

theorem paid (x : Tower.Tm 0) : (visible (paused x)).card = 2 := by
  run_tac ProviderDeclaration.byConversion

theorem on_context (x : Tower.Tm 0) (xs ys : List MClosed)
    (w : HeldWorld) (work : Work) (readyHere : SlotBound w)
    (good : RevisedDemand.logbook.Valid [context x w work]) (count : (visible [context x w work]).card = 2) :
    ∃ cut, ∀ n ≥ cut, let out := proceed api0 (resolve xs ys) n [context x w work]
      out.all isHalted = true ∧ (visible out).card = 2 ∧
        out.map haltedOutcome =
          (results xs ys).map (fun y => some (Settlement.result (.pair x y))) := by
  obtain ⟨cut,h⟩ := returns (resolve := resolve xs ys) (op := .check) (arg := colour (n := 0))
    (σ := Fin.elim0) (v := 0) (k := 0) rfl (produces xs ys) Fin.elim0 Fin.elim0
    w readyHere (.pair x .done) work good
  refine ⟨cut,fun n le => ?_⟩
  exact ⟨(h n le).1,(h n le).2.2.trans count,(h n le).2.1⟩

theorem run_exact (x : Tower.Tm 0) (xs ys : List MClosed) :
    ∃ cut, ∀ n ≥ cut, let out := resume x xs ys n
      out.all isHalted = true ∧ (visible out).card = 2 ∧
        out.map haltedOutcome =
          (results xs ys).map (fun y => some (Settlement.result (.pair x y))) := by
  have good := valid x
  have count := paid x
  unfold resume
  rw [paused_eq] at good count ⊢
  exact on_context x xs ys _ _ (ready x) good count

abbrev Reply := Option (Outcome Tower.Head Operation Event Empty Empty 0)

def view (xs ys : List MClosed) : Reply → Option (Set MClosed)
  | some (.value (.returned (.native (.pair x t)))) => do
    return pairOf (csym (← readName x)) (← atPair xs ys t)
  | _ => none

def collect (xs ys : List MClosed) (ss : List State) : Multiset (Set MClosed) :=
  (ss.map haltedOutcome).filterMap (view xs ys)

theorem row_values (x : MClosed) (zs : List MClosed) :
    (zs.map (pairOf x) : Multiset (Set MClosed)) = rowBag x zs := by
  induction zs with
  | nil => rfl
  | cons g rest ih => rw [List.map_cons,rowBag,← ih]; rfl

theorem decoded (x : String) (xs ys : List MClosed) :
    ((((results xs ys).map (fun y => some (Settlement.result (.pair (symbol x) y)))).filterMap
      (view xs ys)) : Multiset (Set MClosed)) = rowBag (csym x) (twoValues xs ys) := by
  rw [← row_values,← decode_results,List.filterMap_map,List.map_filterMap]
  apply congrArg (fun l : List (Set MClosed) => (l : Multiset (Set MClosed)))
  apply List.filterMap_congr
  intro t _
  cases h : atPair xs ys t <;>
    simp [view,Settlement.result,readName,symbol,h]

theorem revised (x : String) (ys zs : List MClosed) :
    Runs D (Pat (letOperand [csym x])) supply (start "Fresh") (sourceCut (csym x)) ∧
    Has (body ys zs) StrategyReadTimes.dataType ∧
    ∃ cut, ∀ n ≥ cut, let out := resume (symbol x) ys zs n
      out.all isHalted = true ∧ (visible out).card = 2 ∧
      reports (csym x) ys zs = {collect ys zs out} := by
  obtain ⟨hit,law⟩ := reached (csym x) ys zs
  obtain ⟨cut,h⟩ := run_exact (symbol x) ys zs
  refine ⟨hit,body_typed _ _,cut,fun n le => ⟨(h n le).1,(h n le).2.1,?_⟩⟩
  rw [law,collect,(h n le).2.2,decoded]

theorem result_count (xs ys : List MClosed) :
    (results xs ys).length = max 1 (xs.length * ys.length) := by
  cases xs with
  | nil => simp [results]
  | cons x xs =>
    cases ys with
    | nil => simp [results]
    | cons y ys =>
      have nonzero : 1 ≤ (xs.length + 1) * (ys.length + 1) := Nat.mul_pos (by omega) (by omega)
      simp [results,pairRows,addresses,List.length_flatMap,Function.comp_def,max_eq_right nonzero]
      rw [Nat.add_mul,Nat.one_mul]
      omega

theorem width (x : Tower.Tm 0) (xs ys : List MClosed) :
    ∃ cut, ∀ n ≥ cut, (resume x xs ys n).length = max 1 (xs.length * ys.length) := by
  obtain ⟨cut,h⟩ := run_exact x xs ys
  refine ⟨cut,fun n le => ?_⟩
  have count := congrArg List.length (h n le).2.2
  simpa only [List.length_map,result_count] using count

private theorem full_read {A B : Type} (f : A → Option B) (fallback : B) (xs : List A)
    (len : (xs.filterMap f).length = xs.length) :
    xs.filterMap f = xs.map (fun x => (f x).getD fallback) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases seen : f x with
    | none =>
      have bound := List.length_filterMap_le f xs
      simp only [List.filterMap_cons,seen,List.length_cons] at len
      omega
    | some y =>
      simp only [List.filterMap_cons,seen,List.length_cons,Nat.succ.injEq] at len
      simp only [List.filterMap_cons,List.map_cons,seen,Option.getD_some,ih len]

theorem size_product (xs ys : List MClosed) :
    (twoValues xs ys).length = xs.length * ys.length := by
  simp [twoValues,List.length_flatMap]

def readOne (xs ys : List MClosed) (s : State) :=
  (view xs ys (haltedOutcome s)).getD ∅

theorem direct (x : String) (xs ys : List MClosed) (many : 0 < xs.length * ys.length) :
    ∃ cut, ∀ n ≥ cut, let out := resume (symbol x) xs ys n
      out.all isHalted = true ∧ (visible out).card = 2 ∧
        reports (csym x) xs ys = {((out.map (readOne xs ys)) : Multiset (Set MClosed))} := by
  obtain ⟨_,_,a,h⟩ := revised x xs ys
  obtain ⟨b,w⟩ := width (symbol x) xs ys
  refine ⟨max a b,fun n le => ?_⟩
  obtain ⟨done,cost,same⟩ := h n ((le_max_left ..).trans le)
  have size := w n ((le_max_right ..).trans le)
  rw [max_eq_right many] at size
  refine ⟨done,cost,?_⟩
  rw [collect] at same
  have num := congrArg Multiset.card (Set.singleton_eq_singleton_iff.mp
    (same.symm.trans (reached (csym x) xs ys).2))
  rw [Multiset.coe_card,Atlas.StrategyNecessity.card_rowBag,size_product,← size] at num
  rw [full_read _ ∅ _ (num.trans (List.length_map ..).symm),List.map_map] at same
  exact same

end Nested

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveArity
