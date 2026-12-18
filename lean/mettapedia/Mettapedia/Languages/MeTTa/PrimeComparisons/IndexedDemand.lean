module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.SurfaceMachineDemand

/-!
# A typed selector for any nonempty finite bag of closed source values

Use an occurrence table as part of the readout. The machine is passed
positions and the table returns the corresponding source terms, with
no quotient on their binders. This comparison licenses only the stated
pair and write observations, not arbitrary examination of the code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.IndexedDemand

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open PolarizedNeed Strategies PolarizedNeedMachine PolarizedNeedMachine.Settlement
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open SurfaceMachineDemand

variable {n m v k : ℕ}

def token (j : ℕ) : Tower.Tm n := NativeWireData.encode (.natural j)

def tree : ℕ → List ℕ → ProviderStrategies.Program n v k
  | i, [] => .returnValue (.native (token i))
  | i, j :: rest => .choose (.returnValue (.native (token i))) (tree j rest)

def addresses (rest : List MClosed) : List ℕ :=
  (List.range rest.length).map Nat.succ

def tag (first : MClosed) (rest : List MClosed) (x : Tower.Tm m) : MClosed :=
  match NativeWireData.decode x with
  | some (.natural i) => (first :: rest)[i]?.getD first
  | _ => first

theorem read_all (x : MClosed) (xs : List MClosed) :
    ((0 :: addresses xs).map token).map (tag (m := m) x xs) = x :: xs := by
  ext i
  cases i with
  | zero => simp [tag,token]
  | succ i =>
    by_cases h : i < xs.length
    · simp [addresses,tag,token,h]
    · simp [addresses,h]

theorem tree_typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) (i : ℕ) (is : List ℕ) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (tree i is)
      (.returns (.native NativeWireData.dataType)) := by
  induction is generalizing i with
  | nil => exact .returnValue (.native (NativeWireData.encode_typing _ _))
  | cons j js ih =>
    exact .choose (.returnValue (.native (NativeWireData.encode_typing _ _))) (ih j)

abbrev Checker (m : ℕ) := API Tower.Head Operation Empty Empty m

theorem tree_produces (api : Checker m) (i : ℕ) (is : List ℕ) (σ : Sub Tower.Head n m)
    (env : Fin v → RuntimeValue Tower.Head Operation Event m) (cells : Fin k → NeedReference.CellId) :
    Produces api ⟨n,v,k,tree i is,σ,env,cells⟩ ((i :: is).map token) 0 := by
  have one (j : ℕ) : Produces api ⟨n,v,k,.returnValue (.native (token j)),σ,env,cells⟩ [token j] 0 := by
    intro A
    simpa only [token,NativeWireData.subst_encode] using
      Produces.literal (api := api) (token j) σ env cells (A := A)
  induction is generalizing i with
  | nil => intro A; exact one i (A := A)
  | cons j js ih => intro A; exact Produces.choose (one i) (ih j) (A := A)

def operandCode (is : List ℕ) : ProviderStrategies.Program n v k :=
  .emit .selecting (tree 0 is)

def program (is : List ℕ) (s : Strategy) : ProviderStrategies.Program n v k :=
  usePolicy (policy s) (operandCode is) demandPair

theorem use_typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) (s : Strategy) {operand : ProviderStrategies.Program n v k}
    (ok : ComputationTyping NativeWireData.rules signature Γ Δ Ξ operand
      (.returns (.native NativeWireData.dataType))) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ
      (usePolicy (policy s) operand demandPair) (.returns (.native pairType)) := by
  refine usePolicy_typed ?_ ok ?_
  · have data := data_formed Γ
    have out := pair_type_formed Γ
    cases s with
    | eager => exact byValue_typed (.native data) (.returns (.native out))
    | lazy => exact byNeed_typed (.returns (.native data)) (.returns (.native out))
    | resample => exact byName_typed (.returns (.native data)) (.returns (.native out))
  · exact .valueLambda (.thunk (.returns (.native (data_formed Γ))))
      (.returns (.native (pair_type_formed Γ)))
      (.sequenceSigma (pair_type_formed Γ) (.forceThunk (.variable 0)) (.forceThunk (.variable 0)))

theorem typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) (is : List ℕ) (s : Strategy) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (program is s)
      (.returns (.native pairType)) :=
  use_typed Γ Δ Ξ s (.emit (tree_typed Γ Δ Ξ 0 is))

/-- The nonempty case needs neither a failure token nor filtering.
Only the occurrence table and its length depend on the input terms. -/
theorem covers (api : Checker m) (x : MClosed) (xs : List MClosed) (s : Strategy)
    (σ : Sub Tower.Head n m) (env : Fin v → RuntimeValue Tower.Head Operation Event m)
    (cells : Fin k → NeedReference.CellId) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := rows api ⟨n,v,k,program (addresses xs) s,σ,env,cells⟩ fuel
      out.all NeedReference.isHalted = true ∧
        EffectOutcomes (Pat (writeBody (x :: xs))) (start (ProviderSurface.mode s)) =
          {report (tag x xs) out} := by
  have law := SurfaceMachineDemand.writes (tag x xs) _
    (Produces.emit .selecting (tree_produces api 0 (addresses xs) σ env cells)) s
  rw [read_all] at law
  exact law

theorem empty (s : Strategy) :
    EffectOutcomes (Pat (writeBody [])) (start (ProviderSurface.mode s)) = {(0,1)} := by
  obtain ⟨h,n,v⟩ := writes_by_strategy_bag []
  cases s with
  | eager => exact v
  | lazy => exact h
  | resample => exact n

theorem cannot_drop {api : Checker m} {t : Closure Tower.Head Operation Event m}
    {values : List (Tower.Tm m)} {i : ℕ} (p : Produces api t values i)
    (x : MClosed) (xs : List MClosed) (s : Strategy) :
    EffectOutcomes (Pat (writeBody [])) (start (ProviderSurface.mode s)) ≠
      {(viewed (tag x xs) values, i)} := by
  rw [empty, Ne, Set.singleton_eq_singleton_iff]
  intro eq
  exact empty_obstruction _ _ p (congrArg Prod.fst eq.symm)

def marker : Tower.Tm n :=
  .pair (NativeWireData.encode (.symbol "end")) (NativeWireData.encode (.symbol "end"))

def compile (s : Strategy) : List MClosed → ProviderStrategies.Program n v k
  | [] => .emit .selecting (.returnValue (.native marker))
  | _ :: xs => program (addresses xs) s

theorem marker_typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ
      (.returnValue (.native marker) : ProviderStrategies.Program n v k) (.returns (.native pairType)) := by
  apply ComputationTyping.returnValue
  apply ValueTyping.native
  obtain ⟨_,u,f⟩ := pair_type_formed Γ
  exact .pairIntro f u (NativeWireData.encode_typing _ _) (NativeWireData.encode_typing _ _)

theorem compile_typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) (s : Strategy) (xs : List MClosed) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (compile s xs)
      (.returns (.native pairType)) := by
  cases xs with
  | cons => exact typed ..
  | nil => exact .emit (marker_typed Γ Δ Ξ)

def lookup (xs : List MClosed) (x : Tower.Tm m) : Option MClosed :=
  match NativeWireData.decode x with
  | some (.natural i) => xs[i]?
  | _ => none

def extract (xs : List MClosed) : Tower.Tm m → Option (Set MClosed)
  | .pair a b => return pairOf (← lookup xs a) (← lookup xs b)
  | _ => none

def read (xs : List MClosed) :
    Option (Outcome Tower.Head Operation Event Empty Empty m) → Option (Set MClosed)
  | some (.value (.returned (.native x))) => extract xs x
  | _ => none

def collect (xs : List MClosed)
    (out : List (NeedMachine Tower.Head Operation Event Empty Empty m)) :
    Multiset (Set MClosed) × ℕ := ((out.map NeedReference.haltedOutcome).filterMap (read xs), total out)

theorem lookup_ok (x : MClosed) (xs : List MClosed) (t : Tower.Tm m)
    (ht : t ∈ (0 :: addresses xs).map token) : lookup (x :: xs) t = some (tag x xs t) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  rcases List.mem_cons.mp hi with rfl | other
  · simp [lookup,tag,token]
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp other
    simp [lookup,tag,token,List.mem_range.mp hj]

theorem same_table (x : MClosed) (xs : List MClosed) (vs : List (Tower.Tm m))
    (ok : ∀ t ∈ vs, ∃ a ∈ (0 :: addresses xs).map token, ∃ b ∈
      (0 :: addresses xs).map token, t = Tm.pair a b) :
    (vs.filterMap (extract (m := m) (x :: xs)) : Multiset (Set MClosed)) =
      viewed (tag x xs) vs := by
  unfold viewed
  congr 1
  induction vs with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ok h (List.mem_cons_self ..)
    rw [List.filterMap_cons, extract, lookup_ok x xs a ha, lookup_ok x xs b hb,
      ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))]
    rfl

theorem filtered {api : Checker m} {t : Closure Tower.Head Operation Event m}
    {vs : List (Tower.Tm m)} {i : ℕ} (p : Produces api t vs i) (xs : List MClosed) :
    ∃ cut, ∀ n ≥ cut, let out := rows api t n
      out.all NeedReference.isHalted = true ∧
        collect xs out = ((vs.filterMap (extract xs) : Multiset (Set MClosed)),i) := by
  obtain ⟨cut, done⟩ := actual p
  refine ⟨cut, fun n hn => ?_⟩
  obtain ⟨h, r, c⟩ := done n hn
  refine ⟨h,?_⟩
  simp only [collect, r, c, List.filterMap_map]
  rfl

theorem empty_run (api : Checker m) (s : Strategy)
    (σ : Sub Tower.Head n m) (env : Fin v → RuntimeValue Tower.Head Operation Event m)
    (cells : Fin k → NeedReference.CellId) :
    Produces api ⟨n,v,k,compile s [],σ,env,cells⟩ [marker] 1 := by
  intro A
  have fixed : subst σ marker = marker := by simp [marker,subst]
  have claim : Produces api
      ⟨n,v,k,.returnValue (.native marker),σ,env,cells⟩ [marker] 0 := by
    rw [← fixed]
    exact Produces.literal marker σ env cells
  exact Produces.emit .selecting claim (A := A)

theorem diagonal_table (x : MClosed) (xs : List MClosed) :
    let vs := ((0 :: addresses xs).map (token (n := m)))
    ((diagonal vs).filterMap (extract (x :: xs)) : Multiset (Set MClosed)) =
      diagBag (x :: xs) := by
  dsimp only
  refine (same_table x xs _ ?_).trans ?_
  · intro t h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨a,ha,a,ha,rfl⟩
  · rw [diagonal_view, read_all]

theorem square_table (x : MClosed) (xs : List MClosed) :
    let vs := ((0 :: addresses xs).map (token (n := m)))
    ((square vs).filterMap (extract (x :: xs)) : Multiset (Set MClosed)) =
      prodBag (x :: xs) (x :: xs) := by
  dsimp only
  refine (same_table x xs _ ?_).trans ?_
  · intro t h
    obtain ⟨a, ha, row⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp row
    exact ⟨a,ha,b,hb,rfl⟩
  · rw [square, product_view, read_all]

/-- Exact for the answer bag and the count of distinct emissions.
The explicit marker has the same type as real answers but has no
occurrence-table interpretation. -/
theorem all_bags (api : Checker m) (xs : List MClosed) (s : Strategy)
    (σ : Sub Tower.Head n m) (env : Fin v → RuntimeValue Tower.Head Operation Event m)
    (cells : Fin k → NeedReference.CellId) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := rows api ⟨n,v,k,compile s xs,σ,env,cells⟩ fuel
      out.all NeedReference.isHalted = true ∧
        EffectOutcomes (Pat (writeBody xs)) (start (ProviderSurface.mode s)) =
          {collect xs out} := by
  cases xs with
  | nil =>
    obtain ⟨cut, h⟩ := filtered (empty_run api s σ env cells) []
    refine ⟨cut, fun n hn => ⟨(h n hn).1,?_⟩⟩
    rw [empty, (h n hn).2]
    simp [extract, marker, lookup]
  | cons x xs =>
    obtain ⟨shared, fresh, strict⟩ := writes_by_strategy_bag (x :: xs)
    have prod : Produces api ⟨n,v,k,operandCode (addresses xs),σ,env,cells⟩
        ((0 :: addresses xs).map token) 1 :=
      Produces.emit .selecting (tree_produces api 0 (addresses xs) σ env cells)
    have same := diagonal_table (m := m) x xs
    have copies := square_table (m := m) x xs
    dsimp only at same copies
    cases s with
    | lazy =>
      obtain ⟨cut, h⟩ := filtered prod.by_need (x :: xs)
      refine ⟨cut, fun n hn => ⟨(h n hn).1,?_⟩⟩
      exact shared.trans (congrArg (fun z => ({z} : Set _)) ((h n hn).2.trans
        (congrArg (fun rows => (rows,1)) same)).symm)
    | eager =>
      obtain ⟨cut, h⟩ := filtered prod.by_value (x :: xs)
      refine ⟨cut, fun n hn => ⟨(h n hn).1,?_⟩⟩
      exact strict.trans (congrArg (fun z => ({z} : Set _)) ((h n hn).2.trans
        (congrArg (fun rows => (rows,1)) same)).symm)
    | resample =>
      obtain ⟨cut, h⟩ := filtered prod.by_name (x :: xs)
      refine ⟨cut, fun n hn => ⟨(h n hn).1,?_⟩⟩
      exact fresh.trans (congrArg (fun z => ({z} : Set _)) ((h n hn).2.trans
        (Prod.ext copies (by simp [addresses]))).symm)

theorem raw_empty (api : Checker m) (s : Strategy)
    (σ : Sub Tower.Head n m) (env : Fin v → RuntimeValue Tower.Head Operation Event m)
    (cells : Fin k → NeedReference.CellId) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := rows api ⟨n,v,k,compile s [],σ,env,cells⟩ fuel
      out.length = 1 ∧ collect [] out = (0,1) ∧ total out = 1 := by
  obtain ⟨cut, h⟩ := actual (empty_run api s σ env cells)
  refine ⟨cut, fun fuel enough => ?_⟩
  obtain ⟨_, values, cost⟩ := h fuel enough
  have count := congrArg List.length values
  rw [List.length_map] at count
  exact ⟨count, by simp only [collect, values, cost]; simp [read,extract,marker,result,lookup],cost⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.IndexedDemand
