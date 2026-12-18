module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveSelectorComparison
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorLiveMode
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedFunctionChoice

/-!
# Reading a strategy as data and applying a strategy as a function

The source queries a mode space and runs the higher-order selector.
The independent target chooses between functions before applying
the delayed operand. The common observation is the answer bag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProgrammedDemand

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open PolarizedNeed Strategies PolarizedNeedMachine PolarizedNeedMachine.Settlement
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Atlas.SelectorLiveMode
open IndexedDemand (Checker token marker addresses tree collect extract)

def fresh : Policy → Bool
  | .share => false
  | .fresh => true

variable {n m v k : ℕ}

def compile : List Policy → List MClosed → ProviderStrategies.Program n v k
  | p :: ps, _ :: xs =>
    usePolicy (FunctionChoice.select (fresh p) (ps.map fresh)) (tree 0 (addresses xs)) demandPair
  | _, _ => .returnValue (.native marker)

theorem typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) (ps : List Policy) (xs : List MClosed) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (compile ps xs)
      (.returns (.native pairType)) := by
  cases ps with
  | nil => exact IndexedDemand.marker_typed ..
  | cons p ps =>
    cases xs with
    | nil => exact IndexedDemand.marker_typed ..
    | cons x xs =>
      have d := data_formed Γ
      have out := pair_type_formed Γ
      exact usePolicy_typed (FunctionChoice.typed (.returns (.native d)) (.returns (.native out)) _ _)
        (IndexedDemand.tree_typed _ _ _ _ _)
        (.valueLambda (.thunk (.returns (.native d))) (.returns (.native out))
          (.sequenceSigma out (.forceThunk (.variable 0)) (.forceThunk (.variable 0))))

def results (m : ℕ) : List Policy → List MClosed → List (Tower.Tm m)
  | ps@(_ :: _), _ :: xs =>
    let keys := (0 :: addresses xs).map token
    (ps.map fresh).flatMap (FunctionChoice.resultAt keys)
  | _, _ => [marker]

variable (api : Checker m) (σ : Sub Tower.Head n m)
    (env : Fin v → RuntimeValue Tower.Head Operation Event m)
    (cells : Fin k → NeedReference.CellId)

theorem no_rows :
    Produces api ⟨n,v,k,.returnValue (.native marker),σ,env,cells⟩ [marker] 0 := by
  intro A
  simpa only [marker,subst,NativeWireData.subst_encode] using
    Produces.literal (api := api) marker σ env cells (A := A)

theorem produced (ps : List Policy) (xs : List MClosed) :
    Produces api ⟨n,v,k,compile ps xs,σ,env,cells⟩ (results m ps xs) 0 := by
  cases ps with
  | nil => exact no_rows api σ env cells
  | cons p ps =>
    cases xs with
    | nil => exact no_rows api σ env cells
    | cons x xs =>
      intro A
      have typed := @IndexedDemand.tree_produces n m v k api 0 (addresses xs) σ env cells
      have zero (n : ℕ) (ps : List Bool) :
          (ps.map (FunctionChoice.priceAt n 0)).sum = 0 := by
        induction ps with
        | nil => rfl
        | cons a ps ih =>
          rw [List.map_cons,List.sum_cons,ih]
          cases a <;> simp [FunctionChoice.priceAt]
      have chosen := FunctionChoice.run typed (fresh p) (ps.map fresh) (A := A)
      rw [zero] at chosen
      simpa only [compile,results,play,List.map_cons] using chosen

def meaning (ps : List Policy) (xs : List MClosed) := (ps.map (Policy.bag xs)).sum

theorem decoded {m : ℕ} (ps : List Policy) (xs : List MClosed) :
    ((results m ps xs).filterMap (extract xs) : Multiset (Set MClosed)) = meaning ps xs := by
  cases xs with
  | nil =>
    have empty (ps : List Policy) : meaning ps [] = 0 := by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        unfold meaning at *
        rw [List.map_cons,List.sum_cons,ih]
        cases p <;> simp [Policy.bag,diagBag,prodBag]
    rw [empty]
    cases ps <;> simp [results,marker,extract,IndexedDemand.lookup]
  | cons x xs =>
    let keys := (0 :: addresses xs).map (token (n := m))
    have each (p : Policy) :
        ((FunctionChoice.resultAt keys (fresh p)).filterMap (extract (x::xs)) : Multiset _) =
          p.bag (x::xs) := by
      cases p
      · exact IndexedDemand.diagonal_table x xs
      · exact IndexedDemand.square_table x xs
    have fold (qs : List Policy) :
        (((qs.map fresh).flatMap (FunctionChoice.resultAt keys)).filterMap
          (extract (x::xs)) : Multiset _) = meaning qs (x::xs) := by
      induction qs with
      | nil => rfl
      | cons p ps ih =>
        unfold meaning at *
        rw [List.map_cons,List.flatMap_cons,List.filterMap_append,← Multiset.coe_add,
          each,ih,List.map_cons,List.sum_cons]
    cases ps with
    | nil => simp [results,marker,extract,IndexedDemand.lookup,meaning]
    | cons p ps => exact fold _

def execute (ps : List Policy) (xs : List MClosed) (fuel : ℕ) :=
  SurfaceMachineDemand.rows api ⟨n,v,k,compile ps xs,σ,env,cells⟩ fuel

theorem settles (ps : List Policy) (xs : List MClosed) :
    ∃ cut, ∀ n ≥ cut, let out := execute api σ env cells ps xs n
      out.all NeedReference.isHalted = true ∧ collect xs out = (meaning ps xs,0) := by
  obtain ⟨cut,h⟩ := IndexedDemand.filtered (produced api σ env cells ps xs) xs
  refine ⟨cut,fun n le => ⟨(h n le).1,?_⟩⟩
  exact (h n le).2.trans (Prod.ext (decoded ps xs) rfl)

theorem same_program (ps : List Policy) (xs : List MClosed) (w : World mkeys [] ())
    (held : w.spaces modesAddr = ((ps.map Policy.row : List _) : Multiset _)) :
    Runs D (Pat (bagBody xs)) supply ⟨w,{⟨[],.eval modeRead,[],[]⟩}⟩
      ⟨w.fresh,((ps.map (control w.scope) : List _) : Multiset _)⟩ ∧
    ∃ cut, ∀ n ≥ cut, let out := execute api σ env cells ps xs n
      out.all NeedReference.isHalted = true ∧
      SharedWorld.Outcomes D (Pat (bagBody xs)) supply ⟨w,{⟨[],.eval modeRead,[],[]⟩}⟩ =
        {(collect xs out).1} ∧
      ∀ now, SharedWorld.Outcomes D (Pat (bagBody xs)) supply
        ⟨now,((ps.map (control w.scope) : List _) : Multiset _)⟩ = {(collect xs out).1} := by
  obtain ⟨cut,h⟩ := settles api σ env cells ps xs
  refine ⟨modeRead_reaches_control xs ps w held,cut,fun n le => ⟨(h n le).1,?_⟩⟩
  rw [(h n le).2]
  exact ⟨modeRead_outcomes xs ps w held,fun _ => control_outcomes ..⟩

theorem repeated (x : MClosed) :
    meaning [.share,.share] [x] ≠ meaning [.share] [x] := by
  intro eq
  have wrong := congrArg Multiset.card eq
  simp [meaning,Policy.bag,diagBag] at wrong

theorem single (x : MClosed) :
    meaning [.share] [x] = meaning [.fresh] [x] := by
  simp [meaning,Policy.bag,diagBag,prodBag,rowBag]

theorem mixed :
    (results 0 [.share,.fresh] [cnum 1,cnum 2]).length = 6 := by rfl

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProgrammedDemand
