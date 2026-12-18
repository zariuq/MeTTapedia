module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LivePolicyOperand
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedFunctionHandoff
public import Mettapedia.Languages.MeTTa.PrimeComparisons.MenuIdentification

/-!
# Agreement at the pause between policy selection and use

Read both tables in the source language. On the machine, first
execute the method producer and stop. Only after reaching that
frontier compile the operand table. Resume with the saved function
values; the new table of modes is not consulted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveFunctionHandoff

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
open IndexedDemand (Checker token addresses tree collect extract)
open Mettapedia.GSLT.Dynamics.PolicyMixture (Diverse)
open ProgrammedDemand (fresh meaning)
open ScopedActionTrace.Handoff (charges)

variable {n m v k : ℕ}

/-- An empty table has no valid lookup. The generated index zero
is then a terminal marker, not a row of the source space. -/
def operand (xs : List MClosed) : ProviderStrategies.Program n v k :=
  tree 0 (addresses xs.tail)

def labels (m : ℕ) (xs : List MClosed) :=
  (0 :: addresses xs.tail).map (token (n := m))

def answers (m : ℕ) (ps : List Policy) (xs : List MClosed) :=
  (ps.map fresh).flatMap (FunctionChoice.resultAt (labels m xs))

theorem decoded (ps : List Policy) (xs : List MClosed) :
    ((answers m ps xs).filterMap (extract xs) : Multiset _) = meaning ps xs := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    cases xs with
    | cons x xs => exact ProgrammedDemand.decoded (m := m) (p::ps) (x::xs)
    | nil =>
      have empty (qs : List Policy) :
          ((answers m qs []).filterMap (extract []) : Multiset _) = meaning qs [] := by
        induction qs with
        | nil => rfl
        | cons a t ih =>
          unfold answers meaning at *
          rw [List.map_cons,List.flatMap_cons,List.filterMap_append,← Multiset.coe_add,
            ih,List.map_cons,List.sum_cons]
          cases a <;> simp [FunctionChoice.resultAt,labels,addresses,fresh,square,
            diagonal,extract,IndexedDemand.lookup,token,Policy.bag,diagBag,prodBag]
      exact empty _

theorem typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) (xs : List MClosed) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ (operand xs)
      (.returns (.native NativeWireData.dataType)) :=
  IndexedDemand.tree_typed _ _ _ _ _

theorem methods_typed (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n)
    (Ξ : Fin k → CTy Tower.Head n) (p : Policy) (ps : List Policy) :
    ComputationTyping NativeWireData.rules signature Γ Δ Ξ
      (FunctionChoice.select (E := Event) (fresh p) (ps.map fresh))
      (policy (.returns (.native NativeWireData.dataType)) (.returns (.native pairType))) :=
  FunctionChoice.typed (.returns (.native (data_formed Γ)))
    (.returns (.native (pair_type_formed Γ))) _ _

abbrev State (m : ℕ) := NeedMachine Tower.Head Operation Event Empty Empty m

variable (api : Checker m) (σ : Sub Tower.Head n m)
    (env : Fin v → RuntimeValue Tower.Head Operation Event m)
    (cells : Fin k → NeedReference.CellId)

def choose (ps : List Policy) (fuel : ℕ) :=
  FunctionChoice.prepare σ env cells api (ps.map fresh) fuel

def attach (saved : List (State m)) (data : List MClosed) :=
  saved.mapM (continueMethod ⟨n,v,k,operand data,σ,env,cells⟩)

theorem supplied {ps : List Policy} {states : List (State m)}
    (ready : FunctionChoice.Prepared σ env cells (ps.map fresh) states) (xs : List MClosed) :
    ∃ ys, attach σ env cells states xs = some ys ∧
      states.map NeedReference.Machine.world = ys.map NeedReference.Machine.world ∧
      states.map NeedReference.Machine.work = ys.map NeedReference.Machine.work ∧
      ∃ cut, ∀ fuel ≥ cut, let out := proceed api ys fuel
        out.all NeedReference.isHalted = true ∧ collect xs out = (meaning ps xs,0) := by
  obtain ⟨ys,put,worlds,work,cut,enough⟩ :=
    ready.supply (IndexedDemand.tree_produces api 0 (addresses xs.tail) σ env cells)
  refine ⟨ys,put,worlds,work,cut,fun fuel le => ?_⟩
  obtain ⟨stop,seen,cost⟩ := enough fuel le
  refine ⟨stop,Prod.ext ?_ ?_⟩
  · simp only [collect,seen,List.filterMap_map]
    exact decoded (m := m) ps xs
  · have zero (n : ℕ) (bs : List Bool) :
        (bs.map (FunctionChoice.priceAt n 0)).sum = 0 := by
      induction bs with
      | nil => rfl
      | cons a t ih => rw [List.map_cons,List.sum_cons,ih]; cases a <;> simp [FunctionChoice.priceAt]
    exact cost.trans (zero ..)

/-- The cut and its first time bound depend on the *old* modes, not
on the operand. The operand query is interpreted in the resumed world,
even if the mode table has also changed. The target uses call-site
tables of indices, not a mutable-space primitive. -/
theorem live (w : World mkeys [] ()) (ps : List Policy)
    (modeRows : w.spaces modesAddr = ↑(ps.map Policy.row)) :
    Runs D LivePolicyOperand.ProgramHere supply ⟨w,{⟨[],.eval modeRead,[],[]⟩}⟩
      ⟨w.fresh,↑(ps.map (Atlas.SelectorLiveMode.control w.scope))⟩ ∧
    ∃ cut, ∀ fuel ≥ cut, let states := choose api σ env cells ps fuel
      states.all NeedReference.isHalted = true ∧ charges states = 0 ∧
      ∀ xs, ∃ ys, attach σ env cells states xs = some ys ∧
        states.map NeedReference.Machine.world = ys.map NeedReference.Machine.world ∧
        states.map NeedReference.Machine.work = ys.map NeedReference.Machine.work ∧
        ∃ second, ∀ time ≥ second, let out := proceed api ys time
          out.all NeedReference.isHalted = true ∧
          (∀ now, LivePolicyOperand.rows now xs →
            LivePolicyOperand.resume w.scope ps now = {(collect xs out).1}) ∧
          (LivePolicyOperand.rows w xs → LivePolicyOperand.restart w = {(collect xs out).1}) := by
  obtain ⟨cut,enough⟩ := FunctionChoice.ready σ env cells api (ps.map fresh)
  refine ⟨LivePolicyOperand.reaches ps w modeRows,cut,fun fuel le => ?_⟩
  have ready := enough fuel le
  refine ⟨ready.stopped,ready.cost,fun xs => ?_⟩
  obtain ⟨ys,issued,worlds,work,second,h⟩ := supplied api σ env cells ready xs
  refine ⟨ys,issued,worlds,work,second,fun time long => ?_⟩
  obtain ⟨halt,results⟩ := h time long
  refine ⟨halt,?_,?_⟩
  · rw [results]
    exact fun _ now => LivePolicyOperand.after_selection now _ _
  rw [results]
  exact fun before => LivePolicyOperand.outcomes before ps modeRows

open MenuIdentification (computed menu_eq counts modes)
open LivePolicyOperand (instanceAt at_rows at_modes restart)

theorem one_test (ps qs : List Policy) (xs : List MClosed)
    (diverse : Diverse (xs : Multiset MClosed)) :
    meaning ps xs = meaning qs xs ↔ ps.Perm qs := by
  rw [computed,computed,(Multiset.map_injective SurfaceDemand.encode_injective).eq_iff,
    modes,modes,GSLT.Dynamics.PolicyMixture.fixed_operand diverse,← menu_eq,Prod.ext_iff]

/-- At the pause a restart can be validated without inspecting the
old data. One diverse operand suffices to test the complete mode bag. -/
theorem reuse_iff (s : ℕ) (ps qs : List Policy) {xs : List MClosed}
    {now : World mkeys [] ()}
    (seen : LivePolicyOperand.rows now xs)
    (newModes : now.spaces modesAddr = ↑(qs.map Policy.row))
    (two : Diverse (xs : Multiset MClosed)) :
    LivePolicyOperand.resume s ps now = restart now ↔ ps.Perm qs := by
  rw [LivePolicyOperand.resume,restart,LivePolicyOperand.after_selection seen,
    LivePolicyOperand.outcomes seen qs newModes,Set.singleton_eq_singleton_iff]
  exact one_test ps qs xs two

theorem all_later (s : ℕ) (ps qs : List Policy) :
    (∀ n xs, LivePolicyOperand.resume s ps (instanceAt n qs xs) =
      restart (instanceAt n qs xs)) ↔ counts ps = counts qs := by
  constructor
  · intro test
    have ne : cnum 0 ≠ cnum 1 := by
      intro eq
      injection eq with _ _ op _
      injection op with bad
      exact (by decide : (0 : Int) ≠ 1) bad
    exact (menu_eq ..).mpr ((reuse_iff s ps qs (at_rows 0 qs [cnum 0,cnum 1]) (at_modes ..)
      ⟨cnum 0,by simp,cnum 1,by simp,ne⟩).mp (test 0 _))
  intro same n xs
  rw [LivePolicyOperand.resume,restart,LivePolicyOperand.after_selection (at_rows ..),
    LivePolicyOperand.outcomes (at_rows ..) qs (at_modes ..)]
  have ok : meaning ps xs = meaning qs xs := by rw [computed,computed,modes,modes,same]
  exact congrArg singleton ok

/-- A stopped machine and a different, live source query can be
compared from one experiment. The only menu prior is the number
of rows. The new data can arrive after selection on both sides. -/
theorem identifies {ps : List Policy} {states : List (State m)}
    (ready : FunctionChoice.Prepared σ env cells (ps.map fresh) states)
    (xs : List MClosed) (live : ps ≠ []) (two : Diverse (xs : Multiset MClosed)) :
    ∃ ys, attach σ env cells states xs = some ys ∧
      ∃ cut, ∀ fuel ≥ cut, let out := proceed api ys fuel
        out.all NeedReference.isHalted = true ∧
          ∀ s (qs : List Policy), ps.length = qs.length →
            ∀ vs now, LivePolicyOperand.rows now vs →
              ({(collect xs out).1} = LivePolicyOperand.resume s qs now ↔
                xs.Perm vs ∧ ps.Perm qs) := by
  obtain ⟨ys,issued,_,_,cut,done⟩ := supplied api σ env cells ready xs
  refine ⟨ys,issued,cut,fun fuel le => ?_⟩
  obtain ⟨halt,eq⟩ := done fuel le
  refine ⟨halt,fun s qs size vs now seen => ?_⟩
  rw [eq,LivePolicyOperand.resume,LivePolicyOperand.after_selection seen,Set.singleton_eq_singleton_iff]
  exact MenuIdentification.identifies xs vs two live size

theorem homogeneous (x : MClosed) :
    LivePolicyOperand.resume 0 [.share] (instanceAt 1 [.fresh] [x]) =
      restart (instanceAt 1 [.fresh] [x]) ∧
    ¬[Policy.share].Perm [.fresh] := by
  rw [LivePolicyOperand.resume,restart,LivePolicyOperand.after_selection (at_rows ..),
    LivePolicyOperand.outcomes (at_rows ..) _ (at_modes ..)]
  exact ⟨congrArg singleton (ProgrammedDemand.single x),by simp⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveFunctionHandoff
