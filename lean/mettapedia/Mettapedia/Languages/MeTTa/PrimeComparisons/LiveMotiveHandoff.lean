module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveFunctionHandoff
public import Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewReplay

/-!
# Stored policy functions acting on an open identity eliminator

One stopped frontier, independent of the two submissions and of
future authority, can later be applied to a producer of dependent
evidence. The returned data contain the submitted term, the current
verdict and a witness. Count physical requests separately from answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveHandoff

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open ScopedComputation ScopedActionTrace
open PolarizedNeed Strategies PolarizedNeedMachine PolarizedNeedMachine.Settlement
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open NativeIndexedFamilies.Intrinsic (motiveLevel)
open ReviewImplementation (World authority)
open ScopedMotiveReview
open DependentMotiveDemand (Context Input original expanded kind first second)
open ProgrammedDemand (fresh)

abbrev Mode := Atlas.SelectorLiveMode.Policy
abbrev MachineAPI (m : ℕ) := API Tower.Head Operation Empty Empty m
abbrev Menu := List Mode

variable {Γ Δ : Context} (i : Input Γ) (c d : Reply)

def proposals := Code.choose (arm (original i) (ticket c)) (arm (expanded i) (ticket d))

theorem argument :
    ScopedComputation.Typing common.rules signature i.basedContext.raw
      (proposals i c d) (packet (kind i)) :=
  .choose (arm_typed (DependentMotiveDemand.formed i) i.nativeJ.typed (ticket_typed _ _))
    (arm_typed (DependentMotiveDemand.formed i)
      (DependentMotiveDemand.expanded_typed i) (ticket_typed _ _))

theorem typed (p : Mode) (ps : Menu) :
    Checked i.basedContext.raw (usePolicy (FunctionChoice.select (fresh p) (ps.map fresh))
      (code (proposals i c d)) demandPair) (paired (kind i)) := by
  have b := packet_formed (DependentMotiveDemand.formed i)
  have pairForm : ComputationFormation common.rules i.basedContext.raw
      (.returns (.native (paired (kind i)))) :=
    .returns (.native ⟨_,.sort _,.sigmaForm b (.sort _) b.weaken (.sort _) (.sorts ..)⟩)
  have arg : ComputationFormation common.rules i.basedContext.raw
      (.returns (.native (packet (kind i)))) := .returns (.native ⟨_,.sort _,b⟩)
  exact demand_typed some b (.sort _) (.sorts ..) (.sort _)
    (argument i c d) (FunctionChoice.typed arg pairForm ..)

variable (ρ : Δ ⟶ i.basedContext) (old now : World)

def data := [bundle (first i ρ) (decision (ScopedMotiveReview.valid now c)),
             bundle (second i ρ) (decision (ScopedMotiveReview.valid now d))]

def input : Closure Tower.Head Operation Operation Δ.arity :=
  ⟨_,0,0,code (proposals i c d),ρ.substitution,Fin.elim0,Fin.elim0⟩

def service (now : World) (m : ℕ) : MachineAPI m :=
  implementation (reviewer now)

theorem produces :
    Produces (service now Δ.arity) (input i c d ρ) (data i c d ρ now) 2 := by
  intro A
  have law := (realize_compile (F := Empty) (U := Empty) some (reviewer now)
    (proposals i c d) ρ.substitution (v := 0) (k := 0) Fin.elim0 Fin.elim0).produces (A := A)
  have answers : (plan some (reviewer now) ρ.substitution (proposals i c d)).readings.map
      Reading.answer = data i c d ρ now := by
    change [receive (original i) (ticket c) ρ.substitution (reviewer now),
      receive (expanded i) (ticket d) ρ.substitution (reviewer now)] = _
    rw [reviewed,reviewed]
    rfl
  rw [answers] at law
  exact law

def startMenu {a b : ℕ} (σ : Sub Tower.Head a b) (old : World) (ps : Menu) (fuel : ℕ) :=
  FunctionChoice.prepare (v := 0) (k := 0) (E := Operation) σ Fin.elim0 Fin.elim0
    (service old b) (ps.map fresh) fuel

def resume (xs : List (State Δ.arity)) :=
  xs.mapM (continueMethod (input i c d ρ))

def resultList (ps : Menu) :=
  (ps.map fresh).flatMap (FunctionChoice.resultAt (data i c d ρ now))

def calls (ps : Menu) := (ps.map fresh).map (FunctionChoice.priceAt 2 2) |>.sum

theorem charges_eq (ps : Menu) :
    calls ps = 2 * (MenuIdentification.counts ps).1 + 6 * (MenuIdentification.counts ps).2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold calls at *
    cases p <;> simp only [MenuIdentification.counts,List.map_cons,List.sum_cons,
      fresh,FunctionChoice.priceAt,Bool.false_eq_true,ite_true,ite_false] <;> omega

/-- The order of the quantifiers matters. Neither submission nor the
new review authority is needed to choose and retain the methods. -/
theorem staged (ps : Menu) :
    ∃ cut, ∀ n ≥ cut, let held := startMenu ρ.substitution old ps n
      held.all NeedReference.isHalted = true ∧ Handoff.charges held = 0 ∧
      ∀ c d now, ∃ ys, resume i c d ρ held = some ys ∧
        held.map NeedReference.Machine.world = ys.map NeedReference.Machine.world ∧
        held.map NeedReference.Machine.work = ys.map NeedReference.Machine.work ∧
        ∃ finish, ∀ fuel ≥ finish, let out := proceed (service now Δ.arity) ys fuel
          out.all NeedReference.isHalted = true ∧
          out.map NeedReference.haltedOutcome =
            ((resultList i c d ρ now ps).map fun x => some (result x)) ∧
          Handoff.charges out = calls ps := by
  obtain ⟨cut,enough⟩ := FunctionChoice.ready (v := 0) (k := 0) (E := Operation)
    ρ.substitution Fin.elim0 Fin.elim0 (service old Δ.arity) (ps.map fresh)
  refine ⟨cut,fun n le => ?_⟩
  have ready := enough n le
  exact ⟨ready.stopped,ready.cost,fun c d now =>
    ready.supply (p := code (proposals i c d)) (produces i c d ρ now)⟩

/-- Observable tags of the two submissions, with occurrence order. -/
def choices : Mode → List (Bool × Bool)
  | .share => [(false,false),(true,true)]
  | .fresh => [(false,false),(false,true),(true,false),(true,true)]

def pairs (ps : Menu) := ps.flatMap choices

def decisionAt (flag : Bool) :=
  ScopedMotiveReview.valid now (if flag then d else c)

def entry (flag : Bool) :=
  bundle (if flag then second i ρ else first i ρ) (decision (decisionAt c d now flag))

def response (lr : Bool × Bool) :=
  Tm.pair (entry i c d ρ now lr.1) (entry i c d ρ now lr.2)

theorem table (ps : Menu) :
    resultList i c d ρ now ps = (pairs ps).map (response i c d ρ now) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold resultList pairs at *
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,ih]
    cases p <;> rfl

theorem size (ps : Menu) :
    (pairs ps).length = 2 * (MenuIdentification.counts ps).1 +
      4 * (MenuIdentification.counts ps).2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold pairs at *
    cases p <;> simp only [MenuIdentification.counts,List.flatMap_cons,List.length_append,
      choices,List.length_cons,List.length_nil] <;> omega

theorem code_typed (lr : Bool × Bool) :
    Has Δ.raw (response i c d ρ now lr) (subst ρ.substitution (paired (kind i))) := by
  rw [paired_substitute]
  have ok : Has Δ.raw (subst ρ.substitution (kind i)) (.head (.sort motiveLevel)) :=
    (DependentMotiveDemand.formed i).substitute ρ.typed
  have item (a : Bool) : Has Δ.raw (entry i c d ρ now a)
      (packet (subst ρ.substitution (kind i))) := by
    apply bundle_typed ok
    · split
      · exact (DependentMotiveDemand.right i ρ).typed
      · exact (DependentMotiveDemand.left i ρ).typed
    exact HOLNativeRelatorCompatibility.wire_typing (NativeWireData.encode_typing _ _)
  exact pair_typed ok (item _) (item _)

def runLater (held : List (State Δ.arity)) (fuel : ℕ) :=
  (resume i c d ρ held).map fun ys => proceed (service now Δ.arity) ys fuel

theorem reached (ps : Menu) :
    ∃ cut, ∀ n ≥ cut, let held := startMenu ρ.substitution old ps n
      ∀ c d now, ∃ bound, ∀ fuel ≥ bound,
        ∃ ss, runLater i c d ρ now held fuel = some ss ∧
          ss.all NeedReference.isHalted = true ∧
          ss.map NeedReference.haltedOutcome = (pairs ps).map
            (fun lr => some (result (response i c d ρ now lr))) ∧
          Handoff.charges ss = calls ps := by
  obtain ⟨cut,ok⟩ := staged i ρ old ps
  refine ⟨cut,fun n le c d now => ?_⟩
  obtain ⟨ys,issued,_,_,bound,done⟩ := (ok n le).2.2 c d now
  refine ⟨bound,fun k later => ?_⟩
  obtain ⟨stop,answers,paid⟩ := done k later
  rw [runLater,issued,Option.map_some]
  refine ⟨_,rfl,stop,?_,paid⟩
  rw [answers,table,List.map_map]
  rfl

theorem mixed :
    pairs [.share,.fresh] =
      [(false,false),(true,true),(false,false),(false,true),(true,false),(true,true)] ∧
      calls [.share,.fresh] = 8 := ⟨rfl,rfl⟩

/-- Equal bag sizes can still demand different work. -/
theorem equal_sizes :
    (pairs [.share,.share]).length = (pairs [.fresh]).length ∧
    calls [.share,.share] ≠ calls [.fresh] ∧
    ¬ (pairs [.share,.share]).Perm (pairs [.fresh]) := by
  refine ⟨rfl,by decide,fun p => ?_⟩
  have wrong := p.mem_iff.mpr (show (false,true) ∈ pairs [.fresh] from by decide)
  exact (by decide : (false,true) ∉ pairs [.share,.share]) wrong

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveHandoff
