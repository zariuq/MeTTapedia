module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveHandoff
public import Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewSubstitution

/-!
# One reached frontier, three readings

The source selector operates on two closed labels. Its target operates
on actual open identity-elimination submissions and reviews. Read off
the labels by inspecting the returned terms, not by inspecting the
menu or the branch counter. Recover evidence and material membership
from the same run. This does not ascribe native identity elimination
to the source language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveComparison

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open PolarizedNeedMachine.Settlement (result)
open PolarizedNeedInferenceService (Reply Operation)
open ScopedMotiveReview (State paired bundle decision)
open ReviewImplementation (World)
open DependentMotiveDemand (Context Input openMotive first second)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage.Elaboration (MClosed)
open SourceLanguage.ExampleLiveRevision (pairOf)
open Atlas.SelectorLiveMode (Policy)
open LiveMotiveHandoff

variable {Γ Δ : Context} (i : Input Γ) (ρ : Δ ⟶ i.basedContext)

def decode (l r : MClosed) : Tower.Tm Δ.arity → Option (Set MClosed)
  | .pair (.pair a _) (.pair b _) =>
    let label := fun t => if t = second i ρ then r else l
    some (pairOf (label a) (label b))
  | _ => none

abbrev Observation (m : ℕ) :=
  Option (PolarizedNeedMachine.Outcome Tower.Head Operation Operation Empty Empty m)

def project (l r : MClosed) : Observation Δ.arity → Option (Set MClosed)
  | some (.value (.returned (.native x))) => decode i ρ l r x
  | _ => none

def labels (l r : MClosed) (ss : List (State Δ.arity)) : Multiset (Set MClosed) :=
  (ss.map NeedReference.haltedOutcome).filterMap (project i ρ l r)

variable (c d : Reply) (now : World)

theorem read (l r : MClosed) (a b : Bool) :
    decode i ρ l r (response i c d ρ now (a,b)) =
      some (pairOf (if a then r else l) (if b then r else l)) := by
  cases a <;> cases b <;>
    simp [response,entry,bundle,decode,DependentMotiveDemand.quote_distinct i ρ]

def outcome (lr : Bool × Bool) : Observation Δ.arity :=
  some (result (response i c d ρ now lr))

theorem projection (ps : Menu) (l r : MClosed) :
    (((pairs ps).map (outcome i ρ c d now)).filterMap (project i ρ l r) : Multiset _) =
      ProgrammedDemand.meaning ps [l,r] := by
  have one (p : Policy) :
      (((choices p).map (outcome i ρ c d now)).filterMap (project i ρ l r) : Multiset _) =
        p.bag [l,r] := by
    have resultAt (a b : Bool) : project i ρ l r (outcome i ρ c d now (a,b)) =
        some (pairOf (if a then r else l) (if b then r else l)) :=
      read i ρ c d now l r a b
    cases p <;> simp only [choices,List.map_cons,List.map_nil,List.filterMap_cons,resultAt,
      List.filterMap_nil] <;> rfl
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold pairs ProgrammedDemand.meaning at *
    rw [List.flatMap_cons,List.map_append,List.filterMap_append,← Multiset.coe_add,
      ih,one,List.map_cons,List.sum_cons]

def records (ps : Menu) (ss : List (State Δ.arity)) :=
  ss.map NeedReference.haltedOutcome = (pairs ps).map (outcome i ρ c d now)

theorem at_source {ps : Menu} {ss : List (State Δ.arity)}
    (result : records i ρ c d now ps ss)
    {w : SourceLanguage.World SourceLanguage.Elaboration.mkeys [] ()}
    {l r : MClosed} (rows : LivePolicyOperand.rows w [l,r]) (s : ℕ) :
    LivePolicyOperand.resume s ps w = {labels i ρ l r ss} := by
  rw [labels,result,projection,LivePolicyOperand.resume,LivePolicyOperand.after_selection rows]
  rfl

open MaterialMotiveReview (Host expr output pairTree)
open MaterialReviewSubstitution
open ZFSetOpenMotiveReplay (displayed)
open ZFSetTypeExpressionInterpretation (Environment)

section Replay

variable (τ : Δ ⟶ openMotive.basedContext)

def submitted (lr : Bool × Bool) :=
  output lr.1 (decisionAt c d now lr.1) lr.2 (decisionAt c d now lr.2)

theorem substituted (lr : Bool × Bool) :
    response openMotive c d τ now lr = subst τ.substitution (submitted c d now lr) := by
  have left : first openMotive τ = subst τ.substitution (expr false) :=
    congrArg (subst τ.substitution) MaterialMotiveReview.terms.1
  have right : second openMotive τ = subst τ.substitution (expr true) :=
    congrArg (subst τ.substitution) MaterialMotiveReview.terms.2.1
  have fixed (v : Bool) : subst τ.substitution (decision (m := 6) v) = decision v :=
    NativeWireData.subst_encode _ _
  rcases lr with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [response,entry,submitted,output,MaterialMotiveReview.item,bundle,
      left,right,subst,fixed,ite_true,ite_false,Bool.false_eq_true]

universe u

variable (host : Host.{u}) {trees : Trees Δ.arity}
    (accept : admit τ trees = true) (e : Environment.{u} Δ.arity)

/-- Recheck the substituted result and its type. The denotation
comes from the material interpreter, not from the source decoder. -/
theorem replay (ok : ZFSetOpenMotiveReplay.valid host.heads host.constants (pull host accept e))
    (lr : Bool × Bool) :
    let A := paired displayed
    let B := subst τ.substitution A
    let t := response openMotive c d τ now lr
    let witness := NativeJudgmentReplay.substitute τ.substitution trees
      (submitted c d now lr) A (pairTree lr.1 lr.2)
    let form := NativeJudgmentReplay.substitute τ.substitution trees A (.head level) resultTree
    let Z := host.interpretedType (pull host accept e)
    let z := host.report (pull host accept e) (decisionAt c d now lr.1) (decisionAt c d now lr.2)
    MaterialReviewReplay.recover (submitted c d now lr) = some (pairTree lr.1 lr.2) ∧
    checked Δ.raw B (.head level) form = true ∧ checked Δ.raw t B witness = true ∧
    evaluate host e B (.head level) form = some Z ∧ evaluate host e t B witness = some z ∧ z ∈ Z := by
  obtain ⟨yes,pair,_,_,ty,den,inside,rfl,rfl⟩ :=
    typed_meaning host accept e lr.1 (decisionAt c d now lr.1) lr.2 (decisionAt c d now lr.2) ok
  dsimp only
  rw [substituted]
  exact ⟨MaterialReviewReplay.recovered ..,yes,pair,ty,den,inside⟩

theorem every_output (ok : ZFSetOpenMotiveReplay.valid host.heads host.constants (pull host accept e))
    {ps : Menu} {ss : List (State Δ.arity)} (law : records openMotive τ c d now ps ss)
    {s : State Δ.arity} (mem : s ∈ ss) :
    let A := subst τ.substitution (paired displayed)
    ∃ (t : Tower.Tm Δ.arity) (tree : NativeJudgmentReplay.Code Δ.arity) (Z z : ZFSet.{u}),
      NeedReference.haltedOutcome s = some (result t) ∧
      FormationSensitive.Judgment common.rules Δ.raw t A ∧
      checked Δ.raw t A tree = true ∧
      evaluate host e A (.head level)
        (NativeJudgmentReplay.substitute τ.substitution trees
          (paired displayed) (.head level) resultTree) = some Z ∧
      evaluate host e t A tree = some z ∧ z ∈ Z := by
  have observed := List.mem_map_of_mem (f := NeedReference.haltedOutcome) mem
  rw [law] at observed
  obtain ⟨lr,_,atRow⟩ := List.mem_map.mp observed
  obtain ⟨_,_,accepted,ty,value,inside⟩ := replay c d now τ host accept e ok lr
  exact ⟨_,_,_,_,atRow.symm,⟨Δ.formed,code_typed openMotive c d τ now lr⟩,accepted,ty,value,inside⟩

/-- One computation generates every reading. The existential frontier
precedes the quantifiers over the source labels and material hosts. -/
theorem joined (old : World) (ps : Menu)
    (w : SourceLanguage.World SourceLanguage.Elaboration.mkeys [] ())
    (modes : w.spaces Atlas.SelectorLiveMode.modesAddr = ↑(ps.map Policy.row)) :
    SourceLanguage.Runs SourceLanguage.ExampleLiveRevision.D LivePolicyOperand.ProgramHere
      SourceLanguage.ExampleLiveRevision.supply
      ⟨w,{⟨[],.eval Atlas.SelectorLiveMode.modeRead,[],[]⟩}⟩
      ⟨w.fresh,↑(ps.map (Atlas.SelectorLiveMode.control w.scope))⟩ ∧
    ∃ cut, ∀ n ≥ cut, let held := startMenu τ.substitution old ps n
      ∀ a b next, ∃ bound, ∀ fuel ≥ bound,
        ∃ ss, runLater openMotive a b τ next held fuel = some ss ∧
          ss.all NeedReference.isHalted = true ∧
          ScopedActionTrace.Handoff.charges ss = calls ps ∧
          records openMotive τ a b next ps ss ∧
          (∀ l r v, LivePolicyOperand.rows v [l,r] →
            LivePolicyOperand.resume w.scope ps v = {labels openMotive τ l r ss}) ∧
          ∀ (h : Host.{u}) (ts : Trees Δ.arity) (yes : admit τ ts = true)
            (ε : Environment.{u} Δ.arity),
            ZFSetOpenMotiveReplay.valid h.heads h.constants (pull h yes ε) →
            ∀ s ∈ ss, ∃ t z, ∃ tree : NativeJudgmentReplay.Code Δ.arity,
              let B := subst τ.substitution (paired displayed)
              NeedReference.haltedOutcome s = some (result t) ∧
              checked Δ.raw t B tree = true ∧ evaluate h ε t B tree = some z ∧
              z ∈ h.interpretedType (pull h yes ε) := by
  obtain ⟨cut,enough⟩ := reached openMotive τ old ps
  refine ⟨LivePolicyOperand.reaches ps w modes,cut,fun n le a b next => ?_⟩
  obtain ⟨bound,ok⟩ := enough n le a b next
  refine ⟨bound,fun fuel long => ?_⟩
  obtain ⟨ss,ran,halt,seen,cost⟩ := ok fuel long
  have law : records openMotive τ a b next ps ss := seen
  refine ⟨ss,ran,halt,cost,law,fun _ _ _ rows => at_source _ _ _ _ _ law rows _,?_⟩
  intro h ts yes ε valid s mem
  have item := List.mem_map_of_mem (f := NeedReference.haltedOutcome) mem
  rw [seen] at item
  obtain ⟨lr,_,atRow⟩ := List.mem_map.mp item
  obtain ⟨_,_,accepted,_,value,inside⟩ := replay a b next τ h yes ε valid lr
  exact ⟨_,_,_,atRow.symm,accepted,value,inside⟩

end Replay

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveComparison
