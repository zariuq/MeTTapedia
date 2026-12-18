module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialMotiveReview

/-!
# Reading a material result from the actual suspended computation

The replay tree is reconstructed from each returned term and sent
through the shared checker. The observer supplies no expected arm.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewReplay

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open NativeJudgmentReplay (Code)
open ZFSetOpenMotiveReplay (ctx source expanded displayed valid)
open ZFSetTypeExpressionInterpretation (Environment)
open PolarizedNeedInferenceService (Reply)
open ReviewImplementation (World authority)
open ScopedMotiveReview
open DependentMotiveDemand (openMotive)
open MaterialMotiveReview
open LateMotiveStrategy (checkpoint move)

def propose : Tower.Tm 6 → Option (Code 6)
  | .pair (.pair l _) (.pair r _) =>
      some (pairTree (decide (l = expanded)) (decide (r = expanded)))
  | _ => none

def recover (t : Tower.Tm 6) : Option (Code 6) :=
  (propose t).filter (checks t (paired displayed))

theorem recovered (i u j v : Bool) :
    recover (output i u j v) = some (pairTree i j) := by
  have arm (b : Bool) : decide (expr b = expanded) = b := by
    have ne : source ≠ expanded := by
      intro eq
      apply DependentMotiveDemand.quote_distinct openMotive (𝟙 _)
      change subst ids source = subst ids expanded
      rw [subst_ids,subst_ids,eq]
    cases b <;> simp [expr,ne]
  have guess : propose (output i u j v) = some (pairTree i j) := by
    unfold output item bundle
    rw [propose,arm,arm]
  simp [recover,guess,replay]

theorem trusted {t : Tower.Tm 6} {tree : Code 6} (ok : recover t = some tree) :
    FormationSensitive.Judgment common.rules ctx t (paired displayed) := by
  exact sound (Option.filter_eq_some_iff.mp ok).2

theorem bad_shape : recover (.pair source expanded) = none := by rfl

universe u

variable (h : Host.{u}) (e : Environment.{u} 6)

noncomputable def material (t : Tower.Tm 6) : Option ZFSet.{u} :=
  match recover t with
  | none => none
  | some tree => h.den e t (paired displayed) tree

theorem entry (ok : valid h.heads h.constants e) (i x j y : Bool) :
    material h e (output i x j y) = some (h.report e x y) := by
  rw [material,recovered]
  exact h.at_output e ok i x j y

theorem read_sound {t : Tower.Tm 6} {z : ZFSet.{u}} (ok : material h e t = some z) :
    FormationSensitive.Judgment common.rules ctx t (paired displayed) := by
  unfold material at ok
  split at ok
  · contradiction
  · rename_i tree found
    exact trusted found

theorem unsupported :
    material h e (.pair source expanded) = none := by
  simp [material,bad_shape]

def table (x y u v : Bool) : Policy → List (Bool × Bool)
  | .cache => [(x,x),(y,y)]
  | .revisit => [(x,u),(y,v)]
  | .renew => [(x,u),(x,v),(y,u),(y,v)]

open ScopedActionTrace (Reading)

noncomputable def readResult : Bool × Option (Reading Tower.Head PolarizedNeedInferenceService.Operation 6) →
    Option ZFSet.{u}
  | (true,some r) => material h e r.answer
  | _ => none

variable (c d : Reply) (p : Policy) (old now : World)

def run := move p openMotive c d now (checkpoint openMotive c d (𝟙 _) old)

noncomputable def inspect : Option (List (Option ZFSet.{u})) :=
  match run c d p old now with
  | none => none
  | some ss => some ((ss.map view).map (readResult h e))

def expected := table (ScopedMotiveReview.valid old c) (ScopedMotiveReview.valid old d)
  (ScopedMotiveReview.valid now c) (ScopedMotiveReview.valid now d) p

theorem reached :
    ∃ ss : List (State 6), run c d p old now = some ss ∧
      ss.map view = (rows openMotive c d p (𝟙 _) old now).map (fun r => (true,some r)) ∧
      (Mettapedia.Machines.BranchLocalNeed.EffectOccurrences.visible watch ss).card = paid p := by
  obtain ⟨ss,moved,seen,fee⟩ := LateMotiveStrategy.late p openMotive c d (𝟙 _) old now
  exact ⟨ss,moved,seen.trans (exact_replay ..),fee⟩

theorem decoded_table (ok : valid h.heads h.constants e) (x y u v : Bool) :
    ((predict (bundle (expr false) (decision x)) (bundle (expr true) (decision y))
      (bundle (expr false) (decision u)) (bundle (expr true) (decision v)) p).map
      (fun r => (true,some r))).map (readResult h e) =
      (table x y u v p).map (fun pair => some (h.report e pair.1 pair.2)) := by
  have known (i x j y : Bool) (log : ScopedActionTrace.Log PolarizedNeedInferenceService.Operation) :
      readResult h e (true,some (outcome (bundle (expr i) (decision x)) (bundle (expr j) (decision y))
        log)) = some (h.report e x y) :=
    entry h e ok i x j y
  cases p <;> simp only [predict,table,List.map_cons,List.map_nil,known]

theorem values (ok : valid h.heads h.constants e) :
    inspect h e c d p old now =
      some ((expected c d p old now).map (fun pair => some (h.report e pair.1 pair.2))) := by
  obtain ⟨ss,done,eq,_⟩ := reached c d p old now
  simp only [inspect,done]
  erw [eq,rows]
  have first : DependentMotiveDemand.first openMotive (𝟙 _) = source :=
    (subst_ids (DependentMotiveDemand.original openMotive)).trans terms.1
  have second : DependentMotiveDemand.second openMotive (𝟙 _) = expanded :=
    (subst_ids (DependentMotiveDemand.expanded openMotive)).trans terms.2.1
  erw [first,second]
  exact congrArg some (decoded_table h e p ok _ _ _ _)

/-- No partial output at the demonstrated cut: every physical answer
has both a checked native judgment and a mathematical member. -/
theorem every_output (ok : valid h.heads h.constants e)
    {ss : List (State 6)} (ran : run c d p old now = some ss)
    {s : State 6} (hs : s ∈ ss) :
    ∃ r z, view s = (true,some r) ∧ material h e r.answer = some z ∧
      FormationSensitive.Judgment common.rules ctx r.answer (paired displayed) ∧
      z ∈ h.interpretedType e := by
  have observed := values h e c d p old now ok
  simp only [inspect,ran,Option.some.injEq] at observed
  have item := List.mem_map_of_mem (f := readResult h e) (List.mem_map_of_mem (f := view) hs)
  erw [observed] at item
  obtain ⟨⟨u,v⟩,_,eq⟩ := List.mem_map.mp item
  rcases hv : view s with ⟨closed,result⟩
  rw [hv] at eq
  cases closed with
  | false => cases eq
  | true =>
    cases result with
    | none => cases eq
    | some r =>
      have got : material h e r.answer = some (h.report e u v) := eq.symm
      exact ⟨r,_,rfl,got,read_sound h e got,h.report_mem e ok u v⟩

def waiting : List (State 6) := checkpoint openMotive c d (𝟙 _) old

theorem paused :
    ((waiting c d old).map view).map (readResult h e) = [none,none] := by
  run_tac ProviderDeclaration.byConversion

end Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewReplay
