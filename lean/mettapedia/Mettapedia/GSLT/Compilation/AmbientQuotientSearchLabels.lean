module

public import Mettapedia.GSLT.Compilation.AmbientQuotientSearch
public import Mettapedia.OSLF.MeTTaIL.PatternTokens
public import Mathlib.Logic.Encodable.Basic

/-! # Rule and congruence-site labels across ambient static equivalence

The finite normal presentations for plain reductions cover the target classes
of reactions. An observation can also inspect the rule ordinal and a chain of
congruence-premise ordinals in the original witness. An arbitrary equivalent
redex may carry such a witness. The search below checks each candidate redex
by canonical equality and retains the labels of its actual reference firings.

A finite supplied set gives sound positive answers. Enumerating the syntax
and increasing the premise depth makes every finite labelled path visible in
the limit. Failure at one budget is compatible with success at a larger one.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.AmbientQuotientSearch.Labels
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open ReferenceStep
open Mettapedia.OSLF.NativeTypes.GeneratedLogic

/-- Observations of one reaction witness, with explicit congruence sites. -/
inductive ReactionLabel where
  | any
  | rule (ordinal : Nat)
  | under (ordinal : Nat) (inner : ReactionLabel)
  deriving DecidableEq, Repr

def ReactionLabel.toLabel : ReactionLabel → StepLabel
  | .any => .any
  | .rule i => .rule i
  | .under i inner => .under i inner.toLabel

private theorem plainPlacement {L : LanguageDef.Source} {reading : LanguageReading} (l : ReactionLabel) (s r : Pattern) :
    Placed RelationEnv.empty L reading l.toLabel s r ↔ ObjectEquivalent RelationEnv.empty L reading s r := by
  cases l <;> rfl

private theorem base_self (l : ReactionLabel) : l.toLabel.base = l.toLabel := by cases l <;> rfl

/-- A computable complete numbering, using the independently reversible
pattern-token reader and natural codes of finite lists of Unicode scalars. -/
def code (p : Pattern) : Nat :=
  Encodable.encode ((PatternTokens.encode p).map (fun s => s.toList.map Char.toNat))

def decode (n : Nat) : Option Pattern := do
  let words : List (List Nat) ← Encodable.decode n
  PatternTokens.decode (words.map fun chars => String.ofList (chars.map Char.ofNat))

theorem decode_code (p : Pattern) : decode (code p) = some p := by
  simp [decode,code,List.map_map,Function.comp_def,PatternTokens.decode_encode]

def pool (budget : Nat) := (List.range (budget+1)).filterMap decode

theorem mem_pool {p : Pattern} {k : Nat} (bound : code p ≤ k) : p ∈ pool k :=
  List.mem_filterMap.mpr ⟨code p,List.mem_range.mpr (by omega),decode_code p⟩

variable {Label : Type} {L : LanguageDef.Source} {reading : LanguageReading} (F : Profile Label L reading)

def checkedTargets (presentations : List Pattern) (fuel : Nat) (accepts : Witness → Bool) (s : Pattern) : List Pattern :=
  ((presentations.filter (fun redex => F.domain redex && F.canon redex == F.canon s)).flatMap fun redex =>
    ((stepsAt RelationEnv.empty L fuel redex).filter
      (fun entry => accepts entry.1 && F.domain entry.2)).map (fun entry => F.canon entry.2)).eraseDups

theorem mem_checkedTargets (presentations : List Pattern) (fuel : Nat) (accepts : Witness → Bool) (s t : Pattern) :
    t ∈ checkedTargets F presentations fuel accepts s ↔
      ∃ r ∈ presentations, F.domain r = true ∧ F.canon r = F.canon s ∧
        ∃ entry ∈ stepsAt RelationEnv.empty L fuel r,
          accepts entry.1 = true ∧ F.domain entry.2 = true ∧ F.canon entry.2 = t := by
  simp only [checkedTargets,List.mem_eraseDups,List.mem_flatMap,List.mem_filter,List.mem_map,Bool.and_eq_true,beq_iff_eq]
  aesop

abbrev fromPool (presentations : List Pattern) (fuel : Nat) (l : ReactionLabel) (s : Pattern) : List Pattern :=
  checkedTargets F presentations fuel l.toLabel.admits s

/-- The enumerator uses literal inputs. Its witness can be used in the
schematic semantics in either direction on admitted redexes. -/
def Agrees : Prop :=
  ∀ {s w t}, F.domain s = true →
    (Fixed.StepValid RelationEnv.empty L s w t ↔ StepValid RelationEnv.empty L s w t)

theorem nu_agrees : Agrees Nu.profile := by
  intro s w t h
  obtain ⟨typed,obj⟩ := AmbientNuForms.typed_of_domain h
  exact RigidArguments.witness_iff (sorts := ["Name"]) RelationEnv.empty
    AmbientNuForms.profile (by decide) typed obj

theorem comm_agrees : Agrees Communicating.profile := by
  intro s w t h
  obtain ⟨typed,obj⟩ := AmbientCommForms.typed_of_domain h
  exact RigidArguments.witness_iff (sorts := ["Name"]) RelationEnv.empty
    AmbientCommForms.profile (by decide) typed obj

variable (states : ∀ {x}, F.domain x = true → IsState x) (reference : reading.rules = .reference)
  (agreement : Agrees F)

include states reference agreement in
theorem sound {s t : Pattern} (good : F.domain s = true) {presentations fuel l}
    (found : t ∈ fromPool F presentations fuel l s) :
    F.domain t = true ∧ (referenceStructure RelationEnv.empty L reading).step s l.toLabel t := by
  obtain ⟨r,_,admitted,same,⟨w,u⟩,member,labelled,result,rfl⟩ := (mem_checkedTargets ..).mp found
  have valid : RuleValid RelationEnv.empty L reading.rules r w u := by
    rw [reference]
    exact (agreement admitted).mp (stepValid_of_mem_stepsAt RelationEnv.empty L member)
  have before : ObjectEquivalent RelationEnv.empty L reading s r :=
    .trans _ _ _ (F.canonical.equivalent good) (same ▸ .symm _ _ (F.canonical.equivalent admitted))
  exact ⟨F.canonical.admitted_canon result, states good,
    states (F.canonical.admitted_canon result),r,u,w,(plainPlacement _ _ _).mpr before,states admitted,
    valid,states result,F.canonical.equivalent result,by simpa only [base_self] using labelled⟩

variable (plain : Label) (plain_is : F.label plain = .any)

include reference agreement plain_is in
theorem eventually {s t : Pattern} (good : F.domain s = true) {l : ReactionLabel}
    (step : (referenceStructure RelationEnv.empty L reading).step s l.toLabel t) :
    ∃ leastBudget, ∀ k ≥ leastBudget, F.canon t ∈ fromPool F (pool k) k l s := by
  obtain ⟨_,_,r,u,w,placed,rs,valid,us,after,accept⟩ := step
  have before := (plainPlacement _ _ _).mp placed
  have rg := F.canonical.invariant good before
  have ug : F.domain u = true := F.keeps (l := plain) rg (by
    rw [plain_is]
    exact ⟨rs,us,r,u,w,.refl _,rs,valid,us,.refl _,rfl⟩)
  have valid' : StepValid RelationEnv.empty L r w u := by simpa only [reference,RuleValid] using valid
  refine ⟨max (code r) w.depth,fun k hk => (mem_checkedTargets ..).mpr ?_⟩
  exact ⟨r,mem_pool ((le_max_left ..).trans hk),rg,(F.canonical.same good before).symm,
    (w,u),mem_stepsAt_of_stepValid _ _ ((agreement rg).mpr valid') ((le_max_right ..).trans hk),
    by simpa only [base_self] using accept,ug,F.canonical.same ug after⟩

/-- Reaction count is the length of the word. Search budget independently
bounds representative enumeration and the depth of reference premises. -/
def runAt (k : Nat) : List ReactionLabel → Pattern → List Pattern
  | [], s => [F.canon s]
  | l :: rest, s => ((fromPool F (pool k) k l s).flatMap (runAt k rest)).eraseDups

private theorem run_canon {s : Pattern} (good : F.domain s = true) (k : Nat) (word : List ReactionLabel) :
    runAt F k word (F.canon s) = runAt F k word s := by cases word <;> simp [runAt,fromPool,checkedTargets,F.canonical.idempotent good]

include states reference agreement in
theorem run_sound {s : Pattern} (good : F.domain s = true) {z : Pattern} (k : Nat) (word : List ReactionLabel)
    (found : z ∈ runAt F k word s) :
    ∃ t, Profile.Path (fun x (l : ReactionLabel) y =>
      (referenceStructure RelationEnv.empty L reading).step x l.toLabel y) word s t ∧ F.canon t = z := by
  induction word generalizing s z with
  | nil => exact ⟨s,.nil _,(List.mem_singleton.mp found).symm⟩
  | cons l rest ih =>
    obtain ⟨v,hit,remaining⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp found)
    obtain ⟨vg,edge⟩ := sound F states reference agreement good hit
    obtain ⟨t,path,eq⟩ := ih vg remaining
    exact ⟨t,.cons edge path,eq⟩

include reference agreement plain_is in
theorem run_eventually {s t : Pattern} (good : F.domain s = true) {word : List ReactionLabel}
    (path : Profile.Path (fun x (l : ReactionLabel) y =>
      (referenceStructure RelationEnv.empty L reading).step x l.toLabel y) word s t) :
    ∃ bound, ∀ k ≥ bound, F.canon t ∈ runAt F k word s := by
  induction path with
  | nil => exact ⟨0,fun _ _ => .head _⟩
  | @cons l word s u t edge tail ih =>
    obtain ⟨_,_,r,v,w,before,rs,valid,vs,after,_⟩ := edge
    have step : (referenceStructure RelationEnv.empty L reading).step s (F.label plain) u := by
      rw [plain_is]
      refine ⟨?_,?_,r,v,w,(plainPlacement _ _ _).mp before,rs,valid,vs,after,rfl⟩
      all_goals assumption
    have gu := F.keeps good step
    obtain ⟨b₁,first⟩ := eventually F reference agreement plain plain_is good
      (show (referenceStructure RelationEnv.empty L reading).step s l.toLabel u by
        exact ⟨by assumption,by assumption,r,v,w,before,rs,valid,vs,after,by assumption⟩)
    obtain ⟨b₂,rest⟩ := ih gu
    refine ⟨max b₁ b₂,fun k hk => List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,first k ((le_max_left ..).trans hk),?_⟩)⟩
    rw [run_canon F gu k word]
    exact rest k ((le_max_right ..).trans hk)

end Mettapedia.GSLT.Compilation.AmbientQuotientSearch.Labels
