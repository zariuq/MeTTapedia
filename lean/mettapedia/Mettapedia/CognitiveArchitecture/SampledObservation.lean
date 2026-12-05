import Mettapedia.CognitiveArchitecture.ContinuingRevision

/-! # Sampling and decoding as separate Transform firings

The sensor records a raw value against a sampling ticket. A decoder can run
later, after external signals change. Each completed decode agrees with the
signal at sampling if the ticket was clear and no intervening process added
a different sample under that ticket.
-/
set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.SampledObservation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep NamesOnTheStep.IssuingControls
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)
open DialectsAsStrategies.HEOnTheStep (read_firing)
open FragmentsOfTheStep.GroundFirings (ground_valid)

def signal (value : Nat) : Expr := .app (.sym 0) (.sym value)
def sample (ticket value : Nat) : Expr := .app (.app (.sym 1) (.sym ticket)) (.sym value)
def report (ticket value : Nat) : Expr := .app (.app (.sym 2) (.sym ticket)) (.sym value)
def capture (ticket value : Nat) : RuleInstance Expr := ⟨[],[signal value],[],[],[sample ticket value]⟩
def decode (interpret : Nat → Nat) (ticket raw : Nat) : RuleInstance Expr :=
  ⟨[sample ticket raw],[],[],[],[report ticket (interpret raw)]⟩

abbrev Has (s : Conf) (label : Expr) := label ∈ labels Prod.fst s.present
abbrev Firing (r : RuleInstance Expr) (s t : Conf) := Step ground Prod.fst r s t

theorem completed_readout {start sampled later done : Conf} {ticket actual recorded raw : Nat} (interpret : Nat → Nat)
    (uniqueSignal : ∀ v, Has start (signal v) → v = actual)
    (clear : ∀ v, ¬ Has start (sample ticket v))
    (captured : Firing (capture ticket recorded) start sampled)
    (noSpurious : ∀ v, Has later (sample ticket v) → Has sampled (sample ticket v))
    (decoded : Firing (decode interpret ticket raw) later done) :
    raw = actual ∧ Has done (report ticket (interpret actual)) := by
  obtain ⟨_,read,_,made⟩ := read_firing captured
  obtain ⟨takes,_,_,written⟩ := read_firing decoded
  have observed : recorded = actual := uniqueSignal _ (read _ (by simp [capture]))
  have input : Has later (sample ticket raw) := Multiset.mem_of_le takes (by simp [decode])
  have stored := noSpurious raw input
  unfold Has at stored
  rw [made] at stored
  have same : raw = recorded := by
    have either : Has start (sample ticket raw) ∨ sample ticket raw = sample ticket recorded := by
      simpa [capture,Has] using stored
    simpa [sample] using either.resolve_left (clear raw)
  refine ⟨same.trans observed,?_⟩
  unfold Has
  rw [written,← observed,← same]
  exact Multiset.mem_add.mpr (Or.inr (by simp [decode]))

namespace Controls
private def lit : Conf := ⟨[],{(signal 1,0)}⟩
private def sense : Selection Occ := ⟨[],[(signal 1,0)],[(sample 0 1,0)]⟩
private def buffered := sense.result Prod.fst (capture 0 1) lit
private def switchOff : RuleInstance Expr := ⟨[signal 1],[],[],[],[signal 0]⟩
private def flipLamp : Selection Occ := ⟨[(signal 1,0)],[],[(signal 0,0)]⟩
private def dark := flipLamp.result Prod.fst switchOff buffered
private def publishReading : Selection Occ := ⟨[(sample 0 1,0)],[],[(report 0 1,0)]⟩
private def finish := publishReading.result Prod.fst (decode id 0 1) dark

/-- All three steps fire on one actual store. Reading the now-dark lamp at
decode time would give a different answer. -/
theorem flash_then_dark :
    Firing (capture 0 1) lit buffered ∧ Firing switchOff buffered dark ∧
    Has dark (signal 0) ∧ ¬ Has dark (signal 1) ∧
    Firing (decode id 0 1) dark finish ∧ Has finish (report 0 1) ∧
    ¬ ∃ t, Firing (decode id 0 0) dark t := by
  have sensed : sense.Valid ground Prod.fst (capture 0 1) lit := by
    apply ground_valid <;> first | decide | simp [capture,lit]
  have switched : flipLamp.Valid ground Prod.fst switchOff buffered := by
    apply ground_valid <;> first | decide | simp [switchOff]
  have published : publishReading.Valid ground Prod.fst (decode id 0 1) dark := by
    apply ground_valid <;> first | decide | simp [decode]
  refine ⟨⟨_,sensed,rfl⟩,⟨_,switched,rfl⟩,by decide,by decide,⟨_,published,rfl⟩,by decide,?_⟩
  rintro ⟨_,fired⟩
  have required : Has dark (sample 0 0) := Multiset.mem_of_le (read_firing fired).1 (by simp [decode])
  exact (by decide : ¬ Has dark (sample 0 0)) required

end Controls
end Mettapedia.CognitiveArchitecture.SampledObservation
