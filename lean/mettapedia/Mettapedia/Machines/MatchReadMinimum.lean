module

public import Mettapedia.Machines.MatchEvidence

/-!
# Attainable read certificates for indexed match

For a fixed input, these are all possible lists of probes by *any*
adaptive algorithm correct on every input. Sufficiency uses the
candidate reads as a prediction, retaining an ordinary full read on
a failed prediction. It makes no claim that one ordering is best on
all inputs. In particular a successful existence query need not have
a preferred witness.

Only the number of probes into independent buckets is costed here.
Comparisons, indexing and recovering bindings from a bucket are
separate costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open ReadOnlyQuery

variable {K A B : Type} [DecidableEq K] {keys seen : List K} {s : K → List A}

omit [DecidableEq K] in
theorem flatMap_agree {s t : K → List A} (agree : ∀ k ∈ keys, s k = t k) :
    keys.flatMap s = keys.flatMap t := by
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left agree)

def reference (keys : List K) (see : List A → B) : Program K (List A) B :=
  gather (fun t => see (keys.flatMap t)) (fun _ => []) keys

theorem reference_correct (keys : List K) (see : List A → B) (s : K → List A) :
    (run s (reference keys see)).answer = see (keys.flatMap s) := by
  rw [reference, gather_answer]
  exact congrArg see (flatMap_agree fun _ hk => ite_eq_left hk)

def Attainable (s : K → List A) (keys : List K) (see : List A → B) (seen : List K) :=
  ∃ p : Program K (List A) B,
    (∀ t, (run t p).answer = see (keys.flatMap t)) ∧ probes s p = seen

def predict [DecidableEq A] (s : K → List A) (seen keys : List K) (see : List A → B) :=
  bind (gather (fun t => checkReads t (samples s seen)) (fun _ => []) seen)
    (fun passed => if passed then .pure (see (keys.flatMap s)) else reference keys see)

theorem prediction_iff [DecidableEq A] (s t : K → List A) (seen : List K) :
    (run t (gather (fun r => checkReads r (samples s seen)) (fun _ => []) seen)).answer = true ↔
      ∀ k ∈ seen, t k = s k := by
  rw [gather_answer, checkReads_iff, agrees_samples_iff]
  exact forall_congr' fun k => forall_congr' fun hk => by rw [ite_eq_left hk]

theorem attainable_iff (distinct : keys.Nodup) (see : List A → B) :
    Attainable s keys see seen ↔
      Forced (evidence s seen keys) see (see (keys.flatMap s)) := by
  constructor
  · rintro ⟨p, correct, rfl⟩
    rw [← correct s]
    exact sufficient distinct s see p correct
  · intro forced
    classical
    refine ⟨predict s seen keys see, ?_, ?_⟩
    · intro t
      simp only [predict, run_bind]
      split
      · next yes =>
        have agree := (prediction_iff s t seen).mp yes
        exact (forced _ ((realizable distinct).mpr ⟨t, agree, rfl⟩)).symm
      · exact reference_correct keys see t
    · have yes := (prediction_iff s s seen).mpr (fun _ _ => rfl)
      simp only [probes, predict, run_bind, yes, ite_true, gather_reads, run]
      simp [samples, List.map_map, Function.comp_def]

theorem existence_iff [Nonempty A] (distinct : keys.Nodup) :
    Attainable s keys someHit seen ↔
      presence (evidence s seen keys) = some (someHit (keys.flatMap s)) := by
  rw [attainable_iff distinct, presence_iff]

theorem cardinality_iff [Nonempty A] (distinct : keys.Nodup) :
    Attainable s keys (summarize false) seen ↔
      multiplicity (evidence s seen keys) = some (summarize false (keys.flatMap s)) := by
  rw [attainable_iff distinct, multiplicity_iff]

theorem order_iff [Nontrivial A] (distinct : keys.Nodup) :
    Attainable s keys (summarize true) seen ↔
      earliest (evidence s seen keys) = some (summarize true (keys.flatMap s)) := by
  rw [attainable_iff distinct, earliest_iff]

end Mettapedia.Machines.PreparedQuery
