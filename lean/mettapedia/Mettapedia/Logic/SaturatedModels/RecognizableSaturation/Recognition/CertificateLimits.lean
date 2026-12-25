module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.RestartCompiler

/-!
# Incompleteness on both sides of recognition

Even if the receiver is handed a promise, neither polarity of a sound
enumerable service can be made complete by a finite list of exceptions.
We count distinct input texts, not descriptions of successful computations.
No restriction is imposed on the service off the promised family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

private theorem enumerableOr {P Q : ℕ → Prop} (hp : REPred P) (hq : REPred Q) :
    REPred fun n => P n ∨ Q n := by
  obtain ⟨k, hk, mem⟩ := Partrec.merge hp hq fun _ _ _ _ _ => Subsingleton.elim _ _
  refine hk.dom_re.of_eq fun n => ?_
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨x, hx⟩
    rcases (mem n x).mp hx with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  · rintro (h | h)
    · exact ⟨(), (mem n ()).mpr (Or.inl (by simpa using h))⟩
    · exact ⟨(), (mem n ()).mpr (Or.inr (by simpa using h))⟩

/-- A partial proof method on printed questions. Its answers need only be
sound on the range of the effective printer. -/
theorem missed_on_range {P : ℕ → Prop} (hard : ¬ REPred P)
    {printText : ℕ → List ℕ} (eff : Computable printText) (inj : Function.Injective printText)
    {accept : List ℕ → Prop} (hen : REPred accept) (sound : ∀ i, accept (printText i) → P i) :
    let gap := fun t => ∃ i, printText i = t ∧ P i ∧ ¬ accept t
    (¬ REPred gap) ∧ {t | gap t}.Infinite := by
  intro gap
  have no : ¬ REPred gap := by
    intro hg
    apply hard
    refine (enumerableOr (hen.comp eff) (hg.comp eff)).of_eq fun i => ?_
    constructor
    · rintro (ha | ⟨j, hj, hjp, -⟩)
      · exact sound i ha
      · exact inj hj ▸ hjp
    · intro hi
      by_cases ha : accept (printText i)
      · exact Or.inl ha
      · exact Or.inr ⟨i, rfl, hi, ha⟩
  refine ⟨no, fun h => no ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : List (List ℕ), ∀ t, t ∈ l ↔ gap t :=
    ⟨h.toFinset.toList, fun t => by simp⟩
  have member : PrimrecPred fun t => ∃ b ∈ l, b = t :=
    (Primrec.eq (α := List ℕ)).exists_mem_list.comp (Primrec.const l) Primrec.id
  exact member.computablePred.to_re.of_eq fun t => by simp [hl]

/-- One fixed printed family. Even restricting to this promise, every sound
pair of enumerable positive and negative verdicts misses non-enumerably
many distinct texts on each side. Both switches keep the separator clauses. -/
theorem restart_two_sided_gaps :
    ∃ c : Turing.ToPartrec.Code, ∀ d : Bool,
      let question := printRestartCodes c d
      let yes := fun i => ∃ (I : Structure) (_ : Primcodable I.D),
        Theory (restartSystem c i) ⟨d, true, true⟩ I ∧ ComputableModel I
      (∀ i, U3 i ↔ yes i) ∧
      ∀ positive negative : List ℕ → Prop, REPred positive → REPred negative →
        (∀ i, positive (question i) → yes i) → (∀ i, negative (question i) → ¬ yes i) →
        let missedYes := fun t => ∃ i, question i = t ∧ yes i ∧ ¬ positive t
        let missedNo := fun t => ∃ i, question i = t ∧ ¬ yes i ∧ ¬ negative t
        (¬ REPred missedYes) ∧ {t | missedYes t}.Infinite ∧
        (¬ REPred missedNo) ∧ {t | missedNo t}.Infinite := by
  obtain ⟨c, hc⟩ := exists_cU3
  refine ⟨c, fun d => ?_⟩
  intro question yes
  have eq : ∀ i, U3 i ↔ yes i := fun i =>
    (hc i).trans (computable_model_iff
      (System.deterministic_of_check (restartSystem_check c i)) d).symm
  have pos : ¬ REPred yes := fun h => U3_sigma3Hard.not_rePred (h.of_eq fun i => (eq i).symm)
  have neg : ¬ REPred (fun i => ¬ yes i) := fun h =>
    U3_sigma3Hard.not_coREPred (h.of_eq fun i => not_congr (eq i).symm)
  refine ⟨eq, fun _ _ hp hn sp sn => ?_⟩
  have eff : Computable question := (primrec_printRestartCodes c d).to_comp
  have inj := printRestartCodes_injective c d
  exact ⟨(missed_on_range pos eff inj hp sp).1, (missed_on_range pos eff inj hp sp).2,
         missed_on_range neg eff inj hn sn⟩

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.missed_on_range
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.restart_two_sided_gaps
