module

public import Mettapedia.GSLT.Control.ResumableSearch.Cursor
public import Mettapedia.GSLT.Core.EnumerablePaths
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality

/-!
# Effective presentations

`Presentation` asks only that offers be sound and complete. If an offer may consult the
specification, every predicate has a presentation, and eventual discovery restates completeness.
It says something about search when the offers are computed.

- `Presentation.Effective`: distinct witnesses have distinct codes, and the offer of a description
  at a work is computable on codes. Every offer is then a total computable function, so the work
  is the fuel of one offer, no description can hold up a round, and each round of a computable
  schedule is computable (`Presentation.batch_computable`). Without distinct codes a constant
  coding would make every presentation computable.
- `Presentation.offers_enumerable`: the pairs of a description and a witness it offers are
  enumerable on codes. With numbered descriptions the specification itself is enumerable on codes
  (`Presentation.effective_enumerable`), and recursively enumerable when the coding is Mathlib's
  encoding (`Presentation.effective_re`). Effectiveness is relative to the coding of witnesses.
- `Effective.not_effective`: the programs that diverge at zero have a presentation and no
  effective one.
- `Effective.steps`: the reference steps of a MeTTaIL language with their witnesses, presented by
  the fuel-bounded executor. The offers are effective for a computable relation environment, and
  completeness is the executor's, not an assumption (`Effective.steps_effective`,
  `Effective.steps_published`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch

open Mettapedia.Computability

/-! ## Effective offers -/

section General

variable {D W : Type} {Valid : W → Prop}

theorem Presentation.valid_iff_offered (P : Presentation D W Valid) {w : W} :
    Valid w ↔ ∃ d n, w ∈ P.offer d n :=
  ⟨P.complete w, fun ⟨d, n, offered⟩ => P.sound d n w offered⟩

variable [Coded D] [Coded W]

/-- **An effective presentation**: distinct witnesses have distinct codes, and the offer of a
description at a work is computable on codes, from the work and the description. -/
def Presentation.Effective (P : Presentation D W Valid) : Prop :=
  Function.Injective (code : W → ℕ) ∧ CodeComputable₂ fun (n : ℕ) (d : D) => P.offer d n

/-- **The offers of an effective presentation are enumerable on codes.** -/
theorem Presentation.offers_enumerable (P : Presentation D W Valid) (effective : P.Effective) :
    EnumerableOnCodes fun (d : D) (w : W) => ∃ n, w ∈ P.offer d n :=
  enumerableOnCodes_of_bounded (listing := fun (n : ℕ) (d : D) => P.offer d n) effective.1 effective.2
    fun _ _ => Iff.rfl

/-- **Each round is computable.** For an effective presentation and a schedule computable on
codes, the candidates of round `r` are a computable function of `r`. -/
theorem Presentation.batch_computable (P : Presentation D W Valid) (effective : P.Effective)
    {s : Schedule D} (scheduled : CodeComputable s) : CodeComputable (batchOf P s) :=
  CodeComputable.list_flatMap scheduled
    (effective.2.comp ((CodeComputable.snd.comp CodeComputable.snd).pair (CodeComputable.fst.comp CodeComputable.snd)))

end General

section Numbered

variable {W : Type} [Coded W] {Valid : W → Prop}

/-- **With numbered descriptions, an effective presentation presents a specification enumerable
on codes.** Description and work are folded into one bound. -/
theorem Presentation.effective_enumerable (P : Presentation ℕ W Valid) (effective : P.Effective) :
    EnumerableOnCodes fun (_ : ℕ) (w : W) => Valid w := by
  have first : CodeComputable fun n : ℕ => (Nat.unpair n).1 :=
    CodeComputable.of_computable (Computable.fst.comp Primrec.unpair.to_comp)
  have second : CodeComputable fun n : ℕ => (Nat.unpair n).2 :=
    CodeComputable.of_computable (Computable.snd.comp Primrec.unpair.to_comp)
  have folded : CodeComputable₂ fun (bound : ℕ) (_ : ℕ) => P.offer (Nat.unpair bound).1 (Nat.unpair bound).2 :=
    effective.2.comp ((second.comp CodeComputable.fst).pair (first.comp CodeComputable.fst))
  refine enumerableOnCodes_of_bounded effective.1 folded fun _ w => ?_
  rw [P.valid_iff_offered]
  constructor
  · rintro ⟨d, n, offered⟩
    exact ⟨Nat.pair d n, by simpa [Nat.unpair_pair] using offered⟩
  · rintro ⟨bound, offered⟩
    exact ⟨_, _, offered⟩

/-- **Recursively enumerable**, for a coding that is Mathlib's encoding. -/
theorem Presentation.effective_re [Primcodable W] (agrees : ∀ w : W, code w = Encodable.encode w)
    (P : Presentation ℕ W Valid) (effective : P.Effective) : REPred Valid := by
  have pairs := (enumerableOnCodes_iff (fun _ => rfl) agrees _).mp (P.effective_enumerable effective)
  have picked : REPred fun w : W => Valid w := Partrec.comp pairs ((Computable.const 0).pair Computable.id)
  exact picked

end Numbered

namespace Effective

/-! ## A presentation that no search computes -/

open Nat.Partrec (Code)

/-- The programs that diverge at zero have a presentation: an offer may consult the
specification. -/
noncomputable def divergent : Presentation ℕ Code (fun c => ¬ (c.eval 0).Dom) := by
  classical
  exact
    { offer := fun k _ => match (Encodable.decode k : Option Code) with
        | some c => if (c.eval 0).Dom then [] else [c]
        | none => []
      sound := by
        intro k _ c member
        split at member
        · rename_i program _
          split at member
          · cases member
          · rename_i diverges
            obtain rfl := List.mem_singleton.mp member
            exact diverges
        · cases member
      complete := fun c diverges => ⟨Encodable.encode c, 0, by simp [diverges]⟩ }

/-- **No effective presentation of the same specification exists.** -/
theorem not_effective : ¬ ∃ P : Presentation ℕ Code (fun c => ¬ (c.eval 0).Dom), P.Effective := by
  rintro ⟨P, effective⟩
  exact ComputablePred.halting_problem_not_re 0 (P.effective_re (fun _ => rfl) effective)

/-! ## The reference steps of a language -/

section Reference

open Mettapedia.OSLF.MeTTaIL
open Syntax Engine ReferenceStep

local instance : DecidableEq Witness := witnessEq

variable (env : RelationEnv) (language : LanguageDef.Source)

/-- **The reference steps with their witnesses**, presented by the fuel-bounded executor. A
description is the source term and the work is the fuel. -/
def steps : Presentation Pattern (Pattern × Witness × Pattern)
    (fun s => Fixed.StepValid env language s.1 s.2.1 s.2.2) where
  offer x n := (stepsAt env language n x).map fun p => (x, p)
  sound x _ s member := by
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp member
    exact stepValid_of_mem_stepsAt env language inside
  complete s valid := ⟨s.1, s.2.1.depth,
    List.mem_map.mpr ⟨(s.2.1, s.2.2), mem_stepsAt_of_stepValid env language valid le_rfl, rfl⟩⟩

/-- Distinct witnessed steps have distinct codes. -/
theorem codes_injective : Function.Injective (code : Pattern × Witness × Pattern → ℕ) := by
  rintro ⟨x, w, y⟩ ⟨x', w', y'⟩ same
  simp only [code_pair] at same
  obtain ⟨hx, hwy⟩ := Nat.pair_eq_pair.mp same
  obtain ⟨hw, hy⟩ := Nat.pair_eq_pair.mp hwy
  rw [PatternCode.patternCode_injective' hx, EnumerableSteps.witness_injective w w' hw,
    PatternCode.patternCode_injective' hy]

/-- **The reference steps are presented effectively** for a computable relation environment. -/
theorem steps_effective (relations : CodeComputable₂ env.tuples) : (steps env language).Effective :=
  ⟨codes_injective, CodeComputable.list_map (EngineCoded.stepsAt_computable env language relations)
    ((CodeComputable.snd.comp CodeComputable.fst).pair CodeComputable.snd)⟩

/-- **Every reference step with every witness is eventually published**, including distinct
witnesses of one step. -/
theorem steps_published {s : Schedule Pattern} (covers : s.Covers) (c : Cursor (batchOf (steps env language) s))
    {x y : Pattern} {w : Witness} (valid : Fixed.StepValid env language x w y) :
    ∃ k, (x, w, y) ∈ (c.resume k).published :=
  (steps env language).eventually covers c valid

/-- **The witnessed reference steps are enumerable on codes**, through the presentation. -/
theorem steps_enumerable (relations : CodeComputable₂ env.tuples) :
    EnumerableOnCodes fun (x : Pattern) (s : Pattern × Witness × Pattern) => ∃ n, s ∈ (steps env language).offer x n :=
  (steps env language).offers_enumerable (steps_effective env language relations)

end Reference

end Effective

#print axioms Presentation.offers_enumerable
#print axioms Presentation.batch_computable
#print axioms Presentation.effective_enumerable
#print axioms Presentation.effective_re
#print axioms Effective.divergent
#print axioms Effective.not_effective
#print axioms Effective.steps
#print axioms Effective.codes_injective
#print axioms Effective.steps_effective
#print axioms Effective.steps_published
#print axioms Effective.steps_enumerable

end Mettapedia.GSLT.Control.ResumableSearch
