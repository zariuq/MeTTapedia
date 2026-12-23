module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedBoundedNumbers

/-!
# One authored judgment represents every recursively enumerable predicate

The operational program, external provider and inference family are
fixed. Only the numeral arguments of the requested judgment vary.
Even the primitive transition has a decidable graph and a unique
witness on success. The inference may choose an arbitrary third
numeral for its hidden argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Computability CodeComputable
open EngineCoded.Schematic (pattern)
open EngineCoded.Schematic.Uniform.Conversion (decide_eq_computable)
open Nat.Partrec (Code)
open ScopedSearch.Parameter (accept)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

abbrev installedSystem := system accepts

def request (c x : Nat) := question accepts (numeral c) (numeral x)

def acceptsInput (c x : Nat) := Numeric.Provable installedSystem (request c x)

theorem issued_system :
    selectedSteps stage (accept accepts) = installedSystem :=
  problem_eq _

theorem primitive_decidable : DecidableOnCodes (Step (accept accepts) stage.definition) := by
  have computed := CodeComputable.and (accepts_computable.comp (fst (β := Pattern)))
    (decide_eq_computable pattern snd (const yes))
  refine (Numeric.decides computed).of_iff ?_
  intro x y
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,rfl⟩
    exact (lookup accepts x).mpr ok
  · rintro ⟨w,ok⟩
    obtain ⟨yesAt,same,_⟩ := (primitive accepts x y w).mp ok
    exact ⟨yesAt,same⟩

theorem accepted_iff (c x : Nat) :
    acceptsInput c x ↔ ((Denumerable.ofNat Code c).eval x).Dom := by
  unfold acceptsInput request
  rw [provable_iff]
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp ((fields c x t).mp ok.2).2
    exact (Code.evaln_sound (x := v) h).1
  · intro done
    obtain ⟨v,seen⟩ := Part.dom_iff_mem.mp done
    obtain ⟨n,h⟩ := Code.evaln_complete.mp seen
    exact ⟨numeral n,(valid c x n).mpr (Option.isSome_iff_exists.mpr ⟨_,h⟩)⟩

/-- This particular enumeration uses the numerical checker of
the installed judgment program, including its scope and claim tests. -/
theorem enumerated : EnumerableOnCodes acceptsInput := by
  have input : CodeComputable fun z : Nat × Nat =>
      Numeric.goal (base accepts) (request z.1 z.2) :=
    pair (const 0) (pair list_nil (pair (const 1) (list_cons (numeral_computable.comp fst)
      (list_cons (numeral_computable.comp snd) list_nil))))
  exact Numeric.enumerable (family := fun _ : Nat => installedSystem)
    (question := request) (tuples.comp snd) (const _) (const _) (const _) input

theorem universal (P : Nat → Prop) :
    REPred P ↔ ∃ c, ∀ x, acceptsInput c x ↔ P x := by
  constructor
  · intro re
    obtain ⟨c,rep⟩ := Code.exists_code.mp re
    refine ⟨Encodable.encode c,fun x => ?_⟩
    rw [accepted_iff,Denumerable.ofNat_encode,rep]
    simp [Part.assert]
  · rintro ⟨c,rep⟩
    obtain ⟨q,hq,eq⟩ := enumerated
    have result : REPred fun x : Nat => q (c,x) :=
      Partrec.comp hq ((Computable.const _).pair Computable.id)
    exact result.of_eq (fun x => (eq c x).trans (rep x))

theorem undecidable : ¬ DecidableOnCodes acceptsInput := by
  rintro ⟨test,computed,agrees⟩
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun c => test (Encodable.encode c,0),
    computed.comp (Computable.encode.pair (Computable.const 0)),funext fun c => ?_⟩
  have correct := (agrees (Encodable.encode c) 0).trans (accepted_iff _ _)
  rw [Denumerable.ofNat_encode] at correct
  exact propext correct.symm

theorem no_negative_listing : ¬ EnumerableOnCodes fun c x => ¬ acceptsInput c x := by
  rintro ⟨listed,recursive,eq⟩
  have result : REPred fun c : Code => listed (Encodable.encode c,0) :=
    Partrec.comp recursive (Computable.encode.pair (Computable.const _))
  apply ComputablePred.halting_problem_not_re 0
  refine result.of_eq (fun c => ?_)
  have correct := (eq (Encodable.encode c) 0).trans (not_congr (accepted_iff _ _))
  rw [Denumerable.ofNat_encode] at correct
  exact correct

theorem no_effective_cutoff :
    ¬ ∃ bound : Nat × Nat → Nat, CodeComputable bound ∧
      ∀ c x, acceptsInput c x →
        Numeric.agenda installedSystem (bound (c,x)) (request c x) ≠ [] := by
  rintro ⟨bound,effective,complete⟩
  have input : CodeComputable fun z : Nat × Nat =>
      Numeric.goal (base accepts) (request z.1 z.2) :=
    pair (const 0) (pair list_nil (pair (const 1) (list_cons (numeral_computable.comp fst)
      (list_cons (numeral_computable.comp snd) list_nil))))
  have listed := (Numeric.agenda_computable (family := fun _ : Nat => installedSystem)
    (question := request) (tuples.comp snd) (const _) (const _) (const _) input).comp
      (pair effective CodeComputable.id)
  apply undecidable
  refine (Numeric.decides (nat_lt (const 0) (list_length listed))).of_iff (fun c x => ?_)
  simp only [decide_eq_true_eq,List.length_pos_iff]
  exact ⟨fun mem => (Numeric.agenda_iff _ _).mpr ⟨_,by simpa using mem⟩,complete c x⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded
