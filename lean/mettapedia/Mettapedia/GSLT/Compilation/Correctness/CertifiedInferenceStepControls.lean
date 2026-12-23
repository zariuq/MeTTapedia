module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceCofinal
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptControls

/-!
# A step observed through the attestation provider

Test the same nontrivial operational firing as a step and as a path.
The path reader recovers the latter with a one-link certificate.
The restricted test on bare step witnesses does not have a chain
and cannot justify the nonreflexive path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)

def observed (c : Claim) : Steps where
  headers := [⟨"ran",[],[],.ordinary⟩]
  rules := [⟨"Observed",[],[.proving c T T call.start call.finish],⟨"ran",[]⟩⟩]
  env := Phase.start.provider
  language := Phase.start.stage.definition

abbrev asks (c : Claim) : (observed c).system.Judgment :=
  ((observed c).atBound 0).root (⟨0,by change 0 < 1; decide⟩,[])

theorem call_step (k : Claim) :
    ((observed k).atBound 0).object.holds .step T T call.start call.finish :=
  ⟨rfl,rfl,call.proof,transferred.2.sound.1⟩

abbrev Established (k : Claim) : Prop :=
  ((observed k).atBound 0).object.claim k T T call.start call.finish

def statementAt (k : Claim) (h : Established k) :
    Instance ((observed k).atBound 0).object (observed k).headers
      ((observed k).rules.get ⟨0,by change 0 < 1; decide⟩) (asks k).concl where
  assign _ := none
  concl := rfl
  premises := fun _ h => (List.not_mem_nil h).elim
  facts := fun _ h => (List.not_mem_nil h).elim
  conditions := by
    intro c seen
    change c ∈ [Condition.mk [] k T T call.start call.finish] at seen
    obtain rfl := List.mem_singleton.mp seen
    exact ⟨call.start,call.finish,rfl,rfl,h⟩

def evidence (k : Claim) (h : Established k) :
    Derivation (observed k).system (asks k) :=
  .node (.inr ⟨⟨0,by change 0 < 1; decide⟩,statementAt k h⟩) (fun i => Fin.elim0 i)

theorem proper (k : Claim) (h : Established k) :
    (observed k).Representable (evidence k h) := by
  refine ⟨⟨?_,?_⟩,fun i => Fin.elim0 i⟩
  · intro name
    change (none : Option (Nat × Pattern)).isSome ↔ name ∈ ([] : List String)
    simp
  · intro name width term assigned
    contradiction

def one : Claim := .holds .step

theorem eventually :
    ∃ (p : Receipt) (start : Nat), ∀ n ≥ start,
      p ∈ (observed one).trials n (asks one) ∧
      ((observed one).atBound n).replay (asks one) p = some (evidence one (call_step one)) :=
  ((observed one).recovery _).mp (proper one _)

theorem empty_test :
    ((observed one).atBound 0).replay (asks one) (leaf 0) = none := by
  kernel_reflexivity

theorem path : Established .path := .tail (.refl _) (call_step .path)

theorem path_recovered :
    ∃ (p : Receipt) (start : Nat), ∀ n ≥ start,
      p ∈ (observed .path).trials n (asks .path) ∧
      ((observed .path).atBound n).replay (asks .path) p = some (evidence .path path) :=
  ((observed .path).recovery _).mp (proper _ _)

theorem path_limit (ws : List Witness) :
    ¬ (native Phase.start.provider Phase.start.stage.definition ws).check
      .path T T call.start call.finish 0 := by
  rw [Paths.witness_only_path _ _ _ (T,call.start) (T,call.finish),Paths.empty]
  exact fun h => absurd (congrArg Prod.snd h.2) (by decide)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
