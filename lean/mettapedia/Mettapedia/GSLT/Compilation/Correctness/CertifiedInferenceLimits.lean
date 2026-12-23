module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceSupport
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptControls

/-!
# Why bounded failure and exact recovery have different hypotheses

The live attestation query is missed by a shallow search and by a
search that omits its assignment. A telescope instance can also store
a value at a completely unrelated name. The same judgment then has a
perfectly good ordinary proof and a second derivation whose full
assignment cannot be encoded by a receipt for its declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (Instance)

namespace Family

theorem any_replay (f : Family) {q : f.system.Judgment} (d : Derivation f.system q) :
    (∃ p, f.replay q p = some d) ↔ f.FiniteSupport d := by
  constructor
  · rintro ⟨p,h⟩
    exact (f.recovery d).mpr ⟨p,p.need,h,fun _ le => f.receipt h le⟩
  · intro yes
    obtain ⟨p,_,h,_⟩ := (f.recovery d).mp yes
    exact ⟨p,h⟩

end Family

namespace Example

open Phase (framework batch provider stage)

theorem shallow :
    (framework .start).query Phase.start.choices 1 Phase.start.target = [] := by
  kernel_reflexivity

theorem missing_assignment :
    (framework .start).query (fun _ => [[]]) 2 Phase.start.target = [] := by
  kernel_reflexivity

theorem deeper : selectedTree ∈ batch .start := by
  rw [Phase.all_proofs]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem persistent :
    ∀ n ≥ selectedTree.need, selectedTree ∈
      (framework .start).query (proposals n) n Phase.start.target := by
  intro n enough
  exact ((framework .start).discover_iff ..).mpr
    ⟨selectedTree.eligible n n enough enough,(Phase.issued_proof _ _ |>.mp deeper).2⟩

abbrev initial := framework .start
abbrev firstIndex : Fin initial.rules.length := ⟨0,by decide⟩
abbrev markA : initial.J := (⟨0,by decide⟩,[a])
abbrev question := initial.root markA

def unused : Instance initial.object initial.headers (initial.rules.get firstIndex) markA where
  assign x := if x = "outside" then some (0,a) else none
  concl := rfl
  premises := fun _ h => (List.not_mem_nil h).elim
  facts := fun _ h => (List.not_mem_nil h).elim
  conditions := fun _ h => (List.not_mem_nil h).elim

def other : initial.Evidence question :=
  .node (.inr ⟨firstIndex,unused⟩) (fun i => Fin.elim0 i)

theorem hidden_assignment : ¬ ∃ p, initial.replay question p = some other := by
  rw [Family.any_replay]
  intro yes
  have root : initial.Supported (q := question) (.inr ⟨firstIndex,unused⟩) := yes.1
  obtain ⟨defined,_,_⟩ := (initial.supported_iff (q := question) unused).mp root
  have bad := (defined "outside").mp rfl
  exact List.not_mem_nil bad

theorem same_judgment :
    (∃ d, initial.replay question (leaf 0) = some d) ∧
    ¬ (∃ p, initial.replay question p = some other) := by
  refine ⟨Option.isSome_iff_exists.mp ?_,hidden_assignment⟩
  kernel_reflexivity

end Example

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
