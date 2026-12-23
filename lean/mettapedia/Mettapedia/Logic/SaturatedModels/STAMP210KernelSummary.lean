module

public import Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch1
public import Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch2
public import Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch3

/-!
# Complete 210 / 210 Lean-4 Kernel Verification of STAMP Finite-Impossibility Proofs

Combines all 3 batches (132 reconstructed E proofs + 78 reconstructed direct proofs = 210/210)
checked directly in Lean's kernel via `decide` (zero `native_decide`, zero `sorry`,
zero status-only ATP dependencies) against the raw original 2-clause STAMP inputs,
plus mandatory negative controls (changed conclusion refused, non-fresh inverse refused,
missing domain closure refused) and finite-model control incompatibility.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000

namespace Mettapedia.Logic.SaturatedModels.STAMP210KernelSummary

open Mettapedia.Languages.MeTTa.Relay.ClauseArticle
open Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel
open Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch1
open Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch2
open Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch3

def all210 : List (Alphabet × Inputs × List FiniteStep) :=
  batch1 ++ batch2 ++ batch3

theorem all210_length : all210.length = 210 := rfl

theorem all210_no_finite_models :
    ∀ e ∈ all210, ∃ problem, decode e.1 e.2.1 = some problem ∧
      ∀ (D : Type) [Finite D] [Nonempty D] (s : (Mettapedia.Logic.LP.FirstOrderBridge.language (sig e.1)).Structure D),
        ¬ @Mettapedia.Logic.LP.ClauseModels.Models (sig e.1) problem D s := by
  intro e he
  rcases List.mem_append.mp he with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · exact batch1_no_finite_models e h1
    · exact batch2_no_finite_models e h2
  · exact batch3_no_finite_models e h3

theorem all210_reject_every_finite_diagram :
    ∀ e ∈ all210, ∀ u : Diagram, satisfies e.1 e.2.1 u = false := by
  intro e he u
  have hok : refutesFinite e.1 e.2.1 e.2.2 = true := by
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact List.all_eq_true.mp batch1_all_refuted e h1
      · exact List.all_eq_true.mp batch2_all_refuted e h2
    · exact List.all_eq_true.mp batch3_all_refuted e h3
  exact refutesFinite_incompatible_satisfies e.1 e.2.1 e.2.2 u hok

/-! ## Mandatory Negative Controls (Kernel-Checked Refusals) -/

-- Control 1: Changed conclusion on a valid receipt (`115_4273` proof applied to `a ≠ a`? No, to `a ≠ b`!) MUST fail!
def negControl_changedConclusion : Bool :=
  let e := entry_115_4273
  let wrongInputs : Inputs := [e.2.1.head!, (0, [(false, .node "eq" [.node "a" [], .node "b" []])])]
  refutesFinite e.1 wrongInputs e.2.2

theorem negControl_changedConclusion_refused : negControl_changedConclusion = false := by decide

-- Control 2: Forged `introInjectiveInverse` using existing symbol "m" MUST fail freshness guard!
def negControl_nonFreshInverse : Bool :=
  let e := entry_467_2847
  let badSteps := e.2.2.map fun s => match s with
    | .introInjectiveInverse a b c d f L G Gb _ => .introInjectiveInverse a b c d f L G Gb "m"
    | other => other
  refutesFinite e.1 e.2.1 badSteps

theorem negControl_nonFreshInverse_refused : negControl_nonFreshInverse = false := by decide

-- Control 3: Forged `rotateImage` violating parameter disjointness MUST fail!
def negControl_badRotateImage : Bool :=
  let d : Alphabet := ⟨[("a", 0), ("m", 2)], []⟩
  let cs : Inputs := [(2, [(true, .node "eq" [.node "m" [.slot 0, .node "m" [.slot 1, .slot 0]], .slot 0])])]
  refutesFinite d cs [.rotateImage 0 false 0 (.node "m" [.slot 1, .slot 0]) (.node "m" [.slot 0, .slot 1]) (.node "m" [.slot 1, .slot 2]) [] []]

theorem negControl_badRotateImage_refused : negControl_badRotateImage = false := by decide

-- Control 4a: 2-element projection magma control accepted by `ClauseArticle.satisfies` directly!
def finiteControl_proj2_alpha : Alphabet := ⟨[("a", 0), ("b", 0), ("m", 2)], []⟩
def finiteControl_proj2_inputs : Inputs :=
  [(2, [(true, .node "eq" [.node "m" [.slot 0, .slot 1], .slot 0])]),
   (0, [(false, .node "eq" [.node "a" [], .node "b" []])])]
def finiteControl_proj2_diagram : Diagram := ⟨2, [("a", [0]), ("b", [1]), ("m", [0, 0, 1, 1])], []⟩

theorem finiteControl_proj2_accepted :
    satisfies finiteControl_proj2_alpha finiteControl_proj2_inputs finiteControl_proj2_diagram = true := by decide

-- Control 4b: Authentic STAMP 11-element finite countermodel (`1279_203`: `m(x, y) = (x + 7*y) mod 11`, `a = 1`)
-- proved directly in Lean 4's kernel as a genuine finite model of `1279_203`!
def finiteControl_1279_203_alpha : Alphabet := ⟨[("a", 0), ("m", 2)], []⟩
def finiteControl_1279_203_inputs : Inputs :=
  [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)]), (.slot 1)])])]))]),
   (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])]

theorem stamp_1279_203_has_finite_model_11 :
    ∃ (m : Fin 11 → Fin 11 → Fin 11) (a : Fin 11),
      (∀ x y : Fin 11, x = m y (m (m (m x x) y) y)) ∧
      a ≠ m (m a (m a a)) a := by
  refine ⟨fun x y => ⟨(x.val + 7 * y.val) % 11, Nat.mod_lt _ (by decide)⟩, ⟨1, by decide⟩, ?_, ?_⟩
  · decide
  · decide

end Mettapedia.Logic.SaturatedModels.STAMP210KernelSummary
