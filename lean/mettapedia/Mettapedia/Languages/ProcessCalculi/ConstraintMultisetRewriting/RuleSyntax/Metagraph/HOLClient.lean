module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootedValues
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphOperations
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphControls
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphGenesisControls

/-! # A root-local edit using actual HOL term-graph constructors
This is editing a closed application term, not inferring a theorem by editing
a proof. A successful constructor must still check its operands. Other
occurrences keep both their handles and their meaning in the extended graph.
Proof admissibility remains with the world-indexed HOL genesis checker.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.HOLClient
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.Adequacy
open HOLNativeTermGraph
variable {O : Type*} [DecidableEq O]

/-- At the selected live root, replace the argument port of an application
by a supplied closed handle. No other root is redirected. -/
def replaceArgument? (g : Graph) (roots : Roots O Id) (o : O) (arg : Id) :
    Option (Graph × Roots O Id) :=
  if o ∉ roots.live then none else
    match keyAt? g (roots.target o) with
    | some (.app fn _) =>
      match mkApp g fn arg with
      | some (g',i) => some (g', roots.retarget o i)
      | none => none
    | _ => none

theorem argument_local {τ : Id → Ty} {κ : Id → Const} (g : Graph) (roots : Roots O Id)
    (o : O) (live : o ∈ roots.live) {fn old arg i : Id} {g' : Graph} {f a : DBTerm}
    (app : keyAt? g (roots.target o) = some (.app fn old)) (left : TermAt τ κ g fn f)
    (right : TermAt τ κ g arg a) (ok : mkApp g fn arg = some (g',i)) :
    ∃ out, replaceArgument? g roots o arg = some (g',out) ∧ out.live = roots.live ∧
      TermAt τ κ g' (out.target o) (.app f a) ∧
      ∀ p ≠ o, ∀ t, TermAt τ κ g (roots.target p) t →
        out.target p = roots.target p ∧ TermAt τ κ g' (out.target p) t := by
  refine ⟨roots.retarget o i, by simp [replaceArgument?,live,app,ok], rfl,?_,?_⟩
  · simpa [Roots.retarget] using mkApp_correct ok left right
  · intro p different t term
    simpa [Roots.retarget,Function.update_of_ne different] using term.later (mkApp_result ok).1

theorem rejected_argument {g : Graph} (roots : Roots O Id) (o : O) (live : o ∈ roots.live)
    {fn old arg : Id} (app : keyAt? g (roots.target o) = some (.app fn old))
    (no : mkApp g fn arg = none) : replaceArgument? g roots o arg = none := by
  simp [replaceArgument?,live,app,no]

open HOLLightMetagraphGenesis HOLLightMetagraphGenesis.Controls
open Mettapedia.Languages.HOLLight.DefinitionAdapters.ContextControls
open Mettapedia.Languages.HOLLight.ProofExecution.Registered.Controls
/-- The actual closed proof chain is admitted, but citing an existing premise
from an earlier, unauthorized world is refused. Shared address is not authority. -/
theorem client_authority_boundary :
    (∃ st, replayGenesis "HOL.genesis.core" emptyAxiomPolicy validLib coreContext fullChain = some st ∧
      st.cache.size = 6) ∧
    stepGenesis "HOL.genesis.core" emptyAxiomPolicy validLib stateAfterV1 d5CrossWorldPremiseProof = none := by
  obtain ⟨st,ok,_,size,_⟩ := fullChain_checked
  exact ⟨⟨st,ok,size⟩,d5_backwards_cross_world_premise_escape_refused⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.HOLClient
