module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUseControls

/-! # One root, a read and a take beneath different binders
The two equal lambda bodies are selected at different paths of one live
atom. Decode the two typed contexts, run the actual two-port firing, and
publish the swapped body on the left while the right body remains intact.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring.Tests
open Mettapedia.OSLF.Binding
open ContextualBinding.Controls
open ScopedRuleUse.Tests (lam inner both desired entire reverse_ swapped two)
open ScopedHeapTransfer (coded)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
local instance : DecidableEq base.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq extended.Srt := inferInstanceAs (DecidableEq Unit)

def pack : CommonABT.Head extended → Presentation.Payloads.Head
  | ⟨(),.inl .pair⟩ => .symbol 0
  | ⟨(),.inl .lam⟩ => .symbol 1
  | ⟨(),.inl .constant⟩ => .symbol 2
  | ⟨(),.inr (.mk (n,m))⟩ => .hole (Nat.pair n m)

def unpack : Presentation.Payloads.Head → Option (CommonABT.Head extended)
  | .symbol 0 => some ⟨(),.inl .pair⟩
  | .symbol 1 => some ⟨(),.inl .lam⟩
  | .symbol 2 => some ⟨(),.inl .constant⟩
  | .hole k => some ⟨(),.inr (.mk (Nat.unpair k))⟩
  | _ => none

theorem roundtrip : ∀ h : CommonABT.Head extended, unpack (pack h) = some h
  | ⟨(),.inl .pair⟩ => rfl
  | ⟨(),.inl .lam⟩ => rfl
  | ⟨(),.inl .constant⟩ => rfl
  | ⟨(),.inr (.mk (n,m))⟩ => congrArg
      (fun nm : Nat × Nat => some (⟨(),.inr (.mk nm)⟩ : CommonABT.Head extended))
      (Nat.unpair_pair n m)

def heads : Presentation.Intrinsic.HeadPresentation extended where
  key := ⟨"contextual-pair-lambda",1⟩
  view := pack
  expand := unpack
  expand_view := roundtrip

def semanticStore : Store Unit := ⟨{()},fun _ => coded heads both⟩

private abbrev rightHole := (PartTransfer.atAs? both [1,0,0] (two,())).get (by rfl)
private abbrev leftHole := (PartTransfer.atAs? both [0,0,0] (two,())).get (by rfl)

/-- A checked source specialization runs in the *existing* addressed step,
not only in the typed semantic function. The read and replaced values are
identical before publication; only the addressed destination changes. -/
theorem actual_firing :
    let read := coded heads inner
    Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts anywhere (code read read (coded heads swapped))) ground
      ⟨(),[],semanticStore.live,semanticStore.label⟩
      ⟨(),[(read,read),(read,read)],semanticStore.live,Function.update semanticStore.label () (coded heads desired)⟩
      (fun _ => true) := by
  intro read
  have move := issue_scoped (S := base) heads fId semanticStore () () both [1,0,0] both [0,0,0] entire reverse_
    (r := rightHole.1) (wr := leftHole.1) (value := inner) (old := inner) (answer := ContextualBinding.answer fId inner)
    (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) rfl rfl
    (by intro eq; have h := congrArg (fun a : Address Unit => a.2[1]?) eq; cases h)
    (fun _ => true) rfl
  exact move.2 [] (by intro _ mem; cases mem)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring.Tests
