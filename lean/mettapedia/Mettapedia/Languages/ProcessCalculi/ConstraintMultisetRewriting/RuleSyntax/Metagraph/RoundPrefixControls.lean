module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundProviderBoundary
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixCardinality

/-! # Controls separating entry selections from intermediate observations -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixControls
open RoundPrefixView RoundPrefixReplay
def seeds : Entries Nat Nat := [(0,10),(1,20)]
def sem : Semantics Nat Nat Nat Unit Bool where
  solve s _ := some s
  selected | true => ⟨[0],[],[30]⟩ | false => ⟨[1],[],[40]⟩
  closeMade _ := id
  test _ q x := x == q
  admits _ action counts := action || counts 30 == 0

def provider_ : Provider Nat Nat Unit 3 where
  key x := some ⟨x % 3, Nat.mod_lt _ (by decide)⟩
  request _ x := some ⟨x % 3,Nat.mod_lt _ (by decide)⟩

theorem provider_valid (base : Entries Nat Nat) : Covered sem provider_ base := by
  intro _ q k req x _ hit
  have eq : x.2 = q := eq_of_beq hit
  subst q; exact Or.inl req

/-- If the guard is pinned to the entry, both orders appear legal; with
the correct live view only guard-before-put completes. -/
theorem frozen_is_wrong :
    let start : Live Nat Nat := ⟨seeds,[]⟩
    let wrong := replay sem fullPresent (fun s _ => observation sem s start) fullWrite
    (wrong 2 () start [true,false]).stop = .complete ∧
    (full sem 2 () start [true,false]).stop = .guard ∧
    (full sem 2 () start [false,true]).stop = .complete ∧
    publish start (full sem 2 () start [true,false]) = start := by decide_cbv

/-- Independent of arbitrary IDs, provided each stays attached to its own
value. Swapping the values alone keeps the initial bag but changes the
absence answer after taking the original occurrence at slot zero. -/
theorem values_without_identity_are_insufficient :
    let a : Entries Nat Nat := [(0,30),(1,20)]
    let b : Entries Nat Nat := [(0,20),(1,30)]
    let d : Delta Nat Nat := ⟨{0},[]⟩
    (a.map Prod.snd).Perm (b.map Prod.snd) ∧
      (scan (· == 30) (materialize a d)).length = 0 ∧
      (scan (· == 30) (materialize b d)).length = 1 := by decide_cbv

theorem failed_prefix_does_not_spend_its_siblings_inputs :
    let original : Live Nat Nat := ⟨seeds,[]⟩
    let left := full sem 2 () original [true,false]
    let right := full sem 2 () (publish original left) [false,true]
    left.state.born = [30] ∧ right.stop = .complete ∧ right.state.born = [40,30] := by decide_cbv

theorem countdown_is_not_explorer_work :
    let s : Live Nat Nat := ⟨seeds,[]⟩
    (full sem 0 () s []).stop = .complete ∧
    (full sem 0 () s [true]).stop = .budget ∧
    (full sem 1 () s [true,false]).state.born = [30] ∧
    publish s (full sem 1 () s [true,false]) = s := by decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixControls
