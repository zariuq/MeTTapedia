module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RetainedDeclarationSpace
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring

/-!
# A retained read and a live write share one addressed firing

An original receipt is read at its retained address. Descent, the
expected control, and the authority for the proposed replacement are
checked on the reached world. The read and its writer remain two
premises of the ordinary selected read/take/make, not a new sort of
firing or a new interpretation of retained code.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Transfer

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Publication RulePositions RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues
variable {C I : Type}

def item (receipt before after : Tree) (src dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool) :
    Checked.Item (ScopedTransferFiring.code receipt before after) C :=
  ⟨ScopedTransferFiring.prepared src dst receipt before after,dst,strategy,writer⟩

/-- A ready transfer has found the exact old packet, not just some
inspectable or contractible part at the same address. -/
theorem old_packet {receipt before after : Tree} {src dst : Address Nat}
    {strategy : TracedFiringPolicy.Strategy Nat C} {writer : Write Nat → StrategyReads.Q Nat Bool}
    {s t : Store Nat} {k : EquationStore Tree}
    (commit : Commit s k (item receipt before after src dst strategy writer) t) :
    (TracedFiringPolicy.decision strategy s dst).answer.2 = some before := by
  let f := item receipt before after src dst strategy writer
  let mode := TracedFiringPolicy.placement strategy s
  let view := entered mode () k s
  obtain ⟨scope,action,sol⟩ := commit.ready.2.2.2.1
  have matched := Firing.take_solved (s:=view) f.plan.event sol
    (p:=before) (o:=Slot.site dst) (by exact List.mem_cons_self)
  change before = (probe mode (s.label dst.1) dst.2).getD _ at matched
  have demand := commit.demanded
  change (TracedFiringPolicy.decision strategy s dst).answer.2.isSome = true at demand
  rw [TracedFiringPolicy.decision_exact] at demand ⊢
  dsimp only at demand ⊢
  split at demand <;> rename_i mem
  · rw [ite_eq_left mem]
    change ((probe mode _ _).filter _).isSome = true at demand
    change (probe mode _ _).filter _ = some _
    cases h : probe mode (s.label dst.1) dst.2 with
    | none => simp [h] at demand
    | some v => simp only [h,Option.getD_some] at matched
                rw [h] at demand
                simp_all [Option.filter_some]
  · cases demand

/-- The selected transfer reads the original literal stored in its
root pin. A valid live destination alone cannot justify the receipt. -/
theorem receipt_at_root {receipt before after : Tree} {pin : Nat} {dst : Address Nat}
    {strategy : TracedFiringPolicy.Strategy Nat C} {writer : Write Nat → StrategyReads.Q Nat Bool}
    {s t : Store Nat} {k : EquationStore Tree}
    (commit : Commit s k (item receipt before after (pin,[]) dst strategy writer) t) :
    s.label pin = receipt := by
  let f := item receipt before after (pin,[]) dst strategy writer
  let view := entered (TracedFiringPolicy.placement strategy s) () k s
  obtain ⟨scope,action,sol⟩ := commit.ready.2.2.2.1
  have matched := Firing.read_solved (s:=view) f.plan.event sol
    (p:=receipt) (o:=Slot.site (pin,[])) (by exact List.mem_cons_self)
  exact (show receipt = s.label pin from matched).symm

theorem granted_edit {receipt before after : Tree} {src dst : Address Nat}
    {strategy : TracedFiringPolicy.Strategy Nat C} {writer : Write Nat → StrategyReads.Q Nat Bool}
    {s t : Store Nat} {k : EquationStore Tree}
    (commit : Commit s k (item receipt before after src dst strategy writer) t) :
    (run (StrategyReads.store s) (writer (.put dst after))).answer = true ∧
      apply? s (.put dst after) = some t := by
  have result := (batch_exact ..).mpr commit.writes
  change stage _ s [.put dst after] = some t at result
  simpa [stage,grant,item] using result

theorem commit_exact (receipt before after : Tree) (src dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (s t : Store Nat) (k : EquationStore Tree)
    (source : src.1 ∈ s.live) (apart : src ≠ dst)
    (read : probe (TracedFiringPolicy.placement strategy s) (s.label src.1) src.2 = some receipt)
    (consistent : ground.Models (a:=()) (b:=()) () k) :
    Commit s k (item receipt before after src dst strategy writer) t ↔
      (TracedFiringPolicy.decision strategy s dst).answer.2 = some before ∧
      (run (StrategyReads.store s) (writer (.put dst after))).answer = true ∧
      apply? s (.put dst after) = some t := by
  constructor
  · intro commit
    exact ⟨old_packet commit,granted_edit commit⟩
  · rintro ⟨focus,right,edit⟩
    have seen := TracedFiringPolicy.decision_exact strategy s dst
    have focus' := (congrArg Prod.snd seen).symm.trans focus
    dsimp only at focus'
    have target : dst.1 ∈ s.live := by
      by_contra absent
      simp [absent] at focus'
    simp only [ite_eq_left target] at focus'
    have atDst := Option.eq_some_of_filter_eq_some focus'
    have selected := ScopedTransferFiring.receipt_admitted s src dst receipt before after
      (TracedFiringPolicy.placement strategy s) k consistent source target apart read atDst
    refine ⟨by simp [item,ScopedTransferFiring.prepared,ScopedTransferFiring.receipt],
      ?_,⟨⟨by simp [item,ScopedTransferFiring.prepared,ScopedTransferFiring.clause],.nil⟩,selected.1⟩,
      .cons right ((one_exact ..).mp edit) .nil⟩
    change (TracedFiringPolicy.decision strategy s dst).answer.2.isSome
    simp [focus]

def retained (receipt before after : Tree) (pin : Nat) (dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool) :=
  item receipt before after (RetainedSpace.savedId pin,[]) (RetainedSpace.liveAt dst)
    (RetainedSpace.strategy strategy) (RetainedSpace.writer writer)

/-- The retained receipt is not a guest occurrence. The only possible
publication is the authorized edit in the current guest, with the
retained store unchanged. -/
theorem retained_exact (receipt before after : Tree) (pin : Nat) (dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (pins s t : Store Nat) (k : EquationStore Tree)
    (there : pin ∈ pins.live) (pinValue : pins.label pin = receipt)
    (consistent : ground.Models (a:=()) (b:=()) () k) :
    Commit (RetainedSpace.join pins s) k (retained receipt before after pin dst strategy writer)
      (RetainedSpace.join pins t) ↔
      (TracedFiringPolicy.decision strategy s dst).answer.2 = some before ∧
      (run (StrategyReads.store s) (writer (.put dst after))).answer = true ∧
      apply? s (.put dst after) = some t := by
  unfold retained
  rw [commit_exact receipt before after _ _ _ _ _ _ _ (by simpa using there)
    (fun e => RetainedSpace.apart pin dst.1 (congrArg Prod.fst e))
    (by simpa [probe] using pinValue) consistent,
    RetainedSpace.decision_exact,RetainedSpace.writer_live,RetainedSpace.put_live]
  have putExact :
      (apply? s (.put dst after)).map (RetainedSpace.join pins) = some (RetainedSpace.join pins t) ↔
        apply? s (.put dst after) = some t := by
    change (apply? s (.put dst after)).map (RetainedSpace.join pins) =
      (some t).map (RetainedSpace.join pins) ↔ _
    exact Option.map_inj_right (fun _ _ h => RetainedSpace.join_injective pins h)
  rw [putExact]

theorem checked_retained (receipt before after : Tree) (pin : Nat) (dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (pins s t : Store Nat) (k : EquationStore Tree) (tag : I) (trace : List (I × Checked.Word))
    (there : pin ∈ pins.live) (pinValue : pins.label pin = receipt)
    (consistent : ground.Models (a:=()) (b:=()) () k) :
    (∃ out, Checked.fire (retained receipt before after pin dst strategy writer) tag
        ⟨k,RetainedSpace.join pins s,trace⟩ = some out ∧ out.storage = RetainedSpace.join pins t) ↔
      (TracedFiringPolicy.decision strategy s dst).answer.2 = some before ∧
      (run (StrategyReads.store s) (writer (.put dst after))).answer = true ∧
      apply? s (.put dst after) = some t := by
  let f := retained receipt before after pin dst strategy writer
  have check := retained_exact receipt before after pin dst strategy writer pins s t k there pinValue consistent
  constructor
  · rintro ⟨out,yes,storage⟩
    have h := (Checked.fire_exact ..).mp yes
    exact check.mp (storage ▸ h.commit)
  · intro yes
    let world := RetainedSpace.join pins s
    let out : Checked.World I :=
      ⟨k++delta world f,RetainedSpace.join pins t,(tag,reads world f)::trace⟩
    exact ⟨out,(Checked.fire_exact ..).mpr ⟨check.mpr yes,rfl,rfl⟩,rfl⟩

private theorem one_check (s : Store Nat) (writer : Write Nat → StrategyReads.Q Nat Bool) (w : Write Nat) :
    run (StrategyReads.store s) (checks writer [w]) = run (StrategyReads.store s) (writer w) := by
  simp only [checks,Mettapedia.Machines.ReadOnlyQuery.run_bind]
  cases run (StrategyReads.store s) (writer w) with
  | mk answer reads =>
    cases answer <;> simp [run]

/-- The extra receipt premise does not change the ordered live reads.
The lifted word records the policy and writer reads at guest locations,
even when the writer declines. -/
theorem retained_reads (receipt before after : Tree) (pin : Nat) (dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (pins s : Store Nat) :
    reads (RetainedSpace.join pins s) (retained receipt before after pin dst strategy writer) =
      ((TracedFiringPolicy.decision strategy s dst).reads ++
         (run (StrategyReads.store s) (writer (.put dst after))).reads).map
           (fun (k,v) => (RetainedSpace.key k,v)) := by
  unfold reads
  change (TracedFiringPolicy.decision (RetainedSpace.strategy strategy) (RetainedSpace.join pins s)
    (RetainedSpace.liveAt dst)).reads ++
    (run (StrategyReads.store (RetainedSpace.join pins s)) (checks (RetainedSpace.writer writer)
      [.put (RetainedSpace.liveAt dst) after])).reads = _
  rw [RetainedSpace.decision_word, one_check]
  have request : RetainedSpace.request (.put (RetainedSpace.liveAt dst) after) = some (.put dst after) := by
    have odd : (RetainedSpace.liveAt dst).1 % 2 = 1 := by
      simp [RetainedSpace.liveAt,RetainedSpace.liveId]
    simp [RetainedSpace.request,odd]
  simp only [RetainedSpace.writer,request,RetainedSpace.query_exact,List.map_append]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Transfer
