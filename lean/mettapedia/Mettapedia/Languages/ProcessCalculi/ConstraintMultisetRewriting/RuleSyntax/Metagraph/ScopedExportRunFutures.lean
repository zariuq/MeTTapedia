module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportWitnesses

/-! # What a later caller can observe after a certified mixed run
A certificate may also compare unsuccessful words. It is not a claim that
a refusal supplied a successful answer, nor that refusal reasons or costs
are equal. After success, all corresponding future substitutions produce
the same readbacks; omitting an exported alias from the renaming would
lose this property. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (Models mapProblem Problem)
open Activation (View PublicEvent decl key)
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I Y : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer
local notation "W" => ScopedTransfers.Schedules.World S (decl locals captures) outer (I × Nat)
variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O] [DecidableEq I]
variable (P : Catalogue locals captures O I)

theorem readiness (r : R) (F : Finset Nat) (coverage : Ledger.Covers F r)
    {a b moves swaps rigid} (ok : verify P r F a b swaps rigid=some moves)
    (law : ∀ z ∈ b, NaturalAt (NameAlignment.perm moves) (P.recipe z.1)) :
    (JointRound.run (ScopedTransfers.Schedules.step (original P)) (⟨r,[]⟩ : W) a).isSome =
    (JointRound.run (ScopedTransfers.Schedules.step (original P)) (⟨r,[]⟩ : W) b).isSome := by
  obtain ⟨f,g,fixes,ordered,swapped,pair⟩ := evidence P r F ok
  let π := NameAlignment.perm moves
  rw [PrefixExchange.live_certificate_eq] at swapped
  have way := (PrefixExchange.certificate_exact ..).mp ⟨_,swapped⟩
  have same := congrArg Option.isSome (PrefixExchange.class_preserves (Activation.licence (indexed P)) (Set.mem_univ _) way)
  simp only [Option.isSome_map] at same
  have replay := reached P π (outer:=outer) (r,[]) ordered
  have entry : view P π (r,[]) = (r,[]) := Prod.ext (Ledger.initial_fixed r coverage π (fun n mem => fixes n (Finset.mem_union_left _ mem))) rfl
  rw [entry,pair] at replay
  have guest := (unchanged_word P π b (r,[]) law).symm.trans replay
  have a' := congrArg Option.isSome (word P (⟨r,[]⟩ : W) F a coverage f)
  have b' := congrArg Option.isSome (word P (⟨r,[]⟩ : W) F b coverage g)
  have dom : (JointRound.run (Activation.readStep (indexed P)) (r,[]) ordered).isSome =
      (JointRound.run (Activation.readStep (indexed P)) (r,[]) b).isSome := by
    cases h : JointRound.run (Activation.readStep (indexed P)) (r,[]) ordered <;>
      rw [h] at guest <;> exact (congrArg Option.isSome guest).symm
  simp only [Option.isSome_map] at a' b'
  exact a'.trans (same.trans (dom.trans b'.symm))

theorem later (r : R) (F : Finset Nat) (coverage : Ledger.Covers F r)
    {a b moves swaps rigid} (ok : verify P r F a b swaps rigid=some moves)
    (law : ∀ z ∈ b, NaturalAt (NameAlignment.perm moves) (P.recipe z.1))
    {last : W} (ran : JointRound.run (ScopedTransfers.Schedules.step (original P)) ⟨r,[]⟩ a = some last)
    (target : Y → MetaArity S) (known added : Problem D) :
    ∃ out, JointRound.run (ScopedTransfers.Schedules.step (original P)) ⟨r,[]⟩ b = some out ∧
      ∀ h : Assignment D target,
        (Models h (known ++ added) ↔ Models (futures (NameAlignment.perm moves) h)
          (mapProblem (action (NameAlignment.perm moves)) (known ++ added))) ∧
        ∀ o, (out.roots o).map (instantiate (futures (NameAlignment.perm moves) h)) =
          (last.roots o).map (instantiate h) := by
  obtain ⟨out,run_,aligned,_⟩ := verified P r F coverage ok law ran
  refine ⟨out,run_,fun h => ⟨(future_models _ h _).symm,?_⟩⟩
  intro o; rw [aligned]
  unfold roots
  cases last.roots o with
  | none => rfl
  | some t => exact congrArg some (future_value _ h t)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
