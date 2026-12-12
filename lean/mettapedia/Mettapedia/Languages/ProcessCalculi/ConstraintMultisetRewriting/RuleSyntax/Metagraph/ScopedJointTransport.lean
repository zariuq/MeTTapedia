module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointRule

/-! # Transport an original firing and its actual constraint cut together
Both named matchers use their respective allocated keys. A surviving
earlier export is not fixed: it is renamed in the captured body, the
guard, the delayed exclusions and every read of the writer. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening (Ext direct named private_exact readback)
open ScopedOpening.Activation (decl key)
open ScopedOpening.Export (roots tag record reads specialize direct_action same_recipe)
open ScopedOpening.Export.Ledger (Covers formal_free)
open ScopedEncoding (Scope)
open ScopedTransfers.Live (observed)
open Mettapedia.Machines.ReadOnlyQuery (run)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer
local notation "W" => Firings.Witness D O
variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O] (P : Program locals captures O I)

set_option backward.isDefEq.respectTransparency false in
theorem one (π : Equiv.Perm Nat) (z : I × Nat) (natural : Respects P π z.1)
    (F G : Finset Nat) {r next : R} {K : Facts D} {w : W}
    (source : Firings.Admitted r next K (op P z) w)
    (cov : Covers F r) (cov' : Covers G (roots π r))
    (fresh : z.2 ∉ F) (fresh' : π z.2 ∉ G)
    (sep : Sum.inl (P.data_.localOf z.1) ∉ supportArgs (P.data_.recipe z.1).us) :
    Covers (insert z.2 F) next ∧ Covers (insert (π z.2) G) (roots π next) ∧
    ∃ later : W, Firings.Admitted (roots π r) (roots π next) (renameFacts π K) (op P (tag π z)) later ∧
      later.request=Renaming.request π w.request ∧ public_ P (tag π z,later) = moved P π (public_ P (z,w)) := by
  let k := P.data_.localOf z.1
  let recipe := P.data_.recipe z.1
  let x := key (C:=C) z.2 k
  let y := key (C:=C) (π z.2) k
  have raw := (ScopedTransfers.Live.attempt_exact ..).mpr source.committed
  have fired : direct r (specialize recipe z.2)=some (readback x w.entry,next) := by
    rw [← private_exact r x _ (formal_free recipe cov fresh sep)]
    exact congrArg (Option.map (fun en => (readback x en.1,en.2))) raw
  have effect := direct_action π recipe z.2 r
  rw [same_recipe π recipe natural.data_,fired,Option.map_some] at effect
  have target : named (roots π r) y (specialize recipe (π z.2)) =
      some (record π (readback x w.entry),roots π next) :=
    (private_exact _ y _ (formal_free recipe cov' fresh' sep)).trans effect
  obtain ⟨⟨entry,out⟩,computed,matched⟩ := Option.map_eq_some_iff.mp target
  obtain ⟨rb,rfl⟩ := Prod.mk.inj matched
  have body : entry.answer y = instantiate (ScopedOpening.Export.action π) (w.entry.answer x) := congrArg ScopedOpening.Receipt.body rb
  have ex := request_at P π z natural r (w.entry.answer x)
  have seen : run (observed r) (P.constraints z.1 z.2 (w.entry.answer x)) = ⟨some w.request,w.reads⟩ := source.consulted
  rw [← body,seen] at ex
  let nw : W := ⟨entry,Renaming.request π w.request,reads π w.reads⟩
  refine ⟨ScopedOpening.Export.Ledger.after F z.2 recipe cov fired,
    ScopedOpening.Export.Ledger.after G (π z.2) recipe cov' effect,nw,
    ⟨(ScopedTransfers.Live.attempt_exact ..).mp computed,ex,(Renaming.licensed π K w.request).mpr source.authorized⟩,rfl,?_⟩
  exact Prod.ext (congrArg (fun e => (⟨tag π z,e⟩ : ScopedOpening.Activation.PublicEvent (ScopedOpening.Export.indexed P.data_))) rb) rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
