module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionControls

/-! # The recorded reply at the declared equations -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Converted

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv builtinRelationTuples)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open TypedConversion (Query source Step Conversion supportStep conditional)
open Receipts (index transport)
open ConversionReads (Ports Accepts)
open RelationReads (Available)

def Old (T : Setoid Pattern) :=
  TypedConversion.Step (TypedConversion.source client old.sites) .all (HasType earlier .empty) T [] obj obj b a (proof b)

def New (env : RelationEnv) (T : Setoid Pattern) :=
  TypedConversion.Step (TypedConversion.source env new.sites) .all (HasType later .empty) T [] obj obj d c sent

theorem prepared :
    Old (Setoid.ker (collapse a b)) ∧ New server (Setoid.ker (collapse c d)) :=
  (transport change site client server .all .empty (test a b) (test c d) [] obj obj b a
    (proof b)).sound 0 read

theorem old_ready : Old (equivalentSetoid client earlier) := by
  apply (supportStep _ prepared.1).2
  have queries : (proof b).ports.queries = [⟨"known",[a],[b]⟩] := by decide +kernel
  have ports : (proof b).ports.equalities = [(a,a),(b,b),(b,a),(b,b)] := by decide +kernel
  rw [Ports.available,queries,ports]
  simp [Available,Accepts,builtinRelationTuples,client,provide,client_equation]

theorem required (env : RelationEnv) (T : Setoid Pattern) :
    New env T ↔ [d] ∈ env.tuples "recorded" [c] ∧ T.r d c := by
  have exactRead : New env T ↔ sent.ports.available env later T :=
    ⟨fun h => (supportStep _ h).1,(supportStep _ prepared.2).2 env T⟩
  rw [exactRead,Ports.available,recorded.1,recorded.2.1]
  simp [Available,Accepts,builtinRelationTuples]

theorem new_ready : New server (equivalentSetoid server later) :=
  (required server (equivalentSetoid server later)).mpr ⟨by decide +kernel,server_equation⟩

theorem no_receipt :
    checkStep rival later d (sent.witness (index new.sites)) = some c ∧
    ¬ New rival (equivalentSetoid rival later) ∧ ¬ New server ⊥ := by
  rw [required,required]
  refine ⟨erased.1,fun h => ?_,fun h => ?_⟩
  · exact (by decide +kernel : [d] ∉ rival.tuples "recorded" [c]) h.1
  · exact (by decide +kernel : d ≠ c) h.2

theorem accepted :
    ∃ n, (transport change site client server .all .empty
      (conditional client earlier []) (conditional server later [])
      [] obj obj b a (proof b)).run n :=
  (Receipts.accepted_iff ..).mpr ⟨old_ready,new_ready⟩

theorem issued (order : Nat → Bool) :
    let w := sent.witness (index new.sites)
    ScopedContexts.fires .equational order (ScopedContexts.compile server later) d w c ∧
    Receipts.Run server later (equivalentSetoid server later) d w c
      ⟨[⟨"recorded",[c],[d]⟩],[(c,c),(d,d),(d,c),(d,d)]⟩ ∧
    checkStep server later d w = none := by
  obtain ⟨n,hit⟩ := accepted
  obtain ⟨_,firing,run⟩ := Receipts.emitted change site client server .all .empty
    [] obj obj b a (proof b) (fun _ => rfl) (fun _ => rfl) positions [] [] hit order
  have witness : sent.witness (index new.sites) =
      change.plan.proof ((proof b).witness (index old.sites)) :=
    change.witness site _ _ positions _
  have ports : change.ports (proof b).ports =
      (⟨[⟨"recorded",[c],[d]⟩],[(c,c),(d,d),(d,c),(d,d)]⟩ : Ports) := by
    rw [← change.port_order site]
    change sent.ports = _
    exact congrArg₂ Ports.mk recorded.1 recorded.2.1
  rw [← witness] at firing run
  rw [ports] at run
  exact ⟨firing,run,erased.2⟩

#print axioms required
#print axioms no_receipt
#print axioms accepted
#print axioms issued

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Converted
