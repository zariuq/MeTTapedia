module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportPolicyFootprints

/-! # One original scoped application with a live knowledge request
The request builder receives the actual activation and captured body,
not an assignment reconstructed from a later result. Demand, writer and
request reads are separate observations. A policy law is required only
for a comparison that wants to change the spelling of an activation. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening (Body Ext readback)
open ScopedOpening.Activation (decl key PublicEvent)
open ScopedOpening.Export (Catalogue indexed NaturalAt action record reads tag)
open ScopedEncoding (Scope)
open ScopedTransfers.Live (Q Trace observed)
open Mettapedia.Machines.ReadOnlyQuery (run)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "E" => Ext S (decl locals captures)

structure Program (locals : L → MetaArity S) (captures : C → MetaArity S) (O I : Type) where
  data_ : Catalogue locals captures O I
  constraints : (i : I) → Nat → Body (decl locals captures) (locals (data_.localOf i)) →
    Q (Ext S (decl locals captures)) O (Option (Cut.Request (decl locals captures)))

variable (P : Program locals captures O I)

def op (z : I × Nat) : Firings.Event D O :=
  ⟨ScopedOpening.Export.Single.original P.data_ z,
   fun e => P.constraints z.1 z.2 (e.answer (key z.2 (P.data_.localOf z.1)))⟩

abbrev Receipt := PublicEvent (indexed P.data_) × Cut.Request D × Trace E O
def public_ (e : (I × Nat) × Firings.Witness D O) : Receipt P :=
  (ScopedOpening.Export.Single.display P.data_ (e.1,e.2.entry),e.2.request,e.2.reads)
def moved (π : Equiv.Perm Nat) (e : Receipt P) : Receipt P :=
  (ScopedOpening.Export.event P.data_ π e.1,Renaming.request π e.2.1,reads π e.2.2)

structure Respects (π : Equiv.Perm Nat) (i : I) : Prop where
  data_ : NaturalAt π (P.data_.recipe i)
  extract : ∀ n b, P.constraints i (π n) (instantiate (action π) b) =
    Mettapedia.Machines.ReadOnlyQuery.map (Option.map (Renaming.request π))
      (ScopedOpening.Export.query π (P.constraints i n b))

variable [DecidableEq S.Srt]
theorem request_at (π : Equiv.Perm Nat) (z : I × Nat) (rule : Respects P π z.1)
    (r : ScopedOccurrences.Roots (S:=E) outer) (b : Body D (locals (P.data_.localOf z.1))) :
    run (observed (ScopedOpening.Export.roots π r)) (P.constraints z.1 (π z.2) (instantiate (action π) b)) =
    let old := run (observed r) (P.constraints z.1 z.2 b)
    ⟨old.answer.map (Renaming.request π),reads π old.reads⟩ := by
  rw [rule.extract,Mettapedia.Machines.ReadOnlyQuery.run_map,ScopedOpening.Export.run_query]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
