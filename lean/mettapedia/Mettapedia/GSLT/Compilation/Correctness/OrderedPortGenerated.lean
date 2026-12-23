module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortTransfer
public import Mettapedia.GSLT.Compilation.Correctness.OrderedFieldLedger

/-!
# The field compiler produces the installed Rename proofs

A single selected edge is supplied for the object field. The
compiler emits reflexivity for the tag, two consecutive uses
inside Pair, one use under the binder, and the original edge at
the last field. In the nested example the supplied suffix is
preserved after every prefix, including the second binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open Native.Copying.Converting (Proof Ledger)
open Control.OperatorTemplates (slots)

def column (n : Bool) : Native.Copying.Fields.Supply :=
  fun _ i => if i = 0 then edge (suffix n) d c else .refl

def generated (n : Bool) :=
  four.ledger [under n d,blue] [under n c,blue] (column n)

theorem exact_proof (n : Bool) :
    generated n = (0,Proof.refl) :: newProof n := by
  cases n <;> decide +kernel

theorem dependencies :
    four.demands = [(0,1),(0,0),(0,0),(1,0),(0,0)] ∧
    (generated false).length = 4 ∧ (generated true).length = 4 := by
  decide +kernel

theorem local_paths :
    generated true = [
      (0,Proof.refl),
      (1,Proof.trans (pairTerm (nested c) (nested d))
        (edge [0,0,0,1] d c) (edge [1,0,0,1] d c)),
      (2,edge [0,0,1,0,0,1] d c),(3,edge [0,0,1] d c)] := by
  rw [exact_proof];rfl

theorem replay_generated (n : Bool) :
    Native.Copying.Fields.receive (input (under n b)) (sites caller.entry)
      (middle (under n d)) (sites receiver.entry) many (fun _ => picks.issued)
      (sourceJob n) question (oldProof n) ((generated n).drop 1) 0 = some (received n) := by
  rw [exact_proof]
  exact first_eq n

theorem reconstructed :
    ¬ unrepaired picks ∧
    many.tree (fun _ => picks.issued) (sourceJob false).proof ≠ (received false).proof := by
  obtain ⟨_,_,_,_,_,_,_,bad,_⟩ := observed
  refine ⟨bad,?_⟩
  obtain ⟨q,found,_,_,_,extra⟩ := fields false
  intro same
  rw [← same] at found
  have eq := List.cons.inj (show [many.query
    ⟨⟨"want",[a,blue],[b,blue]⟩,[a,blue],[],[a,blue]⟩] = [q] from found)
  rw [← eq.1] at extra
  contradiction

#print axioms reconstructed
#print axioms exact_proof
#print axioms local_paths
#print axioms replay_generated

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts
