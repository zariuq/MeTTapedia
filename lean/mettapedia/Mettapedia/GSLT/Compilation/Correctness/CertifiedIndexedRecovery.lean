module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedIndexedProvider
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPayloadSites
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.Compilation.Correctness.DependentReplay
import all Mettapedia.GSLT.Compilation.Correctness.DependentMapReplay
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Recovering the second proof in the zero-indexed family

A different dependent proof of the same tuple passes ordinary
formation and derivation checks. The site comparison distinguishes
that alternative. The selected payload retains the complete path
witness and the original and interpreted dependent proof records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed

open DependentJudgments.Headers
open TypedRows (resolve Payload matchesSites)

set_option maxHeartbeats 0
set_option maxRecDepth 70000

def chosen := resolve (issuedTables tables) Rows.atZero 1

theorem found : chosen.isSome := by kernel_reflexivity

def saved := chosen.get found

theorem at_rank : resolve (issuedTables tables) Rows.atZero 1 = some saved :=
  (Option.some_get _).symm

theorem ordered : TypedRows.selectProofs id (issuedTables tables) := by kernel_reflexivity

theorem no_third : resolve (issuedTables tables) Rows.atZero 2 = none := by kernel_reflexivity

theorem retrieved :
    saved.index = 2 ∧ saved.source.origin.1.2 = record 2 0 zero ∧
    saved.source.proof = log 2 ∧ saved.target.origin = saved.source.origin ∧
    TypedRows.key saved.target = Rows.atZero ∧
    TypedRows.tuple saved.target = [first,Rows.tag first] := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem activated :
    catalog.issue saved.source.origin.1.2 = some saved.source.origin.1.1 ∧
    expansion.transfer 10 (TypedRows.request (L := plain) .nil saved.source.goal)
      formation formed saved.source.proof = some saved.target.proof ∧
    DependentJudgments.accept display (TypedRows.request (L := display) .nil saved.target.goal)
      formed saved.target.proof := by
  have payload := TypedRows.verified loaded at_rank
  exact ⟨payload.2.2.1,payload.2.2.2.2.2.2.2.2.2.1,payload.2.2.2.2.2.2.2.2.2.2⟩

theorem original_witness :
    catalog.check (.path,0,(T,ask zero),(T,zero)) (.path 0 (chain zero)) := by
  have selected : ((([],2,0,.path,0,(T,ask zero),(T,zero)) : Request),Choice.path
      (m := .presentation) 0 (chain zero)) ∈ saved.source.origin.1.2.trace := by
    rw [retrieved.2.1]
    exact List.mem_cons_self
  exact (TypedRows.primitive loaded at_rank selected).1

theorem citations :
    matchesSites id saved.source ∧ matchesSites (id ∘ id) saved.target := by
  refine TypedRows.selected_sites loaded at_rank id id ordered ?_
  intro i
  change Fin 3 at i
  fin_cases i <;> kernel_reflexivity

def exchanged := [log 2,log 1,log 0]

theorem alternative : (read exchanged).isSome := by kernel_reflexivity

def other := (read exchanged).get alternative

theorem independently_checked :
    TypedRows.build catalog batch plain .nil formation exchanged = some other :=
  (input_eq exchanged).trans (Option.some_get _).symm

theorem same_table :
    TypedRows.declarations prior = TypedRows.declarations other ∧
    prior.map TypedRows.Fact.origin = other.map TypedRows.Fact.origin ∧
    prior.all (matchesSites id) = true ∧ other.all (matchesSites id) = false := by
  constructor
  · kernel_reflexivity
  constructor
  · exact (TypedRows.build_iff.mp checked).2.1.trans
      (TypedRows.build_iff.mp independently_checked).2.1.symm
  · exact ⟨ordered,by kernel_reflexivity⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed
