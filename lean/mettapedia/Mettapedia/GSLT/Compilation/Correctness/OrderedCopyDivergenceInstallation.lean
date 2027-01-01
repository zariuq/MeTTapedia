module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyDivergenceReplay
public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyLineage
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# A second installed target for the divergence test

The first action uses both distinct original guard positions and
duplicates the first child. The two later commitments each consume
a different copy of that child and a different guard. All mappings
are partial actions on the given source derivations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitAgain

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open ModuleGrammar
open Native.Copying.Interpretation (Sends)
open SplitCopies (extended copiedTable)
open Split.OpenJob (leafPremise test table)

def picked := (CertifiedStages.read none trees).bind fun s =>
  (CertifiedStages.installs CertifiedStages.direct s).head?

def resume : RewriteRule :=
  { Split.OpenJob.rule .late with
    name := "Resume"
    premises := [leafPremise .early,test .late] }

def finalTable : LanguageDef.Source := {table with rewrites := extended ++ [resume]}

def twice : Phase :=
  {SplitCopies.applied with copies := fun i n => if i = 3 ∧ n = 0 then 2 else 1}

def first : Native.Copying.Interpretation :=
  ⟨twice.image.plan.term,twice.image.plan.natural,[twice]⟩

def replace (fromName toName : String) : Control.OperatorTemplates.Rule :=
  ⟨fromName,3,.apply toName [.bvar 0,.bvar 1,.bvar 2],rfl⟩

def front : Phase :=
  ⟨⟨Plan.templates [] (fun i => if i = 9 then 6 else i),id⟩,
    fun i n => if i ≠ 9 ∨ n = 0 ∨ n = 2 ∨ n = 3 then 1 else 0⟩

def last : Phase :=
  ⟨⟨Plan.templates [replace "Start" "Pending",replace "Pending" "End"]
    (fun i => if i = 9 then 10 else i),id⟩,
    fun i n => if i ≠ 9 ∨ n = 1 ∨ n = 4 then 1 else 0⟩

def second : Native.Copying.Interpretation :=
  let plan := Plan.templates [replace "Pending" "End"] id
  Native.Copying.Interpretation.mk plan.term plan.natural [front,last]

def middle := twice.send Split.original
def left := front.send middle
def right := last.send middle

def selected := (CertifiedStages.verify files none parse).head?

theorem agrees : selected.map (·.entry) = picked := Batch.verified_head _ _ _ parsed

def results (d : AuthoredCompilation.Declaration) :=
  (d.language.rewrites,Split.recorded Batch.target d left,Split.recorded Batch.target d right)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem installed : picked.map results = some (finalTable.rewrites,true,true) := by
  kernel_reflexivity

theorem exists_at : selected.isSome := by
  have yes : (picked.map results).isSome := by rw [installed];rfl
  rw [← agrees,Option.isSome_map,Option.isSome_map] at yes
  exact yes

def receiver := selected.get exists_at

theorem selected_eq : selected = some receiver := (Option.some_get _).symm

theorem entry_eq : picked = some receiver.entry := by
  rw [← agrees,selected_eq];rfl

theorem recovered :
    receiver.definition.rewrites = finalTable.rewrites ∧
    Split.recorded Batch.target receiver.entry left ∧
    Split.recorded Batch.target receiver.entry right := by
  have eq := installed
  rw [entry_eq,Option.map_some,Option.some.injEq,results,Prod.mk.injEq,Prod.mk.injEq] at eq
  exact eq

#print axioms installed
#print axioms recovered

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitAgain
