module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyInstallation
public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyBooks
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Installed copy rules and their complete typed readbacks

The imported declarations retain the first eight ordinals. The two
new rules occupy positions eight and nine. Each duplicate application
has its own entry in the receiving formation record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open AuthoredCompilation (Declaration)
open Split.OpenJob (leafPremise checkPremise test rule book)

def repeatGuard : RewriteRule :=
  { (rule .early) with
    name := "RepeatedGuard"
    premises := [leafPremise .early,checkPremise,test .early,test .early]}

def repeatBoth : RewriteRule :=
  { (rule .early) with
    name := "RepeatedBoth"
    premises := [leafPremise .early,leafPremise .early,checkPremise,test .early,test .early]}

def extended := book ++ [repeatGuard,repeatBoth]
def copied (both : Bool) := (repeated both).send Split.original

def recordings (d : Declaration) :=
  [Split.recorded Batch.target d (copied false),Split.recorded Batch.target d (copied true),
    Split.recorded Batch.target d Split.last]

def observed (d : Declaration) := (d.language.rewrites,recordings d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem installed_table : observed receiver.entry = (extended,[true,true,true]) := by
  apply Option.some.inj
  rw [← Option.map_some (f := observed),← entry_eq]
  kernel_reflexivity

theorem rules : receiver.definition.rewrites = extended := (Prod.mk.inj installed_table).1

theorem records :
    Split.recorded Batch.target receiver.entry (copied false) ∧
    Split.recorded Batch.target receiver.entry (copied true) ∧
    Split.recorded Batch.target receiver.entry Split.last := by
  have eq := (Prod.mk.inj installed_table).2
  simp only [recordings,List.cons.injEq,and_true] at eq
  exact eq

def Observed (c : Call) :=
  AuthoredFormation.Observed Batch.target Split.question.free [] (.base "T") (.base "T")
    c.start c.proof c.finish receiver.entry.installation (Batch.tickets receiver.entry c)

theorem typed (both : Bool) : Observed (copied both) ∧ Observed Split.last := by
  have hit : Split.recorded Batch.target receiver.entry (copied both) := by
    cases both
    · exact records.1
    · exact records.2.1
  exact ⟨ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ hit,
    ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ records.2.2⟩

theorem visits :
    (Batch.tickets receiver.entry (copied false)).map (·.position) = [0,8,4,1] ∧
    (Batch.tickets receiver.entry (copied true)).map (·.position) = [0,9,4,4,1] ∧
    (Batch.tickets receiver.entry Split.last).map (·.position) = [0,7,5] := by
  rw [Batch.site_sequence,Batch.site_sequence,Batch.site_sequence]
  decide +kernel

#print axioms installed_table
#print axioms typed
#print axioms visits

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies
