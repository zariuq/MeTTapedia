module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedJobs
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The two installed applications and their typed replay checks

The replay tests the selected compatible reply and the source
origins of both receiving phases. All three syntax actions also
pass the constructor signature check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj client server rival law)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

def results := [true,false,false,true,true,true,true,true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem installed : pair inspect = some ([clientLaw],[replyLaw,join],some results) := by
  kernel_reflexivity

theorem both : (selected "Client").isSome ∧ (selected "Server").isSome := by
  have observed := installed
  simp only [pair,Option.bind_eq_bind,Option.bind_eq_some_iff] at observed
  obtain ⟨_,first,_,second,_⟩ := observed
  rw [← agrees] at first second
  have h := congrArg Option.isSome first
  have k := congrArg Option.isSome second
  rw [Option.isSome_map] at h k
  exact ⟨h,k⟩

def old := (selected "Client").get both.1
def new := (selected "Server").get both.2

theorem client_eq : picked "Client" = some old.entry := by
  rw [← agrees,show selected "Client" = some old from (Option.some_get _).symm];rfl

theorem server_eq : picked "Server" = some new.entry := by
  rw [← agrees,show selected "Server" = some new from (Option.some_get _).symm];rfl

theorem checks :
    old.definition.equations = [clientLaw] ∧ new.definition.equations = [replyLaw,join] ∧
    (choose old.entry new.entry).map observation = some results := by
  have ok := installed
  simp only [pair,client_eq,server_eq,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq,inspect,Prod.mk.injEq] at ok
  exact ok

theorem present : (choose old.entry new.entry).isSome := by
  have yes := checks.2.2
  have ok := congrArg Option.isSome yes
  rw [Option.isSome_map] at ok
  exact ok

def choices := (choose old.entry new.entry).get present

theorem observed : observation choices = results := by
  have ok := checks.2.2
  rw [show choose old.entry new.entry = some choices from (Option.some_get _).symm,
    Option.map_some,Option.some.injEq] at ok
  exact ok

open Control.OperatorTemplates.Typing (signature)

theorem confirmed :
    run choices 1 server ∧ ¬ run choices 0 server ∧ ¬ run choices 1 rival ∧
    signature old.definition new.definition (templates start pending rfl rfl) ∧
    signature old.definition new.definition (templates resume stop rfl rfl) ∧
    signature old.definition new.definition (templates start stop rfl rfl) ∧
    clientVisits choices = [0,1] ∧ serverVisits choices = [0,1,2] := by
  have seen := observed
  simp only [observation,results,List.cons.injEq,and_true,decide_eq_true_eq] at seen
  simp only [Bool.not_eq_true]
  exact seen

#print axioms installed
#print axioms confirmed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
