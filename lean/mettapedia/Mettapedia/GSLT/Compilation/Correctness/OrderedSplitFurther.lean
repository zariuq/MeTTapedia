module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitTransport
public import Mettapedia.GSLT.Compilation.Correctness.OrderedScheduleFactorization
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# A second nontrivial interpretation and a failed factorization

The receiving program can seal A once more. A competing exterior
interpretation additionally renames Mid. This preserves the whole
composite computation, since the original exterior has no Mid.
It fails at the intermediate child despite matching both roots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open AuthoredCompilation (Declaration)
open Native.Schedule (Carried)
open Structural (Event)

def more : Image := ⟨Plan.templates [⟨"A",0,Batch.sealedA,by decide⟩] id,id⟩
def widen : Schedule := (Native.Route.via more).schedule
def deep := Pattern.apply "Seal" [Batch.sealedA]
def provider := Batch.declare "approved" [Batch.a,Batch.sealedA,deep] 1
def second := more.plan.send first
def third := more.plan.send last
def check (l : LanguageDef.Source) (c : Call) :=
  Schedule.accepts .rows widen Batch.target l provider l c
def midway : Control.OperatorTemplates.Action :=
  [⟨"A",0,Batch.sealedA,by decide⟩,⟨"Mid",1,.apply "Step" [.bvar 0],by decide⟩]

def detour : Schedule :=
  let d := Plan.templates midway id
  { widen with term := d.term, natural := d.natural }

def twice (d : Declaration) :=
  [check d.language first,check d.language last,
   recorded provider d second,recorded provider d third,
   Schedule.accepts .rows widen Batch.target d.language Batch.target d.language first,
   Schedule.accepts .rows detour Batch.target d.language provider d.language first,
   Schedule.accepts .rows detour Batch.target d.language provider d.language last,
   Schedule.accepts .rows (chosen.comp detour) Batch.source d.language provider d.language original]

open Control.OperatorTemplates.Typing (signature)

def observations (d : Declaration) := (twice d,signature d.language d.language midway)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem observed :
    observations entry = ([true,true,true,true,false,false,false,true],true) := by
  apply Option.some.inj
  rw [← Option.map_some (f := observations),← installed_eq]
  kernel_reflexivity

theorem tested_twice : twice entry = [true,true,true,true,false,false,false,true] :=
  (Prod.mk.inj observed).1

theorem detour_signature : signature entry.language entry.language midway :=
  (Prod.mk.inj observed).2

theorem widened :
    check entry.language first ∧ check entry.language last ∧
    (visit provider second).verify 0 ∧ (visit provider third).verify 0 ∧
    ¬ Schedule.accepts .rows widen Batch.target entry.language Batch.target entry.language first ∧
    ¬ Schedule.accepts .rows detour Batch.target entry.language provider entry.language first ∧
    ¬ Schedule.accepts .rows detour Batch.target entry.language provider entry.language last ∧
    Schedule.accepts .rows (chosen.comp detour) Batch.source entry.language provider entry.language
      original := by
  have eq := tested_twice
  simp only [twice,List.cons.injEq,and_true] at eq
  simp only [Bool.not_eq_true]
  exact eq

#print axioms detour_signature
#print axioms widened

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split
