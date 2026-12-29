module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyReplay
public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyEmbedding
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitOpen
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# The two receiving copy declarations

The original source module is the only library entry. The main
document imports it, supplies the external relation types and
extends its rule table by the two copying rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)

open ModuleGrammar

def picked := (CertifiedStages.read none trees).bind fun s =>
  (CertifiedStages.installs CertifiedStages.direct s).head?

def repeated (both : Bool) : Phase :=
  let d := Split.use .front 2
  let p := {d.image.plan with site := fun i =>
    if i = 3 then (if both then 9 else 8) else d.image.plan.site i}
  Phase.mk {d.image with plan := p} fun i n =>
    if i = 3 then (if n = 0 then (if both then 2 else 1)
      else if n = 1 then 1 else if n = 2 then 2 else 0)
    else 1

def jobRoute (both : Bool) : Native.Copying.Interpretation :=
  ⟨Split.chosen.term,Split.chosen.natural,
    [repeated both,Phase.fromLayout (Split.use .back 3)]⟩

def selected := (CertifiedStages.verify files none parse).head?

theorem agrees : selected.map (·.entry) = picked := Batch.verified_head _ _ _ parsed

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem installed : picked.isSome := by kernel_reflexivity

theorem exists_at : selected.isSome := by
  have yes := installed
  rw [← agrees,Option.isSome_map] at yes
  exact yes

def receiver := selected.get exists_at

theorem selected_eq : selected = some receiver := (Option.some_get _).symm

theorem entry_eq : picked = some receiver.entry := by
  rw [← agrees,selected_eq];rfl

#print axioms installed
#print axioms entry_eq

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies
