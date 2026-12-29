module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchReplay
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Installing both applications of the batch program

The issuing declaration is recovered by the judgment-aware reader.
The application selection is the only change between the two runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch

open ModuleGrammar
open CertifiedStages (Request ModuleAt verify installs direct)
open Mettapedia.OSLF.MeTTaIL Syntax

def request (name : String) : Request := some ([name],[])
def picked (name : String) :=
  (CertifiedStages.read (request name) trees).bind fun s => (installs direct s).head?
def first (name : String) := (verify files (request name) parse).head?

theorem verified_head (input : Files String) (p : Reader.Parse) (q : Request)
    {t : Files Mettapedia.Languages.MeTTa.OSLFCore.Atom} (h : Notation.reader.fileTrees input p = some t) :
    (verify input q p).head?.map (·.entry) =
      (CertifiedStages.read q t).bind fun s => (installs direct s).head? := by
  unfold verify
  split <;> rename_i eq
  · rw [h] at eq
    contradiction
  obtain rfl := Option.some.inj (h.symm.trans eq)
  split <;> rename_i eq
  · rw [eq]; rfl
  · conv_rhs => rw [eq,Option.bind_some]
    rw [List.head?_map,Option.map_map]
    change Option.map Subtype.val (installs direct _).attach.head? = _
    rw [← List.head?_map,List.attach_map_subtype_val]

theorem agrees (name : String) :
    (first name).map (·.entry) = picked name := verified_head _ _ _ parsed

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem installed : [(picked "Source").isSome,(picked "Target").isSome] = [true,true] := by
  kernel_reflexivity

end

theorem exists_at (name : String) (ok : (picked name).isSome) :
    (first name).isSome := by
  rw [← agrees,Option.isSome_map] at ok
  exact ok

def input := (first "Source").get (exists_at "Source" (List.cons.inj installed).1)
def output := (first "Target").get (exists_at "Target" (List.cons.inj (List.cons.inj installed).2).1)

theorem input_eq : first "Source" = some input := (Option.some_get _).symm
theorem output_eq : first "Target" = some output := (Option.some_get _).symm

theorem source_eq : picked "Source" = some input.entry := by
  rw [← agrees,input_eq];rfl

theorem target_eq : picked "Target" = some output.entry := by
  rw [← agrees,output_eq];rfl

#print axioms installed
#print axioms source_eq
#print axioms target_eq

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch
