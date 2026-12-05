import Mettapedia.Languages.Lean.ModuleManifest.Replay

open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.Languages.Lean.ModuleManifest
open Mettapedia.Machines.ReadOnlyQuery

private def provider (name : String) : RegistryEntry upstreamLimits :=
  ⟨.registry name, List.replicate 32 0, ⟨⟨"Theory", [], [⟨"Term", .boolean true⟩]⟩, by decide⟩⟩

private def a := provider "A"
private def b := provider "B"
private def both : Snapshot upstreamLimits := ⟨[a, b], by decide⟩
private def one : Snapshot upstreamLimits := ⟨[a], by decide⟩
private def occurrence (p : RegistryEntry upstreamLimits) (metaIR : Bool) : Occurrence :=
  ⟨⟨p.reference, p.commitment⟩, true, metaIR, false⟩

private def header := [occurrence a false, occurrence a true, occurrence b false]
private def captured := captureImports both header
private def prepared := prepareImportChecks captured

#guard prepared.requirements.length == 2 && captured.val.reads.length == 3
#guard reusePreparedImports? prepared both ==
  some (some [(occurrence a false, a), (occurrence a true, a), (occurrence b false, b)])
#guard reusePreparedImports? prepared one == none
#guard reusePreparedImports? (prepareImportChecks (captureImports one header)) one == some none
#guard reusePreparedImports? (prepareImportChecks (captureImports one header)) both == none

-- A common hash retains distinct keys and the first payload of each.
#guard (letI : Hashable Nat := ⟨fun _ => 0⟩
        List.FirstByKey.select Prod.fst [(3, "left"), (7, "other"), (3, "right")])
    == [(3, "left"), (7, "other")]

-- Conflicting values for one key cannot come from a single snapshot.
private def conflicting : Reads Nat Bool := [(0, false), (0, true)]
example : ¬ ∃ store, Agrees store conflicting := by
  rintro ⟨store, valid⟩
  have first := valid (0, false) (by decide)
  have second := valid (0, true) (by decide)
  exact Bool.noConfusion (first.symm.trans second)

#guard checkReadsOnce (fun _ => false) conflicting && !checkReads (fun _ => false) conflicting
#print axioms reusePreparedImports_eq
#print axioms checkReadsOnce_eq
