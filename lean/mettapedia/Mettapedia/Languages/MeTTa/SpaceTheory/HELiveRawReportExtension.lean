module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReportScope

/-!
# Publishing another word after a name extension

Earlier readout and later readout use the same authored interface.
Only the latter can mention names opened by a later operation. The
run-wide ordinal book observes both words together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Completed (Policy)
open HELiveRawBodies (Answer)
open HECanonicalReports (traceNames canonicalize_append_after_extension renameReport)
open IndexedSpaceQuery (NameExtension)
open MachineReports.UpToRenaming (Fixes)

/-- Run ordinals need only the already presented word. A replay may
preserve that word without comparing the private records that produced it. -/
theorem canonical_word_append_presented_after_extension (policy : Policy) (authored keys : List String)
    {p q : Equiv.Perm String} {live reached : List String} (extension : NameExtension p live q reached)
    (fixed : Fixes (↑authored.toFinset : Set String) p) (authoredKnown : authored ⊆ live)
    {previous otherPrevious later otherLater : List Answer}
    (published : traceNames ((word policy keys previous).map fun report => [report]) ⊆ live)
    (earlier : word policy (keys.map p) otherPrevious = (word policy keys previous).map (renameReport p))
    (new : word policy (keys.map p) otherLater = (word policy keys later).map (renameReport q)) :
    canonicalWord policy authored (keys.map p) (otherPrevious ++ otherLater) =
      canonicalWord policy authored keys (previous ++ later) := by
  have oldPresentation : (word policy (keys.map p) otherPrevious).map (fun report => [report]) =
      ((word policy keys previous).map (fun report => [report])).map (List.map (renameReport p)) := by
    rw [earlier]
    simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil]
  have newPresentation : (word policy (keys.map p) otherLater).map (fun report => [report]) =
      ((word policy keys later).map (fun report => [report])).map (List.map (renameReport q)) := by
    rw [new]
    simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil]
  unfold canonicalWord
  simp only [word,List.map_append]
  exact canonicalize_append_after_extension authored extension fixed authoredKnown published oldPresentation newPresentation

/-- Earlier names must be supported by the actual public readout, not
merely the syntax returned before reading its binding environment. -/
theorem canonical_word_append_after_extension (policy : Policy) (authored keys : List String)
    {p q : Equiv.Perm String} {live reached : List String} (extension : NameExtension p live q reached)
    (fixed : Fixes (↑authored.toFinset : Set String) p) (authoredKnown : authored ⊆ live) (keysKnown : keys ⊆ live)
    {previous otherPrevious later otherLater : List Answer}
    (published : traceNames ((word policy keys previous).map fun report => [report]) ⊆ live)
    (earlier : List.Forall₂ (RenamedAnswer p) previous otherPrevious)
    (new : List.Forall₂ (RenamedAnswer q) later otherLater) :
    canonicalWord policy authored (keys.map p) (otherPrevious ++ otherLater) =
      canonicalWord policy authored keys (previous ++ later) := by
  have seenKeys : keys.map q = keys.map p :=
    List.map_congr_left (fun name member => extension.agrees name (keysKnown member))
  apply canonical_word_append_presented_after_extension policy authored keys extension fixed authoredKnown published
    (word_renames policy p keys earlier)
  rw [← seenKeys]
  exact word_renames policy q keys new

#print axioms canonical_word_append_presented_after_extension
#print axioms canonical_word_append_after_extension

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
