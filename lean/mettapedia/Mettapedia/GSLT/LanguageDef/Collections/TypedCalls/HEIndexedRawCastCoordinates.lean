module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCastGrowingReplay

/-!
# A reached indexed symbolic cast uses growing type coordinates

The cast request itself protects its expected type and incoming
binding record before the real annotation lookup runs. The proof
leaves the ordered matching depth and the semantic subtype limit
unchanged. Validation at a sufficient depth is a separate plan.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open IndexedSpaceQuery (NameExtension)
open HEImportedPullApplicability (GrowingOpen beginTypes)
open HERawInferenceFamilies (indexedAt indexed_cursor_pull indexed_symbol_opening)
open TypeReadSupply (Supply)

theorem indexed_symbol_cast_growing {first second : HEImportedRawTypes.Snapshot}
    (views : HEImportedRawTypes.RelatedViews first second)
    (object : RawReducedTypes.UndefinedObject) (external : RetainedTypePayloads.ExternalView)
    (base otherBase : String) (ground : AtomComparison.GroundEquality) (probes : Nat)
    (p : Equiv.Perm String) (live : List String) (subject : String) {request : Request} {limits : Limits}
    {names otherNames final : Supply} {word : List Result}
    (symbolic : request.original.erase = .symbol subject)
    (firstKeeps : live ⊆ names.used) (secondKeeps : live.map p ⊆ otherNames.used)
    (cast : Read first.read (indexedAt first object external base ground probes) limits request names final word) :
    ∃ (q : Equiv.Perm String) (reached : List String) (bound : Nat) (otherFinal : Supply),
      NameExtension p (live ++ request.typeScope) q reached ∧ word.flatMap resultNames ⊆ reached ∧
      reached ⊆ final.used ∧ reached.map q ⊆ otherFinal.used ∧
      ∀ sourceDepth, bound ≤ sourceDepth →
        Read second.read (indexedAt second object external otherBase ground probes)
          ⟨limits.orderedDepth,sourceDepth⟩ (request.rename p) otherNames otherFinal (word.map (renameResult q)) := by
  let leftSource := indexedAt first object external base ground probes
  let rightSource := indexedAt second object external otherBase ground probes
  have pair : GrowingTypeService first.read second.read leftSource rightSource :=
    indexed_cursor_pull views object external base otherBase ground probes
  let firstScope : Supply := ⟨request.typeScope ++ names.used,names.next⟩
  let secondScope : Supply := ⟨(request.rename p).typeScope ++ otherNames.used,otherNames.next⟩
  let captured := live ++ request.typeScope
  have left : captured ⊆ firstScope.used := by
    intro name member
    exact (List.mem_append.mp member).elim (fun old => List.mem_append_right _ (firstKeeps old))
      (fun requested => List.mem_append_left _ requested)
  have right : captured.map p ⊆ secondScope.used := by
    intro name member
    change name ∈ (live ++ request.typeScope).map p at member
    rw [List.map_append, ← request.typeScope_renamed] at member
    exact (List.mem_append.mp member).elim (fun old => List.mem_append_right _ (secondKeeps old))
      (fun requested => List.mem_append_left _ requested)
  have symbolicOther : (request.rename p).original.erase = .symbol subject := by
    simp [Request.rename,Value.rename_erase,symbolic]
  have opening : GrowingOpen p captured
      (run first.read ((ports leftSource limits request).beginTypes names request.before request.original.erase
        request.expected)).answer
      (run second.read ((ports rightSource ⟨limits.orderedDepth,0⟩ (request.rename p)).beginTypes otherNames
        (request.rename p).before (request.rename p).original.erase (request.rename p).expected)).answer := by
    change GrowingOpen p captured (run first.read (beginTypes leftSource firstScope request.original.erase)).answer
      (run second.read (beginTypes rightSource secondScope (request.rename p).original.erase)).answer
    rw [symbolic,symbolicOther]
    exact indexed_symbol_opening views object external base otherBase ground probes p captured subject firstScope secondScope left right
  exact read_replay_growing pair p captured (fun _ member => List.mem_append_right _ member) opening cast

#print axioms indexed_symbol_cast_growing

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast
