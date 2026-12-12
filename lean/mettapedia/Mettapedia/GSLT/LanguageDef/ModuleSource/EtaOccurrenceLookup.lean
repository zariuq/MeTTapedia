module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses

/-! # Exact lookup of metavariable and collection-rest addresses -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding

/-- All addresses of an endpoint, including repeated uses of one name. -/
def entries (site : RulePatternSite) (p : Pattern) := spineOccurrences (fun _ => 0) site [] 0 p

theorem entry_of_address {s : RulePatternSite} {p : Pattern} {path : List Nat} {x : String}
    (found : occurrenceAt? p path = some x) : ∃ e ∈ entries s p,
      e.occurrence.path = path ∧ e.occurrence.name = x ∧ occurrenceDepthAt? p path 0 = some e.depth := by
  obtain ⟨e, inside, named, address, depth⟩ :=
    Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping.exists_spineOccurrence_of_occurrenceAt? (fun _ => 0) s [] 0 p found
  exact ⟨e, inside, by simpa using address, named, depth⟩

theorem address_of_entry {s : RulePatternSite} {p : Pattern} {e : SpineOccurrence} (member : e ∈ entries s p) :
    e.occurrence.site = s ∧ occurrenceAt? p e.occurrence.path = some e.occurrence.name ∧
      occurrenceDepthAt? p e.occurrence.path 0 = some e.depth := by
  obtain ⟨site,path,where_,found⟩ := spineOccurrences_address _ _ [] 0 p e member
  change e.occurrence.path = path at where_
  rw [←where_] at found
  obtain ⟨z,inside,addr,_,height⟩ := entry_of_address (s := s) found
  obtain rfl := List.inj_on_of_nodup_map (spineOccurrences_nodup (fun _ => 0) s [] 0 p) inside member addr
  exact ⟨site,found,height⟩

#print axioms address_of_entry
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
