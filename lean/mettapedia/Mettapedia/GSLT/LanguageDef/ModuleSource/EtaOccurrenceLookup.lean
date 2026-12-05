import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses

/-! # Exact lookup of metavariable and collection-rest addresses -/
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding

/-- All addresses of an endpoint, including repeated uses of one name. -/
def entries (site : RulePatternSite) (p : Pattern) := spineOccurrences (fun _ => 0) site [] 0 p

private def reads (x : String) (path : List Nat) (base : List Nat) (d : Nat) (p : Pattern) (e : SpineOccurrence) :=
  e.occurrence.path = base ++ path ∧ e.occurrence.name = x ∧ occurrenceDepthAt? p path d = some e.depth

mutual
  private theorem covers (site : RulePatternSite) (p : Pattern) (path prefixPath : List Nat) (depth : Nat) (x : String)
      (found : occurrenceAt? p path = some x) :
      ∃ e ∈ spineOccurrences (fun _ => 0) site prefixPath depth p, reads x path prefixPath depth p e := by
    cases p with
    | bvar => cases path <;> cases found
    | fvar y =>
      cases path with
      | nil => obtain rfl := Option.some.inj found; exact ⟨_,List.mem_singleton_self _,by simp [reads,occurrenceDepthAt?]⟩
      | cons => cases found
    | apply h xs =>
      cases path with
      | nil => cases found
      | cons i path =>
        obtain ⟨v,at_,inner⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨e,inside,addr,name,d⟩ := coversArgs site xs i v at_ path prefixPath depth 0 x inner
        exact ⟨e,inside,by simpa using addr,name,by simpa [occurrenceDepthAt?,at_] using d⟩
    | lambda name body =>
      cases path with
      | nil => cases found
      | cons i rest =>
        cases i with
        | succ => cases found
        | zero =>
          obtain ⟨e,inside,addr,name,d⟩ := covers site body rest (prefixPath ++ [0]) (depth+1) x found
          exact ⟨e,inside,by simpa [List.append_assoc] using addr,name,d⟩
    | multiLambda arity ns body =>
      cases path with
      | nil => cases found
      | cons i rest =>
        cases i with
        | succ => cases found
        | zero =>
          obtain ⟨e,inside,addr,name,d⟩ := covers site body rest (prefixPath ++ [0]) (depth+arity) x found
          exact ⟨e,inside,by simpa [List.append_assoc] using addr,name,d⟩
    | subst body value =>
      cases path with
      | nil => cases found
      | cons i rest =>
        cases i with
        | zero =>
          obtain ⟨e,inside,addr,name,d⟩ := covers site body rest (prefixPath ++ [0]) (depth+1) x found
          exact ⟨e,List.mem_append_left _ inside,by simpa [List.append_assoc] using addr,name,d⟩
        | succ i =>
          cases i with
          | succ => cases found
          | zero =>
            obtain ⟨e,inside,addr,name,d⟩ := covers site value rest (prefixPath ++ [1]) depth x found
            exact ⟨e,List.mem_append_right _ inside,by simpa [List.append_assoc] using addr,name,d⟩
    | collection k xs tail =>
      cases path with
      | nil => cases found
      | cons i path =>
        by_cases within : i < xs.length
        · simp only [occurrenceAt?,within,↓reduceIte] at found
          obtain ⟨v,at_,inner⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨e,inside,addr,name,d⟩ := coversArgs site xs i v at_ path prefixPath depth 0 x inner
          exact ⟨e,List.mem_append_left _ inside,by simpa using addr,name,by simpa only [occurrenceDepthAt?,within,↓reduceIte,at_,Option.bind_some] using d⟩
        · simp only [occurrenceAt?,within,↓reduceIte] at found
          split at found
          · rename_i h
            obtain ⟨rfl,rfl⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] using h : i = xs.length ∧ path = [])
            subst tail
            refine ⟨⟨⟨x,site,prefixPath ++ [xs.length],_⟩,depth,some k⟩,List.mem_append_right _ (List.mem_singleton_self _),rfl,rfl,?_⟩
            simp [occurrenceDepthAt?]
          · cases found
  termination_by structural p
  private theorem coversArgs (site : RulePatternSite) (xs : List Pattern) (i : Nat) (v : Pattern) (at_ : xs[i]? = some v)
      (path prefixPath : List Nat) (depth start : Nat) (x : String) (found : occurrenceAt? v path = some x) :
      ∃ e ∈ spineOccurrencesList (fun _ => 0) site prefixPath depth start xs,
        e.occurrence.path = prefixPath ++ (start+i)::path ∧ e.occurrence.name = x ∧ occurrenceDepthAt? v path depth = some e.depth := by
    cases xs with
    | nil => cases at_
    | cons h t =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj at_
        obtain ⟨e,inside,addr,name,d⟩ := covers site h path (prefixPath ++ [start]) depth x found
        exact ⟨e,List.mem_append_left _ inside,by simpa [List.append_assoc] using addr,name,d⟩
      | succ i =>
        obtain ⟨e,inside,addr,name,d⟩ := coversArgs site t i v at_ path prefixPath depth (start+1) x found
        exact ⟨e,List.mem_append_right _ inside,by simpa [Nat.add_assoc,Nat.add_comm 1] using addr,name,d⟩
  termination_by structural xs
end

theorem entry_of_address {s : RulePatternSite} {p : Pattern} {path : List Nat} {x : String}
    (found : occurrenceAt? p path = some x) : ∃ e ∈ entries s p,
      e.occurrence.path = path ∧ e.occurrence.name = x ∧ occurrenceDepthAt? p path 0 = some e.depth := by
  simpa [entries,reads] using covers s p path [] 0 x found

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
