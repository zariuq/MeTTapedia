module

public import Mettapedia.GSLT.Compilation.Correctness.DependentListings
public import Mettapedia.GSLT.Compilation.Correctness.DependentChannelSources
public import Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction

/-!
# Reading a vertex of a dependent diagram

A vertex specifies its module, theory entry and endpoint profile.
The profile fixes the context, sort, hypotheses and observable
channels. The direct formation procedure and the enumerator feed
the same evidence checker. The second includes every well-formed
profile of every accepted parse.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public

open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open ModuleGrammar (Files Reader)

namespace Profile

variable {L : Language} {n : Nat} (p : Profile L n)

def certificates : Enumeration p.Evidence :=
  (Listing.receipts L.declarations).product (Listing.receipts p.required)

def present (rank : Nat) : Option (View n) :=
  match p.certificates.atRank rank with
  | none => none
  | some w => if checked : p.inspect w then some (p.view w checked) else none

def Data.choose (d : Data) (l : Language) (depth index : Nat) : Option (View depth) :=
  let (method,rank) := index.unpair
  if method = 0 then d.prepare l depth rank
  else (d.resolve l depth).bind fun q => q.present rank

theorem Data.choose_iff (d : Data) (l : Language) (A : View n) :
    (∃ index, d.choose l n index = some A) ↔ A.L = l ∧ d.reads A.L A.profile := by
  constructor
  · rintro ⟨index,h⟩
    unfold choose at h
    dsimp only at h
    split at h
    · exact d.prepared _ h
    · obtain ⟨q,hq,accepted⟩ := Option.bind_eq_some_iff.mp h
      unfold present at accepted
      split at accepted
      · contradiction
      · split at accepted
        · cases accepted; exact ⟨rfl,(d.resolve_iff _ _).mp hq⟩
        · contradiction
  · rintro ⟨rfl,h⟩
    obtain ⟨w,ok⟩ := A.profile.inspect_iff.mpr ⟨A.base.checked,A.checked⟩
    obtain ⟨rank,found⟩ := A.profile.certificates.reaches w
    have read := (d.resolve_iff _ _).mpr h
    exact ⟨Nat.pair 1 rank,by simp [choose,read,present,found,ok,view,View.L]⟩

end Profile

structure Vertex where
  input : Files String
  theory : Option String
  role : Profile.Data
  grammar : String := ModuleGrammar.Notation.source

namespace Vertex

variable (f : Vertex)

def alternatives (R : Reader) (mode depth : Nat) : List (Reader.Parse × Language) :=
  if mode = 0 then (R.packed f.input depth (load f.theory)).getD []
  else R.enumerate f.input (load f.theory) depth

theorem parsed_iff (R : Reader) (L : Language) :
    (∃ m h p, (p,L) ∈ f.alternatives R m h) ↔
      ∃ docs, R.Parses f.input docs ∧ Provides f.theory docs L := by
  rw [← source_iff]
  constructor
  · rintro ⟨m,h,p,inside⟩
    unfold alternatives at inside
    split at inside
    · cases seen : R.packed f.input h (load f.theory) with
      | none => rw [seen] at inside;contradiction
      | some batch =>
        rw [seen] at inside
        obtain ⟨k,atLevel⟩ := (R.enumerate_at _ _ _ _).mpr ((R.packed_at _ _ seen p L).mp inside)
        exact ⟨k,p,atLevel⟩
    · exact ⟨h,p,inside⟩
  · rintro ⟨h,p,mem⟩
    exact ⟨1,h,p,mem⟩

def vertex (n rank : Nat) : Option (View n) := do
  let fmt ← ModuleGrammar.Notation.readFormat f.grammar
  let (code,localRank) := rank.unpair
  let (depth,entry) := code.unpair
  let (method,index) := entry.unpair
  let item ← (f.alternatives fmt.parser method depth)[index]?
  f.role.choose item.2 n localRank

def direct (rounds fuel : Nat) (index : Nat := 0) :=
  Nat.pair (Nat.pair rounds (Nat.pair 0 index)) (Nat.pair 0 fuel)

theorem vertex_iff {n} (A : View n) :
    (∃ rank, f.vertex n rank = some A) ↔
      (∃ fmt docs, ModuleGrammar.Notation.readFormat f.grammar = some fmt ∧
        fmt.parser.Parses f.input docs ∧ Provides f.theory docs A.L) ∧
      f.role.reads A.L A.profile := by
  constructor
  · rintro ⟨rank,seen⟩
    unfold vertex at seen
    simp only [bind,Option.bind_eq_some_iff] at seen
    obtain ⟨fmt,selected,⟨p,L⟩,atSlot,ok⟩ := seen
    obtain ⟨eq,h⟩ := (f.role.choose_iff L A).mp ⟨_,ok⟩
    subst L
    obtain ⟨docs,parsed,valid⟩ := (f.parsed_iff fmt.parser A.L).mp
      ⟨_,_,p,List.mem_of_getElem? atSlot⟩
    exact ⟨⟨fmt,docs,selected,parsed,valid⟩,h⟩
  · rintro ⟨⟨fmt,docs,selected,parsed,valid⟩,h⟩
    obtain ⟨m,d,p,seen⟩ := (f.parsed_iff fmt.parser A.L).mpr ⟨docs,parsed,valid⟩
    obtain ⟨i,len,location⟩ := List.mem_iff_getElem.mp seen
    obtain ⟨r,received⟩ := (f.role.choose_iff A.L A).mpr ⟨rfl,h⟩
    exact ⟨Nat.pair (Nat.pair d (Nat.pair m i)) r,by
      simp [vertex,selected,len,location,received]⟩

#print axioms Profile.Data.choose_iff
#print axioms vertex_iff

end Vertex
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public
