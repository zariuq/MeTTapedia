module

public import Mettapedia.Languages.MeTTa.HE.RawBindingNarrowing
public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits

/-!
# Ordered queries of an HE space

Equations, type assignments, and subtype assignments all use the space's
own query. In the default indexed space it presents the ordered matches
after narrowing. An importing space reads its own offers first, then the
offers of each dependency, with one query and a threaded name supply.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.OrderedSpaceReads

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (Profile)

structure QueryTarget where
  term : Value
  output : String
  supply : Supply

structure Offer where
  position : Nat
  frame : Frame

abbrev VisitOrder := (frame : Frame) → (roots : List String) → RawBindingNarrowing.Order frame roots

def projectIndexed (choose : VisitOrder) (target : QueryTarget) (candidate : IndexedSpaceQuery.Candidate) : Offer :=
  ⟨candidate.1,RawBindingNarrowing.narrow (choose candidate.2 (atomVariables target.term.erase))⟩

def groundingReply (alphabet : IndexedSpaceQuery.Alphabet) (profile : Profile) (depth : Nat)
    (index : IndexedQueryTrie.Trie) (choose : VisitOrder) (target : QueryTarget) : Option (List Offer × Supply) :=
  (IndexedSpaceQuery.query alphabet profile depth index target.term target.supply).map fun (raw,after) =>
    (raw.map (projectIndexed choose target),after)

theorem groundingReply_exact (alphabet : IndexedSpaceQuery.Alphabet) (profile : Profile) (depth : Nat)
    (index : IndexedQueryTrie.Trie) (choose : VisitOrder) (target : QueryTarget) (word : List Offer) (after : Supply) :
    groundingReply alphabet profile depth index choose target = some (word,after) ↔
      ∃ raw, IndexedSpaceQuery.query alphabet profile depth index target.term target.supply = some (raw,after) ∧
        word = raw.map (projectIndexed choose target) := by
  constructor
  · intro published
    obtain ⟨⟨raw,reached⟩,indexed,equal⟩ := Option.map_eq_some_iff.mp published
    obtain ⟨same,rfl⟩ := Prod.mk.inj equal
    exact ⟨raw,indexed,same.symm⟩
  · rintro ⟨raw,indexed,rfl⟩
    simp [groundingReply,indexed]

theorem projected_index_occurrences (choose : VisitOrder) (target : QueryTarget) (raw : List IndexedSpaceQuery.Candidate) :
    (raw.map (projectIndexed choose target)).map Offer.position = raw.map Prod.fst := by
  simp only [List.map_map,Function.comp_def,projectIndexed]

/-- A space answers for the supplied annotated query, without a caller
merge. A suspended read has no reply word. -/
abbrev Reader := Profile → Nat → QueryTarget → Option (List Offer × Supply)

def editedReader (capabilities : IndexedSpaceEdits.Capabilities) (snapshot : IndexedSpaceEdits.Snapshot)
    (choose : VisitOrder) : Reader :=
  fun profile depth => groundingReply (capabilities.alphabet snapshot.directory) profile depth snapshot.trie choose

def readSources (profile : Profile) (depth : Nat) : List Reader → QueryTarget → Option (List Offer × Supply)
  | [],target => some ([],target.supply)
  | read :: rest,target => (read profile depth target).bind fun (word,reached) =>
      (readSources profile depth rest {target with supply := reached}).map fun (later,after) => (word ++ later,after)

def moduleReader (own : Reader) (dependencies : List Reader) : Reader :=
  fun profile depth => readSources profile depth (own :: dependencies)

theorem module_reads_own_then_dependencies (own : Reader) (dependencies : List Reader) (profile : Profile)
    (depth : Nat) (target : QueryTarget) (word : List Offer) (after : Supply) :
    moduleReader own dependencies profile depth target = some (word,after) ↔
      ∃ first reached remaining,
        own profile depth target = some (first,reached) ∧
        readSources profile depth dependencies {target with supply := reached} = some (remaining,after) ∧
        word = first ++ remaining := by
  constructor
  · intro done
    obtain ⟨⟨first,reached⟩,localRead,continued⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨⟨rest,endSupply⟩,importRead,equal⟩ := Option.map_eq_some_iff.mp continued
    obtain ⟨same,rfl⟩ := Prod.mk.inj equal
    exact ⟨first,reached,rest,localRead,importRead,same.symm⟩
  · rintro ⟨first,reached,rest,readOwn,readImports,rfl⟩
    simp [moduleReader,readSources,readOwn,readImports]

#print axioms groundingReply_exact
#print axioms projected_index_occurrences
#print axioms module_reads_own_then_dependencies

end Mettapedia.Languages.MeTTa.HE.OrderedSpaceReads
