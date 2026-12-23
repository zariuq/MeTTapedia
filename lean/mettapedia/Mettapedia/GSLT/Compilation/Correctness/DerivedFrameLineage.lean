module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameOrigin

/-!
# Counting copies by their actual ancestors

The inverse image of a selected source position is a finite list
without duplicates. Under composition the two possible lists of
descendants agree up to permutation, including deletion and copying.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Origin

open SyntaxAction.Occurrences (From slot live lives mem_live read_iff)

abbrev Position := SyntaxAction.Occurrences.Address

/-- All descendants of one parameter occurrence. Earlier copies with
the same ambient index are not interchangeable. -/
def children (term : Pattern → Pattern) (t : Pattern) (p : Position) : List Position :=
  (live (term t)).filter fun q => SyntaxAction.Occurrences.read term t q == some p

variable {term next : Pattern → Pattern}

theorem seen (law : SyntaxAction term) (t : Pattern) (p q : Position) :
    q ∈ children term t p ↔ From term t p q := by
  rw [children,List.mem_filter,beq_iff_eq,read_iff law]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,_,hit⟩ := lives law h
  exact (mem_live ..).mpr (Option.isSome_iff_exists.mpr ⟨i,hit⟩)

theorem no_duplicate (term : Pattern → Pattern) (t : Pattern) (p : Position) :
    (children term t p).Nodup := (List.nodup_dedup _).filter _

theorem single_parent (law : SyntaxAction term) {t : Pattern} {p q r : Position}
    (l : r ∈ children term t p) (h : r ∈ children term t q) : p = q :=
  SyntaxAction.Occurrences.unique ((seen law ..).mp l) ((seen law ..).mp h)

/-- Composition holds on occurrences. The two enumerations need not
visit the children in the same order. -/
theorem follow (law : SyntaxAction term) (more : SyntaxAction next) (t : Pattern)
    (p z : Position) :
    z ∈ children (next ∘ term) t p ↔
      ∃ q ∈ children term t p, z ∈ children next (term t) q := by
  simp only [seen (law.comp more),seen law,seen more,SyntaxAction.Occurrences.composite law more]

theorem reorder (law : SyntaxAction term) (more : SyntaxAction next) (t : Pattern)
    (p : Position) :
    (children (next ∘ term) t p).Perm
      ((children term t p).flatMap (children next (term t))) := by
  have unique : ((children term t p).flatMap (children next (term t))).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => no_duplicate ..,(no_duplicate term t p).imp ?_⟩
    intro x y ne z u v
    exact ne (single_parent more u v)
  exact (List.perm_ext_iff_of_nodup (no_duplicate ..) unique).mpr (fun z => (follow law more t p z).trans
    List.mem_flatMap.symm)

def copies (term : Pattern → Pattern) (ss : Context A) :=
  children term (shape ss) (address ss)

theorem tracks (law : SyntaxAction term) {ss : Context A} {e : Event}
    (active : accepts ss e) {q : Position} (sent : q ∈ copies term ss) :
    slot q (term (shape ss)) = some 0 := by
  obtain ⟨i,original,target⟩ := lives law ((seen law ..).mp sent)
  have zero : slot (address ss) (shape ss) = some 0 := by
    have yes := hole ss e active 0
    rw [Nat.zero_add] at yes
    exact yes
  exact target.trans (original.symm.trans zero)

theorem identity {ss : Context A} {e : Event} (active : accepts ss e) :
    copies id ss = [address ss] := by
  have orig := hole ss e active 0
  rw [Nat.zero_add] at orig
  have hit : (slot (address ss) (shape ss)).isSome :=
    Option.isSome_iff_exists.mpr ⟨_,orig⟩
  have same : (copies id ss).Perm [address ss] := by
    refine (List.perm_ext_iff_of_nodup (no_duplicate ..) (List.nodup_singleton _)).mpr ?_
    intro z
    erw [seen SyntaxAction.identity,SyntaxAction.Occurrences.identity,List.mem_singleton]
    exact ⟨fun h => h.1.symm,by rintro rfl;exact ⟨rfl,hit⟩⟩
  exact List.perm_singleton.mp same

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
