module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenMemberEdits

/-! # When the known part determines a positive query
Queries observe canonical member values. A sequence keeps their order, a
bag their multiplicity, a set their presence. All statements compare an
actual supplied suffix with the explicit prefix, not an implementation's count of allocated nodes.
For a family of permitted suffixes the same tests must hold for each; an
unknown suffix may be left pending without disabling unrelated steps. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenCollectionQueries
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.CanonicalBags
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (sortLex_perm)

def matching (p : Pattern → Bool) (xs : List Pattern) := (xs.map canon).filter p
def collect (k : CollType) (p : Pattern → Bool) (xs : List Pattern) := arrange k (matching p xs)
def count (k : CollType) (p : Pattern → Bool) (xs : List Pattern) := (collect k p xs).length
def exists_ (p : Pattern → Bool) (xs : List Pattern) := !(matching p xs).isEmpty

theorem matching_append (p : Pattern → Bool) (xs tail : List Pattern) :
    matching p (xs++tail) = matching p xs ++ matching p tail := by simp [matching]

/-- Every new accepted occurrence matters in a sequence or bag. In a set
an accepted value already in the prefix contributes nothing new. -/
def addsNothing (k : CollType) (p : Pattern → Bool) (xs tail : List Pattern) : Bool :=
  match k with
  | .vec | .hashBag => (matching p tail).isEmpty
  | .hashSet => (matching p tail).all (fun t => decide (t ∈ matching p xs))

private theorem set_ok (l r : List Pattern) :
    Presents .hashSet (l++r) l ↔ ∀ v ∈ r, v ∈ l := by
  constructor
  · intro eq v mem; exact (eq v).mp (List.mem_append_right _ mem)
  · intro sub v; simp only [List.mem_append]; exact ⟨fun h => h.elim id (sub v),Or.inl⟩

theorem collect_exact (k : CollType) (p : Pattern → Bool) (xs tail : List Pattern) :
    collect k p (xs++tail) = collect k p xs ↔ addsNothing k p xs tail = true := by
  unfold collect; rw [matching_append]
  have eq (a b : List Pattern) : arrange k a = arrange k b ↔ Presents k a b :=
    ⟨presents_of_arrange_eq,arrange_eq_of_presents⟩
  rw [eq]; cases k with
  | vec => simp [Presents,addsNothing]
  | hashSet => simp [set_ok,addsNothing]
  | hashBag =>
    change (matching p xs ++ matching p tail).Perm (matching p xs) ↔ (matching p tail).isEmpty = true
    constructor
    · intro perm; have h := perm.length_eq; simpa using h
    · intro h; rw [List.isEmpty_iff.mp h,List.append_nil]

private theorem elems (k : CollType) (xs : List Pattern) (v : Pattern) : v ∈ arrange k xs ↔ v ∈ xs := arrange_mem ..
private theorem setCount (l r : List Pattern) :
    (arrange .hashSet (l++r)).length = (arrange .hashSet l).length → ∀ v ∈ r, v ∈ l := by
  intro size
  let src := arrange .hashSet l
  let dst := arrange .hashSet (l++r)
  have noS : src.Nodup := List.nodup_dedup _
  have noD : dst.Nodup := List.nodup_dedup _
  have included : src.toFinset ⊆ dst.toFinset := by
    intro x h; exact List.mem_toFinset.mpr ((elems ..).mpr (List.mem_append_left _ ((elems ..).mp (List.mem_toFinset.mp h))))
  have setEq : src.toFinset = dst.toFinset := Finset.eq_of_subset_of_card_le included (by
    simp only [List.toFinset_card_of_nodup noS,List.toFinset_card_of_nodup noD]; exact size.le)
  intro x mem
  have found : x ∈ dst.toFinset := List.mem_toFinset.mpr ((elems ..).mpr (List.mem_append_right _ mem))
  exact (elems ..).mp (List.mem_toFinset.mp (setEq ▸ found))

/-- For *addition of a suffix* the count cannot stay equal while silently
exchanging the identities of matched values. This would not hold for
arbitrary edits. -/
theorem count_exact (k : CollType) (p : Pattern → Bool) (xs tail : List Pattern) :
    count k p (xs++tail) = count k p xs ↔ addsNothing k p xs tail = true := by
  constructor
  · intro total; unfold count collect at total; rw [matching_append] at total
    cases k with
    | vec => simpa [arrange,addsNothing] using total
    | hashBag =>
      have l := (sortLex_perm (matching p xs++matching p tail)).length_eq
      have r := (sortLex_perm (matching p xs)).length_eq
      change (Mettapedia.OSLF.MeTTaIL.PatternLexOrder.sortLex _).length = (Mettapedia.OSLF.MeTTaIL.PatternLexOrder.sortLex _).length at total
      rw [l,r] at total; simpa [addsNothing] using total
    | hashSet => simpa [addsNothing] using setCount _ _ total
  · exact fun safe => congrArg List.length ((collect_exact ..).mpr safe)

theorem exists_exact (p : Pattern → Bool) (xs tail : List Pattern) :
    exists_ p (xs++tail) = exists_ p xs ↔ exists_ p xs = true ∨ exists_ p tail = false := by
  unfold exists_; rw [matching_append]
  cases matching p xs <;> cases matching p tail <;> simp

theorem all_completions (possible : List Pattern → Prop) (k : CollType) (p : Pattern → Bool) (xs : List Pattern) :
    (∀ tail, possible tail → collect k p (xs++tail) = collect k p xs) ↔
      ∀ tail, possible tail → addsNothing k p xs tail = true :=
  forall_congr' (fun tail => imp_congr_right (fun _ => collect_exact k p xs tail))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenCollectionQueries
