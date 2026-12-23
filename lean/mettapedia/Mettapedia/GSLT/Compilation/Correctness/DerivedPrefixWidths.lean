module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixMaximum

/-!
# A compact identifier for a segmentation

For fixed checked input and output words the list of lengths determines
the whole row sequence. The enumeration visits each such identifier
once. This makes the binomial count a count of distinct origins.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Count

def widths (rs : List (Row f)) : List ℕ := rs.map fun r => (word r.output.val).length

theorem recover_cuts (rs ts : List (Row f))
    (input : source rs = source ts) (output : target rs = target ts)
    (same : widths rs = widths ts) : rs = ts := by
  induction rs generalizing ts with
  | nil => cases ts <;> simp_all [source]
  | cons r rs ih =>
    cases ts with
    | nil => simp [source] at input
    | cons t ts =>
      obtain ⟨eq,smaller⟩ := List.cons.inj input
      obtain ⟨len,tail⟩ := List.cons.inj same
      rcases r with ⟨e,b⟩
      rcases t with ⟨d,c⟩
      have events : e = d := Subtype.ext eq
      subst d
      change word b.val ++ target rs = word c.val ++ target ts at output
      change (word b.val).length = (word c.val).length at len
      have left := congrArg (List.take (word b.val).length) output
      rw [List.take_left,len,List.take_left] at left
      have blocks : b = c := Subtype.ext (Live.injective _ _ left)
      subst c
      have right := List.append_cancel_left output
      exact congrArg (_ :: ·) (ih _ smaller right tail)

variable (f : State A → State B) (e : Firing A) (xs : List (Firing A)) (ys : List (Firing B))

theorem first_width (i : ℕ) (bound : i < ys.length + 1) {rs : List (Row f)}
    (present : rs ∈ sectionAt f e xs ys i) :
    (widths rs).head? = some i := by
  obtain ⟨b,h,m⟩ := List.mem_flatMap.mp present
  obtain ⟨rs,_,rfl⟩ := List.mem_map.mp m
  have written := (block_iff ..).mp (Option.mem_toList.mp h)
  change some (word b.val).length = some i
  rw [written,List.length_map,List.length_take,min_eq_left (by omega)]

theorem distinct : ((choices f xs ys).map widths).Nodup := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [choices]
  | cons e xs ih =>
    rw [choices]
    change (((List.range (ys.length+1)).flatMap (sectionAt f e xs ys)).map widths).Nodup
    rw [List.map_flatMap,List.nodup_flatMap]
    constructor
    · intro i _
      unfold sectionAt
      cases h : blockAt (f e.val.start) (f e.val.finish) (ys.take i) with
      | none => simp
      | some b =>
        have d := (ih (ys.drop i)).map (show Function.Injective (List.cons (word b.val).length) from fun _ _ h => (List.cons.inj h).2)
        simpa [List.map_map,Function.comp_def,widths] using d
    · apply List.Pairwise.imp_of_mem _ (List.nodup_range : (List.range (ys.length+1)).Pairwise (· ≠ ·))
      intro i j mi mj ne rs hi hj
      obtain ⟨a,ok,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,good,eq⟩ := List.mem_map.mp hj
      have hw := first_width f e xs ys j (List.mem_range.mp mj) good
      rw [eq,first_width f e xs ys i (List.mem_range.mp mi) ok] at hw
      exact ne (Option.some.inj hw)

theorem plans_distinct (p : History A) (q : History B) :
    ((plans f p q).map widths).Nodup := by
  rw [plans]
  split
  · exact distinct _ _ _
  · simp

end Count

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
