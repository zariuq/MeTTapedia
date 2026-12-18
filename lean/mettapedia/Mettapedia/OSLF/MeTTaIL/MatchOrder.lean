module

public import Mettapedia.OSLF.MeTTaIL.Match

/-!
# Key order of a successful pattern match

The chosen occurrences of a bag determine the values of an assignment.
The displayed order of its keys is fixed by the pattern alone, even for
nonlinear patterns and explicit remainders. This holds for every
equivalence test and every reading at the binding site.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.MatchOrder

open Syntax Match

abbrev Names := List String
abbrev keys (b : Bindings) := b.map Prod.fst

def merge : Names → Names → Names
  | xs,[] => xs
  | xs,y :: ys => merge (if y ∈ xs then xs else y :: xs) ys

theorem absent (x : String) (bs : Bindings) :
    bs.find? (·.1 == x) = none ↔ x ∉ keys bs := by
  constructor
  · intro missing mem
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    have ne := List.find?_eq_none.mp missing p hp
    simp [eq] at ne
  · intro missing
    apply List.find?_eq_none.mpr
    intro p hp eq
    exact missing (List.mem_map.mpr ⟨p,hp,beq_iff_eq.mp eq⟩)

theorem merged {test : Pattern → Pattern → Bool} {a b result : Bindings}
    (ok : mergeBindingsWith test a b = some result) :
    keys result = merge (keys a) (keys b) := by
  induction b generalizing a with
  | nil => cases ok;rfl
  | cons p ps ih =>
    obtain ⟨x,value⟩ := p
    simp only [mergeBindingsWith,List.foldlM_cons] at ok
    change keys result = merge (keys a) (x :: keys ps)
    rw [merge]
    cases found : a.find? (·.1 == x) with
    | none =>
      rw [found] at ok
      rw [ite_eq_right ((absent x a).mp found)]
      exact ih (a := (x,value)::a) ok
    | some prior =>
      have present : x ∈ keys a := by
        by_contra miss
        rw [(absent x a).mpr miss] at found
        contradiction
      rw [ite_eq_left present]
      obtain ⟨name,previous⟩ := prior
      by_cases good : test previous value = true
      · simp only [found,good,ite_true,Option.bind_eq_bind,Option.bind_some] at ok
        exact ih ok
      · simp [found,good] at ok

mutual
def pattern : Pattern → Names
  | .fvar x => [x]
  | .bvar _ => []
  | .lambda _ p | .multiLambda _ _ p => pattern p
  | .apply _ ps => fields ps []
  | .subst p t => merge (pattern p) (pattern t)
  | .collection k ps tail =>
    if k == .vec then merge (fields ps []) tail.toList else fields ps tail.toList
termination_by structural p => p

def fields : List Pattern → Names → Names
  | [],xs => xs
  | p :: ps,xs => merge (pattern p) (fields ps xs)
termination_by structural ps => ps
end

variable {test : Pattern → Pattern → Bool} {reader : OccurrenceReading}
    {a : List Nat} {d i : Nat} {p x : Pattern} {ps xs : List Pattern} {b : Bindings}

def Determined (test : Pattern → Pattern → Bool) (reader : OccurrenceReading) (p : Pattern) :=
  ∀ {a d x b}, b ∈ matchPatternReading test reader a d p x → keys b = pattern p

theorem slot {key : String} (ok : b ∈ readBinding reader key a d x) : keys b = [key] := by
  unfold readBinding at ok
  cases h : reader key a d x with
  | none => rw [h] at ok; contradiction
  | some value =>
    rw [h,Option.map_some,Option.toList_some,List.mem_singleton] at ok
    subst b
    rfl

theorem paired (parts : ∀ q ∈ ps, Determined test reader q)
    (ok : b ∈ matchArgsReading test reader a d i ps xs) : keys b = fields ps [] := by
  induction ps generalizing xs i b with
  | nil =>
    cases xs with
    | nil => obtain rfl := List.mem_singleton.mp ok; rfl
    | cons => contradiction
  | cons q qs ih =>
    cases xs with
    | nil => contradiction
    | cons t ts =>
      rw [matchArgsReading] at ok
      obtain ⟨one,selected,rest⟩ := List.mem_flatMap.mp ok
      obtain ⟨later,follows,joined⟩ := List.mem_filterMap.mp rest
      rw [merged joined,parts _ List.mem_cons_self selected,
        ih (fun _ m => parts _ (List.mem_cons_of_mem _ m)) follows]
      rfl

theorem unordered {k : CollType} {tail : Option String} (parts : ∀ q ∈ ps, Determined test reader q)
    (ok : b ∈ matchBagReading test reader a d i ps tail k xs) : keys b = fields ps tail.toList := by
  induction ps generalizing xs i b with
  | nil =>
    cases tail with
    | none =>
      cases xs with
      | nil => obtain rfl := List.mem_singleton.mp ok; rfl
      | cons => contradiction
    | some q =>
      exact slot (key := q) (x := .collection k xs none) (d := d)
        (a := a ++ [i]) (reader := reader) ok
  | cons q qs ih =>
    rw [matchBagReading] at ok
    obtain ⟨_,_,chosen⟩ := List.mem_flatMap.mp ok
    obtain ⟨one,selected,rest⟩ := List.mem_flatMap.mp chosen
    obtain ⟨later,follows,joined⟩ := List.mem_filterMap.mp rest
    rw [merged joined,parts _ List.mem_cons_self selected,
      ih (fun _ m => parts _ (List.mem_cons_of_mem _ m)) follows]
    rfl

theorem fixed (p : Pattern) (test : Pattern → Pattern → Bool) (reader : OccurrenceReading) :
    Determined test reader p := by
  induction p using Pattern.inductionOn with
  | hfvar x =>
    intro a d t bs ok
    exact slot (key := x) (x := t) (reader := reader) (a := a) (d := d) ok
  | hbvar i =>
    intro a d t bs ok
    cases t <;> simp only [matchPatternReading] at ok <;> try contradiction
    split at ok
    · obtain rfl := List.mem_singleton.mp ok; rfl
    · contradiction
  | hlambda _ _ ih =>
    intro a d t bs ok
    cases t <;> simp only [matchPatternReading] at ok <;> try contradiction
    exact ih ok
  | hmultiLambda _ _ _ ih =>
    intro a d t bs ok
    cases t <;> simp only [matchPatternReading] at ok <;> try contradiction
    split at ok
    · exact ih ok
    · contradiction
  | happly op ps ih =>
    intro a d t bs ok
    cases t <;> simp only [matchPatternReading] at ok <;> try contradiction
    split at ok
    · exact paired ih ok
    · contradiction
  | hsubst _ _ left right =>
    intro a d t bs ok
    cases t <;> simp only [matchPatternReading] at ok <;> try contradiction
    obtain ⟨one,selected,rest⟩ := List.mem_flatMap.mp ok
    obtain ⟨later,follows,joined⟩ := List.mem_filterMap.mp rest
    rw [merged joined,left selected,right follows]
    rfl
  | hcollection k ps tail ih =>
    intro a d t bs ok
    cases t <;> simp only [matchPatternReading] at ok <;> try contradiction
    split at ok
    · rw [pattern]
      split at ok
      · rename_i vector
        rw [ite_eq_left vector]
        cases tail with
        | none => exact paired ih ok
        | some x =>
          obtain ⟨one,selected,rest⟩ := List.mem_filterMap.mp ok
          obtain ⟨_,_,joined⟩ := Option.bind_eq_some_iff.mp rest
          rw [merged joined,paired ih selected]
          rfl
      · rename_i bag
        rw [ite_eq_right bag]
        exact unordered ih ok
    · contradiction

#print axioms fixed

end Mettapedia.OSLF.MeTTaIL.MatchOrder
