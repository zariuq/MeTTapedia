module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementReplies

/-!
# Replaying independently bound fields in the receiving order

A tuple match selects a reading of each field. With distinct names
in different fields the selected values can be merged in either
order. Matching a permutation uses the same permutation on patterns,
actual operands, and selected field readings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Replies

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Control.OperatorTemplates (Action term)

def image (f : Action) (bs : Bindings) : Bindings := bs.map (fun p => (p.1,term f p.2))

theorem keys (f : Action) (bs : Bindings) :
    (image f bs).map Prod.fst = bs.map Prod.fst := by simp [image,List.map_map,Function.comp_def]

theorem merge {a b : Bindings} (separate : ((a ++ b).map Prod.fst).Nodup) :
    ∃ c, mergeBindingsWith Frame.agrees a b = some c ∧ c.Perm (a ++ b) := by
  rw [List.map_append] at separate
  refine ⟨_,ParameterBindings.separate Frame.agrees _ _ separate,?_⟩
  exact ((List.reverse_perm b).append (.refl a)).trans List.perm_append_comm

theorem spine {a b c : Bindings} {left right : List String}
    (first : (a.map Prod.fst).Perm left) (last : (b.map Prod.fst).Perm right)
    (distinct : (left ++ right).Nodup) (ok : mergeBindingsWith Frame.agrees a b = some c) :
    c.Perm (a ++ b) ∧ (c.map Prod.fst).Perm (left ++ right) := by
  have named : ((a ++ b).map Prod.fst).Perm (left ++ right) := by
    rw [List.map_append];exact first.append last
  obtain ⟨w,seen,perm⟩ := merge (named.symm.nodup distinct)
  obtain rfl := Option.some.inj (ok.symm.trans seen)
  exact ⟨perm,(perm.map Prod.fst).trans named⟩

theorem combine {a b c d goal : Bindings}
    (first : c.Perm a) (last : d.Perm b) (separate : (goal.map Prod.fst).Nodup)
    (shape : (a ++ b).Perm goal) :
    ∃ current, mergeBindingsWith Frame.agrees c d = some current ∧ current.Perm goal := by
  have expected := (first.append last).trans shape
  obtain ⟨made,read,valid⟩ := merge ((expected.map Prod.fst).symm.nodup separate)
  exact ⟨made,read,valid.trans expected⟩

abbrev matchesAt (site : OccurrenceReading) (depth : Nat) (path : List Nat) (p x : Pattern) :=
  matchPatternReading Frame.agrees site path depth p x

abbrev fieldsAt (site : OccurrenceReading) (depth : Nat) (path : List Nat) (pos : Nat)
    (ps xs : List Pattern) :=
  matchArgsReading Frame.agrees site path depth pos ps xs

structure Field (site : OccurrenceReading) (d : Nat) where
  pattern : Pattern
  actual : Pattern
  expected : Bindings
  available : ∀ path, ∃ cs ∈ matchesAt site d path pattern actual, cs.Perm expected

variable {u v : OccurrenceReading} {d i : ℕ} {a : List Nat} {ps xs : List Pattern} {bs : Bindings}

theorem gather (rows : List (Field v d)) (path : List Nat) (pos : Nat)
    (distinct : ((rows.flatMap Field.expected).map Prod.fst).Nodup) :
    ∃ cs ∈ fieldsAt v d path pos (rows.map Field.pattern) (rows.map Field.actual),
      cs.Perm (rows.flatMap Field.expected) := by
  induction rows generalizing pos with
  | nil => exact ⟨[],List.mem_cons_self,.refl _⟩
  | cons p tail ih =>
    rw [List.flatMap_cons] at distinct ⊢
    obtain ⟨first,hfirst,left⟩ := p.available (path ++ [pos])
    have rest := distinct
    rw [List.map_append] at rest
    obtain ⟨last,hlast,right⟩ := ih (pos+1) (List.nodup_append.mp rest).2.1
    obtain ⟨made,joined,perm⟩ := combine left right distinct (.refl _)
    refine ⟨made,?_,perm⟩
    rw [List.map_cons,List.map_cons,fieldsAt,matchArgsReading]
    exact List.mem_flatMap.mpr ⟨first,hfirst,List.mem_filterMap.mpr ⟨last,hlast,joined⟩⟩

variable (f : Action)

def Sends (u v : OccurrenceReading) (d : Nat) (p : Pattern) :=
  p.freeFvarNames.Nodup → ∀ {path x bs}, bs ∈ matchesAt u d path p x →
    (bs.map Prod.fst).Perm p.freeFvarNames ∧
    ∀ dest, ∃ cs ∈ matchesAt v d dest (term f p) (term f x), cs.Perm (image f bs)

theorem splitFields (every : ∀ p ∈ ps, Sends f u v d p)
    (linear : (Pattern.freeFvarNamesList ps).Nodup) (hit : bs ∈ fieldsAt u d a i ps xs) :
    (bs.map Prod.fst).Perm (Pattern.freeFvarNamesList ps) ∧
    ∃ rows : List (Field v d), rows.map Field.pattern = ps.map (term f) ∧
      rows.map Field.actual = xs.map (term f) ∧ (rows.flatMap Field.expected).Perm (image f bs) := by
  induction ps generalizing xs bs i with
  | nil =>
    cases xs with
    | nil =>
      obtain rfl := List.mem_singleton.mp hit
      exact ⟨.refl _,[],rfl,rfl,.refl _⟩
    | cons => contradiction
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [fieldsAt,matchArgsReading] at hit
      rw [Pattern.freeFvarNamesList] at linear ⊢
      obtain ⟨lp,ls,_⟩ := List.nodup_append.mp linear
      obtain ⟨one,selected,after⟩ := List.mem_flatMap.mp hit
      obtain ⟨more,tail,ok⟩ := List.mem_filterMap.mp after
      obtain ⟨first,choice⟩ := every _ List.mem_cons_self lp selected
      obtain ⟨last,rows,left,right,expected⟩ :=
        ih (fun q mem => every q (List.mem_cons_of_mem _ mem)) ls tail
      obtain ⟨perm,order⟩ := spine first last linear ok
      refine ⟨order,⟨_,_,_,choice⟩ :: rows,?_,?_,?_⟩
      · simp only [List.map_cons,left]
      · simp only [List.map_cons,right]
      · rw [List.flatMap_cons]
        have whole : (image f one ++ image f more).Perm (image f bs) := by
          simpa only [image,List.map_append] using
            perm.symm.map (fun p => (p.1,term f p.2))
        exact ((List.Perm.refl _).append expected).trans whole

theorem fields (every : ∀ p ∈ ps, Sends f u v d p)
    (linear : (Pattern.freeFvarNamesList ps).Nodup)
    (hit : bs ∈ fieldsAt u d a i ps xs) (order : List Nat)
    (valid : order.Perm (List.range ps.length)) :
    (bs.map Prod.fst).Perm (Pattern.freeFvarNamesList ps) ∧
    ∀ dest j, ∃ cs ∈ fieldsAt v d dest j
      (reorder order (ps.map (term f))) (reorder order (xs.map (term f))),
      cs.Perm (image f bs) := by
  obtain ⟨source,rows,left,right,expected⟩ := splitFields f every linear hit
  refine ⟨source,fun dest j => ?_⟩
  have size := congrArg List.length left
  simp only [List.length_map] at size
  have arranged : (reorder order rows).Perm rows := reorder.perm (by rw [size]; exact valid)
  have grouped := (arranged.flatMap_right Field.expected).trans expected
  have unique : ((image f bs).map Prod.fst).Nodup := by rw [keys];exact source.symm.nodup linear
  obtain ⟨cs,found,record⟩ := gather _ dest j ((grouped.map Prod.fst).symm.nodup unique)
  rw [← reorder.map,← reorder.map,left,right] at found
  exact ⟨cs,found,record.trans grouped⟩

#print axioms fields
#print axioms combine

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Replies
