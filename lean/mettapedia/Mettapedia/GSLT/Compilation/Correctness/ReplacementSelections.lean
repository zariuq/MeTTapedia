module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementTupleMatching
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementUnderGuards

/-!
# Collection selection after a permutation inside an operator

A change of the surrounding operator moves the occurrence of a
collection. Each choice of a particular member still selects the same
occurrence in the mapped collection. Its remainder is read at the
original capture depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Replies

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (Action term args)

variable {u v : OccurrenceReading} {d i : ℕ} {a : List Nat} {ps xs : List Pattern} {bs : Bindings}
  {f : Action}

theorem order_fixed (every : ∀ p ∈ ps, Sends f u v d p)
    (linear : (Pattern.freeFvarNamesList ps).Nodup) (hit : bs ∈ fieldsAt u d a i ps xs) :
    (bs.map Prod.fst).Perm (Pattern.freeFvarNamesList ps) ∧
    ∀ dest j, ∃ cs ∈ fieldsAt v d dest j (ps.map (term f)) (xs.map (term f)),
      cs.Perm (image f bs) := by
  obtain ⟨source,rows,left,right,expected⟩ := splitFields f every linear hit
  refine ⟨source,fun dest j => ?_⟩
  have unique : ((image f bs).map Prod.fst).Nodup := by rw [keys];exact source.symm.nodup linear
  obtain ⟨cs,found,record⟩ := gather _ dest j ((expected.map Prod.fst).symm.nodup unique)
  rw [left,right] at found
  exact ⟨cs,found,record.trans expected⟩

theorem joined {one rest both : Bindings} {left right : List String}
    (first : (one.map Prod.fst).Perm left) (last : (rest.map Prod.fst).Perm right)
    (linear : (left ++ right).Nodup) (ok : mergeBindingsWith Frame.agrees one rest = some both) :
    (both.map Prod.fst).Perm (left ++ right) ∧
    ∀ {a b : Bindings}, a.Perm (image f one) → b.Perm (image f rest) →
      ∃ c, mergeBindingsWith Frame.agrees a b = some c ∧ c.Perm (image f both) := by
  obtain ⟨aggregate,source⟩ := spine first last linear ok
  refine ⟨source,fun {a b} x y => combine x y ?_ ?_⟩
  · rw [keys];exact source.symm.nodup linear
  · simpa only [image,List.map_append] using aggregate.symm.map (fun p => (p.1,term f p.2))

def Commutes (f : Action) (u v : OccurrenceReading) :=
  ∀ x src dst d p q, u x src d p = some q → v x dst d (term f p) = some (term f q)

theorem capture {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
    {a b : Pattern} (same : Guarded.together a b) :
    Commutes r.action (Inputs.atBinding a) (Inputs.atBinding b) := by
  intro x src dst d p q hit
  simp only [Inputs.atBinding,same x] at hit ⊢
  rw [r.movement named,hit]
  rfl

variable (reads : Commutes f u v)

include reads

theorem single {x : String} {p : Pattern}
    (hit : bs ∈ readBinding u x a d p) :
    (bs.map Prod.fst).Perm [x] ∧
    ∀ dest, ∃ cs ∈ readBinding v x dest d (term f p),
      cs.Perm (image f bs) := by
  unfold readBinding at hit ⊢
  cases read : u x a d p with
  | none => rw [read] at hit;contradiction
  | some q =>
    rw [read,Option.map_some,Option.toList_some,List.mem_singleton] at hit
    subst bs
    refine ⟨.refl _,fun dest => ⟨_,?_,.refl _⟩⟩
    rw [reads _ _ dest _ _ _ read]
    exact List.mem_cons_self

abbrev bagAt (sites : OccurrenceReading) (k : CollType) (depth : ℕ) (path : List Nat)
    (n : ℕ) (ps : List Pattern) (tail : Option String) (xs : List Pattern) :=
  matchBagReading Frame.agrees sites path depth n ps tail k xs

theorem arbitrary {k : CollType} {tail : Option String}
    (every : ∀ p ∈ ps, Sends f u v d p)
    (linear : (Pattern.freeFvarNamesList ps ++ tail.toList).Nodup)
    (hit : bs ∈ bagAt u k d a i ps tail xs) :
    (bs.map Prod.fst).Perm (Pattern.freeFvarNamesList ps ++ tail.toList) ∧
    ∀ dest j, ∃ cs ∈ bagAt v k d dest j (ps.map (term f)) tail (xs.map (term f)),
      cs.Perm (image f bs) := by
  induction ps generalizing bs xs i with
  | nil =>
    cases tail with
    | none =>
      cases xs with
      | nil =>
        obtain rfl := List.mem_singleton.mp hit
        exact ⟨.refl _,fun _ _ => ⟨[],List.mem_cons_self,.refl _⟩⟩
      | cons => contradiction
    | some x =>
      obtain ⟨valid,carried⟩ := single reads (p := .collection k xs none)
        (a := a ++ [i]) (x := x) (d := d) hit
      refine ⟨valid,fun dest j => ?_⟩
      simpa only [term,args,List.map_nil,bagAt,matchBagReading] using carried (dest ++ [j])
  | cons p ps ih =>
    rw [Pattern.freeFvarNamesList,List.append_assoc] at linear ⊢
    obtain ⟨lp,ls,_⟩ := List.nodup_append.mp linear
    rw [bagAt,matchBagReading] at hit
    obtain ⟨⟨value,index⟩,taken,selected⟩ := List.mem_flatMap.mp hit
    obtain ⟨one,read,after⟩ := List.mem_flatMap.mp selected
    obtain ⟨rest,picked,merge⟩ := List.mem_filterMap.mp after
    obtain ⟨first,imageAt⟩ := every _ List.mem_cons_self lp read
    obtain ⟨last,supply⟩ :=
      ih (fun q mem => every q (List.mem_cons_of_mem _ mem)) ls picked
    obtain ⟨bound,combine⟩ := joined (f := f) first last linear merge
    refine ⟨bound,fun dest j => ?_⟩
    obtain ⟨x,hx,ax⟩ := imageAt (dest ++ [j])
    obtain ⟨y,hy,ay⟩ := supply dest (j+1)
    obtain ⟨z,hz,az⟩ := combine ax ay
    refine ⟨z,?_,az⟩
    simp only [bagAt,List.map_cons,matchBagReading,List.zipIdx_map,List.flatMap_map]
    refine List.mem_flatMap.mpr ⟨(value,index),taken,?_⟩
    simp only [Prod.map,id,List.eraseIdx_map]
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_filterMap.mpr ⟨y,hy,hz⟩⟩

#print axioms arbitrary

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Replies
