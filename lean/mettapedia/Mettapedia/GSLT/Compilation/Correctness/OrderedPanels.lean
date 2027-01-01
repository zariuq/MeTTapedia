module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedRouteComposition

/-!
# Recovering the premise boundaries of a native observation

Each top-level premise has a width determined by its witness. A
quantifier includes one marker per member and the complete local
observation of each member. Recursive calls occupy one marker, since
their own observations are read separately. This permits replay of
selected premises while retaining all occurrences inside each group.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

mutual

def width : Witness → Nat
  | .forAll ws => groupWidth ws + 1
  | _ => 1

def groupWidth : List Witness → Nat
  | [] => 0
  | w :: ws => (width w + groupWidth ws) + 1
end

variable {v : View} {E F : RelationEnv} {L K : LanguageDef.Source} {a : Call}
    {s : Frame} {bs z : Bindings} {ps : List Premise} {ws : List Witness} {ms : List Mark}

mutual
theorem one_width : ∀ (w : Witness) {s : Frame} {bs z : Bindings} {p : Premise} {ms : List Mark},
    one v E L s bs p w = some (ms,z) → ms.length = width w
  | .base ..,_,_,_,_,_,h => by
    rw [one] at h
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    rfl
  | .premiseStep ..,_,_,_,_,_,h => by
    rw [one] at h
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    rfl
  | .rule ..,_,_,_,_,_,h => by cases h
  | .forAll ws,_,_,_,p,_,h => by
    cases p <;> try cases h
    obtain ⟨k,ts,ns,_,seen,rfl,_⟩ := (group_iff v E L).mp h
    rw [List.length_cons,width,members_width ws 0 seen]

theorem members_width : ∀ (ws : List Witness) (i : Nat) {s : Frame} {bs : Bindings}
    {x : String} {p : Premise} {ts : List Pattern} {ms : List Mark},
    members v E L s bs x p i ts ws = some ms → ms.length = groupWidth ws
  | [],_,_,_,_,_,ts,_,h => by
    cases ts <;> cases h
    rfl
  | w :: ws,i,_,_,_,_,ts,_,h => by
    cases ts with
    | nil => cases h
    | cons t ts =>
      simp only [members,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨⟨here,z⟩,hit,rest,found,rfl⟩ := h
      rw [List.length_cons,List.length_append,one_width w hit,members_width ws (i+1) found,
        groupWidth]
end

def cuts : List Witness → List Mark → List (List Mark)
  | [],_ => []
  | w :: ws,ms => ms.take (width w) :: cuts ws (ms.drop (width w))

theorem cuts_cons {w : Witness} {ns : List Mark} (h : ms.length = width w) :
    cuts (w :: ws) (ms ++ ns) = ms :: cuts ws ns := by
  rw [cuts,← h,List.take_left,List.drop_left]

theorem cuts_flatten (h : sequence v E L s bs ps ws = some (ms,z)) :
    (cuts ws ms).flatten = ms := by
  induction ps generalizing s bs ws ms with
  | nil =>
    cases ws <;> cases h
    rfl
  | cons p ps ih =>
    cases ws with
    | nil => cases h
    | cons w ws =>
      simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨first,m⟩,head,⟨rest,t⟩,tail,rfl,rfl⟩ := h
      rw [cuts_cons (one_width w head),List.flatten_cons,ih tail]

def pieces : Witness → List Mark → Nat × List (List Mark)
  | .rule i _ ws,ms => (i,cuts ws ms)
  | _,_ => (0,[])

def panels (v : View) (E : RelationEnv) (L : LanguageDef.Source) (c : Call) :=
  (read v E L c).map (pieces c.proof)

theorem read_flatten {i : Nat} {xs : List (List Mark)}
    (h : panels v E L a = some (i,xs)) : read v E L a = some xs.flatten := by
  obtain ⟨d,x,w,y⟩ := a
  obtain ⟨ms,hit,eq⟩ := Option.map_eq_some_iff.mp h
  rw [hit]
  cases w <;> try contradiction
  case rule j b ws =>
    cases eq
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨r,_,_,_,⟨_,_⟩,seen,_,_,rfl⟩ := hit
    exact congrArg some (cuts_flatten seen).symm

theorem calls_flatten (xs : List (List Mark)) :
    calls xs.flatten = xs.flatMap calls := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatten_cons,calls_append,ih,List.flatMap_cons]

theorem panel_mem {xs : List (List Mark)} {d : Call} :
    d ∈ calls xs.flatten ↔ ∃ (n : Nat), ∃ ms, xs[n]? = some ms ∧ d ∈ calls ms := by
  rw [calls_flatten,List.mem_flatMap]
  constructor
  · rintro ⟨ts,mem,call⟩
    obtain ⟨n,h⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨n,ts,h,call⟩
  · rintro ⟨n,ts,h,call⟩
    exact ⟨ts,List.mem_of_getElem? h,call⟩

#print axioms cuts_flatten
#print axioms read_flatten

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
