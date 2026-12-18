module

public import Mettapedia.OSLF.MeTTaIL.MatchOrder
public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# Key order at a scoped call

A request adds the names it first mentions, in occurrence order.
A table answer checks previously known arguments and introduces
the remaining ones field by field. A quantified premise introduces
a local parameter, then discards its local assignment on return.
These operations determine key order from the schema alone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.MatchOrder

open Syntax Match
open ReferenceStep

def offered (known : Names) : Pattern → Names
  | .fvar x => if x ∈ known then [] else [x]
  | p => pattern p

def answers : Names → List Pattern → Names
  | _,[] => []
  | known,x :: xs =>
    let first := offered known x
    merge first (answers (merge known first) xs)

def entering (known : Names) (s : Pattern) :=
  merge known (s.freeFvarNames.filter (fun x => x ∉ known)).eraseDups

def returning (known : Names) : Premise → Names
  | .relationQuery _ xs => merge known (answers known xs)
  | .congruence s t => merge (entering known s) (pattern t)
  | .scopedStep p => merge (entering known p.source) (pattern p.target)
  | .freshness _ | .forAll .. => known

def localNames (known : Names) (x : String) := x :: known.filter (· != x)

theorem local_keys (x : String) (p : Pattern) (bs : Bindings) :
    keys (bindParameter bs x p) = localNames (keys bs) x := by
  induction bs with
  | nil => rfl
  | cons q qs ih =>
    simp only [keys,bindParameter,localNames,List.map_cons,List.cons.injEq,true_and] at ih ⊢
    rw [List.filter_cons,List.filter_cons]
    split <;> simp only [List.map_cons,ih]

theorem lookup (bs : Bindings) (x : String) : bs.lookup x = none ↔ x ∉ keys bs := by
  rw [Bindings.lookup,Option.map_eq_none_iff,absent]

variable {bs cs out : Bindings} {p x : Pattern} {site : Frame} {i : Nat}

theorem received (h : cs ∈ site.receive bs i p x) : keys cs = offered (keys bs) p := by
  cases p with
  | fvar y =>
    rw [Frame.receive] at h
    rw [offered]
    cases hit : bs.lookup y with
    | none =>
      rw [hit] at h
      rw [ite_eq_right ((lookup bs y).mp hit)]
      exact fixed (.fvar y) (· == ·) (fun key path d => (site.backward i key path d).act)
        (a := []) (d := site.depth) (x := x) h
    | some before =>
      have present : y ∈ keys bs := by
        by_contra miss
        rw [(lookup bs y).mpr miss] at hit
        contradiction
      simp only [hit] at h
      rw [ite_eq_left present]
      split at h
      · obtain rfl := List.mem_singleton.mp h; rfl
      · contradiction
  | _ => exact fixed _ Frame.agrees (site.compareAt bs i) (a := []) (d := site.depth) (x := x) h

theorem answered {ps xs : List Pattern} (h : cs ∈ site.readFields bs i ps xs) :
    keys cs = answers (keys bs) ps := by
  induction ps generalizing bs cs i xs with
  | nil =>
    cases xs with
    | nil =>
      rw [Frame.readFields] at h
      obtain rfl := List.mem_singleton.mp h
      rfl
    | cons => simp [Frame.readFields] at h
  | cons p ps ih =>
    cases xs with
    | nil => simp [Frame.readFields] at h
    | cons x xs =>
      rw [Frame.readFields] at h
      obtain ⟨first,read,tail⟩ := List.mem_flatMap.mp h
      cases middle : mergeBindings bs first with
      | none => rw [middle] at tail;contradiction
      | some mid =>
        rw [middle] at tail
        obtain ⟨last,supply,done⟩ := List.mem_filterMap.mp tail
        rw [merged (test := (· == ·)) done,ih supply,merged (test := (· == ·)) middle,received read]
        rfl

theorem added {names : Names} (h : Inputs.additions names out = some bs) : keys bs = names := by
  induction names generalizing bs with
  | nil => cases h; rfl
  | cons name tail ih =>
    rw [Inputs.additions,List.mapM_cons] at h
    obtain ⟨_,selected,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,next,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp selected
    exact congrArg (name :: ·) (ih next)

theorem at_request (h : Inputs.schematic.enter? bs p out = some cs) :
    keys cs = entering (keys bs) p := by
  obtain ⟨_,read,mergedAt⟩ := Option.bind_eq_some_iff.mp h
  rw [merged (test := (· == ·)) mergedAt,added read,entering,Inputs.missing]
  have equal : (fun x => (bs.lookup x).isNone) = (fun x => decide (x ∉ keys bs)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [Option.isNone_iff_eq_none,decide_eq_true_eq,lookup]
  rw [equal]

theorem resolved {s t : Pattern} {p : Premise} (edge : stepEndpoints p = some (s,t))
    (h : Inputs.schematic.resolve? bs s cs out = some out) (w : keys cs = pattern t) :
    keys out = returning (keys bs) p := by
  obtain ⟨_,known,applied⟩ := Option.bind_eq_some_iff.mp h
  rw [merged (test := Frame.agrees) applied,at_request known,w]
  cases p <;> cases edge <;> rfl

theorem output {d : Nat} {entered : Option Bindings}
    (h : cs ∈ Inputs.schematic.outputs site d p x entered) : keys cs = pattern p := by
  simp only [Inputs.outputs] at h
  split at h
  · exact fixed _ _ _ h
  · split at h
    · contradiction
    · exact fixed _ _ _ h

theorem head {q : RewriteRule} (h : bs ∈ Inputs.schematic.matchLeft q x) :
    keys bs = pattern q.left := fixed _ _ _ h

#print axioms answered
#print axioms resolved
#print axioms output

end Mettapedia.OSLF.MeTTaIL.MatchOrder
