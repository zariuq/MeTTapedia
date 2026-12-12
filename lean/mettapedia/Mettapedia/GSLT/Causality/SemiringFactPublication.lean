module

public import Mettapedia.GSLT.Causality.SemiringFactLayers
public import Mettapedia.GSLT.Causality.SemiringFactPostings
public import Std.Data.HashMap.Lemmas

/-! # Publish one weighted round from the indexed rule batch
The old and fresh maps are distinct; a rule is priced while both still
denote its entry values. Only after the batch is formed may its outputs
be combined. No input-order, proof-order, or wall-time claim follows
from equality of these finite scalar maps. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Resident

variable {R K : Type} [DecidableEq R] [Hashable R]
abbrev Map (R K : Type) [BEq R] [Hashable R] := Std.HashMap R K

section Sums
variable [AddCommMonoid K]
def get (table : Map R K) (r : R) := table.getD r 0
def sumAt (r : R) (xs : List (R × K)) := (xs.map (fun x => if x.1=r then x.2 else 0)).sum

def addAll (m : Map R K) : List (R × K) → Map R K
  | [] => m
  | (r,w)::xs => addAll (m.insert r (get m r+w)) xs

theorem addition (m : Map R K) (xs : List (R × K)) (r : R) :
    get (addAll m xs) r=get m r+sumAt r xs := by
  induction xs generalizing m with
  | nil => simp [addAll,sumAt]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    rw [addAll,ih]
    by_cases eq : a=r <;> simp [get,Std.HashMap.getD_insert,sumAt,eq,add_assoc]

def bindings (m : Map R K) := m.keys.map (fun k => (k,get m k))
omit [Hashable R] in
private theorem point (r : R) (f : R → K) (ls : List R) (nd : ls.Nodup) :
    (ls.map (fun x => if x=r then f x else 0)).sum=if r∈ls then f r else 0 := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : a=r
    · subst a; simp [ih tail,out]
    · simp [eq,Ne.symm eq,ih tail]

theorem stored (m : Map R K) (r : R) : sumAt r (bindings m)=get m r := by
  simp only [bindings,sumAt,List.map_map,Function.comp_def,point r (get m) _ m.nodup_keys,Std.HashMap.mem_keys]
  split <;> rename_i mem
  · rfl
  · exact (Std.HashMap.getD_eq_fallback mem).symm

def merge (left right : Map R K) := addAll left (bindings right)
theorem merged (left right : Map R K) (r : R) : get (merge left right) r=get left r+get right r := by
  rw [merge,addition,stored]

end Sums

structure Cursor (R K : Type) [BEq R] [Hashable R] where
  old : Map R K
  delta : Map R K

variable [CommSemiring K] [DecidableEq K] (S : System R) (p : Proofs.Presentation S)

def readback (s : Cursor R K) : State R K := ⟨get s.old,get s.delta⟩
def active (s : Cursor R K) := s.delta.keys.filter (fun r => get s.delta r != 0)
theorem active_exact (s : Cursor R K) (r : R) : r ∈ active s ↔ get s.delta r ≠ 0 := by
  simp only [active,List.mem_filter,Std.HashMap.mem_keys,bne_iff_ne,and_iff_right_iff_imp]
  intro ne; by_contra absent; exact ne (Std.HashMap.getD_eq_fallback absent)

def output (batch : List (S.Entry × K)) :=
  batch.flatMap (fun x => (p.makes x.1).map (fun r => (r,x.2)))
omit [DecidableEq K] [Hashable R] in
private theorem copies (t : R) (ms : List R) (w : K) :
    (ms.map (fun r => if r=t then w else 0)).sum=(ms.count t : K)*w := by
  induction ms with
  | nil => simp
  | cons a rest ih =>
    by_cases eq : a=t
    · subst a; simp [ih,add_mul,add_comm]
    · simp [eq,ih]

omit [DecidableEq K] [Hashable R] in
theorem output_exact (batch : List (S.Entry × K)) (r : R) :
    sumAt r (output S p batch)=Postings.amount S batch r := by
  induction batch with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨e,w⟩ := x
    simp only [output,List.flatMap_cons,sumAt,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      Postings.amount,List.map_cons,List.sum_cons,← p.ports e,Multiset.coe_count] at ih ⊢
    rw [copies,ih]

variable {width : Nat}
structure Plan (S : System R) (width : Nat) where
  rules : Array S.Entry
  index : Postings.Index R
  hash : R → Fin width
def prepare (key : R → Fin width) (es : List S.Entry) : Plan S width :=
  ⟨es.toArray,Postings.prepare key p.args es,key⟩

def tick (plan : Plan S width) (weight : S.Entry → K) (s : Cursor R K) : Cursor R K :=
  let work := Postings.prices S p.toLayout plan.hash plan.index plan.rules weight (readback s) (active s)
  ⟨merge s.old s.delta,addAll ∅ (output S p work)⟩

theorem tick_exact (key : R → Fin width) (es : List S.Entry) (weight : S.Entry → K) (s : Cursor R K) :
    readback (tick S p (prepare S p key es) weight s)=advance S p.toLayout es weight (readback s) := by
  have covers (r : R) (out : r∉active s) : (readback s).fresh r=0 := by
    by_contra ne; exact out ((active_exact s r).mpr ne)
  apply State.ext
  · funext r; exact merged s.old s.delta r
  · funext r
    dsimp only [readback,tick,prepare,advance]
    rw [addition,output_exact]
    have empty : get (∅ : Map R K) r=0 := Std.HashMap.getD_empty
    rw [empty,zero_add]
    exact Postings.price_exact S p.toLayout key es weight (readback s) (active s) covers r

end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Resident

