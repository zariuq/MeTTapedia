module

public import Mettapedia.GSLT.Causality.SemiringFactDeltas
public import Mettapedia.Util.ListBuckets
public import Std.Data.HashSet.Lemmas
public import Mathlib.Data.List.Perm.Basic

/-! # Follow changed premise keys to numbered rule occurrences
A posting lookup qualifies the full key even on a hash collision. Union
several lookups by *rule ordinal*, not by rule value or by proof identity.
The selected rule's full premise list still enters its product. No input
facts or rule weights are retained by a read-key posting. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Postings
open Mettapedia.Util.ListBuckets (build build_eq)
variable {R E K : Type} [DecidableEq R] {width : Nat}

def edges (reads : E → List R) (rules : List E) :=
  rules.zipIdx.flatMap (fun (e,i) => (reads e).eraseDups.map (fun r => (r,i)))
abbrev Index (R : Type) := Array (List (R × Nat))
def prepare (key : R → Fin width) (reads : E → List R) (rules : List E) : Index R :=
  build (fun x : R × Nat => (key x.1).val) width (edges reads rules)
def inspect (key : R → Fin width) (table : Index R) (r : R) := (table[(key r).val]?).getD []
def read (key : R → Fin width) (table : Index R) (r : R) :=
  (inspect key table r).filterMap (fun (a,i) => if a=r then some i else none)
def visits (key : R → Fin width) (table : Index R) (changes : List R) : List Nat :=
  (Std.HashSet.ofList (changes.flatMap (read key table))).toList

theorem read_exact (key : R → Fin width) (reads : E → List R) (rules : List E) (r : R) (i : Nat) :
    i ∈ read key (prepare key reads rules) r ↔ ∃ e, rules[i]?=some e ∧ r ∈ reads e := by
  simp only [read,inspect,prepare,build_eq,Array.getElem?_ofFn,(key r).isLt,dite_true,Option.getD_some,
    List.mem_filterMap,List.mem_filter,edges,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨a,j⟩,⟨⟨⟨e,k⟩,slot,q,m,eq⟩,_⟩,kept⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    by_cases same : q=r
    · subst q; obtain rfl : k=i := by simpa using kept
      exact ⟨_,List.mem_zipIdx_iff_getElem?.mp slot,by simpa using m⟩
    · simp [same] at kept
  · rintro ⟨e,found,mem⟩
    exact ⟨(r,i),⟨⟨(e,i),List.mem_zipIdx_iff_getElem?.mpr found,r,by simpa using mem,rfl⟩,by simp⟩,by simp⟩

def touched (reads : E → List R) (changes : List R) (e : E) :=
  (reads e).any (fun r => changes.contains r)

theorem visits_exact (key : R → Fin width) (reads : E → List R) (rules : List E) (changes : List R) :
    (visits key (prepare key reads rules) changes).Perm
      ((List.range rules.length).filter (fun i => rules[i]?.any (touched reads changes))) := by
  apply (List.perm_ext_iff_of_nodup _ ((List.nodup_range).filter _)).mpr
  · intro i
    simp only [visits,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,
      read_exact,List.mem_filter,List.mem_range]
    cases h : rules[i]? with
    | none => simp
    | some e =>
      have lt := (List.getElem?_eq_some_iff.mp h).1
      simp only [Option.some.injEq,exists_eq_left',lt,true_and,Option.any_some,touched,List.any_eq_true,List.contains_iff_mem]
      constructor <;> rintro ⟨a,x,y⟩ <;> exact ⟨a,y,x⟩
  · unfold visits
    simpa only [List.nodup_iff_pairwise_ne,beq_eq_false_iff_ne] using
      (Std.HashSet.ofList (changes.flatMap (read key (prepare key reads rules)))).distinct_toList

private theorem all_amounts {V A : Type} [AddCommMonoid A] (xs : List V) (w : V → A) :
    ((List.range xs.length).map (fun i => (xs[i]?.map w).getD 0)).sum=(xs.map w).sum := by
  apply congrArg List.sum
  rw [List.range_eq_range',← List.zipIdx_map_snd 0 xs,List.map_map]
  calc
    _ = xs.zipIdx.map (fun x => w x.1) := List.map_congr_left (fun x mem => by
      change ((xs[x.2]?).map w).getD 0=w x.1; simp [List.mem_zipIdx_iff_getElem?.mp mem])
    _ = xs.map w := by simpa only [List.map_map,Function.comp_def] using congrArg (List.map w) (List.zipIdx_map_fst 0 xs)

private theorem omit_zero {A : Type} [AddCommMonoid A] (xs : List Nat) (keep : Nat → Bool) (v : Nat → A)
    (cold : ∀ i ∈ xs, keep i=false → v i=0) :
    ((xs.filter keep).map v).sum=(xs.map v).sum := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    have tail := ih (fun j m => cold j (List.mem_cons_of_mem _ m))
    cases h : keep i <;> simp [h,tail,cold i (List.mem_cons_self ..)]

variable [CommSemiring K] (S : System R) (layout : Layout S)

def prices (key : R → Fin width) (table : Index R) (rules : Array S.Entry) (weight : S.Entry → K)
    (s : State R K) (changes : List R) :=
  (visits key table changes).filterMap (fun i => (rules[i]?).map
    (fun e => (e,contribution S layout weight s.before s.fresh e)))

def amount (xs : List (S.Entry × K)) (r : R) :=
  (xs.map (fun (e,c) => ((S.produce e.2).count r : K)*c)).sum

theorem price_exact (key : R → Fin width) (rules : List S.Entry) (weight : S.Entry → K)
    (s : State R K) (changes : List R) (covers : ∀ r, r ∉ changes → s.fresh r=0) (r : R) :
    amount S (prices S layout key (prepare key layout.args rules) rules.toArray weight s changes) r =
      increment S layout rules weight s.before s.fresh r := by
  let f := fun (e : S.Entry) => ((S.produce e.2).count r : K)*contribution S layout weight s.before s.fresh e
  let at_ := fun (i : Nat) => (rules[i]?.map f).getD 0
  let keep := fun (i : Nat) => rules[i]?.any (touched layout.args changes)
  let ids := visits key (prepare key layout.args rules) changes
  have asList (is_ : List Nat) :
      amount S (is_.filterMap (fun i => rules[i]?.map (fun e => (e,contribution S layout weight s.before s.fresh e)))) r =
        (is_.map at_).sum := by
    induction is_ with
    | nil => rfl
    | cons i rest ih =>
      cases h : rules[i]? with
      | none => simpa [amount,at_,h] using ih
      | some e => simpa [amount,at_,h,f] using congrArg (f e + ·) ih
  change amount S (ids.filterMap _) r=_
  simp only [List.getElem?_toArray]
  rw [asList]
  apply (((visits_exact key layout.args rules changes).map at_).sum_eq).trans
  apply (omit_zero (List.range rules.length) keep at_ ?_).trans (all_amounts rules f)
  intro i _ off
  cases h : rules[i]? with
  | none => simp [at_,h]
  | some e =>
    have quiet : ∀ x ∈ layout.args e, s.fresh x=0 := by
      intro x mem; apply covers; intro present
      have on_ : touched layout.args changes e=true := List.any_eq_true.mpr ⟨x,mem,List.contains_iff_mem.mpr present⟩
      simp [keep,h,on_] at off
    simp [at_,h,f,contribution,cold _ _ _ quiet]

end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Postings

