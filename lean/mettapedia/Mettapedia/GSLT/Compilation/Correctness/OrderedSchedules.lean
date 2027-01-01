module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedLayouts

/-!
# Proof transport with independent premise paths

A rule interpretation specifies which source premises each commitment
uses. A premise receives exactly the subsequence of commitments that
use its position. Coverage excludes silently dropped guards, including
an entire empty quantifier. Each recursive call has its own connected,
nonempty path, and every position is tested against the actual matcher,
assignment threading and reduct of the receiving declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

structure Schedule where
  term : Pattern → Pattern
  natural : Control.SyntaxAction term
  phases : List Layout

namespace Schedule

def slot (r : Schedule) (i n : Nat) : Schedule :=
  { r with phases := r.phases.filter fun d => d.keep i n }

def steps (r : Schedule) (c : Call) := r.phases.map fun d => d.send c

def Fits (r : Schedule) (c : Call) :=
  Connects (r.term c.start) (r.term c.finish) (r.steps c)

instance (r : Schedule) (c : Call) : Decidable (r.Fits c) := by
  unfold Fits
  infer_instance

inductive Sends (v : View) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) : Schedule → Call → Prop
  | node {r : Schedule} {c : Call} {i : Nat} {xs : List (List Mark)} :
      panels v E L c = some (i,xs) →
      (∀ d ∈ r.phases, panels v F K (d.send c) =
        some (d.image.plan.site i,d.deliver i xs)) →
      r.Fits c →
      (∀ (n : Nat) ms, xs[n]? = some ms → ∃ d ∈ r.phases, d.keep i n) →
      (∀ (n : Nat) ms, xs[n]? = some ms → ∀ a ∈ calls ms,
        Sends v E L F K (r.slot i n) a) →
      Sends v E L F K r c

variable {v : View} {E F : RelationEnv} {L K : LanguageDef.Source}
    {r : Schedule} {c a : Call} {i n : Nat} {d : Layout}
    {xs : List (List Mark)} {ms : List Mark}

theorem mem_slot :
    d ∈ (r.slot i n).phases ↔ d ∈ r.phases ∧ d.keep i n := List.mem_filter

namespace Sends

theorem fits (h : Sends v E L F K r c) : r.Fits c := by
  cases h with | node _ _ fit _ _ => exact fit

theorem sound (h : Sends v E L F K r c) :
    c.valid E L ∧ ∀ a ∈ r.steps c, a.valid F K := by
  induction h with
  | @node r c i xs seen sent _ _ _ ih =>
    constructor
    · refine (read_iff v E L c).mp ⟨_,read_flatten seen,?_⟩
      intro a mem
      obtain ⟨n,ms,atN,hit⟩ := panel_mem.mp mem
      exact (ih n ms atN a hit).1
    · intro a mem
      obtain ⟨d,part,rfl⟩ := List.mem_map.mp mem
      refine (read_iff v F K _).mp ⟨_,read_flatten (sent d part),?_⟩
      intro b hit
      obtain ⟨n,ms,atN,keep,a,origin,rfl⟩ := d.call_in.mp hit
      exact (ih n ms atN a origin).2 _ (List.mem_map_of_mem (mem_slot.mpr ⟨part,keep⟩))

theorem covered (h : Sends v E L F K r c) (seen : panels v E L c = some (i,xs))
    (atN : xs[n]? = some ms) : ∃ d ∈ r.phases, d.keep i n := by
  cases h with
  | node hit _ _ total _ =>
    cases Option.some.inj (hit.symm.trans seen)
    exact total n ms atN

theorem child (h : Sends v E L F K r c) (seen : panels v E L c = some (i,xs))
    (atN : xs[n]? = some ms) (mem : a ∈ calls ms) :
    Sends v E L F K (r.slot i n) a := by
  cases h with
  | node hit _ _ _ more =>
    cases Option.some.inj (hit.symm.trans seen)
    exact more n ms atN a mem

theorem issued (h : Sends v E L F K r c) (seen : panels v E L c = some (i,xs))
    (part : d ∈ r.phases) :
    panels v F K (d.send c) = some (d.image.plan.site i,d.deliver i xs) := by
  cases h with
  | node hit sent _ _ _ =>
    cases Option.some.inj (hit.symm.trans seen)
    exact sent d part

theorem occurrence (h : Sends v E L F K r c) (seen : panels v E L c = some (i,xs))
    (atN : xs[n]? = some ms) (part : d ∈ (r.slot i n).phases) :
    (panels v F K (d.send c)).bind (fun panel =>
      panel.2[Layout.rank (d.keep i) n]?) = some (ms.map d.mark) := by
  obtain ⟨used,keep⟩ := mem_slot.mp part
  rw [h.issued seen used,Option.bind_some]
  exact Layout.index _ _ atN keep

end Sends

def visit (v : View) (E : RelationEnv) (L : LanguageDef.Source) (F : RelationEnv) (K : LanguageDef.Source) :
    Nat → Schedule → Call → Bool
  | 0,_,_ => false
  | depth+1,r,c =>
    match panels v E L c with
    | none => false
    | some (i,xs) => decide (r.Fits c) &&
      r.phases.all (fun d => decide (panels v F K (d.send c) =
        some (d.image.plan.site i,d.deliver i xs))) &&
      xs.zipIdx.all (fun p => r.phases.any (fun d => d.keep i p.2)) &&
      xs.zipIdx.all (fun p => (calls p.1).all (visit v E L F K depth (r.slot i p.2)))

def accepts (v : View) (r : Schedule) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) (c : Call) : Bool :=
  visit v E L F K (height c.proof) r c

theorem verified {depth : Nat} (yes : visit v E L F K depth r c) : Sends v E L F K r c := by
  induction depth generalizing r c with
  | zero => contradiction
  | succ depth ih =>
    rw [visit] at yes
    split at yes
    · contradiction
    · rename_i i xs seen
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true] at yes
      refine .node seen yes.1.1.2 yes.1.1.1 (fun n ms atN => ?_) (fun n ms atN a mem => ih ?_)
      · exact yes.1.2 (ms,n) (List.mk_mem_zipIdx_iff_getElem?.mpr atN)
      · exact yes.2 (ms,n) (List.mk_mem_zipIdx_iff_getElem?.mpr atN) a mem

theorem accepts_iff : accepts v r E L F K c ↔ Sends v E L F K r c := by
  refine ⟨verified,?_⟩
  intro valid
  suffices ∀ depth ≥ height c.proof, visit v E L F K depth r c by exact this _ le_rfl
  induction valid with
  | @node r c i xs seen sent fits total _ ih =>
    intro depth enough
    cases depth with
    | zero =>
      obtain ⟨d,x,w,y⟩ := c
      cases w <;> contradiction
    | succ depth =>
      rw [visit,seen]
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true]
      refine ⟨⟨⟨fits,sent⟩,fun p hit => total _ _ (List.mem_zipIdx_iff_getElem?.mp hit)⟩,?_⟩
      intro p hit a mem
      have atN := List.mem_zipIdx_iff_getElem?.mp hit
      have bound := smaller (read_flatten seen) a (panel_mem.mpr ⟨_,_,atN,mem⟩)
      exact ih _ _ atN _ mem _ (Nat.le_of_lt_succ (lt_of_lt_of_le bound enough))

#print axioms Sends.sound
#print axioms Sends.occurrence
#print axioms accepts_iff

end Schedule
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
