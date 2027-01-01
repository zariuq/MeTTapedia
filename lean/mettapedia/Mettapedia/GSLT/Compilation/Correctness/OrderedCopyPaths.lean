module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyMaps

/-!
# Independent paths with shared copies inside one phase

Each phase that uses a source position contributes exactly one
commitment to that child's path. Its local copies are distinct
premise occurrences of that commitment. Equal siblings use their
own paths and cannot fill an uncovered source position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

structure Interpretation where
  term : Pattern → Pattern
  natural : Control.SyntaxAction term
  phases : List Phase

namespace Interpretation

def slot (r : Interpretation) (i n : Nat) : Interpretation :=
  {r with phases := r.phases.filter fun d => 0 < d.copies i n}

def steps (r : Interpretation) (c : Call) := r.phases.map fun d => d.send c

def Fits (r : Interpretation) (c : Call) :=
  Connects (r.term c.start) (r.term c.finish) (r.steps c)

instance (r : Interpretation) (c : Call) : Decidable (r.Fits c) := by
  unfold Fits
  infer_instance

def Covered (r : Interpretation) (i : Nat) (xs : List (List Mark)) : Prop :=
  ∀ (n : Nat) ms, xs[n]? = some ms → ∃ d ∈ r.phases, 0 < d.copies i n

inductive Aligned (v : View) (E : RelationEnv) (L : LanguageDef.Source) : Interpretation → Call → Prop
  | node {r : Interpretation} {c : Call} {i : Nat} {xs : List (List Mark)} :
      panels v E L c = some (i,xs) → r.Fits c → r.Covered i xs →
      (∀ (n : Nat) ms, xs[n]? = some ms → ∀ a ∈ calls ms,
        Aligned v E L (r.slot i n) a) → Aligned v E L r c

def Sends (v : View) (r : Interpretation) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) (c : Call) : Prop :=
  Aligned v E L r c ∧ ∀ d ∈ r.phases, Maps v d E L F K c

variable {v : View} {E F : RelationEnv} {L K : LanguageDef.Source}
    {r : Interpretation} {c a : Call} {i n : Nat} {d : Phase}
    {xs : List (List Mark)} {ms : List Mark}

theorem mem_slot :
    d ∈ (r.slot i n).phases ↔ d ∈ r.phases ∧ 0 < d.copies i n := by
  simp [slot]

theorem Aligned.source (h : Aligned v E L r c) : c.valid E L := by
  induction h with
  | node seen _ _ _ ih =>
    refine (read_iff v E L _).mp ⟨_,read_flatten seen,?_⟩
    intro a mem
    obtain ⟨n,ms,atN,hit⟩ := panel_mem.mp mem
    exact ih n ms atN a hit

namespace Sends

theorem fits (h : Sends v r E L F K c) : r.Fits c := by
  cases h.1 with | node _ fit _ _ => exact fit

theorem sound (h : Sends v r E L F K c) : ∀ a ∈ r.steps c, a.valid F K := by
  intro a mem
  obtain ⟨d,part,rfl⟩ := List.mem_map.mp mem
  exact (h.2 d part).sound h.1.source

theorem child (h : Sends v r E L F K c) (seen : panels v E L c = some (i,xs))
    (atN : xs[n]? = some ms) (mem : a ∈ calls ms) :
    Sends v (r.slot i n) E L F K a := by
  constructor
  · cases h.1 with
    | node hit _ _ children =>
      cases Option.some.inj (hit.symm.trans seen)
      exact children n ms atN a mem
  · intro d part
    obtain ⟨earlier,yes⟩ := mem_slot.mp part
    exact (h.2 _ earlier).child seen atN yes mem

theorem node (seen : panels v E L c = some (i,xs))
    (each : ∀ d ∈ r.phases, panels v F K (d.send c) =
      some (d.image.plan.site i,d.deliver i xs))
    (fit : r.Fits c) (total : r.Covered i xs)
    (more : ∀ (n : Nat) ms, xs[n]? = some ms → ∀ a ∈ calls ms,
      Sends v (r.slot i n) E L F K a) : Sends v r E L F K c := by
  refine ⟨.node seen fit total (fun _ _ h _ m => (more _ _ h _ m).1),?_⟩
  intro d part
  exact .node seen (each _ part) (fun _ _ atN yes _ h =>
    (more _ _ atN _ h).2 d (mem_slot.mpr ⟨part,yes⟩))

end Sends

def visit (v : View) (E : RelationEnv) (L : LanguageDef.Source) (F : RelationEnv) (K : LanguageDef.Source) :
    Nat → Interpretation → Call → Bool
  | 0,_,_ => false
  | depth+1,r,c =>
    match panels v E L c with
    | none => false
    | some (i,xs) => decide (r.Fits c) &&
      r.phases.all (fun d => decide (panels v F K (d.send c) =
        some (d.image.plan.site i,d.deliver i xs))) &&
      xs.zipIdx.all (fun p => r.phases.any (fun d => 0 < d.copies i p.2)) &&
      xs.zipIdx.all (fun p => (calls p.1).all (visit v E L F K depth (r.slot i p.2)))

def accepts (v : View) (r : Interpretation) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) (c : Call) : Bool :=
  visit v E L F K (height c.proof) r c

theorem verified {depth : Nat} (yes : visit v E L F K depth r c) : Sends v r E L F K c := by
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

theorem accepts_iff : accepts v r E L F K c ↔ Sends v r E L F K c := by
  refine ⟨verified,?_⟩
  rintro ⟨valid,images⟩
  suffices ∀ depth ≥ height c.proof, visit v E L F K depth r c by exact this _ le_rfl
  induction valid with
  | @node r c i xs seen fit total _ ih =>
    intro depth enough
    cases depth with
    | zero =>
      obtain ⟨d,x,w,y⟩ := c
      cases w <;> contradiction
    | succ depth =>
      rw [visit,seen]
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true]
      refine ⟨⟨⟨fit,fun _ m => (images _ m).received seen⟩,
        fun p hit => total _ _ (List.mem_zipIdx_iff_getElem?.mp hit)⟩,?_⟩
      intro p hit a mem
      have atN := List.mem_zipIdx_iff_getElem?.mp hit
      have bound := smaller (read_flatten seen) a (panel_mem.mpr ⟨_,_,atN,mem⟩)
      refine ih _ _ atN _ mem ?_ _ (Nat.le_of_lt_succ (lt_of_lt_of_le bound enough))
      intro d part
      obtain ⟨hd,yes⟩ := mem_slot.mp part
      exact (images d hd).child seen atN yes mem

#print axioms Sends.sound
#print axioms Sends.child
#print axioms accepts_iff

end Interpretation
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
