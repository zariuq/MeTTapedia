module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativePrograms

/-!
# Interpreting a conditional proof by several commitments

One interpretation of the syntax fixes the exterior endpoints. A
nonempty list of rule images specifies the successive commitments.
At every depth the same phases must line up, including the paths of
the children under each quantified member. Images with matching
outer endpoints but mismatched internal boundaries are rejected.

Composition replaces each commitment by its own ordered block. In
particular, merely finding the composite endpoint is insufficient to
factor the proof through the proposed intermediate language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open Control (SyntaxAction)

def follow (x : Pattern) : List Call → Option Pattern
  | [] => some x
  | c :: cs => if x = c.start then follow c.finish cs else none

theorem follow_append (x : Pattern) (cs ds : List Call) :
    follow x (cs ++ ds) = (follow x cs).bind fun y => follow y ds := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,follow,follow]
    split <;> simp [ih]

/-- Every intermediate boundary in the required order, including at
the first and last phases. -/
def Connects (x y : Pattern) (cs : List Call) := cs ≠ [] ∧ follow x cs = some y

instance (x y : Pattern) (cs : List Call) : Decidable (Connects x y cs) := by
  unfold Connects
  infer_instance

structure Route where
  term : Pattern → Pattern
  natural : SyntaxAction term
  phases : List Image

namespace Route

def via (f : Image) : Route := ⟨f.plan.term,f.plan.natural,[f]⟩

def comp (r s : Route) : Route :=
  ⟨s.term ∘ r.term,r.natural.comp s.natural,
    r.phases.flatMap (fun f => s.phases.map (fun g => f.comp g))⟩

def steps (r : Route) (c : Call) := r.phases.map fun f => f.plan.send c

def Fits (r : Route) (c : Call) :=
  Connects (r.term c.start) (r.term c.finish) (r.steps c)

instance (r : Route) (c : Call) : Decidable (r.Fits c) := by
  unfold Fits
  infer_instance

theorem steps_comp (r s : Route) (c : Call) :
    (r.comp s).steps c = (r.steps c).flatMap s.steps := by
  simp only [steps,comp,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro f _
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  exact f.plan.send_comp g.plan c

theorem follow_expand (s : Route) (cs : List Call) (x y : Pattern)
    (connected : follow x cs = some y) (each : ∀ c ∈ cs, s.Fits c) :
    follow (s.term x) (cs.flatMap s.steps) = some (s.term y) := by
  induction cs generalizing x with
  | nil =>
    cases connected
    rfl
  | cons c cs ih =>
    rw [follow] at connected
    split at connected
    · rename_i eq
      subst x
      rw [List.flatMap_cons,follow_append,(each c List.mem_cons_self).2,Option.bind_some]
      exact ih c.finish connected (fun d hd => each _ (List.mem_cons_of_mem _ hd))
    · contradiction

theorem Fits.comp {r s : Route} {a : Call} (left : r.Fits a)
    (next : ∀ c ∈ r.steps a, s.Fits c) : (r.comp s).Fits a := by
  unfold Fits
  rw [steps_comp]
  constructor
  · obtain ⟨c,hit⟩ := List.exists_mem_of_ne_nil _ left.1
    obtain ⟨d,mem⟩ := List.exists_mem_of_ne_nil _ (next c hit).1
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨c,hit,mem⟩)
  · exact follow_expand s _ _ _ left.2 next

inductive Sends (v : View) (r : Route) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) : Call → Prop
  | node {c : Call} {ms : List Mark} :
      read v E L c = some ms →
      (∀ f ∈ r.phases, read v F K (f.plan.send c) = some (ms.map f.mark)) →
      r.Fits c →
      (∀ d ∈ calls ms, Sends v r E L F K d) → Sends v r E L F K c

variable {v : View} {E F G : RelationEnv} {L K M : LanguageDef.Source}
  {a : Call} {r s : Route} {f : Image} {ms : List Mark}

namespace Sends

theorem fits (h : Sends v r E L F K a) : r.Fits a := by
  cases h with | node _ _ fit _ => exact fit

theorem phase (h : Sends v r E L F K a) (part : f ∈ r.phases) :
    Linked v f E L F K a := by
  induction h with
  | node seen moved _ _ ih => exact .rule seen (moved _ part) ih

theorem source (h : Sends v r E L F K a) : a.valid E L := by
  obtain ⟨c,mem⟩ := List.exists_mem_of_ne_nil _ h.fits.1
  obtain ⟨_,part,_⟩ := List.mem_map.mp mem
  exact (h.phase part).sound.1

theorem sound (h : Sends v r E L F K a) : ∀ c ∈ r.steps a, c.valid F K := by
  intro c mem
  obtain ⟨f,part,rfl⟩ := List.mem_map.mp mem
  exact (h.phase part).sound.2

theorem child (h : Sends v r E L F K a) (seen : read v E L a = some ms)
    {d : Call} (mem : d ∈ calls ms) : Sends v r E L F K d := by
  cases h with
  | node hit _ _ children =>
    obtain rfl := Option.some.inj (hit.symm.trans seen)
    exact children d mem

theorem aligned (h : Sends v r E L F K a) (seen : read v E L a = some ms)
    {i : Nat} {d : Call} (entry : ms[i]? = some (.step d)) :
    r.Fits d ∧ ∀ f ∈ r.phases,
      (read v F K (f.plan.send a)).bind (·[i]?) = some (.step (f.plan.send d)) := by
  have inside : d ∈ calls ms :=
    List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? entry,rfl⟩
  exact ⟨(h.child seen inside).fits,fun _ part => (h.phase part).at_index seen entry⟩

theorem compose (left : Sends v r E L F K a)
    (next : ∀ c ∈ r.steps a, Sends v s F K G M c) :
    Sends v (r.comp s) E L G M a := by
  induction left with
  | @node a ms seen moved fit _ ih =>
    refine .node seen ?_ (fit.comp (fun c h => (next c h).fits)) ?_
    · intro u part
      obtain ⟨f,first,part⟩ := List.mem_flatMap.mp part
      obtain ⟨g,second,rfl⟩ := List.mem_map.mp part
      have right := next (f.plan.send a) (List.mem_map_of_mem first)
      cases right with
      | node received delivered _ _ =>
        obtain rfl := Option.some.inj (received.symm.trans (moved f first))
        rw [show (f.comp g).plan = f.plan.comp g.plan from rfl,Plan.send_comp,
          delivered g second,List.map_map]
        exact congrArg some (List.map_congr_left fun c _ => (f.mark_comp g c).symm)
    · intro d mem
      refine ih d mem ?_
      intro c hit
      obtain ⟨f,part,rfl⟩ := List.mem_map.mp hit
      have child := next (f.plan.send a) (List.mem_map_of_mem part)
      apply child.child (moved f part)
      rw [Image.call_map]
      exact List.mem_map_of_mem mem

end Sends

theorem via_iff :
    Sends v (via f) E L F K a ↔ Linked v f E L F K a := by
  constructor
  · intro h
    exact h.phase List.mem_cons_self
  · intro h
    induction h with
    | rule seen moved _ ih =>
      refine .node seen ?_ ?_ ih
      · intro g mem
        rw [List.mem_singleton.mp mem]
        exact moved
      · exact ⟨by simp [steps,via],by simp [steps,via,follow,Plan.send]⟩

def visit (v : View) (r : Route) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) : Nat → Call → Bool
  | 0,_ => false
  | n+1,c =>
    match read v E L c with
    | none => false
    | some ms => decide (r.Fits c) &&
        r.phases.all (fun f => decide (read v F K (f.plan.send c) = some (ms.map f.mark))) &&
        (calls ms).all (visit v r E L F K n)

def accepts (v : View) (r : Route) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) (c : Call) :=
  visit v r E L F K (height c.proof) c

theorem verified {n : Nat} (yes : visit v r E L F K n a) : Sends v r E L F K a := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    rw [visit] at yes
    split at yes
    · contradiction
    · rename_i marks seen
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at yes
      exact .node seen yes.1.2 yes.1.1 (fun c m => ih (yes.2 c m))

theorem accepts_iff : accepts v r E L F K a ↔ Sends v r E L F K a := by
  refine ⟨verified,?_⟩
  intro valid
  suffices ∀ n ≥ height a.proof, visit v r E L F K n a by exact this _ le_rfl
  induction valid with
  | @node a ms seen moved fit _ ih =>
    intro n enough
    cases n with
    | zero =>
      obtain ⟨d,x,w,y⟩ := a
      cases w <;> contradiction
    | succ n =>
      rw [visit,seen]
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
      exact ⟨⟨fit,moved⟩,fun c mem =>
        ih c mem n (Nat.le_of_lt_succ (lt_of_lt_of_le (smaller seen c mem) enough))⟩

#print axioms Sends.compose
#print axioms Sends.aligned
#print axioms via_iff
#print axioms accepts_iff

end Route
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
