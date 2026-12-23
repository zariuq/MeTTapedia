module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedPaths

/-!
# Conversion boundaries of every recursive obligation

The exterior map must transport the given answer presentations and
the internal changes of representative. Each local call is checked
along its own ordered subsequence. Groups retain the full sequence
of member occurrences. Bound terms are inspected in place, without
opening them in a new context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

variable {I : Type} {X Y : Setoid Pattern}

def boundaries : Pattern → Pattern → List (Pattern × Pattern) → Pairs
  | x,y,[] => [(x,y)]
  | x,y,(a,b) :: cs => (x,a) :: boundaries b y cs

def span (r : Interpretation) (x y : Pattern) : Obligations :=
  ⟨!r.phases.isEmpty,boundaries (r.term x) (r.term y)
    (r.phases.map fun d => (d.image.plan.term x,d.image.plan.term y))⟩

theorem boundaries_eq (x y : Pattern) (cs : List Call) :
    boundaries x y (cs.map fun c => (c.start,c.finish)) = changes x y cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons,boundaries,changes,ih]

theorem span_bridge (r : Interpretation) (c : Call) : span r c.start c.finish = bridge r c := by
  rw [span,bridge,← boundaries_eq,Interpretation.steps,List.map_map]
  rfl

def part (r : Interpretation) (j : Nat) : Option Nat → Interpretation
  | some i => r.slot i j
  | none => r

mutual
def inside (before : I → Nat) (r : Interpretation) : Receipt I → Obligations
  | .rule i _ ws => sequence before r (some (before i)) 0 ws
  | .fresh _ => .empty
  | .query q _ =>
    ⟨true,(q.use.result.zip q.shown).map (Prod.map r.term r.term)⟩
  | .call p w .. =>
    let pairs := [(r.term p.input,r.term p.redex),(r.term p.contractum,r.term p.output),
      (r.term p.output,r.term p.shown)]
    (span r p.redex p.contractum).append
      ((Obligations.mk true pairs).append (inside before r w))
  | .each ws => sequence before r none 0 ws

def sequence (before : I → Nat) (r : Interpretation) (i : Option Nat) :
    Nat → List (Receipt I) → Obligations
  | _,[] => .empty
  | j,w :: ws =>
    let s := part r j i
    (Obligations.mk (!s.phases.isEmpty) []).append
      ((inside before s w).append (sequence before r i (j+1) ws))
end

theorem sequence_iff (before : I → Nat) (r : Interpretation) (i : Option Nat)
    (j : Nat) (ws : List (Receipt I)) :
    (sequence before r i j ws).valid X ↔
      ∀ (n : Nat) w, ws[n]? = some w →
        (part r (j+n) i).phases ≠ [] ∧ (inside before (part r (j+n) i) w).valid X := by
  induction ws generalizing j with
  | nil => simp [sequence,Obligations.empty,Obligations.valid,Satisfies]
  | cons w ws ih =>
    rw [sequence,Obligations.append_valid,Obligations.append_valid,ih]
    have active : (Obligations.mk (!(part r j i).phases.isEmpty) []).valid X ↔
        (part r j i).phases ≠ [] := by simp [Obligations.valid,Satisfies]
    rw [active]
    constructor
    · rintro ⟨yes,head,tail⟩ n t hit
      cases n with
      | zero => obtain rfl := Option.some.inj hit;exact ⟨yes,head⟩
      | succ n =>
        rw [show j+n.succ = j+1+n by omega]
        exact tail n t hit
    · intro all
      have head := all 0 w rfl
      refine ⟨head.1,head.2,?_⟩
      intro n t hit
      rw [show j+1+n = j+n.succ by omega]
      exact all n.succ t hit

theorem local_call {before : I → Nat} {r : Interpretation} {p : TypedConversion.Passage}
    {w : Receipt I} {ms z : Bindings}
    (ok : (inside before r (.call p w ms z)).valid X) (depth : Nat) :
    let c : Call := ⟨depth,p.redex,w.witness before,p.contractum⟩
    Joins X (r.term c.start) (r.term c.finish) (r.steps c) ∧
    X.r (r.term p.input) (r.term p.redex) ∧
    X.r (r.term p.contractum) (r.term p.output) ∧
    X.r (r.term p.output) (r.term p.shown) ∧ (inside before r w).valid X := by
  rw [inside] at ok
  obtain ⟨joined,other⟩ := Obligations.append_valid.mp ok
  obtain ⟨pairs,nested⟩ := Obligations.append_valid.mp other
  simp only [Obligations.valid,Satisfies,List.forall_mem_cons,
    true_and] at pairs
  have eq := span_bridge r (Call.mk depth p.redex (w.witness before) p.contractum)
  exact ⟨(bridge_iff ..).mp (eq ▸ joined),pairs.1,pairs.2.1,pairs.2.2.1,nested⟩

theorem Obligations.more {a : Obligations} (ok : a.valid X) (larger : ∀ x y, X.r x y → Y.r x y) :
    a.valid Y := ⟨ok.1,fun p mem => larger _ _ (ok.2 p mem)⟩

#print axioms sequence_iff
#print axioms local_call

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
