module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortTransport

/-!
# Reconstructing the local matcher extension after an arity change

A variable offered directly can give an empty extension, while the
same variable inside a constructed field is returned by matching.
The projected final assignment is fixed. Reconstruct the extension
from the actual receiving frame and displayed reply, never from an
alternative provider row. Each quantified member has its own scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open Converting (Request Ready)

variable {I J : Type} (L : LanguageDef.Source) (idx : I → Nat)

def extensionAt (s : Frame) (bs z : Bindings) (args : List Pattern) (q : Query) :=
  (Guard.accept (some s) bs args q.shown).find? fun δ => decide (mergeBindings bs δ = some z)

theorem extension_at {s : Frame} {bs z δ : Bindings} {args : List Pattern} {q : Query}
    (seen : extensionAt s bs z args q = some δ) :
    δ ∈ Guard.accept (some s) bs args q.shown ∧ mergeBindings bs δ = some z :=
  by
    have yes := List.find?_some seen
    exact ⟨List.mem_of_find?_eq_some seen,of_decide_eq_true yes⟩

mutual
def rematch : Receipt I → Option (Receipt I)
  | .rule i bs ws => do
    let r ← L.rewrites[idx i]?
    return .rule i bs (← align (schematic.start r) bs r.premises ws)
  | _ => none

def guardAt (s : Frame) (bs : Bindings) (p : Premise) : Receipt I → Option (Receipt I)
  | .rule .. => none
  | .fresh z => some (.fresh z)
  | .query q z => do
    let .relationQuery name args := p | none
    guard (q.use.relation = name)
    let extra ← extensionAt s bs z args q
    return .query {q with extra} z
  | .call c w ms z => do
    return .call c (← rematch w) ms z
  | .each ws => do
    let .forAll col x body := p | none
    let .collection _ ts none ← bs.lookup col | none
    return .each (← grouped (schematic.localSites s col x body) bs x body ts ws)

def grouped (s : Frame) (bs : Bindings) (x : String) (p : Premise) (ts : List Pattern) :
    List (Receipt I) → Option (List (Receipt I))
  | [] => if ts.isEmpty then some [] else none
  | w :: ws => do
    let t :: rest := ts | none
    let first ← guardAt s (bindParameter bs x t) p w
    return first :: (← grouped s bs x p rest ws)

def align (s : Frame) (bs : Bindings) (ps : List Premise) :
    List (Receipt I) → Option (List (Receipt I))
  | [] => if ps.isEmpty then some [] else none
  | w :: ws => do
    let p :: ps := ps | none
    let first ← guardAt s bs p w
    return first :: (← align (schematic.next s) (w.returned bs) ps ws)
end

mutual
def forget : Receipt I → Receipt I
  | .rule i bs ws => .rule i bs (forgetList ws)
  | .fresh z => .fresh z
  | .query q z => .query {q with extra := []} z
  | .call c w ms z => .call c (forget w) ms z
  | .each ws => .each (forgetList ws)

def forgetList : List (Receipt I) → List (Receipt I)
  | [] => []
  | w :: ws => forget w :: forgetList ws
end

theorem same_result (bs : Bindings) (w : Receipt I) :
    (forget w).returned bs = w.returned bs := by cases w <;> rfl

mutual
theorem unchanged : ∀ w, rematch L idx (forget w) = rematch L idx w
  | .rule .. => by simp only [forget,rematch,unchangedList]
  | .fresh .. | .query .. | .call .. | .each .. => rfl

theorem unchangedOne : ∀ w s bs p,
    guardAt L idx s bs p (forget w) = guardAt L idx s bs p w
  | .rule ..,_,_,_ | .fresh ..,_,_,_ => rfl
  | .query ..,_,_,p => by cases p <;> rfl
  | .call ..,_,_,_ => by rw [forget,guardAt,guardAt,unchanged]
  | .each ..,_,_,p => by
    cases p <;> simp only [forget,guardAt]
    simp only [unchangedGroup]

theorem unchangedGroup : ∀ ws s bs x p ts,
    grouped L idx s bs x p ts (forgetList ws) = grouped L idx s bs x p ts ws
  | [],_,_,_,_,_ => rfl
  | _ :: _,_,_,_,_,[] => rfl
  | _ :: _,_,_,_,_,_ :: _ => by rw [forgetList,grouped,grouped,unchangedOne,unchangedGroup]

theorem unchangedList : ∀ ws s bs ps,
    align L idx s bs ps (forgetList ws) = align L idx s bs ps ws
  | [],_,_,_ => rfl
  | _ :: _,_,_,[] => rfl
  | _ :: _,_,_,_ :: _ => by rw [forgetList,align,align,unchangedOne,same_result,unchangedList]
end

variable (f : Action) (site : I → J)
mutual
theorem natural : ∀ w, forget (f.tree site w) = f.tree site (forget w)
  | .rule .. => by rw [Action.tree,forget,forget,Action.tree,naturalList]
  | .fresh .. | .query .. => rfl
  | .call .. => by rw [Action.tree,forget,forget,Action.tree,natural]
  | .each .. => by rw [Action.tree,forget,forget,Action.tree,naturalList]

theorem naturalList : ∀ ws, forgetList (f.forest site ws) = f.forest site (forgetList ws)
  | [] => rfl
  | _ :: _ => by rw [Action.forest,forgetList,forgetList,Action.forest,natural,naturalList]
end

#print axioms unchanged
#print axioms natural

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields
