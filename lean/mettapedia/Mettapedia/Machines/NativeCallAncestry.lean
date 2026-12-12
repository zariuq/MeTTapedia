module

public import Mettapedia.Machines.NativeCallReturn

/-!
# Shared ancestry for original call returns

A selected occurrence extends one inherited word. Copying its key through a
tail replacement preserves that word even when the caller's frame disappears.
An alternative instead takes its saved entry key. The log grows monotonically;
a later selection cannot change a loan's context or a pending alternative.

The reader checks that every link goes backwards. These are storage and
observation laws, not a proof of a scheduler's choice or permission to resume
a stale continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NativeCallAncestry

universe u v w x
variable {Origin : Type u}

/-- Key zero is the empty ancestry. Other keys number links from one. -/
structure Link (Origin : Type u) where
  parent : Nat
  origin : Origin

def ancestry (log : List (Link Origin)) (key : Nat) : Option (List Origin) :=
  match key with
  | 0 => some []
  | k+1 => do
    let link ← log[k]?
    if _h : link.parent < k+1 then
      (ancestry log link.parent).map (· ++ [link.origin])
    else none
termination_by key

theorem old_append (log extra : List (Link Origin)) (key : Nat)
    (old : key ≤ log.length) :
    ancestry (log ++ extra) key = ancestry log key := by
  induction key using Nat.strong_induction_on with
  | ind key ih =>
    cases key with
    | zero => simp [ancestry]
    | succ k =>
      have read : (log ++ extra)[k]? = log[k]? :=
        List.getElem?_append_left (by omega)
      cases atKey : log[k]? with
      | none => simp [ancestry,read,atKey]
      | some link =>
        by_cases earlier : link.parent ≤ k
        · have same := ih link.parent (by omega) (by omega)
          simp [ancestry,read,atKey,earlier,same]
        · simp [ancestry,read,atKey,earlier]

/-- Selection does not materialize or copy the parent's word. -/
def select (log : List (Link Origin)) (parent : Nat) (origin : Origin) :
    Option (List (Link Origin) × Nat) :=
  if parent ≤ log.length then
    some (log ++ [⟨parent,origin⟩],log.length+1)
  else none

theorem selection_reads (log : List (Link Origin)) (parent : Nat) (origin : Origin)
    (prior : List Origin) (saved : ancestry log parent = some prior)
    (inside : parent ≤ log.length) :
    ancestry (log ++ [⟨parent,origin⟩]) (log.length+1) = some (prior ++ [origin]) := by
  simp [ancestry,inside,old_append log [⟨parent,origin⟩] parent inside,saved]

/-- The selected child inherits the saved entry's word. A retired frame
can drop its key without invalidating either the child or an existing loan. -/
theorem fork_reads (log next : List (Link Origin)) (parent fresh remembered : Nat)
    (origin : Origin) (before : List Origin)
    (old : remembered ≤ log.length)
    (entry : ancestry log parent = some before)
    (made : select log parent origin = some (next,fresh)) :
    ancestry next fresh = some (before ++ [origin]) ∧
      ancestry next parent = some before ∧
      ancestry next remembered = ancestry log remembered := by
  by_cases inside : parent ≤ log.length
  · rw [select,ite_eq_left inside] at made
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj made)
    exact ⟨selection_reads log parent origin before entry inside,
      (old_append log _ parent inside).trans entry,old_append log _ remembered old⟩
  · simp [select,inside] at made

open Mettapedia.Machines.NativeCallReturn

variable {Value : Type v} {Fault : Type w} {Delay : Type x}

/-- The borrowed packet's role is kept verbatim. Missing ancestry is not
a returned value, nor a certificate of logical exhaustion. -/
def observe (log : List (Link Origin)) (cursor : Cursor Value Fault Delay Nat) :
    Option (Pull (Returned Value Fault Delay (List Origin)) (Cursor Value Fault Delay Nat)) :=
  match ancestry log cursor.context with
  | none => none
  | some context =>
    match NativeCallReturn.read cursor with
    | .returned item next => some (.returned (context,item.2) next)
    | .stopped reason => some (.stopped reason)

theorem loan_stable (log extra : List (Link Origin)) (cursor : Cursor Value Fault Delay Nat)
    (issued : cursor.context ≤ log.length) :
    observe (log ++ extra) cursor = observe log cursor := by
  unfold observe
  rw [old_append log extra cursor.context issued]

def expanded (cursor : Cursor Value Fault Delay Nat) (history : List Origin) :
    Cursor Value Fault Delay (List Origin) :=
  ⟨cursor.source,history,cursor.position⟩

/-- Decoding the borrowed key refines the existing ordered list observer.
It preserves the packet's actual role, the next position and the stop tag. -/
theorem observe_refines (log : List (Link Origin)) (cursor : Cursor Value Fault Delay Nat)
    (history : List Origin) (resolved : ancestry log cursor.context = some history) :
    (observe log cursor).map
        (fun step => step.mapState fun next => residual (expanded next history)) =
      some (referenceRead (residual (expanded cursor history))) := by
  rw [← read_refines (expanded cursor history)]
  rcases cursor with ⟨source,key,position⟩
  cases source with
  | one packet =>
    cases position <;> simp [observe,resolved,expanded,NativeCallReturn.read,Pull.mapState]
  | frontier role values =>
    cases atPosition : values[position]? <;>
      simp [observe,resolved,expanded,NativeCallReturn.read,atPosition,Pull.mapState]
  | failure => simp [observe,resolved,expanded,NativeCallReturn.read,Pull.mapState]
  | interrupted => simp [observe,resolved,expanded,NativeCallReturn.read,Pull.mapState]
  | invalid => simp [observe,resolved,expanded,NativeCallReturn.read,Pull.mapState]

namespace Controls

def siblings : List (Link Nat) := [⟨0,10⟩,⟨1,44⟩,⟨0,11⟩,⟨3,44⟩]

/-- These two answers reach the same last rule but have different callers.
One latest-rule field cannot serve the ancestry observer. -/
theorem equal_leaf_unequal_callers :
    ancestry siblings 2 = some [10,44] ∧ ancestry siblings 4 = some [11,44] := by
  decide_cbv

theorem refuses_forward_link :
    ancestry ([⟨1,10⟩] : List (Link Nat)) 1 = none := by
  decide_cbv

end Controls

end Mettapedia.Machines.NativeCallAncestry
