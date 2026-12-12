module

public import Mettapedia.Machines.OrderedDependencyStore

/-!
# Reusing verification of an immutable candidate word

An observation can be checked once for a complete ordered read. The check
is keyed by its source stamp, the lookup's name and rule forms, and the
lifetime identity of the immutable candidate owner. This saves another
verification of the word; it is not evidence that the owner's original
physical positions were acquired at this later observation.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.CheckedAliasWordMemo

open Mettapedia.Machines.OrderedDependencyStore

structure Memo (Entry Head Forms : Type) (size : Nat) where
  source : ReadStamp size
  owner : Nat
  head : Head
  forms : Forms
  word : List Entry

variable {Entry Head Forms : Type} {size : Nat}

def issue [DecidableEq Entry] (select : Head → Forms → List Entry → List Entry)
    (store : Store Entry size) (reader : Fin size) (owner : Nat) (head : Head)
    (forms : Forms) (native : List Entry) : Option (Memo Entry Head Forms size) :=
  if native = select head forms (query store reader) then
    some ⟨readStamp store reader, owner, head, forms, native⟩
  else none

def reuse [DecidableEq Head] [DecidableEq Forms] (memo : Memo Entry Head Forms size)
    (store : Store Entry size) (owner : Nat) (head : Head) (forms : Forms) : Option (List Entry) :=
  if memo.owner = owner ∧ memo.head = head ∧ memo.forms = forms ∧ checkRead store memo.source = true
    then some memo.word else none

theorem checked_word_reusable [DecidableEq Entry] [DecidableEq Head] [DecidableEq Forms]
    (select : Head → Forms → List Entry → List Entry)
    (store : Store Entry size) (invariant : ObserverInvariant store) (reader : Fin size)
    (actions : List (Action Entry size)) (owner liveOwner : Nat)
    (head liveHead : Head) (forms liveForms : Forms) (native verified : List Entry)
    (memo : Memo Entry Head Forms size)
    (issued : issue select store reader owner head forms native = some memo)
    (hit : reuse memo (execute store actions) liveOwner liveHead liveForms = some verified) :
    verified = select liveHead liveForms (query (execute store actions) reader) := by
  unfold issue at issued
  split at issued
  · rename_i same
    cases issued
    unfold reuse at hit
    split at hit
    · rename_i valid
      obtain ⟨_, heads, plans, current⟩ := valid
      change head = liveHead at heads
      change forms = liveForms at plans
      have quiet := validated_query store invariant actions reader current
      have observed : native = verified := Option.some.inj hit
      rw [← observed, quiet, ← heads, ← plans, same]
    · contradiction
  · contradiction

section Controls

private def choose (head : Nat) (all : Bool) (xs : List Nat) : List Nat :=
  if all then xs else xs.filter (fun x => x == head)

example :
    let s : Store Nat 1 := initial 4 (fun _ => [2, 2, 5])
    (issue choose s 0 11 2 true [2, 5, 2]).isNone = true ∧
    ((issue choose s 0 11 2 true [2, 2, 5]).bind fun m => reuse m s 11 2 true) = some [2, 2, 5] := by
  decide_cbv

example :
    let s : Store Nat 2 := initial 4 (fun _ => [3])
    let memo := issue choose s 0 11 2 false []
    (memo.bind fun m => reuse m (appendOwn s 1 [2]) 11 2 false) = some [] ∧
    (memo.bind fun m => reuse m (appendOwn s 0 [2]) 11 2 false) = none ∧
    (memo.bind fun m => reuse m s 12 2 false) = none ∧
    (memo.bind fun m => reuse m s 11 3 false) = none ∧
    (memo.bind fun m => reuse m s 11 2 true) = none := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.CheckedAliasWordMemo
