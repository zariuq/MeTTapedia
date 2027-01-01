module

public import Mettapedia.GSLT.Compilation.BottomUp.TriePorts

/-!
# Where key presence and order fail to determine occurrence order

The focus has a value but its bucket is empty. The next key has two
copies, and first success stops between those copies. Moving one copy
to the end preserves the first payload and the whole bag, but changes
the second observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.TriePorts.Controls

open AnswerSearch AnswerSearch.PortUse
open Mettapedia.Machines.Cursor.Polling
open Mettapedia.OSLF.PathMap.Trie
open Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling (offer)

def tree : FTrie Nat :=
  .node (some 5) [(1, .node (some 7) []),(2, .node (some 9) [])]

def copies (e : ZipperPolling.Entry Nat) :=
  if e.1.isEmpty then 0 else if e.1 == [1] then 2 else 1

def mid : State Nat :=
  .send (.leave [(1,[(2,.node (some 9) [])])]) ([1],7) 0

def out := port copies Prod.snd tree

theorem first_at_second_key :
    Reads (pull copies Prod.snd) .first (root tree) 3 [7] .cut mid :=
  .progress rfl (.progress rfl (.first rfl))

theorem second_in_same_key :
    Reads (pull copies Prod.snd) .first mid 1 [7] .cut
      (.seek (.leave [(1,[(2,.node (some 9) [])])])) :=
  .first rfl

theorem charge :
    Reads (pull copies Prod.snd) .all (root tree) 9 [7,7,9] .exhausted (.seek (.leave [])) :=
  drain copies Prod.snd tree

theorem order_matters :
    Preserves (offer [7,9,7]) out .first ∧
    Preserves (offer [7,9,7]) out .bag ∧
    ¬Preserves (offer [7,9,7]) out .stream := by
  refine ⟨(first ..).mpr rfl,(bag ..).mpr ?_,fun h => ?_⟩
  · exact .cons 7 (.swap ..)
  · have eq : [7,9,7] = [7,7,9] := (stream ..).mp h
    cases eq

theorem bare_keys_fail :
    ¬Preserves (offer [7,7,9]) (port (fun _ => 1) Prod.snd tree) .bag ∧
    ¬Preserves (offer [7,7,9]) (port (fun _ => 1) Prod.snd tree) .first := by
  constructor
  · intro h
    have e : [7,7,9].Perm [5,7,9] := (bag ..).mp h
    have wrong := e.count_eq 7
    cases wrong
  · intro h
    have e : [7] = [5] := (first ..).mp h
    cases e

/-- A provider may fail *after* advertising a nonempty key. First
success can cut before that failure, while no complete bag exists. -/
def limited : Pull Bool Nat
  | false => (.item 7,true)
  | true => (.failed .capacity,true)

theorem failed_tail :
    let q := Occurrences.pull limited (fun _ => 2)
    let s := Occurrences.State.seek (Key := Nat) false
    Search.once (Cursor.answers q s) (.done [(7,1)]) ∧
      ∀ b, ¬ Search.ends (Cursor.answers q s) b := by
  intro q s
  have fault : Reads limited .all false 2 [7] (.failed .capacity) true :=
    .item rfl (.fault rfl)
  exact ⟨Cursor.one.mpr ⟨2,_,Occurrences.first _ _ (n := 1) rfl rfl⟩,
    Cursor.no_false_absence (Occurrences.lift _ _ fault)⟩

end Mettapedia.GSLT.Compilation.BottomUp.TriePorts.Controls
