module

/-!
# Ordered finite search judgments

A search records its emitted word and whether the remaining alternatives
were exhausted or stopped. Choice and continuation rules never visit a
later branch after a stop. Inspecting a private search need not expose its
answers, and a stopped empty word is not an absence witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ConstraintTypes.OrderedSearch

structure Word (Frame Issue : Type) where
  frames : List Frame
  stop : Option Issue

variable {Atom Frame Issue : Type}

inductive Plan (Atom Frame Issue : Type) where
  | failure
  | offer (frame : Frame)
  | stopped (reason : Issue)
  | atomic (action : Atom)
  | choice (left right : Plan Atom Frame Issue)
  | seq (first : Plan Atom Frame Issue) (later : Frame → Plan Atom Frame Issue)
  | consume (word : Word Frame Issue) (later : Frame → Plan Atom Frame Issue)
  | inspect (test : Plan Atom Frame Issue) (select : Word Frame Issue → Plan Atom Frame Issue)

inductive Searches (atomic : Atom → Word Frame Issue → Prop) : Plan Atom Frame Issue → Word Frame Issue → Prop where
  | failure : Searches atomic .failure ⟨[], none⟩
  | offer (frame : Frame) : Searches atomic (.offer frame) ⟨[frame], none⟩
  | stopped (issue : Issue) : Searches atomic (.stopped issue) ⟨[], some issue⟩
  | atom {action word} : atomic action word → Searches atomic (.atomic action) word
  | choiceNext {left right first last} : Searches atomic left ⟨first, none⟩ → Searches atomic right last →
      Searches atomic (.choice left right) ⟨first ++ last.frames, last.stop⟩
  | choiceStops {left right first issue} : Searches atomic left ⟨first, some issue⟩ →
      Searches atomic (.choice left right) ⟨first, some issue⟩
  | seq {first later word answer} : Searches atomic first word → Searches atomic (.consume word later) answer →
      Searches atomic (.seq first later) answer
  | consumeEnd {stop later} : Searches atomic (.consume ⟨[], stop⟩ later) ⟨[], stop⟩
  | consumeNext {frame rest stop later first last} : Searches atomic (later frame) ⟨first, none⟩ →
      Searches atomic (.consume ⟨rest, stop⟩ later) last →
      Searches atomic (.consume ⟨frame :: rest, stop⟩ later) ⟨first ++ last.frames, last.stop⟩
  | consumeStops {frame rest stop later first issue} : Searches atomic (later frame) ⟨first, some issue⟩ →
      Searches atomic (.consume ⟨frame :: rest, stop⟩ later) ⟨first, some issue⟩
  | inspect {test select word answer} : Searches atomic test word → Searches atomic (select word) answer →
      Searches atomic (.inspect test select) answer

/-- Test for a witness without exporting its frame. A stopped empty
search neither proves absence nor produces a witness. -/
def Plan.probe (test present absent : Plan Atom Frame Issue) : Plan Atom Frame Issue :=
  .inspect test fun word =>
    match word.frames, word.stop with
    | _ :: _, _ => present
    | [], none => absent
    | [], some reason => .stopped reason

/-- After any witness the success arm visits every offered frame, in the
test's original order. The empty arm runs only after exhaustion. -/
def Plan.soft (test : Plan Atom Frame Issue) (present : Frame → Plan Atom Frame Issue)
    (absent : Plan Atom Frame Issue) : Plan Atom Frame Issue :=
  .inspect test fun word =>
    match word.frames, word.stop with
    | _ :: _, _ => .consume word present
    | [], none => absent
    | [], some reason => .stopped reason

end Mettapedia.Logic.ConstraintTypes.OrderedSearch
