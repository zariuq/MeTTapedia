module

public import Mettapedia.Machines.Cursor.RankedReplies
public import Mettapedia.Machines.Cursor.LetBindingReplay

/-!
# Exact selection and recomputation of a changed closed call

Each reply has a joint class of instantiated input and result. For open
terms the two components use one common renaming. Renaming each in
isolation can erase sharing across them. `none` denotes a question with
unknown inputs, `some i` a question already closed at input i.

The continuation may reject a retrieved answer. That cannot promote a
different answer under the old identity. A closed calculation receives a
fresh identity when its arguments change. In particular a total computed
on a smaller bag can change. A change to the result alone cannot justify
such a recalculation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.LetSelectedReplay

open RankedReplies

variable {A I V : Type} [DecidableEq I] [DecidableEq V]

/-- Classify the origin of the result. A new input always gets its own
tag, even when the value happens to be the same. -/
inductive Origin
  | retained
  | recalculated
  deriving Repr, DecidableEq

structure Selection (I V : Type) where
  question : Option I
  single : Bool
  position : Ticket (I × V)
  deriving Repr, DecidableEq

def proposals (key : A → I × V) (q : Option I) (answers : List A) : List (Selection I V) :=
  (issue key answers).map fun t => ⟨q, decide (answers.length = 1), t⟩

/-- Only two closed, unequal inputs establish a change of arguments. -/
def changed (earlier current : Option I) : Option I :=
  match earlier, current with
  | some i, some j => if i = j then none else some j
  | _, _ => none

def select (key : A → I × V) (p : Selection I V) (q : Option I) (now : List A) :
    Option (Origin × A) :=
  match changed p.question q with
  | none => (fetch key now p.position).map (Origin.retained, ·)
  | some i =>
    if p.single && now.length == 1 then now.head?.map (Origin.recalculated, ·)
    else (fetch key now ((i,p.position.1.2), p.position.2)).map (Origin.recalculated, ·)

/-- The outside producer can change the menu when control returns to it.
Within the same question there is no fallback to another position. -/
theorem retained_iff (key : A → I × V) (p : Selection I V) (q : Option I)
    (now : List A) (a : A) :
    select key p q now = some (.retained,a) ↔
      changed p.question q = none ∧ fetch key now p.position = some a := by
  unfold select
  cases h : changed p.question q with
  | none => simp
  | some i => simp only; split <;> simp

theorem retained_key {key : A → I × V} {p : Selection I V} {q : Option I}
    {now : List A} {a : A}
    (h : select key p q now = some (.retained,a)) :
    a ∈ now ∧ key a = p.position.1 :=
  fetch_sound ((retained_iff _ _ _ _ _).mp h).2

theorem absent (key : A → I × V) (p : Selection I V) (q : Option I) (now : List A)
    (unchanged : changed p.question q = none) :
    select key p q now = none ↔
      counts key now p.position.1 ≤ p.position.2 := by
  simp [select, unchanged, fetch_none, counts]

theorem same_question (key : A → I × V) (q : Option I) (answers : List A) :
    (proposals key q answers).map (fun p => select key p q answers) =
      answers.map (fun x => some (.retained,x)) := by
  have h : changed q q = none := by cases q <;> simp [changed]
  have e := congrArg (List.map (Option.map (Origin.retained, ·))) (unchanged key answers)
  simpa [proposals, select, h, List.map_map, Function.comp_def] using e

theorem changed_iff (q r : Option I) (j : I) :
    changed q r = some j ↔ ∃ i, q = some i ∧ r = some j ∧ i ≠ j := by
  cases q <;> cases r <;> simp [changed]
  grind

theorem current {key : A → I × V} {p : Selection I V} {q : Option I}
    {now : List A} {origin : Origin} {a : A}
    (h : select key p q now = some (origin,a)) : a ∈ now := by
  cases origin with
  | retained => exact (retained_key h).1
  | recalculated =>
    unfold select at h
    cases e : changed p.question q with
    | none => simp [e] at h
    | some i =>
      simp only [e] at h
      split at h
      · simp at h
        exact List.mem_of_mem_head? h
      · simp at h
        exact (fetch_sound h).1

/-- If a reported value changed, both invocations were singleton and
the input changed. No effect or scheduling assumption is used here. -/
theorem new_value {key : A → I × V} {q r : Option I} {old now : List A}
    {p : Selection I V} {a : A} {origin : Origin} (made : p ∈ proposals key q old)
    (live : select key p r now = some (origin,a))
    (different : (key a).2 ≠ p.position.1.2) :
    origin = .recalculated ∧ (∃ i j, q = some i ∧ r = some j ∧ i ≠ j) ∧
      old.length = 1 ∧ now.length = 1 := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp made
  unfold select at live
  cases e : changed q r with
  | none =>
    simp [e] at live
    exact (different (congrArg Prod.snd (fetch_sound live.1).2)).elim
  | some j =>
    simp only [e] at live
    obtain ⟨i,hi,hj,ne⟩ := (changed_iff _ _ _).mp e
    split at live
    · rename_i one
      simp at one live
      exact ⟨live.2.symm, ⟨i,j,hi,hj,ne⟩, one⟩
    · simp at live
      have same := congrArg Prod.snd (fetch_sound live.1).2
      exact (different same).elim


/-- A pure successful singleton reply can be used without calling its
producer again on any state in which the same answer function is defined
by equal dependencies. The function can read only the declared view. -/
theorem reuse_singleton {S D : Type} (key : A → I × V) (q : Option I)
    (view : S → D) (answer : D → A) {before after : S}
    (stable : view before = view after) :
    (proposals key q [answer (view before)]).map
        (fun p => select key p q [answer (view after)]) =
      [some (.retained, answer (view before))] := by
  rw [← stable, same_question]
  rfl

namespace Controls

abbrev Reply := LetChoicePackets.Packet Nat Bool
def key (p : Reply) := (p.bindings,p.value)

def earlier : List Reply := [⟨1,7,true⟩,⟨2,8,true⟩,⟨3,7,true⟩]
def later : List Reply := [⟨4,7,true⟩,⟨5,9,true⟩]

theorem keys_and_positions :
    issue key earlier = [((7,true),0),((8,true),0),((7,true),1)] ∧
    (replay key earlier earlier).map LetChoicePackets.Packet.bindings = [7,8,7] ∧
    (replay key earlier later).map LetChoicePackets.Packet.bindings = [7] ∧
    (replay key later later).map LetChoicePackets.Packet.bindings = [7,9] := by decide

/-- Both 8 and 9 pass the same test. A 9 witness has to come from a
different proposal. -/
theorem threshold :
    let guard := fun (r : Reply) => decide (r.bindings > 7)
    (replay key earlier earlier).filter guard = [⟨2,8,true⟩] ∧
    (replay key earlier later).filter guard = [] ∧
    (replay key later later).filter guard = [⟨5,9,true⟩] := by decide

theorem single_input :
    let idKey := fun x : Nat × Nat => x
    let x : Selection Nat Nat := ⟨some 2,true,((2,2),0)⟩
    select idKey x (some 1) [(1,1)] = some (.recalculated,(1,1)) ∧
    select idKey x (some 2) [(2,1)] = none ∧
    select idKey x (some 1) [(1,1),(1,3)] = none ∧
    select idKey x (some 1) [(1,1),(1,2)] = some (.recalculated,(1,2)) := by decide

theorem exact_source :
    let proofKey := fun x : Reply => (key x,x.occurrence)
    replay key earlier later = [⟨4,7,true⟩] ∧ replay proofKey earlier later = [] ∧
    replay key (replay key earlier later) earlier ≠ replay key earlier earlier := by decide

/-- Two edits remove opposite copies. The visible survivor is the same
in both cases. No rule on those observations alone can recover its site. -/
theorem site_unrecoverable :
    ¬ ∃ decode : List (Nat × Bool) → Nat,
      ∀ p : Reply, p ∈ earlier → decode [key p] = p.occurrence := by
  rintro ⟨decode, h⟩
  have one : decode [(7,true)] = 1 := h ⟨1,7,true⟩ (by decide)
  have three : decode [(7,true)] = 3 := h ⟨3,7,true⟩ (by decide)
  exact (by decide : (1 : Nat) ≠ 3) (one.symm.trans three)

end Controls

end Mettapedia.Machines.Cursor.LetSelectedReplay
