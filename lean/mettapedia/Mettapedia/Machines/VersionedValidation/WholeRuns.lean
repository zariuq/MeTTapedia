module

public import Mettapedia.Machines.CreditSimulation
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Decisions that a whole run remembers

A machine decides something at certain places, again and again: at a call, whether the name is a function,
which of its arguments are evaluated, and which equations there are. What it decides depends on what it
reads from a store, and the run itself changes this store. `VersionedValidation.Versions` says when one
decision may be used again, at a later moment that is given. Here a machine remembers for each place what it
has decided there, this memory belongs to its state, and the moments and the changes come from the run.

A place may have several moments of reading. A call reads whether its name is a function when it is reached,
and its equations when its arguments have run. These are two places, and each is checked at its own moment.

## What is proved

* `Deciding.Right.later`: what is remembered stays right as long as the counters tell of every change
  (`Deciding.Told`): none of them goes back, and if a key gets another value, its counter moves. This holds
  for any division of the keys: one counter for each name, or one for everything.
* **`remembering_runs_like_anew`**: the machine that remembers goes step by step like the machine that decides
  everything anew. After the same number of steps it stands in the same state.
* **`sharing_runs_like_owning`**: the same for a machine that goes through what it has decided, as a call goes
  through its equations, while calls inside it use the same place. All uses share one record. If the
  decision has to be made anew, the new record is written where nobody is reading (`Shelf.unused`); this may
  be the old one, if no use goes through it any more (`Shelf.inPlaceIfUnused`). A record may be freed when no
  use goes through it and its place will not use it again (`Shelf.Tidy`, `Shelf.sweep`).

`Machines.VersionedValidation.WholeRunControls` shows what goes wrong without each of these conditions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation

open ReadOnlyQuery
open Mettapedia.Machines.CreditSimulation (Machine)

/-! ## What is read, and what is remembered -/

/-- **What the decisions of a machine read.** The store belongs to its state. -/
structure Deciding (S Key Value K : Type*) {Place : Type*} (D : Place → Type*) where
  /-- What can be read now. A key that has no value can be read, too: this is one of the values. -/
  store : S → Key → Value
  /-- How it is decided at a place. What is read next may depend on what has been read. -/
  asks : (p : Place) → Program Key Value (D p)
  /-- The counter that tells of changes of this key. -/
  cls : Key → K
  /-- The counters now. -/
  counter : S → K → ℕ

/-- **What is remembered**: a decision, and the counters of everything that was read for it. -/
structure Remembered (K D : Type*) where
  decision : D
  stamp : Stamp K

namespace Deciding

variable {S Key Value K Place : Type*} {D : Place → Type*} (M : Deciding S Key Value K D)

/-- No counter has moved since. -/
def unmoved (s : S) (stamp : Stamp K) : Bool := stamp.all fun e => decide (M.counter s e.1 = e.2)

theorem unmoved_iff {s : S} {stamp : Stamp K} :
    M.unmoved s stamp = true ↔ ∀ e ∈ stamp, M.counter s e.1 = e.2 := by
  simp [unmoved]

/-- **The counters tell of every change** between `s` and `s'`: none of them goes back, and if a key has got
another value, its counter has moved. This is asked of keys that had no value, too. -/
structure Told (s s' : S) : Prop where
  forward : ∀ k, M.counter s k ≤ M.counter s' k
  moved : ∀ key, M.store s' key ≠ M.store s key → M.counter s (M.cls key) < M.counter s' (M.cls key)

theorem Told.refl (s : S) : M.Told s s := ⟨fun _ => le_rfl, fun _ changed => absurd rfl changed⟩

theorem Told.trans {s s' s'' : S} (first : M.Told s s') (second : M.Told s' s'') : M.Told s s'' where
  forward k := (first.forward k).trans (second.forward k)
  moved key changed := by
    classical
    by_cases same : M.store s' key = M.store s key
    · exact (first.forward _).trans_lt (second.moved key (same ▸ changed))
    · exact (first.moved key same).trans_le (second.forward _)

variable [DecidableEq K]

/-- The counters, now, of what was read. -/
def stampNow (s : S) (reads : Reads Key Value) : Stamp K :=
  (classes M.cls reads).map fun k => (k, M.counter s k)

/-- **A decision that is made now.** -/
def fresh (s : S) (p : Place) : Remembered K (D p) :=
  let made := run (M.store s) (M.asks p)
  ⟨made.answer, M.stampNow s made.reads⟩

/-- **What is remembered is right** at `s`: its counters are not ahead of the ones now, and if they are the
same, it is what would be decided now. -/
structure Right (s : S) {p : Place} (kept : Remembered K (D p)) : Prop where
  behind : ∀ e ∈ kept.stamp, e.2 ≤ M.counter s e.1
  same : M.unmoved s kept.stamp = true → kept = M.fresh s p

theorem fresh_right (s : S) (p : Place) : M.Right s (M.fresh s p) where
  behind e inside := by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp inside
    exact le_rfl
  same _ := rfl

/-- The decision of a later moment is the same, if no counter of what was read has moved. -/
theorem fresh_later {s s' : S} (told : M.Told s s') (p : Place)
    (still : M.unmoved s' (M.fresh s p).stamp = true) : M.fresh s p = M.fresh s' p := by
  have counters : ∀ read ∈ (run (M.store s) (M.asks p)).reads,
      M.counter s' (M.cls read.1) = M.counter s (M.cls read.1) := fun read member =>
    M.unmoved_iff.mp still (M.cls read.1, M.counter s (M.cls read.1))
      (List.mem_map_of_mem (mem_classes.mpr ⟨read, member, rfl⟩))
  have same : run (M.store s') (M.asks p) = run (M.store s) (M.asks p) := by
    refine run_eq_of_agrees _ _ _ fun read member => ?_
    refine Eq.trans ?_ (run_agrees _ _ read member)
    by_contra changed
    exact absurd (counters read member) (told.moved read.1 changed).ne'
  unfold fresh
  rw [same]
  refine congrArg _ (List.map_congr_left fun k member => ?_)
  obtain ⟨read, inside, rfl⟩ := mem_classes.mp member
  rw [counters read inside]

/-- **What is remembered stays right**, whatever has been changed, if the counters tell of it. -/
theorem Right.later {s s' : S} {p : Place} {kept : Remembered K (D p)} (right : M.Right s kept)
    (told : M.Told s s') : M.Right s' kept where
  behind e inside := (right.behind e inside).trans (told.forward _)
  same still := by
    have before : M.unmoved s kept.stamp = true := M.unmoved_iff.mpr fun e inside =>
      le_antisymm ((told.forward _).trans (M.unmoved_iff.mp still e inside).le) (right.behind e inside)
    obtain rfl := right.same before
    exact M.fresh_later told p still

/-- **What is used at a place**: what is remembered there, if no counter has moved, and otherwise what is
decided now. -/
def used (s : S) (p : Place) : Option (Remembered K (D p)) → Remembered K (D p)
  | some kept => if M.unmoved s kept.stamp then kept else M.fresh s p
  | none => M.fresh s p

theorem used_eq {s : S} {p : Place} {memory : Option (Remembered K (D p))}
    (right : ∀ kept, memory = some kept → M.Right s kept) : M.used s p memory = M.fresh s p := by
  cases memory with
  | none => rfl
  | some kept =>
      change (if M.unmoved s kept.stamp then kept else M.fresh s p) = _
      split
      · next still => exact (right kept rfl).same still
      · rfl

/-! ## A machine that remembers -/

/-- **What a machine does next**: it goes on, or it decides at a place, and goes on, or stops, as the decision
says. -/
inductive Step (S : Type*) {Place : Type*} (D : Place → Type*) where
  | goes (s : S)
  | decides (p : Place) (go : D p → Option S)

variable {V : Type*} (step : S → Option (Step S D)) (seen : S → V)

/-- **The machine that decides everything anew.** -/
def anew : Machine S V where
  next s := (step s).bind fun
    | .goes s' => some s'
    | .decides p go => go (M.fresh s p).decision
  seen := seen

/-- What is remembered at each place, if anything. -/
abbrev Memory (K : Type*) {Place : Type*} (D : Place → Type*) := (p : Place) → Option (Remembered K (D p))

/-- **The machine that remembers** what it has decided last at each place. It may forget anything at any time:
`forget` says what is left of the memory after a step. -/
def remembering [DecidableEq Place] (forget : S → Memory K D → Memory K D) :
    Machine (S × Memory K D) V where
  next x := (step x.1).bind fun
    | .goes s => some (s, forget s x.2)
    | .decides p go =>
        let now := M.used x.1 p (x.2 p)
        (go now.decision).map fun s => (s, forget s (Function.update x.2 p (some now)))
  seen x := seen x.1

/-- **The machine that remembers goes step by step like the one that decides everything anew.** The run
changes the store itself, and the counters tell of it. After `n` steps both stand in the same state, and if
the one has stopped before, so has the other. -/
theorem remembering_runs_like_anew [DecidableEq Place]
    (told : ∀ ⦃s s'⦄, (M.anew step seen).next s = some s' → M.Told s s')
    {forget : S → Memory K D → Memory K D}
    (forgets : ∀ s memory p kept, forget s memory p = some kept → memory p = some kept) (n : ℕ)
    {s : S} {memory : Memory K D} (right : ∀ p kept, memory p = some kept → M.Right s kept) :
    ((M.remembering step seen forget).run n (s, memory)).map Prod.fst = (M.anew step seen).run n s := by
  induction n generalizing s memory with
  | zero => rfl
  | succ n ih =>
      have ahead : ∀ s', (M.anew step seen).next s = some s' → M.Told s s' := fun s' => @told s s'
      rw [Machine.run_succ, Machine.run_succ]
      simp only [remembering, anew] at ahead ⊢
      cases does : step s with
      | none => rfl
      | some act =>
          rw [does] at ahead
          cases act with
          | goes s' =>
              exact ih fun p kept there =>
                (right p kept (forgets _ _ _ _ there)).later M (ahead s' rfl)
          | decides p go =>
              have now := M.used_eq (right p)
              simp only [Option.bind_some, now] at ahead ⊢
              cases goes : go (M.fresh s p).decision with
              | none => rfl
              | some s' =>
                  refine ih fun q kept there => ?_
                  have there := forgets _ _ _ _ there
                  have later := ahead _ goes
                  by_cases same : q = p
                  · subst same
                    rw [Function.update_self] at there
                    obtain rfl := Option.some.inj there
                    exact (M.fresh_right s q).later M later
                  · rw [Function.update_of_ne same] at there
                    exact (right q kept there).later M later

/-- With an empty memory in the beginning. -/
theorem remembering_from_nothing [DecidableEq Place]
    (told : ∀ ⦃s s'⦄, (M.anew step seen).next s = some s' → M.Told s s')
    {forget : S → Memory K D → Memory K D}
    (forgets : ∀ s memory p kept, forget s memory p = some kept → memory p = some kept) (n : ℕ) (s : S) :
    ((M.remembering step seen forget).run n (s, fun _ => none)).map Prod.fst =
      (M.anew step seen).run n s :=
  M.remembering_runs_like_anew step seen told forgets n fun _ _ none => nomatch none

/-! ## Uses that go through a decision while others are made -/

/-- **What a machine does next that goes through its decisions**, as a call goes through its equations. It has
looked at all decisions that are in use, the newest first. `keep` says which of them stay in use, by their
places in this list. It cannot change them. If it decides at a place, this decision comes first. -/
inductive Pace (S Place : Type*) where
  | goes (s : S) (keep : List ℕ)
  | decides (p : Place) (s : S) (keep : List ℕ)

/-- The state after it. -/
def Pace.state : Pace S Place → S
  | .goes s _ => s
  | .decides _ s _ => s

/-- What is kept of a list. -/
def pick {α : Type*} (keep : List ℕ) (l : List α) : List α := keep.filterMap (l[·]?)

theorem mem_of_mem_pick {α : Type*} {keep : List ℕ} {l : List α} {x : α} (inside : x ∈ pick keep l) :
    x ∈ l := by
  obtain ⟨i, -, here⟩ := List.mem_filterMap.mp inside
  exact List.mem_of_getElem? here

/-- To look something up and to pick can be done in either order, if everything is there. -/
theorem pick_filterMap {α β : Type*} {f : α → Option β} {l : List α} (all : ∀ x ∈ l, (f x).isSome)
    (keep : List ℕ) : (pick keep l).filterMap f = pick keep (l.filterMap f) := by
  have here (i : ℕ) : (l.filterMap f)[i]? = l[i]?.bind f := by
    induction l generalizing i with
    | nil => simp
    | cons x l ih =>
        obtain ⟨y, there⟩ := Option.isSome_iff_exists.mp (all x (List.mem_cons_self ..))
        rw [List.filterMap_cons_some there]
        cases i with
        | zero => simp [there]
        | succ i => simpa using ih (fun z inside => all z (List.mem_cons_of_mem _ inside)) i
  unfold pick
  rw [List.filterMap_filterMap]
  exact congrArg (List.filterMap · keep) (funext fun i => (here i).symm)

variable (pace : S → List ((p : Place) × D p) → Option (Pace S Place))

/-- **Each use has a copy of its own.** -/
def owning : Machine (S × List ((p : Place) × D p)) V where
  next x := (pace x.1 x.2).map fun
    | .goes s keep => (s, pick keep x.2)
    | .decides p s keep => (s, ⟨p, (M.fresh x.1 p).decision⟩ :: pick keep x.2)
  seen x := seen x.1

end Deciding

/-- **All uses share the records.** A record has the place that has made it, and a number there. -/
structure Shelf (S K : Type*) {Place : Type*} (D : Place → Type*) where
  state : S
  /-- The records that uses go through, the newest use first. -/
  uses : List (Place × ℕ)
  records : (p : Place) → ℕ → Option (Remembered K (D p))
  /-- The record that the place will use again, if it is still right. -/
  newest : Place → Option ℕ

namespace Shelf

variable {S K Place : Type*} {D : Place → Type*}

/-- What a use sees. -/
def look (x : Shelf S K D) (r : Place × ℕ) : Option ((p : Place) × D p) :=
  (x.records r.1 r.2).map fun kept => ⟨r.1, kept.decision⟩

/-- What all uses see. -/
def view (x : Shelf S K D) : S × List ((p : Place) × D p) := (x.state, x.uses.filterMap x.look)

/-- A number that no use has. -/
def unused (x : Shelf S K D) (_ : Place) : ℕ := (x.uses.map Prod.snd).sum + 1

theorem unused_free (x : Shelf S K D) (p : Place) : (p, x.unused p) ∉ x.uses := fun inside => by
  have less := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Prod.snd) inside)
  simp only [unused] at less
  omega

/-- The old record, if no use goes through it, and otherwise a number that no use has. -/
def inPlaceIfUnused [DecidableEq Place] (x : Shelf S K D) (p : Place) : ℕ :=
  match x.newest p with
  | some n => if (p, n) ∈ x.uses then x.unused p else n
  | none => x.unused p

theorem inPlaceIfUnused_free [DecidableEq Place] (x : Shelf S K D) (p : Place) :
    (p, x.inPlaceIfUnused p) ∉ x.uses := by
  unfold inPlaceIfUnused
  split
  · split
    · exact x.unused_free p
    · next free => exact free
  · exact x.unused_free p

/-- **What may be tidied up after a step**: everything that no use goes through, and what is remembered. -/
structure Tidy (tidy : Shelf S K D → Shelf S K D) : Prop where
  state : ∀ x, (tidy x).state = x.state
  uses : ∀ x, (tidy x).uses = x.uses
  look : ∀ x, ∀ r ∈ x.uses, (tidy x).look r = x.look r
  newest : ∀ x p n kept, (tidy x).newest p = some n → (tidy x).records p n = some kept →
    x.newest p = some n ∧ x.records p n = some kept

theorem Tidy.nothing : Tidy (S := S) (K := K) (D := D) id :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ newest record => ⟨newest, record⟩⟩

/-- Free every record that no use goes through and that its place will not use again. -/
def sweep [DecidableEq Place] (x : Shelf S K D) : Shelf S K D :=
  { x with records := fun p n => if (p, n) ∈ x.uses ∨ x.newest p = some n then x.records p n else none }

theorem sweep_tidy [DecidableEq Place] : Tidy (sweep (S := S) (K := K) (D := D)) where
  state _ := rfl
  uses _ := rfl
  look x r inside := by simp only [look, sweep, inside, true_or, ite_true]
  newest x p n kept newest record := by
    refine ⟨newest, ?_⟩
    have here : (p, n) ∈ x.uses ∨ x.newest p = some n := .inr newest
    simpa only [sweep, here, ite_true] using record

end Shelf

namespace Deciding

variable {S Key Value K Place V : Type*} {D : Place → Type*} [DecidableEq K]
  (M : Deciding S Key Value K D) (pace : S → List ((p : Place) × D p) → Option (Pace S Place))
  (seen : S → V)

/-- The record that a place may use again now. -/
def again (x : Shelf S K D) (p : Place) : Option ℕ :=
  (x.newest p).filter fun n => (x.records p n).any fun kept => M.unmoved x.state kept.stamp

/-- **The machine whose uses share the records.** If it decides anew, `room` says where the new record is
written, and `tidy` says what is left after a step. -/
def sharing [DecidableEq Place] (room : Shelf S K D → Place → ℕ) (tidy : Shelf S K D → Shelf S K D) :
    Machine (Shelf S K D) V where
  next x := (pace x.state x.view.2).map fun
    | .goes s keep => tidy { x with state := s, uses := pick keep x.uses }
    | .decides p s keep =>
        match M.again x p with
        | some n => tidy { x with state := s, uses := (p, n) :: pick keep x.uses }
        | none => tidy {
            state := s
            uses := (p, room x p) :: pick keep x.uses
            records := Function.update x.records p
              (Function.update (x.records p) (room x p) (some (M.fresh x.state p)))
            newest := Function.update x.newest p (some (room x p)) }
  seen x := seen x.state

/-- **The shelf is in order**: each use has its record, and what is remembered is right. -/
structure InOrder (x : Shelf S K D) : Prop where
  there : ∀ r ∈ x.uses, (x.look r).isSome
  right : ∀ p n kept, x.newest p = some n → x.records p n = some kept → M.Right x.state kept

theorem InOrder.tidied {tidy : Shelf S K D → Shelf S K D} (tidies : Shelf.Tidy tidy) {x : Shelf S K D}
    (order : M.InOrder x) : M.InOrder (tidy x) ∧ (tidy x).view = x.view := by
  refine ⟨⟨fun r inside => ?_, fun p n kept newest record => ?_⟩, ?_⟩
  · rw [tidies.uses] at inside
    rw [tidies.look x r inside]
    exact order.there r inside
  · obtain ⟨newest', record'⟩ := tidies.newest x p n kept newest record
    rw [tidies.state]
    exact order.right p n kept newest' record'
  · unfold Shelf.view
    rw [tidies.state, tidies.uses]
    exact congrArg _ (List.filterMap_congr (tidies.look x))

/-- **Uses that share their records go step by step like uses with copies of their own**, if a new record is
written where no use is reading. The run may change the store while a call goes through its equations, and
calls inside it may decide at the same place again. -/
theorem sharing_runs_like_owning [DecidableEq Place] {room : Shelf S K D → Place → ℕ}
    {tidy : Shelf S K D → Shelf S K D}
    (told : ∀ ⦃s held act⦄, pace s held = some act → M.Told s act.state)
    (free : ∀ x p, (p, room x p) ∉ x.uses) (tidies : Shelf.Tidy tidy) (n : ℕ) {x : Shelf S K D}
    (order : M.InOrder x) :
    ((M.sharing pace seen room tidy).run n x).map Shelf.view = (M.owning seen pace).run n x.view := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      have picked (keep : List ℕ) :
          (pick keep x.uses).filterMap x.look = pick keep (x.uses.filterMap x.look) :=
        pick_filterMap order.there keep
      rw [Machine.run_succ, Machine.run_succ]
      have goes_on {y : Shelf S K D} (good : M.InOrder y) :
          ((M.sharing pace seen room tidy).run n (tidy y)).map Shelf.view =
            (M.owning seen pace).run n y.view := by
        obtain ⟨good', same⟩ := InOrder.tidied M tidies good
        rw [ih good', same]
      simp only [sharing, owning]
      change ((Option.map _ (pace x.state x.view.2)).bind _).map _ =
        (Option.map _ (pace x.state x.view.2)).bind _
      cases does : pace x.state x.view.2 with
      | none => rfl
      | some act =>
          have later := told does
          cases act with
          | goes s keep =>
              refine (goes_on (y := { x with state := s, uses := pick keep x.uses })
                ⟨fun r inside => order.there r (mem_of_mem_pick inside), fun p n kept newest record =>
                  (order.right p n kept newest record).later M later⟩).trans ?_
              exact congrArg (fun held => (M.owning seen pace).run n (s, held)) (picked keep)
          | decides p s keep =>
              simp only [Option.map_some, Option.bind_some]
              cases found : M.again x p with
              | some m =>
                  obtain ⟨newest, ok⟩ := Option.filter_eq_some_iff.mp found
                  obtain ⟨kept, record, still⟩ : ∃ kept, x.records p m = some kept ∧
                      M.unmoved x.state kept.stamp = true := by
                    cases record : x.records p m with
                    | none => simp [record] at ok
                    | some kept => exact ⟨kept, rfl, by simpa [record] using ok⟩
                  have fresh := (order.right p m kept newest record).same still
                  have here : x.look (p, m) = some ⟨p, (M.fresh x.state p).decision⟩ := by
                    simp only [Shelf.look, record, Option.map_some, fresh]
                  refine (goes_on (y := { x with state := s, uses := (p, m) :: pick keep x.uses })
                    ⟨fun r inside => ?_, fun p n kept newest record =>
                      (order.right p n kept newest record).later M later⟩).trans ?_
                  · rcases List.mem_cons.mp inside with rfl | inside
                    · exact Option.isSome_iff_exists.mpr ⟨_, here⟩
                    · exact order.there r (mem_of_mem_pick inside)
                  · refine congrArg (fun held => (M.owning seen pace).run n (s, held)) ?_
                    exact (List.filterMap_cons_some here).trans (congrArg _ (picked keep))
              | none =>
                  have others : ∀ r ∈ x.uses, ((Function.update x.records p (Function.update
                      (x.records p) (room x p) (some (M.fresh x.state p)))) r.1 r.2) =
                        x.records r.1 r.2 := by
                    rintro ⟨q, m⟩ inside
                    by_cases same : q = p
                    · subst same
                      have other : m ≠ room x q := fun same => free x q (same ▸ inside)
                      simp only [Function.update_self, Function.update_of_ne other]
                    · simp only [Function.update_of_ne same]
                  have looks : ∀ r ∈ x.uses, (Shelf.look (S := S) ⟨s, (p, room x p) :: pick keep x.uses,
                      Function.update x.records p (Function.update (x.records p) (room x p)
                        (some (M.fresh x.state p))), Function.update x.newest p (some (room x p))⟩ r) =
                          x.look r := fun r inside => congrArg (Option.map _) (others r inside)
                  refine (goes_on ⟨fun r inside => ?_, fun q m kept newest record => ?_⟩).trans ?_
                  · rcases List.mem_cons.mp inside with rfl | inside
                    · simp [Shelf.look]
                    · rw [looks r (mem_of_mem_pick inside)]
                      exact order.there r (mem_of_mem_pick inside)
                  · dsimp only at newest record
                    by_cases same : q = p
                    · subst same
                      rw [Function.update_self] at newest record
                      obtain rfl := Option.some.inj newest
                      rw [Function.update_self] at record
                      obtain rfl := Option.some.inj record
                      exact (M.fresh_right x.state q).later M later
                    · rw [Function.update_of_ne same] at newest record
                      exact (order.right q m kept newest record).later M later
                  · refine congrArg (fun held => (M.owning seen pace).run n (s, held)) ?_
                    refine (List.filterMap_cons_some (b := ⟨p, (M.fresh x.state p).decision⟩)
                      (by simp [Shelf.look])).trans (congrArg _ ?_)
                    exact (List.filterMap_congr fun r inside => looks r (mem_of_mem_pick inside)).trans
                      (picked keep)

end Deciding

end Mettapedia.Machines.VersionedValidation
