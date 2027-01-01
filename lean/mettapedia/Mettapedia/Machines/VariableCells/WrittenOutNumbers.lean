module

public import Mettapedia.Machines.VariableCells.WrittenOutCosts
public import Mettapedia.Machines.VariableCells.CycleCheck

/-!
# The numbers for the check for cycles, written out

`CycleCheck` keeps a number with each cell, so that most bindings need one comparison and no walk. A walk may bring
numbers down, and going back does not undo that. The numbers belong to a branch, and whoever gets a term takes them
with it.

In a store that is written out when somebody looks (`WrittenOut`) the version has a number for each variable, too.
**The law is the same**: a version can stay the base as long as everything that may differ from it is known to have
changed. Going back changes no number. But to bring down the number of a variable that was there at the last look
is a change, and it has to be noted (`OnCells.noteNumber`).

* **`whoever_looks_has_the_numbers`**: then, in any run, whoever looks finds for each of his variables the number that
  it has in the branch at this moment.
* **`whoever_looks_closes_no_cycle`**: with these numbers he goes on as a branch that binds with the test. Every run
  that binds with the test can be done in this way (`every_checked_run`).
* `Stands.note_owes`: such a note costs one entry at the next look. The walk that brings the number down has been at this
  variable anyway.
* `Controls.lowering_not_noted` in `WrittenOutControls`: without the note he finds the old number, which is too high.
  The comparison lets a binding pass that closes a cycle.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

universe u v w w'

variable {X : Type u} {T : Type v} {S : Type w} {N : Type w'} [DecidableEq X]

theorem mem_changed {b : OnCells X T S} {x : X} :
    x ∈ b.changed ↔ x ∈ b.known ∧ (x ∉ oldest b.known b.seen ∨ x ∈ b.notes) := by
  simp [OnCells.changed]

/-- The numbers `now` of the variables of a branch. -/
def numbersOf (b : OnCells X T S) (now : X → ℕ) : Env X ℕ := ⟨b.known, fun x => some (now x)⟩

/-- **The law, for the numbers**: what is neither noted nor new has in the version `v` the number that it has now. -/
def NumbersFit (numbers : DroppingVersions X ℕ N) (b : OnCells X T S) (now : X → ℕ) (v : N) : Prop :=
  Fits numbers v (· ∈ b.changed) (numbersOf b now)

/-- The number of `x` changes. If the variable was there at the last look, this is noted. -/
def OnCells.noteNumber (b : OnCells X T S) (x : X) : OnCells X T S :=
  { b with notes := if x ∈ oldest b.known b.seen ∧ x ∉ b.notes then x :: b.notes else b.notes }

/-- The version of the numbers after an operation. A look writes out the numbers of the same variables as their
contents, as they are at this moment, also for an alternative that goes on by itself. -/
def numbersAfter (numbers : DroppingVersions X ℕ N) (vars : T → List X) (b : OnCells X T S) (now : X → ℕ)
    (v : N) : Op X T → N
  | .escape t => if ∀ y ∈ vars t, y ∈ b.known then
      writeOut numbers (fun x => some (now x)) v b.gone b.changed else v
  | .detach i => match b.left[i]? with
    | none => v
    | some a => writeOut numbers (fun x => some (now x)) v (b.goBackTo a.1 a.2 []).gone
        (b.goBackTo a.1 a.2 []).changed
  | _ => v

section Laws

variable {store : DroppingVersions X T S} {numbers : DroppingVersions X ℕ N} {vars : T → List X} {b : OnCells X T S}
  {s : Separate X T} {now now' : X → ℕ} {v : N}

/-- What may differ may become more, and the branch may have fewer variables. -/
theorem NumbersFit.of {b' : OnCells X T S} (fits : NumbersFit numbers b now v)
    (same : ∀ x ∈ b.known, now' x = now x)
    (old : ∀ x ∈ b'.known, x ∉ b'.changed → x ∈ b.known ∧ x ∉ b.changed) : NumbersFit numbers b' now' v :=
  fun x known unchanged => by
    obtain ⟨here, still⟩ := old x known unchanged
    change numbers.find v x = some (some (now' x))
    rw [same x here]
    exact fits x here still

/-- What was noted stays noted. -/
theorem noted_before {x y : X} (h : y ∈ b.notes) : y ∈ (b.noteNumber x).notes := by
  simp only [OnCells.noteNumber]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

/-- **The note changes nothing for the contents**: the branch stands for the same as before. -/
theorem Stands.note (r : Stands store b s) (x : X) : Stands store (b.noteNumber x) s := by
  refine r.count_more le_rfl ?_ (fun y h => ?_) fun y h _ => noted_before h
  · split
    · next new => exact List.nodup_cons.mpr ⟨new.2, r.order.notes_once⟩
    · exact r.order.notes_once
  · split at h
    · next new => exact (List.mem_cons.mp h).elim (· ▸ new.1) (r.order.notes_seen y)
    · exact r.order.notes_seen y h

/-- **The note costs one entry** at the next look. -/
theorem Stands.note_owes (r : Stands store b s) (x : X) : (b.noteNumber x).owed ≤ b.owed + 1 := by
  have before := changed_length r.order
  have after := changed_length (r.note x).order
  have notes : (b.noteNumber x).notes.length ≤ b.notes.length + 1 := by
    simp only [OnCells.noteNumber]; split <;> simp
  have same : (b.noteNumber x).known.length = b.known.length ∧ (b.noteNumber x).seen = b.seen ∧
      (b.noteNumber x).gone = b.gone ∧ (b.noteNumber x).held = b.held := ⟨rfl, rfl, rfl, rfl⟩
  simp only [OnCells.owed, before, after, same.1, same.2.1, same.2.2.1, same.2.2.2]
  omega

/-- **Bringing a number down keeps the law**, if it is noted. -/
theorem NumbersFit.lower (fits : NumbersFit numbers b now v) (x : X) (l : ℕ) :
    NumbersFit numbers (b.noteNumber x) (Function.update now x l) v := by
  intro y known unchanged
  have unchanged : ¬(y ∉ oldest b.known b.seen ∨ y ∈ (b.noteNumber x).notes) := fun h =>
    unchanged (mem_changed.mpr ⟨known, h⟩)
  rw [not_or, not_not] at unchanged
  have other : y ≠ x := by
    rintro rfl
    refine unchanged.2 ?_
    simp only [OnCells.noteNumber]
    split
    · exact List.mem_cons_self ..
    · next no => exact not_not.mp fun absent => no ⟨unchanged.1, absent⟩
  change numbers.find v y = some (some (Function.update now x l y))
  rw [Function.update_of_ne other]
  refine fits y known fun h => ?_
  rcases (mem_changed.mp h).2 with h | h
  · exact h unchanged.1
  · exact unchanged.2 (noted_before h)

/-- **Going back changes no number**, so the law stays. -/
theorem NumbersFit.goBackTo (fits : NumbersFit numbers b now v) (a : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    NumbersFit numbers (b.goBackTo a.1 a.2 rest) now v := by
  refine fits.of (fun _ _ => rfl) fun x known unchanged => ?_
  have known : x ∈ oldest b.known a.2 := known
  refine ⟨mem_of_oldest known, fun h => unchanged (mem_changed.mpr ⟨known, ?_⟩)⟩
  by_cases seen : x ∈ oldest b.known (min b.seen a.2)
  · rcases (mem_changed.mp h).2 with new | noted
    · exact absurd (oldest_mono (min_le_left _ _) seen) new
    · exact .inr (List.mem_filter.mpr
        ⟨List.mem_dedup.mpr (List.mem_append_left _ noted), by simpa using seen⟩)
  · refine .inl ?_
    change x ∉ oldest (oldest b.known a.2) (min b.seen a.2)
    rwa [oldest_oldest (min_le_right _ _)]

/-- **After a look the version has all numbers as they are now.** -/
theorem NumbersFit.written (r : Stands store b s) (fits : NumbersFit numbers b now v) :
    Fits numbers (writeOut numbers (fun x => some (now x)) v b.gone b.changed) (fun _ => False) (numbersOf b now) :=
  Fits.written fits fun x gone known => mem_changed.mpr ⟨known, .inl (r.order.gone_away x gone)⟩

/-- **Every operation keeps the law**, for the branch and for those that it makes. A new variable can have any
number. -/
theorem NumbersFit.step (r : Stands store b s) (fits : NumbersFit numbers b now v) (op : Op X T)
    (same : ∀ y ∈ b.known, now' y = now y) :
    NumbersFit numbers (b.step store vars op).1 now' (numbersAfter numbers vars b now v op) ∧
      ∀ c ∈ (b.step store vars op).2, NumbersFit numbers c now (numbersAfter numbers vars b now v op) := by
  have stays : NumbersFit numbers b now' v := fits.of same fun x known unchanged => ⟨known, unchanged⟩
  cases op with
  | make x =>
      refine ⟨?_, List.forall_mem_nil _⟩
      simp only [OnCells.step, numbersAfter]
      split
      · exact stays
      · next new =>
          refine fits.of same fun y known unchanged => ?_
          have unchanged : ¬(y ∉ oldest (x :: b.known) b.seen ∨ y ∈ b.notes) := fun h =>
            unchanged (mem_changed.mpr ⟨known, h⟩)
          rw [oldest_cons r.order.seen_le, not_or, not_not] at unchanged
          have old := mem_of_oldest unchanged.1
          exact ⟨old, fun h => (mem_changed.mp h).2.elim (· unchanged.1) unchanged.2⟩
  | bind x t =>
      refine ⟨?_, List.forall_mem_nil _⟩
      simp only [OnCells.step, numbersAfter]
      split
      · refine fits.of same fun y known unchanged => ⟨known, fun h => unchanged (mem_changed.mpr ⟨known, ?_⟩)⟩
        refine (mem_changed.mp h).2.imp id fun noted => ?_
        simp only [OnCells.write]
        split
        · exact List.mem_cons_of_mem _ noted
        · exact noted
      · exact stays
  | back =>
      refine ⟨?_, List.forall_mem_nil _⟩
      simp only [OnCells.step, numbersAfter]
      split
      · exact stays
      · next a rest _ => exact stays.goBackTo a rest
  | escape t =>
      simp only [OnCells.step, numbersAfter]
      split
      · have all := fits.written r
        refine ⟨fun x known _ => ?_, fun c h => ?_⟩
        · change numbers.find _ x = some (some (now' x))
          rw [same x known]
          exact all x known not_false
        · obtain rfl := List.mem_singleton.mp h
          exact fun x known _ => all x (List.mem_of_mem_filter known) not_false
      · exact ⟨stays, List.forall_mem_nil _⟩
  | copy t =>
      refine ⟨stays, fun c h => ?_⟩
      simp only [OnCells.step] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact fun x known unchanged => absurd (mem_changed.mpr ⟨known, .inl (by simp [oldest_none])⟩) unchanged
      · cases h
  | detach i =>
      cases here : b.left[i]? with
      | none =>
          simp only [OnCells.step, numbersAfter, here]
          exact ⟨stays, List.forall_mem_nil _⟩
      | some a =>
          obtain ⟨e, -, finds⟩ := forall₂_getElem? r.left here
          have there : Stands store (b.goBackTo a.1 a.2 []) ⟨e, []⟩ :=
            r.goBackTo (List.mem_of_getElem? here) finds (List.forall_mem_nil _) .nil (List.forall_mem_nil _) .nil
          have all := (fits.goBackTo a []).written there
          simp only [OnCells.step, numbersAfter, here]
          refine ⟨fun x known unchanged => ?_, fun c h => ?_⟩
          · have inside : x ∈ oldest b.known a.2 := by
              by_contra young
              exact unchanged (mem_changed.mpr ⟨known, .inl young⟩)
            change numbers.find _ x = some (some (now' x))
            rw [same x (mem_of_oldest inside)]
            exact all x inside not_false
          · obtain rfl := List.mem_singleton.mp h
            exact fun x known _ => all x known not_false
  | tidy =>
      refine ⟨?_, List.forall_mem_nil _⟩
      simp only [OnCells.step, OnCells.tidy, numbersAfter]
      split <;> exact stays
  | read x | leave | cut n => exact ⟨stays, List.forall_mem_nil _⟩

end Laws

/-- **A run with numbers.** `KeepsNumbers b now v`: the branch `b` has come about by operations and by bringing numbers
down. Its numbers are `now`, and `v` is the version of the numbers that was written out last. A run may also be
followed to a branch that somebody has got (`handed`). -/
inductive KeepsNumbers (store : DroppingVersions X T S) (numbers : DroppingVersions X ℕ N) (vars : T → List X) :
    OnCells X T S → (X → ℕ) → N → Prop
  /-- At the start there is no variable. -/
  | start (now : X → ℕ) : KeepsNumbers store numbers vars { base := store.start } now numbers.start
  /-- An operation. If it makes a variable, this can have any number. -/
  | step {b : OnCells X T S} {now now' : X → ℕ} {v : N} (op : Op X T) : KeepsNumbers store numbers vars b now v →
      (∀ y ∈ b.known, now' y = now y) →
      KeepsNumbers store numbers vars (b.step store vars op).1 now' (numbersAfter numbers vars b now v op)
  /-- Whoever gets a term, and an alternative that goes on by itself. -/
  | handed {b c : OnCells X T S} {now : X → ℕ} {v : N} (op : Op X T) : KeepsNumbers store numbers vars b now v →
      c ∈ (b.step store vars op).2 → KeepsNumbers store numbers vars c now (numbersAfter numbers vars b now v op)
  /-- The number of a variable changes, and this is noted. -/
  | lower {b : OnCells X T S} {now : X → ℕ} {v : N} (x : X) (l : ℕ) : KeepsNumbers store numbers vars b now v →
      KeepsNumbers store numbers vars (b.noteNumber x) (Function.update now x l) v

section Runs

variable {store : DroppingVersions X T S} {numbers : DroppingVersions X ℕ N} {vars : T → List X} {b : OnCells X T S}
  {now : X → ℕ} {v : N}

/-- **The law holds in every run**, and every branch stands for one with separate environments. -/
theorem KeepsNumbers.fits (keeps : KeepsNumbers store numbers vars b now v) :
    (∃ s, Stands store b s) ∧ NumbersFit numbers b now v := by
  induction keeps with
  | start now =>
      refine ⟨⟨{}, ?_⟩, fun _ known => nomatch known⟩
      cases begin_stands store with
      | cons first _ => exact first
  | step op _ same ih =>
      obtain ⟨⟨s, r⟩, fits⟩ := ih
      exact ⟨⟨_, (step_stands r op).1⟩, (fits.step r op same).1⟩
  | handed op _ made ih =>
      obtain ⟨⟨s, r⟩, fits⟩ := ih
      refine ⟨?_, (fits.step r op fun _ _ => rfl).2 _ made⟩
      obtain ⟨i, here⟩ := List.getElem?_of_mem made
      obtain ⟨m, -, stands⟩ := forall₂_getElem? (step_stands (vars := vars) r op).2 here
      exact ⟨m, stands⟩
  | lower x l _ ih =>
      obtain ⟨⟨s, r⟩, fits⟩ := ih
      exact ⟨⟨s, r.note x⟩, fits.lower x l⟩

/-- **Whoever looks has the right numbers.** In any run, whatever numbers were brought down and whatever was undone
before: whoever gets to look finds for each of his variables the number that it has in the branch at this moment. -/
theorem whoever_looks_has_the_numbers (keeps : KeepsNumbers store numbers vars b now v) {op : Op X T}
    (looks : op.looks = true) {c : OnCells X T S} (made : c ∈ (b.step store vars op).2) {x : X}
    (known : x ∈ c.known) : numbers.find (numbersAfter numbers vars b now v op) x = some (some (now x)) := by
  obtain ⟨⟨s, r⟩, fits⟩ := keeps.fits
  refine (fits.step r op fun _ _ => rfl).2 c made x known fun changed => ?_
  have nothing : c.changed = [] := by
    have fresh (known : List X) (v : S) : (OnCells.fromVersion (T := T) known v).changed = [] :=
      List.filter_eq_nil_iff.mpr fun x h => by
        simp [OnCells.fromVersion, oldest_all le_rfl, show x ∈ known from h]
    cases op with
    | escape t =>
        simp only [OnCells.step] at made
        split at made
        · obtain rfl := List.mem_singleton.mp made
          exact fresh _ _
        · cases made
    | detach i =>
        simp only [OnCells.step] at made
        split at made
        · cases made
        · obtain rfl := List.mem_singleton.mp made
          exact fresh _ _
    | _ => cases looks
  rw [nothing] at changed
  cases changed

/-- **And he closes no cycle.** A branch binds with the test of `CycleCheck`, with the numbers `n`, and notes when it
brings a number down. Whoever gets to look goes on as a branch that binds with this test, and the numbers that count
for his variables are those that he finds in his version. So `no_cycle_in_any_run` speaks of him, too. -/
theorem whoever_looks_closes_no_cycle {s : Separate X T} {n : Numbers X T} (r : Stands store b s)
    (checked : Checked vars s n) (keeps : KeepsNumbers store numbers vars b n.cell v) {op : Op X T}
    (looks : op.looks = true) {c : OnCells X T S} (made : c ∈ (b.step store vars op).2) :
    ∃ m, Stands store c m ∧ Checked vars m n ∧
      ∀ x ∈ c.known, numbers.find (numbersAfter numbers vars b n.cell v op) x = some (some (n.cell x)) := by
  obtain ⟨i, here⟩ := List.getElem?_of_mem made
  obtain ⟨m, there, stands⟩ := forall₂_getElem? (step_stands (vars := vars) r op).2 here
  exact ⟨m, stands, checked.handed (List.mem_of_getElem? there), fun x known =>
    whoever_looks_has_the_numbers keeps looks made known⟩

/-- All numbers of a branch may be brought down at once, one after the other. -/
theorem KeepsNumbers.renumber {s : Separate X T} (keeps : KeepsNumbers store numbers vars b now v)
    (r : Stands store b s) (now' : X → ℕ) : ∃ b', Stands store b' s ∧ KeepsNumbers store numbers vars b' now' v := by
  have some : ∀ xs : List X, ∃ b', Stands store b' s ∧ b'.known = b.known ∧
      KeepsNumbers store numbers vars b' (fun y => if y ∈ xs then now' y else now y) v := by
    intro xs
    induction xs with
    | nil => exact ⟨b, r, rfl, by simpa using keeps⟩
    | cons x xs ih =>
        obtain ⟨b', r', same, keeps'⟩ := ih
        have one : Function.update (fun y => if y ∈ xs then now' y else now y) x (now' x) =
            fun y => if y ∈ x :: xs then now' y else now y := by
          funext y
          by_cases h : y = x
          · subst h; simp
          · simp [h]
        exact ⟨b'.noteNumber x, r'.note x, same, one ▸ keeps'.lower x (now' x)⟩
  obtain ⟨b', r', same, keeps'⟩ := some b.known
  exact ⟨_, (step_stands (vars := vars) r' (.cut 0)).1,
    keeps'.step (.cut 0) fun y known => by simp [show y ∈ b.known from same ▸ known]⟩

/-- **Every run that binds with the test can be done like this**, by a branch on cells that notes when it brings a
number down. So for each of them `whoever_looks_closes_no_cycle` says something. -/
theorem every_checked_run (store : DroppingVersions X T S) (numbers : DroppingVersions X ℕ N) {s : Separate X T}
    {n : Numbers X T} (checked : Checked vars s n) :
    ∃ b v, Stands store b s ∧ KeepsNumbers store numbers vars b n.cell v := by
  induction checked with
  | start cell term =>
      cases begin_stands store with
      | cons first _ => exact ⟨_, _, first, .start cell⟩
  | make l _ unknown _ ih =>
      obtain ⟨b, v, r, keeps⟩ := ih
      refine ⟨_, _, (step_stands r _).1, keeps.step _ fun y known => Function.update_of_ne ?_ _ _⟩
      rintro rfl
      exact unknown (r.known ▸ known)
  | build _ _ ih => exact ih
  | renumber _ _ _ ih =>
      obtain ⟨b, v, r, keeps⟩ := ih
      obtain ⟨b', r', keeps'⟩ := keeps.renumber r _
      exact ⟨b', v, r', keeps'⟩
  | forget _ _ _ ih => exact ih
  | first _ _ _ _ _ _ ih | compare _ _ _ _ _ _ ih | other _ _ _ ih =>
      obtain ⟨b, v, r, keeps⟩ := ih
      exact ⟨_, _, (step_stands r _).1, keeps.step _ fun _ _ => rfl⟩
  | walk _ _ _ _ _ _ _ _ _ _ ih =>
      obtain ⟨b, v, r, keeps⟩ := ih
      obtain ⟨b', r', keeps'⟩ := keeps.renumber r _
      exact ⟨_, _, (step_stands r' _).1, keeps'.step _ fun _ _ => rfl⟩
  | handed _ made ih =>
      obtain ⟨b, v, r, keeps⟩ := ih
      obtain ⟨i, here⟩ := List.getElem?_of_mem made
      obtain ⟨c, there, stands⟩ := forall₂_getElem? (R := flip (Stands store))
        (step_stands (vars := vars) r _).2.flip here
      exact ⟨c, _, stands, keeps.handed _ (List.mem_of_getElem? there)⟩

end Runs

end Mettapedia.Machines.VariableCells
