module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Order
public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules

/-!
# Waiting rules at a space that keeps its order

In `WaitingRules` the atoms are in a bag, and of two atoms that match either can be the one that a rule takes. Here they
stand in a line, in the order in which they came, and a rule that waits for one atom takes the first that it wants.
Which of the rules goes next, and with which alternative a `choose` goes on, is left open. Its steps are steps of the
bag (`inLine_within`), so the laws of `WaitingRules` on runs hold here too, and in addition:

* **a rule passes over what it doesn't want** and isn't held up by it (`not_held_up`);
* **what is passed over keeps its place** (`passed_over_keeps_its_place`);
* **the oldest first** (`takes_in_order`, `takes_the_oldest`), for atoms that each rule wants all or none of.

This is what an Erlang process does with its mailbox (`ErlangReceive.server_not_held_up`,
`ErlangReceive.server_passes_over`, `ErlangReceive.serving_inOrder`). In the bag the first of the three holds too. There
are no places in it to keep (`Interaction.no_places_in_a_bag`), and no order of the atoms is the one in which they are
taken (`Controls.a_bag_has_no_order`).

It is a model of a space that is kept and searched in this order. That an engine does so is a question about its code; a
program that needs the order of its messages should say so, for example with numbers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.WaitingInLine

open Interaction WaitingRules
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

universe u v

variable {D : Type v} {T : Type u}

/-! ## Rules that take one atom -/

/-- What comes of the waiting rule `a` when it fires with the row `r`. -/
def firingOf : Agent T → Rule (Lbl D T) → Rule (Lbl D T)
  | .await t, r => linearRule (.await t) r
  | .whenever t, r => wheneverRule t r
  | .choose ts, r => linearRule (.choose ts) r

/-- The waiting rule has the alternative `t`. -/
def Offers : Agent T → T → Prop
  | .await t, t' => t' = t
  | .whenever t, t' => t' = t
  | .choose ts, t' => t' ∈ ts

theorem fires_iff {rows : T → Rule (Lbl D T) → Prop} {ρ : Rule (Lbl D T)} :
    Fires rows ρ ↔ ∃ a t r, Offers a t ∧ rows t r ∧ ρ = firingOf a r := by
  constructor
  · rintro (⟨row⟩ | ⟨row⟩ | ⟨member, row⟩)
    · exact ⟨.await _, _, _, rfl, row, rfl⟩
    · exact ⟨.whenever _, _, _, rfl, row, rfl⟩
    · exact ⟨.choose _, _, _, member, row, rfl⟩
  · rintro ⟨a, t, r, offers, row, rfl⟩
    cases a with
    | await t' => cases offers; exact .await row
    | whenever t' => cases offers; exact .whenever row
    | choose ts => exact .choose offers row

theorem firingOf_redex (a : Agent T) (r : Rule (Lbl D T)) : (firingOf a r).redex = .agent a ::ₘ r.redex := by
  cases a with
  | whenever t => exact wheneverRule_redex t r
  | _ => exact linearRule_redex _ r

theorem atoms_of_firing (P : D → Prop) [DecidablePred P] (a : Agent T) (r : Rule (Lbl D T)) :
    (firingOf a r).take.filter (Atom P) = r.take.filter (Atom P) := by
  cases a with
  | whenever t => rfl
  | _ => exact Multiset.filter_cons_of_neg _ id

variable (gives : T → D → Multiset (Lbl D T))

/-- The rule `t` takes the atom `d`, and `gives t d` is what comes. -/
def takesOne (t : T) (d : D) : Rule (Lbl D T) := ⟨{.data d}, 0, gives t d, fun _ => false⟩

variable (wants : T → D → Prop)

/-- Each rule takes one atom that it wants. -/
def oneEach (t : T) (r : Rule (Lbl D T)) : Prop := ∃ d, wants t d ∧ r = takesOne gives t d

variable [∀ t, DecidablePred (wants t)]

/-- The first atom in the line that `t` wants is `d`. -/
def FirstFor (l : List (Lbl D T)) (t : T) (d : D) : Prop :=
  ∃ rest, l.filter (fun x => Atom (wants t) x) = .data d :: rest

/-- The firing takes the first atom that is wanted by the alternative with which its rule goes on. -/
def TakesFirst (l : List (Lbl D T)) (ρ : Rule (Lbl D T)) : Prop :=
  ∃ a t d, Offers a t ∧ FirstFor wants l t d ∧ ρ = firingOf a (takesOne gives t d)

variable [DecidableEq D] [DecidableEq T]

/-- **Waiting rules where the atoms stand in a line.** -/
abbrev spaceInLine : Interaction (List (Lbl D T)) (Lbl D T) :=
  onLine (Fires (oneEach gives wants)) (TakesFirst gives wants)

/-- Each step is one of the bag. -/
theorem inLine_within :
    Within (spaceInLine gives wants) (stores (oneEach gives wants)) (fun l => (l : Multiset (Lbl D T))) :=
  onLine_within _ _

theorem inLine_exact : (spaceInLine gives wants).Exact := onLine_exact _ _

theorem inLine_places : (spaceInLine gives wants).KeepsPlaces id := onLine_places _ _

variable {gives wants}

omit [DecidableEq D] [DecidableEq T] in
theorem firstFor_of_mem {l : List (Lbl D T)} {t : T} {d : D} (there : .data d ∈ l) (wanted : wants t d) :
    ∃ d', FirstFor wants l t d' ∧ wants t d' ∧ .data d' ∈ l := by
  have here : .data d ∈ l.filter (fun x => Atom (wants t) x) :=
    List.mem_filter.mpr ⟨there, decide_eq_true (show Atom (wants t) (.data d) from wanted)⟩
  obtain ⟨x, rest, first⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem here)
  have inside : x ∈ l.filter (fun x => Atom (wants t) x) := first ▸ List.mem_cons_self
  obtain ⟨member, kind⟩ := List.mem_filter.mp inside
  cases x with
  | data d' => exact ⟨d', ⟨rest, first⟩, of_decide_eq_true kind, member⟩
  | agent a => exact (of_decide_eq_true kind).elim

/-- **A rule isn't held up by what it doesn't want.** If it waits, and an atom is there that one of its alternatives
wants, it can fire with this alternative, whatever stands before the atom. It takes the first that the alternative
wants. -/
theorem not_held_up {l : List (Lbl D T)} {a : Agent T} {t : T} {d : D} (waits : .agent a ∈ l) (offers : Offers a t)
    (there : .data d ∈ l) (wanted : wants t d) : ∃ d' l', FirstFor wants l t d' ∧ wants t d' ∧
      (spaceInLine gives wants).Step l (firingOf a (takesOne gives t d')) l' := by
  obtain ⟨d', first, wanted', there'⟩ := firstFor_of_mem there wanted
  refine ⟨d', _, first, wanted', fires_iff.mpr ⟨a, t, _, offers, ⟨d', wanted', rfl⟩, rfl⟩, ⟨?_, fun x _ => ?_⟩,
    ⟨a, t, d', offers, first, rfl⟩, _, _, Multiset.coe_toList _, Multiset.coe_toList _, rfl⟩
  · rw [firingOf_redex]
    exact cons_le_of_mem (Multiset.mem_coe.mpr waits) (by simp [takesOne, Rule.redex])
      (Multiset.singleton_le.mpr (Multiset.mem_coe.mpr there'))
  · cases a <;> rfl

/-- So wherever a rule can fire in the bag, one can here. -/
theorem inLine_answers : (spaceInLine gives wants).Answers (Fires (oneEach gives wants)) := by
  intro l ρ fires ready
  obtain ⟨a, t, _, offers, ⟨d, wanted, rfl⟩, rfl⟩ := fires_iff.mp fires
  have there : ∀ x ∈ (firingOf a (takesOne gives t d)).redex, x ∈ l := fun x member =>
    Multiset.mem_coe.mp (Multiset.mem_of_le ready.1 member)
  rw [firingOf_redex] at there
  obtain ⟨d', l', _, _, step⟩ := not_held_up (gives := gives) (there _ (Multiset.mem_cons_self _ _)) offers
    (there (.data d) (by simp [takesOne, Rule.redex])) wanted
  exact ⟨_, l', step.1, step⟩

/-- **What is passed over keeps its place**: the atoms that nobody wants stand after every run as before, and behind
them those that came. -/
theorem passed_over_keeps_its_place {P : D → Prop} [DecidablePred P] (unwanted : ∀ t d, P d → ¬ wants t d)
    {l l' : List (Lbl D T)} {steps : List (Rule (Lbl D T))} (run : (spaceInLine gives wants).Run l steps l') :
    ∃ came : List (Lbl D T), l'.filter (fun x => Atom P x) = l.filter (fun x => Atom P x) ++ came ∧
      came.length = made (Atom P) steps := by
  refine passed_over_in_place (inLine_places gives wants) (fun _ => Multiset.coe_countP _ _)
    ((inLine_exact gives wants).leaves _) run fun ρ member => ?_
  rintro ⟨x, taken', kind⟩
  obtain ⟨_, _, step⟩ := run.step_of_mem member
  obtain ⟨a, t, _, _, ⟨d, wanted, rfl⟩, rfl⟩ := fires_iff.mp step.1
  have inside : x ∈ (firingOf a (takesOne gives t d)).take.filter (Atom P) := Multiset.mem_filter.mpr ⟨taken', kind⟩
  rw [atoms_of_firing] at inside
  obtain rfl := Multiset.mem_singleton.mp (Multiset.mem_filter.mp inside).1
  exact unwanted t d kind wanted

/-- **The oldest first**, for the atoms that `t` wants, if every rule wants all of them or none. -/
theorem takes_in_order {t : T} (alike : ∀ t', (∀ d, wants t' d ↔ wants t d) ∨ ∀ d, wants t' d → ¬ wants t d) :
    (spaceInLine gives wants).InOrder id (Atom (wants t)) := by
  refine onLine_inOrder fun l ρ fires _ ⟨a, t', d, _, ⟨rest, first⟩, same⟩ => ?_
  subst same
  have inside : Lbl.data d ∈ l.filter (fun x => Atom (wants t') x) := first ▸ List.mem_cons_self
  have wanted : wants t' d := of_decide_eq_true (List.mem_filter.mp inside).2
  rcases alike t' with same | other
  · refine ⟨[.data d], rest, ?_, ?_⟩
    · rw [List.singleton_append, ← first]
      exact List.filter_congr fun x _ => by
        cases x with
        | data d' => exact decide_eq_decide.mpr (same d').symm
        | agent _ => rfl
    · rw [atoms_of_firing]
      exact (Multiset.filter_eq_self.mpr fun x member => by
        obtain rfl := Multiset.mem_singleton.mp member
        exact (same d).mp wanted).symm
  · refine ⟨[], _, rfl, ?_⟩
    rw [atoms_of_firing]
    exact (Multiset.filter_eq_nil.mpr fun x member => by
      obtain rfl := Multiset.mem_singleton.mp member
      exact other d wanted).symm

/-- So whoever takes one of these atoms takes the oldest. -/
theorem takes_the_oldest {t : T} (alike : ∀ t', (∀ d, wants t' d ↔ wants t d) ∨ ∀ d, wants t' d → ¬ wants t d)
    {l l' : List (Lbl D T)} {ρ : Rule (Lbl D T)} (step : (spaceInLine gives wants).Step l ρ l')
    (takes : Takes (Atom (wants t)) ρ) {x : Lbl D T} {rest : List (Lbl D T)}
    (first : l.filter (fun x => Atom (wants t) x) = x :: rest) : x ∈ ρ.take :=
  (takes_in_order alike).oldest step takes first

/-! ## A program

Four messages and a rule that wants those of the kind `a`: `(x 1)`, `(a 2)`, `(x 3)`, `(a 4)`. What follows the firing
goes to another space. -/

namespace Controls

/-- The atom `(x n)` is `(false, n)`, and `(a n)` is `(true, n)`. -/
abbrev Mail : Type := Bool × ℕ

def x (n : ℕ) : Lbl Mail Unit := .data (false, n)

def a (n : ℕ) : Lbl Mail Unit := .data (true, n)

def isA (_ : Unit) (d : Mail) : Prop := d.1 = true

instance : ∀ t, DecidablePred (isA t) := fun _ d => inferInstanceAs (Decidable (d.1 = true))

def nothing (_ : Unit) (_ : Mail) : Multiset (Lbl Mail Unit) := 0

/-- The firing with `(a n)`. -/
abbrev gets (n : ℕ) : Rule (Lbl Mail Unit) := firingOf (.await ()) (takesOne nothing () (true, n))

/-- **Whatever the order**: it gets the first `a`, and the others keep their places. No other firing is possible. -/
theorem first_a :
    (spaceInLine nothing isA).Step [x 1, a 2, x 3, a 4, .agent (.await ())] (gets 2) [x 1, x 3, a 4] ∧
      ∀ ρ l, (spaceInLine nothing isA).Step [x 1, a 2, x 3, a 4, .agent (.await ())] ρ l → ρ = gets 2 := by
  have goes : FirstFor isA [x 1, a 2, x 3, a 4, .agent (.await ())] () (true, 2) := ⟨[a 4], by decide⟩
  refine ⟨⟨fires_iff.mpr ⟨.await (), (), _, rfl, ⟨(true, 2), rfl, rfl⟩, rfl⟩, by decide,
    ⟨.await (), (), _, rfl, goes, rfl⟩, [.agent (.await ()), a 2], [], rfl, rfl, by decide⟩, ?_⟩
  rintro ρ l step
  obtain ⟨b, _, d, _, ⟨rest, first⟩, rfl⟩ := step.2.2.1
  obtain ⟨rest', first'⟩ := goes
  have : (Lbl.data d : Lbl Mail Unit) = .data (true, 2) := (List.cons.inj (first.symm.trans first')).1
  cases this
  have there : Lbl.agent b ∈ [x 1, a 2, x 3, a 4, Lbl.agent (.await ())] := by
    have := (inLine_exact nothing isA).finds.all_there step (x := .agent b) (by
      rw [firingOf_redex]
      exact Multiset.mem_cons_self _ _)
    exact Multiset.mem_coe.mp this
  obtain rfl : b = .await () := by simpa [x, a] using there
  rfl

/-- **In a bag either `a` can be the one**, and no order of the atoms is the order in which they are taken. -/
theorem a_bag_has_no_order (line : Multiset (Lbl Mail Unit) → List (Lbl Mail Unit))
    (inLine : ∀ M : Multiset (Lbl Mail Unit), M.countP (Atom (isA ())) = (line M).countP fun x => Atom (isA ()) x) :
    ¬ (stores (oneEach nothing isA)).InOrder line (Atom (isA ())) := by
  have rule : ∀ n, Fires (oneEach nothing isA) (gets n) := fun n =>
    fires_iff.mpr ⟨.await (), (), _, rfl, ⟨(true, n), rfl, rfl⟩, rfl⟩
  exact (waiting_open _).no_order inLine (waiting_exact _).finds (s := {a 2, a 4, .agent (.await ())}) (rule 2) (rule 4)
    (by decide) (by decide) ⟨a 2, by decide, rfl⟩ ⟨a 4, by decide, rfl⟩ (by decide)

end Controls

#print axioms fires_iff
#print axioms inLine_within
#print axioms not_held_up
#print axioms inLine_answers
#print axioms passed_over_keeps_its_place
#print axioms takes_in_order
#print axioms takes_the_oldest
#print axioms Controls.first_a
#print axioms Controls.a_bag_has_no_order

end Mettapedia.GSLT.Coordination.InteractionLaws.WaitingInLine
