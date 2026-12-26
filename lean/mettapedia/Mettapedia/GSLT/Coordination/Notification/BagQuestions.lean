module

public import Mettapedia.GSLT.Coordination.Notification.LeastWakePolicy
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Minimal
public import Mathlib.Tactic.FinCases

/-!
# Which arrivals and departures concern a question to a bag

A shared state is a bag (a multiset) of atoms, one of which arrives or leaves at a time. A waiter
asks a **question**: the bags at which it can proceed. This module computes the least wake policy of
`LeastWakePolicy` for the shapes that such questions have. The bags may be restricted to a set
`allowed`; `free` is the system with every bag.

## One pattern

* `one_arrive_iff`, `one_leave`: "there is an atom that matches" is told of an arrival exactly when
  the arriving atom matches **and** the rest of some allowed bag holds no match, and never of a
  departure. Where every bag is allowed the second condition holds by itself (`free_one_arrive`).
  Whether the atom is then read or taken makes no difference to who is told.
* `one_not_in_vain`: a sleeper told by this rule can proceed at that moment.

## An absence

* `none_leave_iff`, `none_arrive`: "no atom matches" is told exactly of the departure of a matching
  atom, under the same condition.

The two are the two directions of one fact: `enables_leave_iff_not` turns departures into arrivals
for the opposite question.

## Several patterns, and any question that more atoms cannot spoil

* `arrive_iff_minimal`: for a question that stays answered when atoms are added, an arrival concerns
  the waiter exactly when the atom belongs to a minimal bag that answers it. A departure never does
  (`leave_of_monotone`).
* `guarded_arrive_iff`: a rule that needs one atom for each of several patterns, together satisfying a
  relation, and that tolerates no atom matching a further pattern, is told of an arrival exactly when
  the atom is one of the atoms of some solution that the absence tolerates. For independent patterns
  (`all_arrive_iff`) this is: the atom matches one of them **and each of the others can be matched at
  all**.
* `guarded_leave`, `guarded_leave_iff`: of a departure it is told at most when the atom matches the
  absent pattern of some such solution, and exactly then if the absence does not depend on the
  solution.

## Alternatives and combinations

* `Enables.of_combination`: whatever is built from questions by "and" and "or" is concerned at most by
  what concerns a part. So a notifier may be told the parts and need not understand the whole.
* `any_one_arrive`: for alternatives of one pattern each this is exact.

## An index by heads

* `head_told`, `head_price`: a notifier that keeps only the head of each pattern tells all patterns with
  the head of the arriving atom. No wake-up is lost, and those told in vain are exactly the patterns
  with this head that do not match.
* `key_exact`: where a key decides what matches, keeping the key tells nobody in vain.

## Conditions that cannot be dropped

* `Controls.always_answered`: if every allowed bag already holds a match, no arrival need be told.
* `Controls.unsatisfiable_rest`: if another pattern can never be matched, no arrival need be told.
* `Controls.absorbed_alternative`: with the alternatives "`b`" and "`a` and `b`", the arrival of `a`
  need never be told, though `a` concerns the second.
* `Controls.shared_reading`: if two patterns may read the same atom, the same thing happens inside one
  rule.
* `Controls.join_in_vain`, `Controls.absence_in_vain`: with two patterns, or an absence, a notifier that
  does not look at the bag tells sleepers in vain, and cannot avoid it.

## Why a hint

* `exact_clerk_infinite`: somebody who hears of every arrival and departure and has to **say** whether
  the waiter can proceed must count, so no finite memory is enough, even for one pattern. To give a
  hint, the pattern is enough. The bag itself is the memory, and the waiter looks at it.

## Scope

One atom arrives or leaves at a time; patterns are arbitrary predicates on atoms, and nothing is said
about how a match is found.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Notification

universe u v w

/-- One atom comes or goes. -/
inductive Change (α : Type u) where
  | arrive (a : α)
  | leave (a : α)

/-- A question to a bag: the bags at which the waiter can proceed. -/
abbrev Question (α : Type u) := Multiset α → Prop

/-- Bags that change by one atom at a time and stay among the allowed ones. -/
def bags {α : Type u} [DecidableEq α] (allowed : Set (Multiset α)) :
    WaitSystem (Multiset α) (Change α) (Question α) where
  start := allowed
  can s
    | .arrive a => a ::ₘ s ∈ allowed
    | .leave a => a ∈ s ∧ s.erase a ∈ allowed
  after s
    | .arrive a => a ::ₘ s
    | .leave a => s.erase a
  enabled q s := q s

namespace Bags

variable {α : Type u} [DecidableEq α] {allowed : Set (Multiset α)} {q : Question α} {a : α}

/-- Every bag is allowed. -/
abbrev free : WaitSystem (Multiset α) (Change α) (Question α) := bags Set.univ

theorem occurs_iff {s : Multiset α} : (bags allowed).Occurs s ↔ s ∈ allowed := by
  constructor
  · intro occurs
    cases occurs with
    | start member => exact member
    | @after s e _ possible =>
        cases e with
        | arrive a => exact possible
        | leave a => exact possible.2
  · exact fun member => WaitSystem.Occurs.start (W := bags allowed) member

/-- An arrival concerns the waiter exactly when it answers the question at some allowed bag. -/
theorem enables_arrive_iff :
    (bags allowed).Enables q (.arrive a) ↔
      ∃ s, s ∈ allowed ∧ a ::ₘ s ∈ allowed ∧ ¬ q s ∧ q (a ::ₘ s) := by
  simp only [WaitSystem.Enables, WaitSystem.EnablesAt, occurs_iff]
  exact Iff.rfl

/-- A departure concerns the waiter exactly when the atom stood in the way at some allowed bag. -/
theorem enables_leave_iff :
    (bags allowed).Enables q (.leave a) ↔
      ∃ s, s ∈ allowed ∧ a ::ₘ s ∈ allowed ∧ ¬ q (a ::ₘ s) ∧ q s := by
  simp only [WaitSystem.Enables, WaitSystem.EnablesAt, occurs_iff]
  constructor
  · rintro ⟨s, member, ⟨inside, left⟩, cannot, can⟩
    refine ⟨s.erase a, left, ?_, ?_, can⟩
    · rwa [Multiset.cons_erase inside]
    · rwa [Multiset.cons_erase inside]
  · rintro ⟨s, member, whole, cannot, can⟩
    exact ⟨a ::ₘ s, whole, ⟨Multiset.mem_cons_self a s, by rwa [Multiset.erase_cons_head]⟩, cannot,
      by change q ((a ::ₘ s).erase a); rwa [Multiset.erase_cons_head]⟩

/-- **Departures are arrivals for the opposite question.** -/
theorem enables_leave_iff_not :
    (bags allowed).Enables q (.leave a) ↔ (bags allowed).Enables (fun s => ¬ q s) (.arrive a) := by
  rw [enables_leave_iff, enables_arrive_iff]
  simp only [not_not]
  exact exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => and_comm

/-! ## One pattern, and an absence -/

/-- Some atom matches. -/
def one (p : α → Prop) : Question α := fun s => ∃ b ∈ s, p b

/-- No atom matches. -/
def none (p : α → Prop) : Question α := fun s => ∀ b ∈ s, ¬ p b

/-- **One pattern, arrivals.** The arriving atom matches, and it can arrive where nothing does yet. -/
theorem one_arrive_iff {p : α → Prop} :
    (bags allowed).Enables (one p) (.arrive a) ↔
      p a ∧ ∃ s, s ∈ allowed ∧ a ::ₘ s ∈ allowed ∧ ∀ b ∈ s, ¬ p b := by
  rw [enables_arrive_iff]
  constructor
  · rintro ⟨s, member, whole, cannot, b, inside, matched⟩
    have unmatched : ∀ b ∈ s, ¬ p b := fun b inside matched => cannot ⟨b, inside, matched⟩
    rcases Multiset.mem_cons.mp inside with rfl | inside
    · exact ⟨matched, s, member, whole, unmatched⟩
    · exact absurd matched (unmatched b inside)
  · rintro ⟨matched, s, member, whole, unmatched⟩
    exact ⟨s, member, whole, fun ⟨b, inside, also⟩ => unmatched b inside also, a,
      Multiset.mem_cons_self a s, matched⟩

/-- One pattern is never concerned by a departure. -/
theorem one_leave {p : α → Prop} : ¬ (bags allowed).Enables (one p) (.leave a) := by
  rw [enables_leave_iff]
  rintro ⟨s, -, -, cannot, b, inside, matched⟩
  exact cannot ⟨b, Multiset.mem_cons_of_mem inside, matched⟩

/-- **An absence, departures.** The departing atom matches, and it can leave where nothing else
does. -/
theorem none_leave_iff {p : α → Prop} :
    (bags allowed).Enables (none p) (.leave a) ↔
      p a ∧ ∃ s, s ∈ allowed ∧ a ::ₘ s ∈ allowed ∧ ∀ b ∈ s, ¬ p b := by
  have opposite : (fun s => ¬ none p s) = one p := by
    funext s
    simp [none, one]
  rw [enables_leave_iff_not, opposite, one_arrive_iff]

/-- An absence is never concerned by an arrival. -/
theorem none_arrive {p : α → Prop} : ¬ (bags allowed).Enables (none p) (.arrive a) := by
  rw [enables_arrive_iff]
  rintro ⟨s, -, -, cannot, can⟩
  exact cannot fun b inside => can b (Multiset.mem_cons_of_mem inside)

/-- Where every bag is allowed, one pattern is told exactly of the atoms that match. -/
theorem free_one_arrive {p : α → Prop} : free.Enables (one p) (.arrive a) ↔ p a := by
  rw [one_arrive_iff]
  exact ⟨And.left, fun matched => ⟨matched, 0, trivial, trivial, by simp⟩⟩

/-- Where every bag is allowed, an absence is told exactly of the departures of what matches. -/
theorem free_none_leave {p : α → Prop} : free.Enables (none p) (.leave a) ↔ p a := by
  rw [none_leave_iff]
  exact ⟨And.left, fun matched => ⟨matched, 0, trivial, trivial, by simp⟩⟩

/-- **With one pattern nobody is woken in vain**: at every bag at which the waiter cannot proceed, an
arrival that concerns it lets it proceed at once. -/
theorem one_not_in_vain {p : α → Prop} (concerned : (bags allowed).Enables (one p) (.arrive a))
    (s : Multiset α) : one p (a ::ₘ s) :=
  ⟨a, Multiset.mem_cons_self a s, (one_arrive_iff.mp concerned).1⟩

/-! ## Questions that more atoms cannot spoil -/

/-- If more atoms never spoil the answer, no departure concerns the waiter. -/
theorem leave_of_monotone (keeps : Monotone q) : ¬ (bags allowed).Enables q (.leave a) := by
  rw [enables_leave_iff]
  rintro ⟨s, -, -, cannot, can⟩
  exact cannot (keeps (Multiset.le_cons_self s a) can)

/-- **If more atoms never spoil the answer, an arrival concerns the waiter exactly when the atom
belongs to a minimal bag that answers the question.** -/
theorem arrive_iff_minimal (keeps : Monotone q) :
    free.Enables q (.arrive a) ↔ ∃ needs, Minimal q needs ∧ a ∈ needs := by
  rw [enables_arrive_iff]
  constructor
  · rintro ⟨s, -, -, cannot, can⟩
    obtain ⟨needs, below, minimal⟩ := exists_minimal_le_of_wellFoundedLT q _ can
    refine ⟨needs, minimal, ?_⟩
    by_contra outside
    exact cannot (keeps ((Multiset.le_cons_of_notMem outside).mp below) minimal.prop)
  · rintro ⟨needs, minimal, inside⟩
    refine ⟨needs.erase a, trivial, trivial, minimal.not_prop_of_lt (Multiset.erase_lt.mpr inside), ?_⟩
    rw [Multiset.cons_erase inside]
    exact minimal.prop

/-! ## Several patterns and an absence -/

section Guarded

variable {ι : Type v} [Fintype ι]

/-- The bag of the atoms chosen for the patterns, one occurrence for each. -/
def chosen (f : ι → α) : Multiset α := Finset.univ.val.map f

omit [DecidableEq α] in
theorem mem_chosen {f : ι → α} {b : α} : b ∈ chosen f ↔ ∃ i, f i = b := by simp [chosen]

omit [DecidableEq α] in
theorem card_chosen (f : ι → α) : (chosen f).card = Fintype.card ι := by
  simp [chosen, Finset.card_univ]

/-- A rule with several patterns and an absence: atoms can be chosen, one occurrence for each pattern,
that together satisfy `joint`, and no atom of the bag is one that this choice does not tolerate. -/
def guarded (joint : (ι → α) → Prop) (absent : (ι → α) → α → Prop) : Question α :=
  fun s => ∃ f, joint f ∧ chosen f ≤ s ∧ ∀ b ∈ s, ¬ absent f b

variable {joint : (ι → α) → Prop} {absent : (ι → α) → α → Prop}

/-- **Several patterns and an absence, arrivals.** The atom is one of those of a solution that its own
absence tolerates. -/
theorem guarded_arrive_iff :
    free.Enables (guarded joint absent) (.arrive a) ↔
      ∃ f, joint f ∧ (∀ i, ¬ absent f (f i)) ∧ ∃ i, f i = a := by
  rw [enables_arrive_iff]
  constructor
  · rintro ⟨s, -, -, cannot, f, solves, below, tolerated⟩
    refine ⟨f, solves, fun i => tolerated _ (Multiset.mem_of_le below (mem_chosen.mpr ⟨i, rfl⟩)), ?_⟩
    by_contra outside
    exact cannot ⟨f, solves, (Multiset.le_cons_of_notMem (mt mem_chosen.mp outside)).mp below,
      fun b inside => tolerated b (Multiset.mem_cons_of_mem inside)⟩
  · rintro ⟨f, solves, tolerated, i, rfl⟩
    have inside : f i ∈ chosen f := mem_chosen.mpr ⟨i, rfl⟩
    refine ⟨(chosen f).erase (f i), trivial, trivial, ?_, f, solves, ?_, ?_⟩
    · rintro ⟨g, -, below, -⟩
      have fewer := Multiset.card_lt_card (lt_of_le_of_lt below (Multiset.erase_lt.mpr inside))
      rw [card_chosen, card_chosen] at fewer
      exact lt_irrefl _ fewer
    · rw [Multiset.cons_erase inside]
    · rw [Multiset.cons_erase inside]
      intro b member
      obtain ⟨j, rfl⟩ := mem_chosen.mp member
      exact tolerated j

/-- **Several patterns and an absence, departures.** The waiter is concerned at most when the atom is
one that some solution, tolerated by its own absence, does not tolerate. -/
theorem guarded_leave (concerned : (bags allowed).Enables (guarded joint absent) (.leave a)) :
    ∃ f, joint f ∧ (∀ i, ¬ absent f (f i)) ∧ absent f a := by
  obtain ⟨s, -, -, cannot, f, solves, below, tolerated⟩ := enables_leave_iff.mp concerned
  refine ⟨f, solves, fun i => tolerated _ (Multiset.mem_of_le below (mem_chosen.mpr ⟨i, rfl⟩)), ?_⟩
  by_contra harmless
  refine cannot ⟨f, solves, below.trans (Multiset.le_cons_self s a), fun b inside => ?_⟩
  rcases Multiset.mem_cons.mp inside with rfl | inside
  · exact harmless
  · exact tolerated b inside

/-- If the absence does not depend on the solution, the converse holds as well. -/
theorem guarded_leave_iff {excluded : α → Prop} :
    free.Enables (guarded joint fun _ => excluded) (.leave a) ↔
      excluded a ∧ ∃ f, joint f ∧ ∀ i, ¬ excluded (f i) := by
  constructor
  · intro concerned
    obtain ⟨f, solves, tolerated, isExcluded⟩ := guarded_leave concerned
    exact ⟨isExcluded, f, solves, tolerated⟩
  · rintro ⟨isExcluded, f, solves, tolerated⟩
    refine enables_leave_iff.mpr ⟨chosen f, trivial, trivial, ?_, f, solves, le_rfl, ?_⟩
    · rintro ⟨g, -, -, clear⟩
      exact clear a (Multiset.mem_cons_self a _) isExcluded
    · intro b member
      obtain ⟨i, rfl⟩ := mem_chosen.mp member
      exact tolerated i

/-- One occurrence for each of several independent patterns. -/
def all (p : ι → α → Prop) : Question α := guarded (fun f => ∀ i, p i (f i)) fun _ _ => False

/-- **Independent patterns.** The atom matches one of them, and every other can be matched at all. -/
theorem all_arrive_iff {p : ι → α → Prop} :
    free.Enables (all p) (.arrive a) ↔ (∃ i, p i a) ∧ ∀ i, ∃ b, p i b := by
  classical
  rw [all, guarded_arrive_iff]
  constructor
  · rintro ⟨f, solves, -, i, rfl⟩
    exact ⟨⟨i, solves i⟩, fun j => ⟨f j, solves j⟩⟩
  · rintro ⟨⟨i, matched⟩, others⟩
    choose f solves using others
    refine ⟨Function.update f i a, fun j => ?_, fun _ impossible => impossible, i, by simp⟩
    by_cases same : j = i
    · subst same
      simpa using matched
    · simpa [Function.update_of_ne same] using solves j

end Guarded

/-! ## Alternatives and combinations -/

/-- **Whatever is built by "and" and "or" is concerned at most by what concerns a part.** `combine` is
any combination that does not turn from true to false when more of the parts hold. -/
theorem Enables.of_combination {ι : Type v} {parts : ι → Question α} {combine : (ι → Prop) → Prop}
    (monotone : Monotone combine) {e : Change α}
    (concerned : (bags allowed).Enables (fun s => combine fun i => parts i s) e) :
    ∃ i, (bags allowed).Enables (parts i) e := by
  obtain ⟨s, occurs, possible, cannot, can⟩ := concerned
  by_contra nobody
  refine cannot (monotone (fun i after => ?_) can)
  by_contra before
  exact nobody ⟨i, s, occurs, possible, before, after⟩

/-- One of several questions is answered. -/
def any {ι : Type v} (parts : ι → Question α) : Question α := fun s => ∃ i, parts i s

/-- Alternatives are concerned at most by what concerns one of them. -/
theorem any_enables {ι : Type v} {parts : ι → Question α} {e : Change α}
    (concerned : (bags allowed).Enables (any parts) e) : ∃ i, (bags allowed).Enables (parts i) e :=
  Enables.of_combination (combine := fun holds => ∃ i, holds i)
    (fun _ _ more held => held.imp fun i => more i) concerned

/-- For alternatives of one pattern each this is exact. -/
theorem any_one_arrive {ι : Type v} {p : ι → α → Prop} :
    free.Enables (any fun i => one (p i)) (.arrive a) ↔ ∃ i, p i a := by
  have same : (any fun i => one (p i)) = one fun b => ∃ i, p i b := by
    funext s
    simp only [any, one, eq_iff_iff]
    exact ⟨fun ⟨i, b, inside, matched⟩ => ⟨b, inside, i, matched⟩,
      fun ⟨b, inside, i, matched⟩ => ⟨i, b, inside, matched⟩⟩
  rw [same, free_one_arrive]

/-! ## An index by the head of a pattern -/

section Index

variable {P : Type v} {H : Type w} (found : P → α → Prop)

/-- Waiters that are patterns; each waits for one atom that it matches. -/
def patterns : WaitSystem (Multiset α) (Change α) P := free.byQuestion fun r => one (found r)

theorem patterns_arrive {r : P} : (patterns found).Enables r (.arrive a) ↔ found r a :=
  (free.byQuestion_enables _).trans free_one_arrive

theorem patterns_leave {r : P} : ¬ (patterns found).Enables r (.leave a) := fun concerned =>
  one_leave ((free.byQuestion_enables fun r => one (found r)).mp concerned)

variable {found} {head : P → H} {headOf : α → H}

/-- **Who is told when only the head is kept.** If a pattern matches only atoms with its own head, a
notifier that has kept the heads tells all patterns with the head of the arriving atom, provided that
some pattern at all matches the atom. -/
theorem head_told (sound : ∀ r b, found r b → head r = headOf b) {h : H} :
    (patterns found).OfClass head h (.arrive a) ↔ h = headOf a ∧ ∃ r, found r a := by
  constructor
  · rintro ⟨r, rfl, concerned⟩
    have matched := (patterns_arrive found).mp concerned
    exact ⟨sound r a matched, r, matched⟩
  · rintro ⟨rfl, r, matched⟩
    exact ⟨r, sound r a matched, (patterns_arrive found).mpr matched⟩

open scoped Classical in
/-- **The price of keeping only the head**: of the patterns present, those that match are told, and in
vain exactly those that have the head of the atom and do not match it. -/
theorem head_price (sound : ∀ r b, found r b → head r = headOf b) (some : ∃ r, found r a)
    (present : Finset P) :
    (present.filter fun r => (patterns found).OfClass head (head r) (.arrive a)).card =
      (present.filter fun r => found r a).card +
        (present.filter fun r => head r = headOf a ∧ ¬ found r a).card := by
  rw [WaitSystem.card_told]
  simp only [patterns_arrive, head_told sound, some, and_true]

/-- If a key of the pattern decides which atoms match, the key is an exact note. -/
theorem key_exact {key : P → H} {keyOf : α → H} (decides : ∀ r b, found r b ↔ key r = keyOf b) :
    (patterns found).Exact key fun k e => ∃ b, e = .arrive b ∧ k = keyOf b := by
  refine (patterns found).exact_iff.mpr fun r e => ?_
  cases e with
  | arrive b =>
      rw [patterns_arrive, decides]
      constructor
      · rintro ⟨c, same, equal⟩
        cases same
        exact equal
      · exact fun equal => ⟨b, rfl, equal⟩
  | leave b =>
      constructor
      · rintro ⟨c, impossible, -⟩
        cases impossible
      · exact fun concerned => absurd concerned (patterns_leave found)

end Index

/-! ## Why a hint -/

/-- Somebody who hears of every change and keeps a memory of them. -/
structure Clerk (α : Type u) (M : Type w) where
  first : M
  hear : M → Change α → M

/-- What a clerk remembers after some changes. -/
def Clerk.recall {M : Type w} (c : Clerk α M) (changes : List (Change α)) : M :=
  changes.foldl c.hear c.first

/-- The bag after some changes, from the empty one. -/
def bagAfter (changes : List (Change α)) : Multiset α :=
  changes.foldl (free (α := α)).after 0

theorem bagAfter_arrivals (a : α) (n m : ℕ) (few : m ≤ n) :
    bagAfter (List.replicate n (.arrive a) ++ List.replicate m (.leave a)) =
      Multiset.replicate (n - m) a := by
  have come : ∀ (n : ℕ) (s : Multiset α),
      (List.replicate n (Change.arrive a)).foldl (free (α := α)).after s = Multiset.replicate n a + s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        intro s
        rw [List.replicate_succ, List.foldl_cons, ih]
        change Multiset.replicate n a + (a ::ₘ s) = _
        rw [Multiset.replicate_succ, Multiset.add_cons, Multiset.cons_add]
  have go : ∀ (m k : ℕ), m ≤ k →
      (List.replicate m (Change.leave a)).foldl (free (α := α)).after (Multiset.replicate k a) =
        Multiset.replicate (k - m) a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        intro k few
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [List.replicate_succ, List.foldl_cons]
        change (List.replicate m (Change.leave a)).foldl _ ((Multiset.replicate (k + 1) a).erase a) = _
        rw [Multiset.replicate_succ, Multiset.erase_cons_head, ih k (by omega)]
        congr 1
        omega
  rw [bagAfter, List.foldl_append, come, add_zero, go m n few]

/-- **To say whether the waiter can proceed, one must count.** If a clerk who hears of every arrival
and departure can always tell from its memory whether an atom matching `p` is there, its memory is
infinite, as soon as `p` matches anything. -/
theorem exact_clerk_infinite {M : Type w} (c : Clerk α M) (claims : M → Prop) {p : α → Prop} (matched : p a)
    (exact : ∀ n m, m ≤ n →
      (claims (c.recall (List.replicate n (.arrive a) ++ List.replicate m (.leave a))) ↔
        one p (bagAfter (List.replicate n (.arrive a) ++ List.replicate m (.leave a))))) :
    Infinite M := by
  refine Infinite.of_injective (fun n : ℕ => c.recall (List.replicate n (.arrive a))) ?_
  have apart : ∀ n m : ℕ, n < m → c.recall (List.replicate n (.arrive a)) ≠
      c.recall (List.replicate m (.arrive a)) := by
    intro n m less same
    have alike : c.recall (List.replicate n (.arrive a) ++ List.replicate n (.leave a)) =
        c.recall (List.replicate m (.arrive a) ++ List.replicate n (.leave a)) := by
      simp only [Clerk.recall, List.foldl_append] at same ⊢
      rw [same]
    have gone := exact n n le_rfl
    have still := exact m n less.le
    rw [alike, bagAfter_arrivals a n n le_rfl, Nat.sub_self] at gone
    rw [bagAfter_arrivals a m n less.le] at still
    have there : one p (Multiset.replicate (m - n) a) :=
      ⟨a, Multiset.mem_replicate.mpr ⟨by omega, rfl⟩, matched⟩
    obtain ⟨b, inside, -⟩ := gone.mp (still.mpr there)
    simp at inside
  intro n m same
  rcases lt_trichotomy n m with less | equal | more
  · exact absurd same (apart n m less)
  · exact equal
  · exact absurd same.symm (apart m n more)

/-! ## Conditions that cannot be dropped -/

namespace Controls

/-- If every allowed bag holds a match already, no arrival need be told, matching or not. -/
theorem always_answered (c : α) (p : α → Prop) (matched : p c) (a : α) :
    ¬ (bags {s : Multiset α | c ∈ s}).Enables (one p) (.arrive a) := by
  rw [one_arrive_iff]
  rintro ⟨-, s, member, -, unmatched⟩
  exact unmatched c member matched

/-- If another pattern can never be matched, no arrival need be told. -/
theorem unsatisfiable_rest (a : α) :
    ¬ free.Enables (all ![(· = a), fun _ => False]) (.arrive a) := by
  rw [all_arrive_iff]
  rintro ⟨-, others⟩
  obtain ⟨b, impossible⟩ := others 1
  simp at impossible

/-- With the other pattern satisfiable the arrival must be told. -/
theorem satisfiable_rest (a b : α) : free.Enables (all ![(· = a), (· = b)]) (.arrive a) := by
  rw [all_arrive_iff]
  exact ⟨⟨0, rfl⟩, fun i => by fin_cases i <;> simp⟩

/-- "`b`, or `a` and `b`" is a question about `b` alone: the arrival of `a` need never be told, though
it concerns the second alternative taken by itself. -/
theorem absorbed_alternative (a b : α) (distinct : a ≠ b) :
    ¬ free.Enables (any ![one (· = b), all ![(· = a), (· = b)]]) (.arrive a) ∧
      free.Enables (all ![(· = a), (· = b)]) (.arrive a) := by
  refine ⟨?_, satisfiable_rest a b⟩
  rw [enables_arrive_iff]
  rintro ⟨s, -, -, cannot, i, can⟩
  refine cannot ⟨0, ?_⟩
  have answered : b ∈ a ::ₘ s := by
    fin_cases i
    · obtain ⟨c, inside, rfl⟩ := can
      exact inside
    · obtain ⟨f, solves, below, -⟩ := can
      have second : f 1 = b := solves 1
      exact Multiset.mem_of_le below (mem_chosen.mpr ⟨1, second⟩)
  rcases Multiset.mem_cons.mp answered with same | inside
  · exact absurd same.symm distinct
  · exact ⟨b, inside, rfl⟩

/-- Two patterns that may read the same atom: "an `a` or a `b`" and "a `b`". The arrival of `a` need
never be told, since where it helps a `b` is there and answers both. -/
theorem shared_reading (a b : α) (distinct : a ≠ b) :
    ¬ free.Enables (fun s : Multiset α => (∃ x ∈ s, x = a ∨ x = b) ∧ ∃ y ∈ s, y = b) (.arrive a) := by
  rw [enables_arrive_iff]
  rintro ⟨s, -, -, cannot, -, y, inside, rfl⟩
  rcases Multiset.mem_cons.mp inside with same | inside
  · exact distinct same.symm
  · exact cannot ⟨⟨y, inside, Or.inr rfl⟩, y, inside, rfl⟩

/-- With two patterns a sleeper is told in vain: at the empty bag the arrival of `a` concerns the
waiter and does not let it proceed. A notifier that looks at the bag need not tell it. -/
theorem join_in_vain (a b : α) :
    free.Enables (all ![(· = a), (· = b)]) (.arrive a) ∧
      ¬ free.EnablesAt 0 (all ![(· = a), (· = b)]) (.arrive a) := by
  refine ⟨satisfiable_rest a b, ?_⟩
  rintro ⟨-, -, -, f, -, below, -⟩
  have few : (chosen f).card ≤ (a ::ₘ (0 : Multiset α)).card := Multiset.card_le_card below
  rw [card_chosen] at few
  simp at few

/-- With an absence as well: one of two matching atoms leaves, and the other is still there. -/
theorem absence_in_vain (a : α) :
    free.Enables (none (· = a)) (.leave a) ∧
      ¬ free.EnablesAt {a, a} (none (· = a)) (.leave a) := by
  refine ⟨free_none_leave.mpr rfl, ?_⟩
  rintro ⟨-, -, -, clear⟩
  refine clear a ?_ rfl
  change a ∈ Multiset.erase {a, a} a
  simp

/-- An absence that depends on the solution can be told in vain at every bag: the waiter needs a `c`
while there is no `a`, or an `a`. The departure of `a` is one that the first solution waits for, and it
never lets the waiter proceed. -/
theorem dependent_absence (a c : α) (distinct : a ≠ c) :
    let joint : (Fin 1 → α) → Prop := fun f => f 0 = c ∨ f 0 = a
    let absent : (Fin 1 → α) → α → Prop := fun f b => f 0 = c ∧ b = a
    (∃ f, joint f ∧ (∀ i, ¬ absent f (f i)) ∧ absent f a) ∧
      ¬ free.Enables (guarded joint absent) (.leave a) := by
  intro joint absent
  refine ⟨⟨fun _ => c, Or.inl rfl, fun i h => distinct h.2.symm, rfl, rfl⟩, ?_⟩
  rw [enables_leave_iff]
  rintro ⟨s, -, -, cannot, -⟩
  refine cannot ⟨fun _ => a, Or.inr rfl, ?_, fun b _ h => distinct h.1⟩
  rw [Multiset.le_iff_count]
  intro b
  simp only [chosen, Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton,
    Multiset.count_singleton, Multiset.count_cons]
  split_ifs <;> omega

/-- Telling nobody loses a wake-up, as soon as there is an atom to wait for. -/
theorem silence_loses (a : α) :
    ¬ (free (α := α)).NoLostWakeup fun _ _ _ => False := by
  intro safe
  obtain ⟨s, needed⟩ := free_one_arrive (p := (· = a)) (a := a) |>.mpr rfl
  exact ((free (α := α)).noLostWakeup_iff.mp safe) s _ _ needed

end Controls

end Bags

end Mettapedia.GSLT.Coordination.Notification
