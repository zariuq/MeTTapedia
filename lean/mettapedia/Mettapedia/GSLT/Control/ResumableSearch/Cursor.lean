module

public import Mettapedia.Machines.LevinSearch
public import Mettapedia.Machines.ResumableSearchRunner
public import Mettapedia.Data.List.EraseDups

/-!
# Resumable enumeration of all witnesses

Search observes the witnesses of a nondeterministic semantics and is no part of it. A
*presentation* lists the witnesses of a specification through finite descriptions: given an
amount of work, a description offers finitely many candidates. A *schedule* decides which
descriptions receive how much work in each round. Work bounds belong to the schedule, never to
the specification. A *cursor* is the state of the observation: the rounds done and the
witnesses published so far, each once, in order of discovery. A round is a finite computation
returning the new evidence and the residual cursor.

- **Soundness** (`Cursor.sound`): every published witness is valid.
- **Eventual discovery** (`Cursor.eventually`, `Presentation.eventually`): under a covering
  schedule, or a fair schedule with persistent offers, every valid witness is published after
  finitely many further rounds of any cursor. Witnesses are compared as whole data, so two
  witnesses with one endpoint are published separately.
- **Resumption** (`Cursor.resume_add`, `Cursor.resume_eq_start`, `Cursor.published_prefix`,
  `Cursor.later_iff`): pausing anywhere gives the uninterrupted run, published witnesses keep
  their places, and the witnesses published later are exactly the valid ones not yet published.
- **Bounded misses** (`publishedUpTo_congr`, `no_bounded_decision`): a bounded run sees only the
  offers it scheduled, so no bounded run decides the absence of a witness.
- **Exhaustion** (`Cursor.exhausts_iff`, `closed_of_finite`): actual exhaustion is stability
  under every later round. It needs a certificate from outside the run, such as finitely many
  descriptions whose offers stop growing at a known work.
- **Fair schedules**: dovetailing a listing (`Schedule.diagonal_covers`) and Levin's allocation
  over a Kraft family (`Schedule.levin_fair`). A legal depth-first schedule can starve a
  witness (`Examples.sequential_starves`).
- **One answer** (`levin_first`): the existing first-answer Levin search returns the first
  publication of the all-witness cursor on Levin's allocation, and every witness, not only the
  first, is published within Levin's bound for its own description (`levin_bound`).
- **Guidance** (`Presentation.guided`, `guided_published`): checked proposals run beside a complete
  presentation; whatever the proposals, the eventually published witnesses are the valid ones,
  and proposals can only bring a publication forward.
- The cursor is a lawful search of `ResumableSearchRunner` (`asSearch_lawful`), so its committed
  single-path execution is the existing machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch

universe u v w

/-! ## Presentations -/

/-- **A presentation** of the witnesses of a specification `Valid`. Given work `n`, a finite
description `d` offers the finite list `offer d n`. Every offered candidate is valid, and every
valid witness is offered by some description at some work. Nothing here asks that the offers be
computed; `Presentation.Effective` asks that. -/
structure Presentation (D : Type u) (W : Type v) (Valid : W → Prop) where
  offer : D → Nat → List W
  sound : ∀ d n w, w ∈ offer d n → Valid w
  complete : ∀ w, Valid w → ∃ d n, w ∈ offer d n

/-- **Proposals**: sound offers that need not be complete, such as a heuristic guide. -/
structure Proposals (E : Type u) (W : Type v) (Valid : W → Prop) where
  offer : E → Nat → List W
  sound : ∀ e n w, w ∈ offer e n → Valid w

/-- Offers that survive more work. -/
def Persistent {D : Type u} {W : Type v} (offer : D → Nat → List W) : Prop :=
  ∀ d n m, n ≤ m → ∀ x ∈ offer d n, x ∈ offer d m

namespace Proposals

variable {E : Type u} {W : Type v} {Valid : W → Prop}

/-- Arbitrary candidates, filtered by a sound checker. A wrong guess costs work and is never
offered. -/
def checked {C : Type w} (guide : E → Nat → List C) (check : C → Option W)
    (sound : ∀ c x, check c = some x → Valid x) : Proposals E W Valid where
  offer e n := (guide e n).filterMap check
  sound e n x member := by
    obtain ⟨c, _, read⟩ := List.mem_filterMap.mp member
    exact sound c x read

end Proposals

namespace Presentation

variable {D : Type u} {E : Type u} {W : Type v} {Valid : W → Prop}

/-- **A guided presentation**: proposals beside a complete presentation. -/
def guided (P : Presentation D W Valid) (G : Proposals E W Valid) : Presentation (E ⊕ D) W Valid where
  offer
    | .inl e, n => G.offer e n
    | .inr d, n => P.offer d n
  sound
    | .inl e, n, x, member => G.sound e n x member
    | .inr d, n, x, member => P.sound d n x member
  complete x valid := by
    obtain ⟨d, n, member⟩ := P.complete x valid
    exact ⟨.inr d, n, member⟩

/-- **Dependent composition.** A first presentation chooses `a`; a family of presentations
then lists witnesses at `a`. A composite description is a description of `a` with its work
and a description at `a`; the composite work is the work at `a`. -/
def sigma {A : Type v} {B : A → Type w} {ValidA : A → Prop} {ValidB : ∀ a, B a → Prop}
    (P : Presentation D A ValidA) (Q : ∀ a, Presentation E (B a) (ValidB a)) :
    Presentation (D × Nat × E) (Σ a, B a) (fun x => ValidA x.1 ∧ ValidB x.1 x.2) where
  offer g n := (P.offer g.1 g.2.1).flatMap fun a => ((Q a).offer g.2.2 n).map fun b => ⟨a, b⟩
  sound g n x member := by
    obtain ⟨a, first, rest⟩ := List.mem_flatMap.mp member
    obtain ⟨b, second, rfl⟩ := List.mem_map.mp rest
    exact ⟨P.sound _ _ _ first, (Q a).sound _ _ _ second⟩
  complete x valid := by
    obtain ⟨a, b⟩ := x
    obtain ⟨d, m, first⟩ := P.complete a valid.1
    obtain ⟨e, n, second⟩ := (Q a).complete b valid.2
    exact ⟨(d, m, e), n, List.mem_flatMap.mpr ⟨a, first, List.mem_map.mpr ⟨b, second, rfl⟩⟩⟩

end Presentation

/-! ## Schedules -/

/-- **A schedule**: in each round, finitely many descriptions receive an amount of work. -/
abbrev Schedule (D : Type u) := Nat → List (D × Nat)

namespace Schedule

variable {D : Type u} {E : Type u}

/-- Every description receives every amount of work in some round. -/
def Covers (s : Schedule D) : Prop := ∀ d n, ∃ r, (d, n) ∈ s r

/-- **Fairness**: every description eventually receives at least any given amount of work. -/
def Fair (s : Schedule D) : Prop := ∀ d n, ∃ r m, n ≤ m ∧ (d, m) ∈ s r

theorem Covers.fair {s : Schedule D} (covers : s.Covers) : s.Fair := by
  intro d n
  obtain ⟨r, member⟩ := covers d n
  exact ⟨r, n, le_rfl, member⟩

/-- **Dovetailing** over a listing of descriptions: round `r` gives the description listed at
`k` the work `r - k`, for every `k ≤ r`. -/
def diagonal (listing : Nat → Option D) : Schedule D := fun r =>
  (List.range (r + 1)).filterMap fun k => (listing k).map fun d => (d, r - k)

theorem mem_diagonal {listing : Nat → Option D} {r : Nat} {d : D} {n : Nat} :
    (d, n) ∈ diagonal listing r ↔ ∃ k ≤ r, listing k = some d ∧ n = r - k := by
  simp only [diagonal, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, below, read⟩
    cases listed : listing k with
    | none => simp [listed] at read
    | some d' =>
        simp only [listed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        exact ⟨k, by omega, listed, rfl⟩
  · rintro ⟨k, below, listed, rfl⟩
    exact ⟨k, by omega, by simp [listed]⟩

/-- A listing onto the descriptions is dovetailed into a covering schedule. -/
theorem diagonal_covers {listing : Nat → Option D} (onto : ∀ d, ∃ k, listing k = some d) :
    (diagonal listing).Covers := by
  intro d n
  obtain ⟨k, listed⟩ := onto d
  exact ⟨k + n, mem_diagonal.mpr ⟨k, by omega, listed, by omega⟩⟩

open Mettapedia.Machines.LevinSearch (Family)

/-- **Levin's allocation**: in round `r`, each member of length at most `r` works
`2^(r - length)`. Only the lengths of the family are read, never its searchers. -/
def levin {ι : Type u} {α : Type v} (F : Family ι α) : Schedule ι := fun r =>
  (F.upTo r).map fun m => (m, 2 ^ (r - F.length m))

theorem mem_levin {ι : Type u} {α : Type v} {F : Family ι α} {r : Nat} {m : ι} {n : Nat} :
    (m, n) ∈ levin F r ↔ F.length m ≤ r ∧ n = 2 ^ (r - F.length m) := by
  simp only [levin, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨m', member, rfl, rfl⟩
    exact ⟨(F.upTo_exact r m').mp member, rfl⟩
  · rintro ⟨fits, rfl⟩
    exact ⟨m, (F.upTo_exact r m).mpr fits, rfl, rfl⟩

/-- Levin's allocation is fair: member `m` works at least `n` in round `length m + ⌈log₂ n⌉`. -/
theorem levin_fair {ι : Type u} {α : Type v} (F : Family ι α) : (levin F).Fair := by
  intro m n
  refine ⟨F.length m + Nat.clog 2 n, 2 ^ Nat.clog 2 n, Nat.le_pow_clog (by norm_num) n, ?_⟩
  exact mem_levin.mpr ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]⟩

/-- The work Levin's allocation grants in a round is the round's cost in `LevinSearch`. -/
theorem levin_work {ι : Type u} {α : Type v} (F : Family ι α) (r : Nat) :
    ((levin F r).map Prod.snd).sum = F.phaseCost r := by
  simp [levin, Family.phaseCost, Function.comp_def]

/-- A **depth-first** schedule spends every round on one description. -/
def sequential (first : D) : Schedule D := fun r => [(first, r)]

/-- Two schedules run side by side. -/
def interleave (s : Schedule E) (t : Schedule D) : Schedule (E ⊕ D) := fun r =>
  (s r).map (fun g => (.inl g.1, g.2)) ++ (t r).map (fun g => (.inr g.1, g.2))

end Schedule

/-! ## Rounds of a presentation -/

section Rounds

variable {D : Type u} {W : Type v} {Valid : W → Prop}

/-- The candidates of one round, in schedule order. -/
def batchOf (P : Presentation D W Valid) (s : Schedule D) (r : Nat) : List W :=
  (s r).flatMap fun grant => P.offer grant.1 grant.2

theorem mem_batchOf {P : Presentation D W Valid} {s : Schedule D} {r : Nat} {x : W} :
    x ∈ batchOf P s r ↔ ∃ d n, (d, n) ∈ s r ∧ x ∈ P.offer d n := by
  simp only [batchOf, List.mem_flatMap]
  constructor
  · rintro ⟨⟨d, n⟩, granted, offered⟩
    exact ⟨d, n, granted, offered⟩
  · rintro ⟨d, n, granted, offered⟩
    exact ⟨(d, n), granted, offered⟩

theorem batchOf_sound (P : Presentation D W Valid) (s : Schedule D) {r : Nat} {x : W}
    (member : x ∈ batchOf P s r) : Valid x := by
  obtain ⟨d, n, _, offered⟩ := mem_batchOf.mp member
  exact P.sound d n x offered

theorem batchOf_complete (P : Presentation D W Valid) {s : Schedule D} (covers : s.Covers)
    {x : W} (valid : Valid x) : ∃ r, x ∈ batchOf P s r := by
  obtain ⟨d, n, offered⟩ := P.complete x valid
  obtain ⟨r, granted⟩ := covers d n
  exact ⟨r, mem_batchOf.mpr ⟨d, n, granted, offered⟩⟩

theorem batchOf_complete_of_fair (P : Presentation D W Valid) {s : Schedule D} (fair : s.Fair)
    (keep : Persistent P.offer) {x : W} (valid : Valid x) : ∃ r, x ∈ batchOf P s r := by
  obtain ⟨d, n, offered⟩ := P.complete x valid
  obtain ⟨r, m, enough, granted⟩ := fair d n
  exact ⟨r, mem_batchOf.mpr ⟨d, m, granted, keep d n m enough x offered⟩⟩

end Rounds

/-! ## Cursors -/

section Cursor

variable {W : Type v} [DecidableEq W] (batch : Nat → List W)

/-- The witnesses published by the first `r` rounds, each once, in order of discovery. -/
def publishedUpTo (r : Nat) : List W := ((List.range r).flatMap batch).eraseDups

theorem mem_publishedUpTo {r : Nat} {x : W} : x ∈ publishedUpTo batch r ↔ ∃ i < r, x ∈ batch i := by
  simp [publishedUpTo, List.mem_eraseDups, List.mem_flatMap, List.mem_range]

theorem nodup_publishedUpTo (r : Nat) : (publishedUpTo batch r).Nodup := List.nodup_eraseDups _

/-- A round appends the new candidates of that round, each once. -/
theorem publishedUpTo_succ (r : Nat) :
    publishedUpTo batch (r + 1) =
      publishedUpTo batch r ++ ((batch r).removeAll (publishedUpTo batch r)).eraseDups := by
  rw [publishedUpTo, List.range_succ, List.flatMap_append, List.eraseDups_append]
  simp [publishedUpTo, List.removeAll]

/-- **A cursor**: the rounds done and the witnesses published so far. -/
structure Cursor where
  round : Nat
  published : List W
  history : published = publishedUpTo batch round

variable {batch}

namespace Cursor

/-- **Start**: no round done, nothing published. -/
def start : Cursor batch := ⟨0, [], by simp [publishedUpTo]⟩

/-- The new evidence of the current round: its candidates not yet published, each once. -/
def fresh (c : Cursor batch) : List W := ((batch c.round).removeAll c.published).eraseDups

theorem extend (c : Cursor batch) : c.published ++ c.fresh = publishedUpTo batch (c.round + 1) := by
  rw [publishedUpTo_succ, ← c.history]
  rfl

/-- **One finite round**: the new evidence and the residual cursor. -/
def advance (c : Cursor batch) : List W × Cursor batch :=
  (c.fresh, ⟨c.round + 1, c.published ++ c.fresh, c.extend⟩)

/-- The residual cursor of one round. -/
def next (c : Cursor batch) : Cursor batch := c.advance.2

/-- **Resume** a saved cursor for some rounds. -/
def resume (c : Cursor batch) : Nat → Cursor batch
  | 0 => c
  | k + 1 => (c.resume k).next

/-- The published list is a function of the round. -/
theorem ext_round {c c' : Cursor batch} (same : c.round = c'.round) : c = c' := by
  obtain ⟨r, p, h⟩ := c
  obtain ⟨r', p', h'⟩ := c'
  simp only at same
  subst same h h'
  rfl

theorem round_resume (c : Cursor batch) (k : Nat) : (c.resume k).round = c.round + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [resume, next, advance, ih, Nat.add_succ]

theorem resume_add (c : Cursor batch) (i j : Nat) : c.resume (i + j) = (c.resume i).resume j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, resume, ih, resume]

/-- **Pausing is invisible**: a cursor resumed for `k` rounds is the cursor reached from the
start without pausing. -/
theorem resume_eq_start (c : Cursor batch) (k : Nat) : c.resume k = start.resume (c.round + k) := by
  apply ext_round
  rw [round_resume, round_resume]
  simp [start]

theorem published_resume (c : Cursor batch) (k : Nat) :
    (c.resume k).published = publishedUpTo batch (c.round + k) := by
  rw [(c.resume k).history, round_resume]

theorem next_published (c : Cursor batch) : c.next.published = c.published ++ c.fresh := rfl

theorem advance_fst (c : Cursor batch) : c.advance.1 = c.fresh := rfl

/-- **Published witnesses stay published, in place.** -/
theorem published_prefix (c : Cursor batch) (k : Nat) : c.published <+: (c.resume k).published := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih => exact ih.trans ⟨_, (next_published (c.resume k)).symm⟩

theorem mem_published (c : Cursor batch) {x : W} : x ∈ c.published ↔ ∃ i < c.round, x ∈ batch i := by
  rw [c.history]
  exact mem_publishedUpTo batch

theorem nodup (c : Cursor batch) : c.published.Nodup := by
  rw [c.history]
  exact nodup_publishedUpTo batch _

/-- The new evidence is new, and each piece of it is reported once. -/
theorem fresh_new (c : Cursor batch) {x : W} (member : x ∈ c.fresh) : x ∉ c.published := by
  have parts : x ∈ batch c.round ∧ x ∉ c.published := by
    simpa [fresh, List.removeAll] using member
  exact parts.2

theorem fresh_nodup (c : Cursor batch) : c.fresh.Nodup := List.nodup_eraseDups _

variable {Valid : W → Prop}

/-- **Soundness**: every published witness is valid. -/
theorem sound (sound : ∀ i x, x ∈ batch i → Valid x) (c : Cursor batch) {x : W}
    (published : x ∈ c.published) : Valid x := by
  obtain ⟨i, _, member⟩ := c.mem_published.mp published
  exact sound i x member

/-- **Eventual discovery** from any cursor. -/
theorem eventually (complete : ∀ x, Valid x → ∃ i, x ∈ batch i) (c : Cursor batch) {x : W}
    (valid : Valid x) : ∃ k, x ∈ (c.resume k).published := by
  obtain ⟨i, member⟩ := complete x valid
  refine ⟨i + 1, ?_⟩
  rw [published_resume, mem_publishedUpTo]
  exact ⟨i, by omega, member⟩

/-- Finitely many valid witnesses are all published by one common round. -/
theorem eventually_all (complete : ∀ x, Valid x → ∃ i, x ∈ batch i) (c : Cursor batch)
    (xs : List W) (valid : ∀ x ∈ xs, Valid x) : ∃ k, ∀ x ∈ xs, x ∈ (c.resume k).published := by
  induction xs with
  | nil => exact ⟨0, fun _ member => nomatch member⟩
  | cons x xs ih =>
      obtain ⟨i, first⟩ := c.eventually complete (valid x List.mem_cons_self)
      obtain ⟨j, rest⟩ := ih fun y member => valid y (List.mem_cons_of_mem _ member)
      refine ⟨max i j, fun y member => ?_⟩
      have later : ∀ m, m ≤ max i j → ∀ z, z ∈ (c.resume m).published → z ∈ (c.resume (max i j)).published := by
        intro m le z seen
        obtain ⟨extra, total⟩ := Nat.exists_eq_add_of_le le
        rw [total, resume_add]
        exact (published_prefix (c.resume m) extra).subset seen
      rcases List.mem_cons.mp member with rfl | inside
      · exact later i (Nat.le_max_left _ _) y first
      · exact later j (Nat.le_max_right _ _) y (rest y inside)

/-- **Remaining alternatives.** The witnesses published after a pause are exactly the valid
witnesses not yet published. -/
theorem later_iff (sound : ∀ i x, x ∈ batch i → Valid x) (complete : ∀ x, Valid x → ∃ i, x ∈ batch i)
    (c : Cursor batch) {x : W} :
    ((∃ k, x ∈ (c.resume k).published) ∧ x ∉ c.published) ↔ (Valid x ∧ x ∉ c.published) := by
  constructor
  · rintro ⟨⟨k, seen⟩, fresh⟩
    exact ⟨(c.resume k).sound sound seen, fresh⟩
  · rintro ⟨valid, fresh⟩
    exact ⟨c.eventually complete valid, fresh⟩

/-- The cursor has published every valid witness. -/
def Exhausts (c : Cursor batch) (Valid : W → Prop) : Prop := ∀ x, Valid x → x ∈ c.published

/-- **Exhaustion is stability under every later round.** No finite part of the run shows it;
it needs a certificate from outside the run. -/
theorem exhausts_iff (sound : ∀ i x, x ∈ batch i → Valid x)
    (complete : ∀ x, Valid x → ∃ i, x ∈ batch i) (c : Cursor batch) :
    c.Exhausts Valid ↔ ∀ k, (c.resume k).published = c.published := by
  constructor
  · intro all k
    obtain ⟨tail, extends_⟩ := c.published_prefix k
    have empty : tail = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x member
      have valid : Valid x := (c.resume k).sound sound (by rw [← extends_]; simp [member])
      have disjoint := (c.resume k).nodup
      rw [← extends_, List.nodup_append] at disjoint
      exact disjoint.2.2 x (all x valid) x member rfl
    rw [← extends_, empty, List.append_nil]
  · intro stable x valid
    obtain ⟨k, seen⟩ := c.eventually complete valid
    rwa [stable k] at seen

/-- **A closed search.** When every valid witness occurs before round `r`, every cursor from
round `r` on has exhausted the specification. -/
theorem exhausts_of_closed {r : Nat} (closed : ∀ x, Valid x → ∃ i < r, x ∈ batch i)
    (c : Cursor batch) (late : r ≤ c.round) : c.Exhausts Valid := by
  intro x valid
  obtain ⟨i, below, member⟩ := closed x valid
  exact c.mem_published.mpr ⟨i, by omega, member⟩

end Cursor

/-- **Locality.** A bounded run sees only the batches of the rounds it ran. -/
theorem publishedUpTo_congr {batch batch' : Nat → List W} {r : Nat}
    (agree : ∀ i < r, batch i = batch' i) : publishedUpTo batch r = publishedUpTo batch' r := by
  unfold publishedUpTo
  congr 1
  exact List.flatMap_congr fun i member => agree i (List.mem_range.mp member)

omit [DecidableEq W] in
/-- **A bounded miss establishes no negative answer.** No procedure that reads the batches of a
bounded number of rounds decides whether a given witness is ever offered. For finite parts of a
diagram of languages the same holds by `FairExecution.Examples.no_local_decider`. -/
theorem no_bounded_decision (target : W) (decideAt : (Nat → List W) → Bool)
    (bounded : ∀ batch : Nat → List W, ∃ r, ∀ batch' : Nat → List W,
      (∀ i < r, batch i = batch' i) → decideAt batch' = decideAt batch) :
    ¬ ∀ batch : Nat → List W, decideAt batch = true ↔ ∃ i, target ∈ batch i := by
  intro decides
  obtain ⟨r, same⟩ := bounded fun _ => []
  let late : Nat → List W := fun i => if i = r then [target] else []
  have agree : ∀ i < r, (fun _ => ([] : List W)) i = late i := by
    intro i below
    simp [late, Nat.ne_of_lt below]
  have yes : decideAt late = true := (decides late).mpr ⟨r, by simp [late]⟩
  rw [same late agree] at yes
  obtain ⟨i, member⟩ := (decides _).mp yes
  exact List.not_mem_nil member

end Cursor

/-! ## Cursors of a presentation -/

section Presented

variable {D : Type u} {W : Type v} [DecidableEq W] {Valid : W → Prop}

namespace Presentation

/-- **Eventual discovery for a presentation** under a covering schedule. -/
theorem eventually (P : Presentation D W Valid) {s : Schedule D} (covers : s.Covers)
    (c : Cursor (batchOf P s)) {x : W} (valid : Valid x) : ∃ k, x ∈ (c.resume k).published :=
  c.eventually (fun _ valid => batchOf_complete P covers valid) valid

/-- **Eventual discovery** under a fair schedule, for offers that survive more work. -/
theorem eventually_of_fair (P : Presentation D W Valid) {s : Schedule D} (fair : s.Fair)
    (keep : Persistent P.offer) (c : Cursor (batchOf P s)) {x : W} (valid : Valid x) :
    ∃ k, x ∈ (c.resume k).published :=
  c.eventually (fun _ valid => batchOf_complete_of_fair P fair keep valid) valid

theorem published_valid (P : Presentation D W Valid) (s : Schedule D) (c : Cursor (batchOf P s))
    {x : W} (published : x ∈ c.published) : Valid x :=
  c.sound (fun _ _ member => batchOf_sound P s member) published

omit [DecidableEq W] in
/-- **Finitely many descriptions with bounded work close the search.** If every description
is in a finite list and its offers stop growing at work `N`, some round exhausts the
specification under a covering schedule. -/
theorem closed_of_finite (P : Presentation D W Valid) {s : Schedule D} (covers : s.Covers)
    (all : List D) (listed : ∀ d, d ∈ all) (N : Nat)
    (bounded : ∀ d n x, x ∈ P.offer d n → x ∈ P.offer d N) :
    ∃ r, ∀ x, Valid x → ∃ i < r, x ∈ batchOf P s i := by
  have rounds : ∀ ds : List D, ∃ r, ∀ d ∈ ds, ∃ i < r, (d, N) ∈ s i := by
    intro ds
    induction ds with
    | nil => exact ⟨0, fun _ member => nomatch member⟩
    | cons d ds ih =>
        obtain ⟨r, earlier⟩ := ih
        obtain ⟨i, granted⟩ := covers d N
        refine ⟨max r (i + 1), fun e member => ?_⟩
        rcases List.mem_cons.mp member with rfl | inside
        · exact ⟨i, by omega, granted⟩
        · obtain ⟨j, below, at_⟩ := earlier e inside
          exact ⟨j, by omega, at_⟩
  obtain ⟨r, served⟩ := rounds all
  refine ⟨r, fun x valid => ?_⟩
  obtain ⟨d, n, offered⟩ := P.complete x valid
  obtain ⟨i, below, granted⟩ := served d (listed d)
  exact ⟨i, below, mem_batchOf.mpr ⟨d, N, granted, bounded d n x offered⟩⟩

omit [DecidableEq W] in
/-- A guided round contains the unguided round. -/
theorem guided_batch {E : Type u} (P : Presentation D W Valid) (G : Proposals E W Valid)
    (s : Schedule E) (t : Schedule D) (r : Nat) {x : W} (member : x ∈ batchOf P t r) :
    x ∈ batchOf (P.guided G) (Schedule.interleave s t) r := by
  obtain ⟨d, n, granted, offered⟩ := mem_batchOf.mp member
  refine mem_batchOf.mpr ⟨.inr d, n, ?_, offered⟩
  simp only [Schedule.interleave, List.mem_append, List.mem_map]
  exact .inr ⟨(d, n), granted, rfl⟩

/-- **Guidance never delays and never decides.** Whatever the proposals and their schedule,
a witness published without them by round `r` is published with them by round `r`, and the
witnesses eventually published are exactly the valid ones. -/
theorem guided_published {E : Type u} (P : Presentation D W Valid) (G : Proposals E W Valid)
    (s : Schedule E) {t : Schedule D} (covers : t.Covers) :
    (∀ r x, x ∈ publishedUpTo (batchOf P t) r →
      x ∈ publishedUpTo (batchOf (P.guided G) (Schedule.interleave s t)) r) ∧
    ∀ x, (∃ r, x ∈ publishedUpTo (batchOf (P.guided G) (Schedule.interleave s t)) r) ↔ Valid x := by
  refine ⟨fun r x seen => ?_, fun x => ⟨fun ⟨r, seen⟩ => ?_, fun valid => ?_⟩⟩
  · obtain ⟨i, below, member⟩ := (mem_publishedUpTo _).mp seen
    exact (mem_publishedUpTo _).mpr ⟨i, below, guided_batch P G s t i member⟩
  · obtain ⟨i, _, member⟩ := (mem_publishedUpTo _).mp seen
    exact batchOf_sound (P.guided G) _ member
  · obtain ⟨r, member⟩ := batchOf_complete P covers valid
    exact ⟨r + 1, (mem_publishedUpTo _).mpr ⟨r, by omega, guided_batch P G s t r member⟩⟩

end Presentation

end Presented

/-! ## Levin's allocation -/

section Levin

open Mettapedia.Machines.LevinSearch (Family Searcher)

variable {ι : Type u} {α : Type v}

/-- The answers of a family's searchers, as a presentation. -/
def answers (F : Family ι α) : Presentation ι α (fun a => ∃ m n, (F.searcher m).result n = some a) where
  offer m n := ((F.searcher m).result n).toList
  sound m n a member := ⟨m, n, by simpa using member⟩
  complete a found := by
    obtain ⟨m, n, read⟩ := found
    exact ⟨m, n, by simp [read]⟩

theorem answers_persistent (F : Family ι α) : Persistent (answers F).offer := by
  intro m n k le a member
  have read : (F.searcher m).result n = some a := by simpa [answers] using member
  simp [answers, (F.searcher m).persists le read]

private theorem head_flatMap_toList {β : Type w} (f : β → Option α) :
    ∀ l : List β, (l.flatMap fun b => (f b).toList).head? = l.findSome? f
  | [] => rfl
  | b :: rest => by
      cases found : f b with
      | none => simp [List.findSome?, found, head_flatMap_toList f rest]
      | some a => simp [List.findSome?, found]

private theorem head_eraseDups [DecidableEq α] : ∀ l : List α, l.eraseDups.head? = l.head?
  | [] => rfl
  | a :: rest => by simp [List.eraseDups_cons]

/-- **One answer is the first of all answers.** Levin search over a family returns, after any
number of rounds, the first witness published by the all-witness cursor on Levin's allocation. -/
theorem levin_first [DecidableEq α] (F : Family ι α) :
    ∀ r, F.search r = (publishedUpTo (batchOf (answers F) (Schedule.levin F)) r).head?
  | 0 => by simp [Family.search, publishedUpTo]
  | r + 1 => by
      rw [Family.search, publishedUpTo_succ, levin_first F r]
      cases earlier : publishedUpTo (batchOf (answers F) (Schedule.levin F)) r with
      | cons a rest => rfl
      | nil =>
          simp only [List.removeAll_nil, List.nil_append, head_eraseDups]
          rw [Family.phase, batchOf, Schedule.levin, List.flatMap_map]
          exact (head_flatMap_toList _ _).symm

/-- **Levin's bound holds for every witness.** A witness offered by member `m` at work `t` is
published by round `length m + ⌈log₂ t⌉ + 1`, after total work at most `4 · 2^length m · max t 1`,
whatever the other members do. This is the bound of `Family.search_finds`, read on the cursor's
publication of every witness rather than on the first answer. Work counts the units the schedule
grants; turning it into time needs a bound on the time of one offer per unit. -/
theorem levin_bound {W : Type w} [DecidableEq W] {Valid : W → Prop} (F : Family ι α)
    (P : Presentation ι W Valid) (keep : Persistent P.offer) {m : ι} {t : Nat} {x : W}
    (offered : x ∈ P.offer m t) :
    x ∈ publishedUpTo (batchOf P (Schedule.levin F)) (F.length m + Nat.clog 2 t + 1) ∧
      F.cost (F.length m + Nat.clog 2 t + 1) ≤ 4 * 2 ^ F.length m * max t 1 := by
  constructor
  · refine (mem_publishedUpTo _).mpr ⟨F.length m + Nat.clog 2 t, by omega, ?_⟩
    refine mem_batchOf.mpr ⟨m, 2 ^ Nat.clog 2 t, ?_, ?_⟩
    · exact Schedule.mem_levin.mpr ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]⟩
    · exact keep m t _ (Nat.le_pow_clog (by norm_num) t) x offered
  · have total := F.cost_lt (F.length m + Nat.clog 2 t + 1)
    have bound := Family.pow_clog_le t
    calc F.cost (F.length m + Nat.clog 2 t + 1)
        ≤ 2 ^ (F.length m + Nat.clog 2 t + 1) := total.le
      _ = 2 * 2 ^ F.length m * 2 ^ Nat.clog 2 t := by ring
      _ ≤ 2 * 2 ^ F.length m * (2 * max t 1) := Nat.mul_le_mul_left _ bound
      _ = 4 * 2 ^ F.length m * max t 1 := by ring

end Levin

/-! ## The cursor as a lawful resumable search -/

section Runner

open Mettapedia.Machines.ResumableSearchRunner (Search Status)

variable {σ W : Type} [DecidableEq W]

/-- The cursor as a `ResumableSearchRunner` search at each state. A bounded run never claims
completion, so its status stays pending. -/
def asSearch (batch : σ → Nat → List W) (target : W → σ) (Valid : σ → W → Prop) :
    Search σ (Σ s, Cursor (batch s)) W where
  run s n := ⟨s, Cursor.start.resume n⟩
  resume c n := ⟨c.1, c.2.resume n⟩
  publication c := c.2.published
  status _ := .pending
  target := target
  Valid := Valid

theorem asSearch_lawful (batch : σ → Nat → List W) (target : W → σ) (Valid : σ → W → Prop)
    (sound : ∀ s i x, x ∈ batch s i → Valid s x) : (asSearch batch target Valid).Lawful where
  resume_run s first extra := by
    simp only [asSearch]
    rw [← Cursor.resume_add]
  publication_prefix s first extra := by
    simp only [asSearch]
    rw [Cursor.resume_add]
    exact Cursor.published_prefix _ extra
  sound s n x member := (Cursor.start.resume n).sound (sound s) member

end Runner

/-! ## Separating examples -/

namespace Examples

/-- Two alternatives: the first never offers anything, whatever its work; the second offers
its answer at work one. -/
def divergent : Presentation Bool Nat (fun n => n = 7) where
  offer
    | false, _ => []
    | true, n => if 1 ≤ n then [7] else []
  sound
    | false, _, _, member => nomatch member
    | true, n, x, member => by
        by_cases enough : 1 ≤ n
        · simpa [enough] using member
        · simp [enough] at member
  complete x same := ⟨true, 1, by simp [same]⟩

def bools : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

theorem bools_onto (b : Bool) : ∃ k, bools k = some b := by
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- **A divergent first alternative starves the second under depth-first scheduling**, as
`BranchingTemporal.depthFirst_starves_answer` shows for a branching system. -/
theorem sequential_starves (k : Nat) :
    (Cursor.start.resume k : Cursor (batchOf divergent (Schedule.sequential false))).published = [] := by
  rw [Cursor.published_resume]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x member
  obtain ⟨i, _, inside⟩ := (mem_publishedUpTo _).mp member
  simp [batchOf, Schedule.sequential, divergent] at inside

/-- **Dovetailing finds the second alternative** after three rounds. -/
theorem diagonal_finds :
    (Cursor.start.resume 3 : Cursor (batchOf divergent (Schedule.diagonal bools))).published = [7] := by
  decide

/-- An irrelevant family offers a new valid witness at every work, without end. -/
def growing : Presentation Bool (Bool × Nat) (fun x => x.1 = false ∨ x = (true, 0)) where
  offer
    | false, n => (List.range n).map fun i => (false, i)
    | true, n => if 2 ≤ n then [(true, 0)] else []
  sound
    | false, n, x, member => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
        exact .inl rfl
    | true, n, x, member => by
        by_cases enough : 2 ≤ n
        · simp only [enough, ite_true, List.mem_singleton] at member
          exact .inr member
        · simp [enough] at member
  complete
    | (false, i), _ => ⟨false, i + 1, by simp⟩
    | (true, j), valid => by
        rcases valid with no | same
        · cases no
        · exact ⟨true, 2, by simp [same]⟩

/-- **An irrelevant infinite family does not hide the relevant witness**: it is published after
four rounds, among irrelevant witnesses, and the irrelevant family keeps growing. -/
theorem growing_finds :
    (true, 0) ∈ (Cursor.start.resume 4 : Cursor (batchOf growing (Schedule.diagonal bools))).published ∧
    (false, 5) ∉ (Cursor.start.resume 4 : Cursor (batchOf growing (Schedule.diagonal bools))).published ∧
    (false, 5) ∈ (Cursor.start.resume 7 : Cursor (batchOf growing (Schedule.diagonal bools))).published := by
  decide

/-- Any listing of the irrelevant family alone never reaches the relevant witness. -/
theorem irrelevant_alone (k : Nat) :
    (true, 0) ∉ (Cursor.start.resume k : Cursor (batchOf growing (Schedule.sequential false))).published := by
  rw [Cursor.published_resume, mem_publishedUpTo]
  rintro ⟨i, _, inside⟩
  simp [batchOf, Schedule.sequential, growing] at inside

end Examples

#print axioms Cursor.sound
#print axioms Cursor.eventually
#print axioms Cursor.eventually_all
#print axioms Cursor.resume_eq_start
#print axioms Cursor.published_prefix
#print axioms Cursor.later_iff
#print axioms Cursor.exhausts_iff
#print axioms Cursor.exhausts_of_closed
#print axioms publishedUpTo_congr
#print axioms no_bounded_decision
#print axioms Presentation.eventually
#print axioms Presentation.eventually_of_fair
#print axioms Presentation.closed_of_finite
#print axioms Presentation.guided_published
#print axioms Schedule.diagonal_covers
#print axioms Schedule.levin_fair
#print axioms levin_first
#print axioms levin_bound
#print axioms asSearch_lawful
#print axioms Examples.sequential_starves
#print axioms Examples.diagonal_finds
#print axioms Examples.growing_finds
#print axioms Examples.irrelevant_alone

end Mettapedia.GSLT.Control.ResumableSearch
