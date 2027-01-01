module

public import Mettapedia.Machines.ReadOnlyQueryDemand
public import Mathlib.Data.Finset.Card

/-!
# Loading missing groups of observations

One loaded cell may answer several different questions. For example a
declaration supplies the body at every instantiation of its parameters.
The arguments of a question remain part of the read, even when the cells
of two questions coincide.

A retry starts the same pure computation on the same snapshot with one
more cell available. It can return any answer, including a refusal or a
limit, or ask for another cell. The cost here counts distinct loads,
independently of time spent replaying the prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQueryDemand.Load

open ReadOnlyQuery

variable {Key Reply Answer Cell : Type}

/-- Retain the failed request for the supplier. An `ok` may itself contain
an absent answer to a completed lookup. -/
def probe (view : Key → Option Reply) : Program Key Reply Answer → Except Key Answer
  | .pure a => .ok a
  | .read k next => match view k with
    | none => .error k
    | some v => probe view (next v)

variable {source : Key → Reply} {view : Key → Option Reply}
  {p : Program Key Reply Answer} {k : Key} {a : Answer}

theorem projected (view : Key → Option Reply) (p : Program Key Reply Answer) :
    (probe view p).toOption = (run view (demand p)).answer := by
  induction p with
  | pure => rfl
  | read k next ih =>
    cases h : view k <;> simp [probe, demand, run, h, ih]
    rfl

theorem complete (trueReads : Truthful source view) (done : probe view p = .ok a) :
    a = (run source p).answer ∧ Covered view (run source p).reads := by
  have yes : (run view (demand p)).answer = some a := by rw [← projected, done]; rfl
  have got := (demand_success_iff_covered source view trueReads p).mp
    (by rw [yes]; simp)
  rw [demand_eq_of_covered source view p got] at yes
  exact ⟨(Option.some.inj yes).symm, got⟩

theorem first (trueReads : Truthful source view) (miss : probe view p = .error k) :
    view k = none ∧ ∃ before after,
      (run source p).reads = before ++ (k, source k) :: after ∧ Covered view before := by
  induction p with
  | pure => contradiction
  | read q next ih =>
    cases value : view q with
    | none =>
      simp only [probe, value, Except.error.injEq] at miss
      subst k
      exact ⟨value, [], _, rfl, by simp [Covered]⟩
    | some v =>
      have eq := trueReads q v value
      subst v
      simp only [probe, value] at miss
      obtain ⟨absent, before, after, seen, known⟩ := ih _ miss
      refine ⟨absent, (q, source q) :: before, after, ?_, ?_⟩
      · simp only [run, seen, List.cons_append]
      · intro read h
        rcases List.mem_cons.mp h with rfl | rest
        · exact value
        exact known read rest

variable [DecidableEq Cell] (cell : Key → Cell)

/-- The set is used to measure a computation. The algorithm only sees
questions raised by the partial view. -/
def missing (source : Key → Reply) (view : Key → Option Reply)
    (p : Program Key Reply Answer) : Finset Cell :=
  ((run source p).reads.filterMap fun r =>
    if (view r.1).isNone then some (cell r.1) else none).toFinset

/-- Fill the entire cell from the same source. The reply can depend on
the whole key and need not be constant on the cell. -/
def fill (source : Key → Reply) (view : Key → Option Reply) (c : Cell) (q : Key) :
    Option Reply :=
  if cell q = c then some (source q) else view q

variable {c : Cell}

theorem truthful_fill (trueReads : Truthful source view) (c : Cell) :
    Truthful source (fill cell source view c) := by
  intro q v h
  by_cases same : cell q = c
  · simpa [fill, same] using h.symm
  · exact trueReads q v (by simpa [fill, same] using h)

theorem mem_missing :
    c ∈ missing cell source view p ↔
      ∃ r ∈ (run source p).reads, view r.1 = none ∧ cell r.1 = c := by
  simp [missing, List.mem_filterMap, ite_eq_iff']
  grind

theorem requested (trueReads : Truthful source view) (miss : probe view p = .error k) :
    cell k ∈ missing cell source view p := by
  obtain ⟨empty, before, after, seen, _⟩ := first trueReads miss
  exact (mem_missing cell).mpr ⟨(k, source k), by rw [seen]; simp, empty, rfl⟩

theorem empty (trueReads : Truthful source view) (done : probe view p = .ok a) :
    missing cell source view p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c mem
  obtain ⟨r, hr, absent, _⟩ := (mem_missing cell).mp mem
  rw [(complete trueReads done).2 r hr] at absent
  contradiction

theorem remove (c : Cell) :
    missing cell source (fill cell source view c) p = (missing cell source view p).erase c := by
  ext d
  rw [Finset.mem_erase, mem_missing, mem_missing]
  constructor
  · rintro ⟨r, hr, empty, rfl⟩
    by_cases same : cell r.1 = c
    · simp [fill, same] at empty
    exact ⟨same, r, hr, by simpa [fill, same] using empty, rfl⟩
  · rintro ⟨different, r, hr, absent, rfl⟩
    exact ⟨r, hr, by simp [fill, different, absent], rfl⟩

/-- At most one new load per retry. A last attempt is allowed even with
zero load credits. A caller that runs short gets the next missing key. -/
def retry (source : Key → Reply) (p : Program Key Reply Answer) :
    Nat → (Key → Option Reply) → List Cell × Except Key Answer
  | 0, v => ([], probe v p)
  | n+1, v => match probe v p with
    | .ok a => ([], .ok a)
    | .error k =>
      let more := retry source p n (fill cell source v (cell k))
      (cell k :: more.1, more.2)

/-- Exactly the individually missing cells are fetched. The first
unavailable reply is distinct from any completed answer, even when
the client is itself a test for failure. -/
theorem sufficient (trueReads : Truthful source view) (p : Program Key Reply Answer)
    {n : Nat} (enough : (missing cell source view p).card ≤ n) :
    let result := retry cell source p n view
    result.2 = .ok (run source p).answer ∧ result.1.Nodup ∧
      result.1.toFinset = missing cell source view p := by
  induction n generalizing view with
  | zero =>
    rw [retry]
    cases h : probe view p with
    | ok a =>
      rw [empty cell trueReads h, (complete trueReads h).1]
      simp
    | error k =>
      have pos := Finset.card_pos.mpr ⟨_, requested cell trueReads h⟩
      omega
  | succ n ih =>
    rw [retry]
    cases h : probe view p with
    | ok a =>
      rw [empty cell trueReads h, (complete trueReads h).1]
      simp
    | error k =>
      have here := requested cell trueReads h
      have left : (missing cell source (fill cell source view (cell k)) p).card ≤ n := by
        rw [remove, Finset.card_erase_of_mem here]
        omega
      obtain ⟨agrees, once, cells⟩ := ih (truthful_fill cell trueReads _) left
      rw [remove] at cells
      have fresh : cell k ∉ (retry cell source p n (fill cell source view (cell k))).1 := by
        rw [← List.mem_toFinset, cells]
        exact Finset.notMem_erase _ _
      exact ⟨agrees, List.nodup_cons.mpr ⟨fresh, once⟩,
        by simp only [List.toFinset_cons, cells, Finset.insert_erase here]⟩

/-- A short allowance leaves a genuine missing cell, and every load
made so far was both new and required on the full path. -/
theorem short (trueReads : Truthful source view) (p : Program Key Reply Answer)
    {n : Nat} (few : n < (missing cell source view p).card) :
    let result := retry cell source p n view
    ∃ k, result.2 = .error k ∧ result.1.length = n ∧
      (cell k :: result.1).Nodup ∧ (cell k :: result.1).toFinset ⊆ missing cell source view p := by
  induction n generalizing view with
  | zero =>
    rw [retry]
    cases h : probe view p with
    | ok a => simp [empty cell trueReads h] at few
    | error k =>
      exact ⟨k, rfl, rfl, by simp, by simp [requested cell trueReads h]⟩
  | succ n ih =>
    rw [retry]
    cases h : probe view p with
    | ok a => simp [empty cell trueReads h] at few
    | error k =>
      have here := requested cell trueReads h
      have left : n < (missing cell source (fill cell source view (cell k)) p).card := by
        rw [remove, Finset.card_erase_of_mem here]
        omega
      obtain ⟨q, stop, count, once, sub⟩ := ih (truthful_fill cell trueReads _) left
      rw [remove] at sub
      have fresh : cell k ∉ cell q :: (retry cell source p n (fill cell source view (cell k))).1 :=
        fun had => Finset.notMem_erase _ _ (sub (List.mem_toFinset.mpr had))
      have all := List.nodup_cons.mpr ⟨fresh, once⟩
      refine ⟨q, stop, congrArg Nat.succ count, (List.Perm.swap _ _ _).nodup_iff.mp all, ?_⟩
      intro c mem
      simp only [List.mem_toFinset, List.mem_cons] at mem
      rcases mem with rfl | rfl | tail
      · exact Finset.mem_of_mem_erase (sub (List.mem_toFinset.mpr List.mem_cons_self))
      · exact here
      · exact Finset.mem_of_mem_erase (sub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ tail)))

theorem result_iff (trueReads : Truthful source view) (n : Nat) :
    (retry cell source p n view).2 = .ok a ↔
      (missing cell source view p).card ≤ n ∧ (run source p).answer = a := by
  rcases le_or_gt (missing cell source view p).card n with enough | few
  · rw [(sufficient cell trueReads p enough).1]
    simp [enough]
  · obtain ⟨_, stop, _⟩ := short cell trueReads p few
    rw [stop]
    simp [Nat.not_le.mpr few]

/-- Even a different prefetch schedule must acquire every missing cell
if its final view completes the same read protocol. This counts loads,
not instructions, and does not constrain a different decision method. -/
theorem necessary {after : Key → Option Reply} (trueReads : Truthful source after)
    (loaded : List Cell) (new : ∀ q, view q = none → after q ≠ none → cell q ∈ loaded)
    (done : probe after p = .ok a) :
    (missing cell source view p).card ≤ loaded.length := by
  have sub : missing cell source view p ⊆ loaded.toFinset := by
    intro c mem
    obtain ⟨r, hr, absent, rfl⟩ := (mem_missing cell).mp mem
    apply List.mem_toFinset.mpr
    apply new _ absent
    rw [(complete trueReads done).2 r hr]
    simp
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le loaded)

end Mettapedia.Machines.ReadOnlyQueryDemand.Load
