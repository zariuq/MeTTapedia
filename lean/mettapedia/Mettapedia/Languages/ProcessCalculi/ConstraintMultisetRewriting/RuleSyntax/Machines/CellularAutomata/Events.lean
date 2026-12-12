module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.Generations

/-!
# The runs of the generation form are the linearizations of one order of events

In the generation form (`Generations`) a firing is an **event**: the making of one cell `(h, j)` of a
positive generation. Its **causes** are the three cells it reads, `(h - 1, j - 1)`, `(h - 1, j)`,
`(h - 1, j + 1)` (`causes`). The causes do not depend on the run: they are one partial order of events,
fixed by the automaton.

* `run_linearizes`: **every run of the step lists its events in an order that extends the causal order**:
  each event is new, of a generation at most `T`, and comes after its causes (`Linearizes`).
* `linearizes_run`: **conversely every such order is the order of a run**, when identities are infinitely
  many.
* `maximal_events_perm`: **any two maximal runs from the first generation make the same events**, each
  once: their lists are permutations of one another, and the store they end in is the same
  (`Automaton.maximal_run`).

So the order of firings is a linearization of one event structure, and only that: the generation form is
causally invariant in the sense of Wolfram's model (every maximal run has the same events, the same causal
graph, the same final state). The in-place form fired one at a time is not (`Controls.one_leaves_the_orbit`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata

open Presentation.Schematic

namespace Automaton

variable {α : Type} (M : Automaton α)

/-- **The causes of an event**: the three cells of the generation before that it reads. -/
def causes (e : ℕ × ZMod M.n) : List (ℕ × ZMod M.n) :=
  [(e.1 - 1, e.2 - 1), (e.1 - 1, e.2), (e.1 - 1, e.2 + 1)]

/-- **A linearization of the causal order** from the cells of `S`: each event is a new cell of a generation
between `1` and `T` whose causes are made before it. -/
def Linearizes : Finset (ℕ × ZMod M.n) → List (ℕ × ZMod M.n) → Prop
  | _, [] => True
  | S, e :: rest => 0 < e.1 ∧ e.1 ≤ M.T ∧ e ∉ S ∧ (∀ c ∈ M.causes e, c ∈ S) ∧ Linearizes (insert e S) rest

/-- A ready cell is the next event of a linearization. -/
theorem ready_iff (S : Finset (ℕ × ZMod M.n)) (g : ℕ) (j : ZMod M.n) :
    M.Ready S g j ↔ 0 < g + 1 ∧ g + 1 ≤ M.T ∧ (g + 1, j) ∉ S ∧ ∀ c ∈ M.causes (g + 1, j), c ∈ S := by
  simp only [Ready, causes, Nat.add_sub_cancel, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  constructor
  · rintro ⟨below, left, here, right, fresh⟩
    exact ⟨Nat.succ_pos g, below, fresh, left, here, right⟩
  · rintro ⟨-, below, fresh, left, here, right⟩
    exact ⟨below, left, here, right, fresh⟩

/-- **The events of a linearization are distinct and new.** -/
theorem Linearizes.nodup : ∀ {S : Finset (ℕ × ZMod M.n)} {events : List (ℕ × ZMod M.n)},
    M.Linearizes S events → events.Nodup ∧ ∀ e ∈ events, e ∉ S
  | _, [], _ => ⟨List.nodup_nil, fun _ inside => absurd inside List.not_mem_nil⟩
  | S, e :: rest, ⟨_, _, fresh, _, later⟩ => by
      obtain ⟨nodup, outside⟩ := Linearizes.nodup later
      refine ⟨List.nodup_cons.mpr ⟨fun inside => outside e inside (Finset.mem_insert_self e S), nodup⟩,
        fun e' inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | inRest
      · exact fresh
      · exact fun inS => outside e' inRest (Finset.mem_insert_of_mem inS)

/-- The cells after a linearization. -/
theorem union_cons (S : Finset (ℕ × ZMod M.n)) (e : ℕ × ZMod M.n) (rest : List (ℕ × ZMod M.n)) :
    S ∪ (e :: rest).toFinset = insert e S ∪ rest.toFinset := by
  ext x
  simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
  tauto

variable [Fintype α] {O : Type} [DecidableEq O]

/-- **Every run lists its events in a linearization of the causal order.** -/
theorem run_linearizes :
    ∀ {s : SState O} (r : Interface.Step.Run (schematicStep O Generations.program).toStep s)
      (S : Finset (ℕ × ZMod M.n)), ReadsBag s (M.bag S) →
      ∃ events, M.Linearizes S events ∧ events.length = r.word.length ∧
        ReadsBag r.last (M.bag (S ∪ events.toFinset))
  | _, .nil s, S, reads => ⟨[], trivial, rfl, by
      show ReadsBag s (M.bag (S ∪ ([] : List (ℕ × ZMod M.n)).toFinset))
      simpa using reads⟩
  | _, .cons g admitted rest, S, reads => by
      obtain ⟨bag', rewrites, reads'⟩ :=
        readsBag_backward_tested Generations.program_fragment reads g admitted
      obtain ⟨m, j, ready, rfl⟩ := (M.testedRewrites_iff S bag').mp rewrites
      obtain ⟨events, linear, length, last⟩ := run_linearizes rest _ reads'
      obtain ⟨positive, below, fresh, causesIn⟩ := (M.ready_iff S m j).mp ready
      refine ⟨(m + 1, j) :: events, ⟨positive, below, fresh, causesIn, linear⟩, ?_, ?_⟩
      · rw [List.length_cons, length]
        rfl
      · rw [union_cons]
        exact last

/-- **Every linearization of the causal order is the order of a run.** -/
theorem linearizes_run [Infinite O] :
    ∀ (events : List (ℕ × ZMod M.n)) (S : Finset (ℕ × ZMod M.n)) {s : SState O}, M.Linearizes S events →
      ReadsBag s (M.bag S) →
      ∃ r : Interface.Step.Run (schematicStep O Generations.program).toStep s,
        r.word.length = events.length ∧ ReadsBag r.last (M.bag (S ∪ events.toFinset))
  | [], S, s, _, reads => ⟨.nil s, rfl, by
      show ReadsBag s (M.bag (S ∪ ([] : List (ℕ × ZMod M.n)).toFinset))
      simpa using reads⟩
  | e :: rest, S, s, ⟨positive, below, fresh, causesIn, later⟩, reads => by
      obtain ⟨g, j⟩ := e
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at positive; omega⟩
      have ready : M.Ready S g j := (M.ready_iff S g j).mpr ⟨positive, below, fresh, causesIn⟩
      obtain ⟨f, admitted, reads'⟩ := readsBag_forward_tested Generations.program_fragment reads
        ((M.testedRewrites_iff S _).mpr ⟨g, j, ready, rfl⟩)
      obtain ⟨rest', length, last⟩ := linearizes_run rest _ later reads'
      refine ⟨.cons f admitted rest', ?_, ?_⟩
      · show rest'.word.length + 1 = rest.length + 1
        rw [length]
      · rw [union_cons]
        exact last

/-- **The events of a maximal run from the first generation are every cell of the box above it, once.** -/
theorem maximal_events [Infinite O] {s : SState O} (reads : ReadsBag s (M.bag M.firstRow))
    (r : Interface.Step.Run (schematicStep O Generations.program).toStep s)
    (maximal : ∀ g : Firing O E (Program.ofList Generations.program) r.last.frame,
      ¬ (schematicStep O Generations.program).Admits (s := r.last) g) :
    ∃ events, M.Linearizes M.firstRow events ∧ events.length = r.word.length ∧
      events.toFinset = M.box \ M.firstRow := by
  obtain ⟨events, linear, length, last⟩ := M.run_linearizes r M.firstRow reads
  obtain ⟨nodup, outside⟩ := Linearizes.nodup M linear
  obtain ⟨runLength, final⟩ := M.maximal_run reads r maximal
  have sameBag := readsAs_unique (ReadsBag.readsAs last).1 (ReadsBag.readsAs last).2 (ReadsBag.readsAs final).2
  refine ⟨events, linear, length, ?_⟩
  have cellsEq : M.firstRow ∪ events.toFinset = M.box := by
    ext p
    obtain ⟨g, j⟩ := p
    constructor
    · intro inside
      have row : M.cellRow g j (M.value g j) ∈ M.bag (M.firstRow ∪ events.toFinset) := by
        rw [cellRow, mem_bag_cell]
        exact ⟨(g, j), inside, rfl, rfl, rfl⟩
      rw [sameBag, cellRow, mem_bag_cell] at row
      obtain ⟨q, inQ, gq, jq, -⟩ := row
      have same : q = (g, j) := Prod.ext (genE_injective gq) (posE_injective jq)
      rwa [same] at inQ
    · intro inside
      have row : M.cellRow g j (M.value g j) ∈ M.bag M.box := by
        rw [cellRow, mem_bag_cell]
        exact ⟨(g, j), inside, rfl, rfl, rfl⟩
      rw [← sameBag, cellRow, mem_bag_cell] at row
      obtain ⟨q, inQ, gq, jq, -⟩ := row
      have same : q = (g, j) := Prod.ext (genE_injective gq) (posE_injective jq)
      rwa [same] at inQ
  ext p
  constructor
  · intro inside
    have inBox : p ∈ M.box := cellsEq ▸ Finset.mem_union_right _ inside
    exact Finset.mem_sdiff.mpr ⟨inBox, outside p (List.mem_toFinset.mp inside)⟩
  · intro inside
    obtain ⟨inBox, notFirst⟩ := Finset.mem_sdiff.mp inside
    rw [← cellsEq] at inBox
    rcases Finset.mem_union.mp inBox with first | event
    · exact absurd first notFirst
    · exact event

/-- **Causal invariance**: two maximal runs from the first generation make the same events, each once; their
lists of events are permutations of one another. -/
theorem maximal_events_perm [Infinite O] {s : SState O} (reads : ReadsBag s (M.bag M.firstRow))
    (r r' : Interface.Step.Run (schematicStep O Generations.program).toStep s)
    (maximal : ∀ g : Firing O E (Program.ofList Generations.program) r.last.frame,
      ¬ (schematicStep O Generations.program).Admits (s := r.last) g)
    (maximal' : ∀ g : Firing O E (Program.ofList Generations.program) r'.last.frame,
      ¬ (schematicStep O Generations.program).Admits (s := r'.last) g) :
    ∃ events events', M.Linearizes M.firstRow events ∧ M.Linearizes M.firstRow events' ∧
      events.length = r.word.length ∧ events'.length = r'.word.length ∧ events.Perm events' := by
  obtain ⟨events, linear, length, cells⟩ := M.maximal_events reads r maximal
  obtain ⟨events', linear', length', cells'⟩ := M.maximal_events reads r' maximal'
  refine ⟨events, events', linear, linear', length, length', ?_⟩
  exact (List.perm_ext_iff_of_nodup (Linearizes.nodup M linear).1 (Linearizes.nodup M linear').1).mpr
    fun p => by rw [← List.mem_toFinset, cells, ← cells', List.mem_toFinset]

end Automaton

#print axioms Automaton.ready_iff
#print axioms Automaton.run_linearizes
#print axioms Automaton.linearizes_run
#print axioms Automaton.maximal_events
#print axioms Automaton.maximal_events_perm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata
