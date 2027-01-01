module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Accounts
public import Mathlib.GroupTheory.Perm.ClosureSwap
public import Mathlib.Order.Filter.Cofinite

/-!
# Which words a system knows, and which are dead

Somebody writes `whenever` into a store and nothing ever comes of it. Is that a slow answer, a mistake in the
program, or has the word no meaning there? This module says when a word is **dead**: when the system does the same,
step for step, if almost any other word is written in its place. A dead word may be a good word for data. It is not
an operation.

The definition looks at the system from outside only: at what is put in, what is seen there and which steps are
made. So it holds for a language, for a machine that hides an index in its states, and for a running program, where
it is a test: write a nonsense word instead and compare.

Whether one request that waits can still be answered is another question, that of `Notification`. A live `await` can
wait for something that never comes. Here the question is whether the word is an operation at all.

## Exchanging words

* `symmetries`: the exchanges of things that nobody notices who puts things in and watches. They form a group.
* `Dead`: a word that can be exchanged with almost every other word. `Live`: the others.
* **All dead words are alike** (`Dead.swap_mem`): any two of them can be exchanged. And what can be exchanged with a
  dead word is dead (`Dead.of_swap`), so no live word is like a dead one.
* **What a system does depends on its live words only** (`rename_dead`): rename any finite number of dead words as
  you like, and nobody notices.
* **Few words are live** (`dead_of_not_mem`): if a finite set of words is all that the system distinguishes, then
  every word outside it is dead.

## Systems of rules

* **An exchange goes unnoticed exactly if the rules are the same after it** (`mem_symmetries_ofRules`). So whether a
  word is dead can be read off the rules.

## Nothing hidden

A system is **plain** (`Plain`) if what is seen there decides what can happen.

* **In a plain system calling is adding** (`Plain.symmetries_only`): if all ways of putting a thing in show it
  afterwards, any one of them has the live words of all. So where an operation works when it is called and lies dead
  when it is added, something is hidden (`Plain.live_every_way`): the system isn't plain, or one of the ways doesn't
  show what it has put in. `LiveWordsInStores` has such a machine.

## New words

* **Who doesn't write the new word doesn't notice it** (`old_programs_unchanged`): if each new rule needs a thing with
  the new word, and the old rules never bring one in, then the runs from states without it are the old runs.

## Literature

The live words are the least support of the system in the sense of M. J. Gabbay and A. M. Pitts, *A new approach to
abstract syntax with variable binding*, Formal Aspects of Computing 13, 2002. That what can be renamed away is no
operation is the criterion of M. Felleisen, *On the expressive power of programming languages*, Science of Computer
Programming 17, 1991, for the simplest translation there is.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.LiveWords

open Interaction
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v w x

/-! ## Words that can be exchanged -/

section Words

variable {Word : Type w} [DecidableEq Word] (G : Subgroup (Equiv.Perm Word))

/-- **Dead**: almost every other word could stand in its place. `G` are the exchanges that go unnoticed. -/
def Dead (a : Word) : Prop := ∀ᶠ b in Filter.cofinite, Equiv.swap a b ∈ G

/-- The words that the system knows. -/
def Live (a : Word) : Prop := ¬ Dead G a

variable {G} {a b : Word}

/-- **All dead words are alike.** -/
theorem Dead.swap_mem [Infinite Word] (first : Dead G a) (second : Dead G b) : Equiv.swap a b ∈ G := by
  by_cases same : a = b
  · subst same
    rw [Equiv.swap_self]
    exact G.one_mem
  have others : ∀ᶠ c in Filter.cofinite, c ≠ b := (Set.finite_singleton b).compl_mem_cofinite
  obtain ⟨c, ⟨withA, withB⟩, notB⟩ := ((first.and second).and others).exists
  have chain : Equiv.swap c a * Equiv.swap b c * Equiv.swap c a = Equiv.swap a b :=
    Equiv.swap_mul_swap_mul_swap (Ne.symm notB) (Ne.symm same)
  rw [← chain, Equiv.swap_comm c a]
  exact G.mul_mem (G.mul_mem withA withB) withA

/-- **What can be exchanged with a dead word is dead.** -/
theorem Dead.of_swap (exchange : Equiv.swap a b ∈ G) (dead : Dead G b) : Dead G a := by
  by_cases same : a = b
  · exact same ▸ dead
  have others : ∀ᶠ c in Filter.cofinite, c ≠ a := (Set.finite_singleton a).compl_mem_cofinite
  filter_upwards [dead, others] with c withB notA
  have chain : Equiv.swap b c * Equiv.swap a b * Equiv.swap b c = Equiv.swap c a :=
    Equiv.swap_mul_swap_mul_swap same (Ne.symm notA)
  rw [Equiv.swap_comm a c, ← chain]
  exact G.mul_mem (G.mul_mem withB exchange) withB

/-- So a live word is never like a dead one. -/
theorem Live.swap_not_mem (live : Live G a) (dead : Dead G b) : Equiv.swap a b ∉ G :=
  fun exchange => live (dead.of_swap exchange)

/-- **Few words are live**: if the system tells apart only words of a finite set, every other word is dead. -/
theorem dead_of_not_mem {known : Set Word} (finite : known.Finite)
    (unnoticed : ∀ c d, c ∉ known → d ∉ known → Equiv.swap c d ∈ G) (notKnown : a ∉ known) : Dead G a :=
  finite.compl_mem_cofinite |> Filter.mem_of_superset <| fun d notD => unnoticed a d notKnown notD

/-- One word that can be exchanged with none of infinitely many is live. -/
theorem live_of_infinite (noticed : {b | Equiv.swap a b ∉ G}.Infinite) : Live G a :=
  fun dead => noticed (Filter.mem_cofinite.mp dead)

/-- **What a system does depends on its live words only**: a renaming of finitely many words that leaves the live ones
alone goes unnoticed. -/
theorem rename_dead [Infinite Word] {π : Equiv.Perm Word} (finite : {a | π a ≠ a}.Finite)
    (keeps : ∀ a, Live G a → π a = a) : π ∈ G := by
  set swaps : Set (Equiv.Perm Word) := {σ | ∃ a b, a ≠ b ∧ Dead G a ∧ Dead G b ∧ σ = Equiv.swap a b}
  have areSwaps : ∀ σ ∈ swaps, σ.IsSwap := by
    rintro _ ⟨a, b, apart, _, _, rfl⟩
    exact ⟨a, b, apart, rfl⟩
  have inside : Subgroup.closure swaps ≤ G := (Subgroup.closure_le G).mpr (by
    rintro _ ⟨a, b, _, first, second, rfl⟩
    exact first.swap_mem second)
  refine inside ((mem_closure_isSwap areSwaps).mpr ⟨?_, fun a => ?_⟩)
  · refine finite.subset fun a moved => ?_
    simpa [MulAction.fixedBy] using moved
  · by_cases moved : π a = a
    · rw [moved]
      exact MulAction.mem_orbit_self a
    · have deadA : Dead G a := by
        by_contra live
        exact moved (keeps a live)
      have deadB : Dead G (π a) := by
        by_contra live
        exact moved (π.injective (keeps (π a) live))
      refine ⟨⟨Equiv.swap a (π a), Subgroup.subset_closure ⟨a, π a, Ne.symm moved, deadA, deadB, rfl⟩⟩, ?_⟩
      exact Equiv.swap_apply_left a (π a)

end Words

/-! ## Exchanges that nobody notices -/

section Systems

variable {State : Type u} {Thing : Type v} {Way : Type x}

/-- A rule with its things exchanged. -/
def exchange (π : Equiv.Perm Thing) (ρ : Rule Thing) : Rule Thing :=
  ⟨ρ.take.map π, ρ.keep.map π, ρ.make.map π, fun y => ρ.closed (π.symm y)⟩

@[simp] theorem exchange_one (ρ : Rule Thing) : exchange 1 ρ = ρ := by
  cases ρ
  simp [exchange]
  rfl

theorem exchange_mul (π π' : Equiv.Perm Thing) (ρ : Rule Thing) :
    exchange (π * π') ρ = exchange π (exchange π' ρ) := by
  simp [exchange, Multiset.map_map]
  rfl

@[simp] theorem exchange_inv_exchange (π : Equiv.Perm Thing) (ρ : Rule Thing) : exchange π⁻¹ (exchange π ρ) = ρ := by
  rw [← exchange_mul, inv_mul_cancel, exchange_one]

@[simp] theorem exchange_exchange_inv (π : Equiv.Perm Thing) (ρ : Rule Thing) : exchange π (exchange π⁻¹ ρ) = ρ := by
  rw [← exchange_mul, mul_inv_cancel, exchange_one]

/-- How a system is used from outside: where it starts, and what each way of putting a thing in does. -/
structure Entrance (State : Type u) (Thing : Type v) (Way : Type x) where
  start : State
  put : Way → Thing → State → State

/-- **Whoever puts things in and watches doesn't notice the exchange `π`**: `B` relates each state to one in which
everything is exchanged, from the start on, whatever is put in, and step for step in both directions. -/
structure Unnoticed (S : Interaction State Thing) (E : Entrance State Thing Way) (π : Equiv.Perm Thing)
    (B : State → State → Prop) : Prop where
  start : B E.start E.start
  holds : ∀ {s s'}, B s s' → S.holds s' = (S.holds s).map π
  put : ∀ {s s'} (i : Way) (y : Thing), B s s' → B (E.put i y s) (E.put i (π y) s')
  step : ∀ {s s' t ρ}, B s s' → S.Step s ρ t → ∃ t', S.Step s' (exchange π ρ) t' ∧ B t t'
  back : ∀ {s s' t' ρ}, B s s' → S.Step s' ρ t' → ∃ t, S.Step s (exchange π⁻¹ ρ) t ∧ B t t'

/-- **The exchanges that nobody notices** form a group. -/
def symmetries (S : Interaction State Thing) (E : Entrance State Thing Way) : Subgroup (Equiv.Perm Thing) where
  carrier := {π | ∃ B, Unnoticed S E π B}
  one_mem' := ⟨(· = ·), rfl, fun same => by subst same; simp, fun _ _ same => by subst same; rfl,
    fun same step => ⟨_, by subst same; simpa using step, rfl⟩,
    fun same step => ⟨_, by subst same; simpa using step, rfl⟩⟩
  mul_mem' := by
    rintro π π' ⟨B, first⟩ ⟨B', second⟩
    refine ⟨fun s s' => ∃ m, B' s m ∧ B m s', ⟨_, second.start, first.start⟩, ?_, ?_, ?_, ?_⟩
    · rintro s s' ⟨m, left, right⟩
      rw [first.holds right, second.holds left, Multiset.map_map]
      rfl
    · rintro s s' i y ⟨m, left, right⟩
      exact ⟨_, second.put i y left, first.put i (π' y) right⟩
    · rintro s s' t ρ ⟨m, left, right⟩ step
      obtain ⟨n, middle, left'⟩ := second.step left step
      obtain ⟨t', last, right'⟩ := first.step right middle
      exact ⟨t', by rwa [exchange_mul], n, left', right'⟩
    · rintro s s' t' ρ ⟨m, left, right⟩ step
      obtain ⟨n, middle, right'⟩ := first.back right step
      obtain ⟨t, last, left'⟩ := second.back left middle
      exact ⟨t, by rwa [mul_inv_rev, exchange_mul], n, left', right'⟩
  inv_mem' := by
    rintro π ⟨B, same⟩
    refine ⟨fun s s' => B s' s, same.start, ?_, ?_, ?_, ?_⟩
    · intro s s' related
      rw [same.holds related, Multiset.map_map]
      simp
    · intro s s' i y related
      simpa using same.put i (π⁻¹ y) related
    · intro s s' t ρ related step
      exact same.back related step
    · intro s s' t' ρ related step
      rw [inv_inv]
      exact same.step related step

theorem mem_symmetries {S : Interaction State Thing} {E : Entrance State Thing Way} {π : Equiv.Perm Thing} :
    π ∈ symmetries S E ↔ ∃ B, Unnoticed S E π B := Iff.rfl

/-- **The exchanges of words that nobody notices**, where `act` says what an exchange of words does to the things that
are written with them. -/
def wordSymmetries {Word : Type w} (act : Equiv.Perm Word →* Equiv.Perm Thing) (S : Interaction State Thing)
    (E : Entrance State Thing Way) : Subgroup (Equiv.Perm Word) := (symmetries S E).comap act

/-! ## Systems of rules -/

/-- A bag that starts empty and into which things are put. -/
def bag (Thing : Type v) : Entrance (Multiset Thing) Thing Unit := ⟨0, fun _ y s => y ::ₘ s⟩

variable [DecidableEq Thing] {rules : Rule Thing → Prop} {π : Equiv.Perm Thing}

theorem map_sub_perm (π : Equiv.Perm Thing) (s t : Multiset Thing) : (s - t).map π = s.map π - t.map π := by
  ext y
  have count : ∀ m : Multiset Thing, (m.map π).count y = m.count (π.symm y) := fun m => by
    conv_lhs => rw [← π.apply_symm_apply y]
    exact Multiset.count_map_eq_count' _ _ π.injective _
  rw [Multiset.count_sub, count, count, count, Multiset.count_sub]

omit [DecidableEq Thing] in
theorem map_undone (π : Equiv.Perm Thing) (s : Multiset Thing) : s.map (⇑(π⁻¹) ∘ ⇑π) = s := by
  have undone : ⇑(π⁻¹) ∘ ⇑π = id := funext fun y => π.symm_apply_apply y
  rw [undone, Multiset.map_id]

/-- The firing of a rule, exchanged. -/
theorem step_exchange (closed : ∀ ρ, rules ρ → rules (exchange π ρ)) {s t : Multiset Thing} {ρ : Rule Thing}
    (step : (ofRules rules).Step s ρ t) : (ofRules rules).Step (s.map π) (exchange π ρ) (t.map π) := by
  obtain ⟨rule, ⟨there, avoids⟩, rfl⟩ := step
  have redex : (exchange π ρ).redex = ρ.redex.map π := by simp [exchange, Rule.redex, Multiset.map_add]
  refine ⟨closed ρ rule, ⟨?_, ?_⟩, ?_⟩
  · rw [redex]
    exact Multiset.map_le_map there
  · rw [redex, ← map_sub_perm]
    intro y member
    obtain ⟨z, inRest, rfl⟩ := Multiset.mem_map.mp member
    simpa [exchange] using avoids z inRest
  · simp [exchange, Rule.result, Multiset.map_add, map_sub_perm]

/-- **An exchange goes unnoticed exactly if the rules are the same after it.** -/
theorem mem_symmetries_ofRules : π ∈ symmetries (ofRules rules) (bag Thing) ↔ ∀ ρ, rules ρ ↔ rules (exchange π ρ) := by
  constructor
  · rintro ⟨B, same⟩ ρ
    have reached : ∀ s : Multiset Thing, B s (s.map π) := fun s => by
      induction s using Multiset.induction with
      | empty => exact same.start
      | cons y s ih => rw [Multiset.map_cons]; exact same.put () y ih
    have fires : ∀ σ : Rule Thing, σ.Enabled σ.redex := fun σ => ⟨le_rfl, by simp [Avoids]⟩
    have redex : (exchange π ρ).redex = ρ.redex.map π := by simp [exchange, Rule.redex, Multiset.map_add]
    constructor
    · intro rule
      obtain ⟨_, step, _⟩ := same.step (reached ρ.redex) ⟨rule, fires ρ, rfl⟩
      exact step.1
    · intro rule
      obtain ⟨_, step, _⟩ := same.back (reached ρ.redex) ⟨rule, redex ▸ fires (exchange π ρ), rfl⟩
      simpa using step.1
  · intro closed
    have forth : ∀ ρ, rules ρ → rules (exchange π ρ) := fun ρ => (closed ρ).mp
    have back : ∀ ρ, rules ρ → rules (exchange π⁻¹ ρ) := fun ρ rule => (closed _).mpr (by simpa using rule)
    refine ⟨fun s s' => s' = s.map π, rfl, fun same => same, ?_, ?_, ?_⟩
    · rintro s _ _ y rfl
      exact (Multiset.map_cons _ _ _).symm
    · rintro s _ t ρ rfl step
      exact ⟨_, step_exchange forth step, rfl⟩
    · rintro s _ t' ρ rfl step
      refine ⟨t'.map ⇑(π⁻¹), ?_, ?_⟩
      · have undone := step_exchange back step
        rwa [Multiset.map_map, map_undone] at undone
      · have undone := map_undone π⁻¹ t'
        rwa [inv_inv, ← Multiset.map_map, eq_comm] at undone

end Systems

/-! ## Nothing hidden -/

section Hidden

variable {State : Type u} {Thing : Type v} {Way : Type x}

/-- **Plain**: what is seen there decides what can happen. -/
def Plain (S : Interaction State Thing) : Prop := ∀ ⦃s s' t : State⦄ ⦃ρ : Rule Thing⦄, S.holds s = S.holds s' →
  S.Step s ρ t → ∃ t', S.Step s' ρ t' ∧ S.holds t' = S.holds t

/-- A system of rules is plain. -/
theorem plain_ofRules [DecidableEq Thing] (rules : Rule Thing → Prop) : Plain (ofRules rules) := by
  intro s s' t ρ same step
  obtain rfl : s = s' := same
  exact ⟨t, step, rfl⟩

/-- Only one of the ways of putting a thing in. -/
def Entrance.only (E : Entrance State Thing Way) (i : Way) : Entrance State Thing Unit := ⟨E.start, fun _ => E.put i⟩

variable {S : Interaction State Thing} {E : Entrance State Thing Way}

/-- The way shows afterwards what it has put in. -/
def Shows (S : Interaction State Thing) (E : Entrance State Thing Way) (i : Way) : Prop :=
  ∀ y s, S.holds (E.put i y s) = y ::ₘ S.holds s

/-- **In a plain system calling is adding.** If all ways show what they put in, then whoever uses only one of them
notices as much as somebody who uses all. -/
theorem Plain.symmetries_only (plain : Plain S) (shows : ∀ i, Shows S E i) (i : Way) :
    symmetries S (E.only i) = symmetries S E := by
  apply le_antisymm
  · rintro π ⟨B, same⟩
    refine ⟨fun s s' => ∃ m m', S.holds s = S.holds m ∧ B m m' ∧ S.holds m' = S.holds s',
      ⟨_, _, rfl, same.start, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro s s' ⟨m, m', left, related, right⟩
      rw [← right, same.holds related, left]
    · rintro s s' j y ⟨m, m', left, related, right⟩
      refine ⟨_, _, ?_, same.put () y related, ?_⟩
      · exact (shows j y s).trans ((congrArg _ left).trans (shows i y m).symm)
      · exact (shows i (π y) m').trans ((congrArg _ right).trans (shows j (π y) s').symm)
    · rintro s s' t ρ ⟨m, m', left, related, right⟩ step
      obtain ⟨n, step₁, seen₁⟩ := plain left step
      obtain ⟨n', step₂, related'⟩ := same.step related step₁
      obtain ⟨t', step₃, seen₂⟩ := plain right step₂
      exact ⟨t', step₃, n, n', seen₁.symm, related', seen₂.symm⟩
    · rintro s s' t' ρ ⟨m, m', left, related, right⟩ step
      obtain ⟨n', step₁, seen₁⟩ := plain right.symm step
      obtain ⟨n, step₂, related'⟩ := same.back related step₁
      obtain ⟨t, step₃, seen₂⟩ := plain left.symm step₂
      exact ⟨t, step₃, n, n', seen₂, related', seen₁⟩
  · rintro π ⟨B, same⟩
    exact ⟨B, same.start, same.holds, fun _ => same.put i, same.step, same.back⟩

/-- **So no word works in one way and lies dead in another.** Where one does, the system hides something. -/
theorem Plain.live_every_way {Word : Type w} [DecidableEq Word] {act : Equiv.Perm Word →* Equiv.Perm Thing}
    (plain : Plain S) (shows : ∀ i, Shows S E i) {a : Word} (live : Live (wordSymmetries act S E) a) (i : Way) :
    Live (wordSymmetries act S (E.only i)) a := by
  unfold wordSymmetries at live ⊢
  rwa [plain.symmetries_only shows i]

end Hidden

/-! ## New words -/

section NewWords

variable {Thing : Type v} [DecidableEq Thing] {old new : Rule Thing → Prop} {speaks : Thing → Prop}

/-- **Who doesn't write the new word doesn't notice it.** Each new rule needs a thing with the new word, and the old
rules bring in none. Then the runs from a state without it are those of the old rules. -/
theorem old_programs_unchanged (needs : ∀ ρ, new ρ → ∃ y ∈ ρ.redex, speaks y)
    (silent : ∀ ρ, old ρ → ∀ y ∈ ρ.make, ¬ speaks y) {s t : Multiset Thing} {steps : List (Rule Thing)}
    (none : ∀ y ∈ s, ¬ speaks y) :
    (ofRules fun ρ => old ρ ∨ new ρ).Run s steps t ↔ (ofRules old).Run s steps t := by
  have stays : ∀ {s : Multiset Thing} {ρ : Rule Thing}, (∀ y ∈ s, ¬ speaks y) → old ρ → ∀ y ∈ ρ.result s, ¬ speaks y := by
    intro s ρ none rule y member
    rcases Multiset.mem_add.mp member with rest | made
    · exact none y (Multiset.mem_of_le tsub_le_self rest)
    · exact silent ρ rule y made
  constructor
  · intro run
    induction run with
    | nil s => exact .nil s
    | cons step _ ih =>
        obtain ⟨rule, ready, rfl⟩ := step
        have isOld : old _ := rule.resolve_right fun isNew => by
          obtain ⟨y, member, new⟩ := needs _ isNew
          exact none y (Multiset.mem_of_le ready.1 member) new
        exact .cons ⟨isOld, ready, rfl⟩ (ih (stays none isOld))
  · intro run
    induction run with
    | nil s => exact .nil s
    | cons step _ ih =>
        obtain ⟨rule, ready, rfl⟩ := step
        exact .cons ⟨.inl rule, ready, rfl⟩ (ih (stays none rule))

end NewWords

#print axioms Dead.swap_mem
#print axioms rename_dead
#print axioms mem_symmetries_ofRules
#print axioms Plain.live_every_way
#print axioms old_programs_unchanged

end Mettapedia.GSLT.Coordination.InteractionLaws.LiveWords
