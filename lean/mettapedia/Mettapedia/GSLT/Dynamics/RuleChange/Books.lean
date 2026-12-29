module

public import Mettapedia.GSLT.Dynamics.RuleChange.Spans
public import Mettapedia.GSLT.Meredith.GSLT

/-!
# Theories as sets of named rules, and what a change of them keeps

The rules of a system have names. A **book** says what the rule of each name does: from which state to which it can
lead. A **theory** over the book is a set of names; it makes a step when one of its rules fires. A rule that somebody
edits is a removed rule and a new one, and the new one has a name of its own.

A **change** of the theory `A` into the theory `B` says which rules stay: `Change.shared`. The other rules of `A` are
**removed**, the other rules of `B` are **added**. As maps of theories: the shared rules with their maps into `A` and
into `B`, both the identity on states (`Change.span`).

Three kinds of statements about a state `s`:

* `Can A P s`: from `s` the theory can reach a state where `P` holds;
* `Never A P s`: from `s` it never reaches one;
* `Eventually A P s`: every run from `s` gets to one in the end. Nothing runs past it for ever, nothing gets stuck before.

## The table

| the change | keeps | may break (`Controls`) |
|---|---|---|
| adds rules | `Can` (`can_mono`), every positive formula (`positive_mono`) | `Never`, `Eventually` |
| takes rules away | `Never` (`never_anti`) | `Can`; `Eventually`, by getting stuck |
| splits a rule into several | `Can`, in more steps (`within_of_split`) | "next"; `Never`, in between; `Eventually` |
| adds no new step to the old states | every modal statement there (`sat_iff_of_sameSteps`) | nothing |
| puts one rule in the place of another | `Can` for the runs of shared rules (`can_of_shared_rules`) | the rest |

Why adding rules goes one way: a statement can use the steps of a theory in two manners. "Can" names some step, and a
step that was there is still there. "Never" goes through all steps, and now there are more. "In the end" does both, so
neither adding nor taking away is harmless.

## Changes compose

Two changes in a row share what both share (`Change.andThen`). Here composition has units and is associative on the
nose (`Change.same_andThen`, `Change.andThen_same`, `Change.andThen_assoc`), since the shared part is a set of names.
A rule that is taken out and put back later is an added rule: nobody looked after it in between.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange

open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.HennessyMilner (Formula PosFormula)
open Mettapedia.GSLT.InevitableObservation (Inevitable)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

universe u v w

/-- **A book of rules**: from which state to which the rule of each name can lead. -/
abbrev Book (Rule : Type u) (State : Type v) := Rule → State → State → Prop

namespace Book

variable {Rule : Type u} {State : Type v} (fires : Book Rule State)

/-- **A step of the theory `A`**: one of its rules fires. -/
def Step (A : Set Rule) (s t : State) : Prop := ∃ r ∈ A, fires r s t

/-- A run of the theory `A`: finitely many steps, one after the other. -/
abbrev Reach (A : Set Rule) : State → State → Prop := Relation.ReflTransGen (fires.Step A)

/-- From `s`, the theory `A` can reach a state where `P` holds. -/
def Can (A : Set Rule) (P : State → Prop) (s : State) : Prop := ∃ t, fires.Reach A s t ∧ P t

/-- From `s`, the theory `A` never reaches a state where `P` holds. -/
def Never (A : Set Rule) (P : State → Prop) (s : State) : Prop := ∀ t, fires.Reach A s t → ¬ P t

/-- From `s`, every run of the theory `A` gets to a state where `P` holds in the end. -/
abbrev Eventually (A : Set Rule) (P : State → Prop) (s : State) : Prop := Inevitable (fires.Step A) P s

variable {fires} {A B C D : Set Rule} {P : State → Prop} {s t : State}

theorem never_iff_not_can : fires.Never A P s ↔ ¬ fires.Can A P s := by simp [Never, Can]

theorem Step.mono (more : A ⊆ B) (step : fires.Step A s t) : fires.Step B s t := by
  obtain ⟨r, inA, fired⟩ := step
  exact ⟨r, more inA, fired⟩

theorem Reach.mono (more : A ⊆ B) (run : fires.Reach A s t) : fires.Reach B s t := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (Step.mono more step)

/-! ## As a rewrite theory -/

variable (fires) in
/-- The theory `A` as a rewrite theory. Equal states are the same state. -/
def theory (A : Set Rule) : OperationalTheory.{v} := ⟨equalityGSLT State (fires.Step A)⟩

variable (fires) in
/-- **More rules**: a map of theories, the identity on states. -/
def incl (more : A ⊆ B) : fires.theory A ⟶ fires.theory B :=
  ⟨id, id, fun step => Step.mono more step⟩

variable (fires A) in
/-- A property of states as an observation of the theory `A`. -/
def observe (P : State → Prop) : EquationPredicate (fires.theory A).theory :=
  ⟨P, fun {_ _} same => iff_of_eq (congrArg P same)⟩

theorem multiStep_iff : (fires.theory A).theory.MultiStep s t ↔ fires.Reach A s t :=
  Meredith.multiStep_iff_reflTransGen _ _ _

/-- `Can` is the library's reachability. -/
theorem can_iff_semanticReach :
    fires.Can A P s ↔ semanticReach (fires.theory A).theory (fires.observe A P) s :=
  exists_congr fun _ => and_congr multiStep_iff.symm Iff.rfl

variable (fires) in
/-- The modal formula `φ` at the state `s` of the theory `A`; `V` says where each of its observations holds. -/
def Sat {Atom : Type w} (A : Set Rule) (V : Atom → State → Prop) (φ : Formula Atom Unit) (s : State) : Prop :=
  (logic fun a => fires.observe A (V a)).sat φ s

variable (fires) in
/-- The positive formula `φ` at the state `s` of the theory `A`. -/
def PosSat {Atom : Type w} (A : Set Rule) (V : Atom → State → Prop) (φ : PosFormula Atom Unit) (s : State) : Prop :=
  (logic fun a => fires.observe A (V a)).psat φ s

/-! ### When is "leave the state as it is" a map?

There are three classes of maps, and for each a plain question about the rules. -/

/-- **A map that carries a step to a step**: `B` can make each step of `A`. -/
theorem exists_stepMap_iff : (∃ f : fires.theory A ⟶ fires.theory B, f.mapTerm = id) ↔
    ∀ s t, fires.Step A s t → fires.Step B s t := by
  constructor
  · rintro ⟨⟨_, _, mapStep⟩, rfl⟩ s t step
    exact mapStep step
  · exact fun h => ⟨⟨id, id, fun step => h _ _ step⟩, rfl⟩

/-- **A map that carries a step to a run**: `B` has a run for each step of `A`. -/
theorem exists_runMap_iff :
    (∃ f : (⟨(fires.theory A).theory⟩ : PathTheory) ⟶ ⟨(fires.theory B).theory⟩, f.mapTerm = id) ↔
      ∀ s t, fires.Step A s t → fires.Reach B s t := by
  constructor
  · rintro ⟨⟨_, _, mapStep⟩, rfl⟩ s t step
    obtain ⟨_, run, rfl⟩ := mapStep step
    exact multiStep_iff.mp run
  · exact fun h => ⟨⟨id, id, fun step => ⟨_, multiStep_iff.mpr (h _ _ step), rfl⟩⟩, rfl⟩

/-- **A map that covers**, for a theory with more rules: these rules do nothing that the others can't do. -/
theorem covers_incl_iff (more : A ⊆ B) :
    covers (fires.incl more) ↔ ∀ s t, fires.Step B s t → fires.Step A s t :=
  ⟨fun h s t step => by
    obtain ⟨_, small, rfl⟩ := h (s := s) (t := t) step
    exact small, fun h s t step => ⟨t, h s t step, rfl⟩⟩

end Book

/-! ## Changes -/

/-- **A change** of the theory `A` into the theory `B`: which rules stay. -/
@[ext] structure Change {Rule : Type u} (A B : Set Rule) where
  /-- The rules that stay. -/
  shared : Set Rule
  old : shared ⊆ A
  new : shared ⊆ B

namespace Change

variable {Rule : Type u} {State : Type v} {fires : Book Rule State} {A B C D : Set Rule}

/-- The rules that go. -/
def removed (c : Change A B) : Set Rule := A \ c.shared

/-- The rules that come. -/
def added (c : Change A B) : Set Rule := B \ c.shared

/-- Every rule that is in both theories stays. -/
def keepAll (A B : Set Rule) : Change A B := ⟨A ∩ B, Set.inter_subset_left, Set.inter_subset_right⟩

/-- The change back. -/
def undo (c : Change A B) : Change B A := ⟨c.shared, c.new, c.old⟩

/-- Nothing changes. -/
def same (A : Set Rule) : Change A A := ⟨A, subset_rfl, subset_rfl⟩

/-- **One change after another**: what stays is what both keep. -/
def andThen (c : Change A B) (d : Change B C) : Change A C :=
  ⟨c.shared ∩ d.shared, Set.inter_subset_left.trans c.old, Set.inter_subset_right.trans d.new⟩

section Laws

variable (c : Change A B) (d : Change B C) (e : Change C D)

@[simp] theorem same_andThen : (same A).andThen c = c := Change.ext (Set.inter_eq_right.mpr c.old)

@[simp] theorem andThen_same : c.andThen (same B) = c := Change.ext (Set.inter_eq_left.mpr c.new)

theorem andThen_assoc : (c.andThen d).andThen e = c.andThen (d.andThen e) := Change.ext (Set.inter_assoc _ _ _)

@[simp] theorem undo_undo : c.undo.undo = c := rfl

theorem undo_andThen : (c.andThen d).undo = d.undo.andThen c.undo := Change.ext (Set.inter_comm _ _)

@[simp] theorem added_undo : c.undo.added = c.removed := rfl

@[simp] theorem removed_undo : c.undo.removed = c.added := rfl

theorem shared_union_added : c.shared ∪ c.added = B := Set.union_sdiff_cancel c.new

theorem shared_union_removed : c.shared ∪ c.removed = A := Set.union_sdiff_cancel c.old

/-- What the whole adds: what the second part adds, and what the first added and the second kept. -/
theorem added_andThen : (c.andThen d).added = d.added ∪ (c.added ∩ d.shared) := by
  ext r
  have : r ∈ d.shared → r ∈ C := fun h => d.new h
  have : r ∈ d.shared → r ∈ B := fun h => d.old h
  simp only [added, andThen, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
  tauto

/-- What the whole removes: what the first part removes, and what the first kept and the second removes. -/
theorem removed_andThen : (c.andThen d).removed = c.removed ∪ (c.shared ∩ d.removed) := by
  ext r
  have : r ∈ c.shared → r ∈ A := fun h => c.old h
  have : r ∈ c.shared → r ∈ B := fun h => c.new h
  simp only [removed, andThen, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
  tauto

end Laws

/-- A step of the new theory is a step by a shared rule or by an added one. -/
theorem step_new_iff (c : Change A B) {s t : State} :
    fires.Step B s t ↔ fires.Step c.shared s t ∨ fires.Step c.added s t := by
  constructor
  · rintro ⟨r, inB, fired⟩
    by_cases stays : r ∈ c.shared
    · exact .inl ⟨r, stays, fired⟩
    · exact .inr ⟨r, ⟨inB, stays⟩, fired⟩
  · rintro (step | step)
    · exact Book.Step.mono c.new step
    · exact Book.Step.mono Set.sdiff_subset step

/-- A step of the old theory is a step by a shared rule or by a removed one. -/
theorem step_old_iff (c : Change A B) {s t : State} :
    fires.Step A s t ↔ fires.Step c.shared s t ∨ fires.Step c.removed s t := c.undo.step_new_iff

variable (fires) in
/-- **The change as a pair of maps** out of the theory of the shared rules. Both leave the state as it is. -/
def span (c : Change A B) : Span ⊤ ⊤ (fires.theory A) (fires.theory B) :=
  ⟨fires.theory c.shared, fires.incl c.old, fires.incl c.new, trivial, trivial⟩

/-- The map into the new theory covers exactly when the added rules do nothing that shared rules can't do. -/
theorem covers_new_iff (c : Change A B) :
    covers (c.span fires).r ↔ ∀ r ∈ c.added, ∀ s t, fires r s t → fires.Step c.shared s t := by
  refine (Book.covers_incl_iff c.new).trans ⟨fun h r isNew s t fired => h s t ⟨r, isNew.1, fired⟩, ?_⟩
  intro h s t step
  rcases c.step_new_iff.mp step with old | ⟨r, isNew, fired⟩
  · exact old
  · exact h r isNew s t fired

/-- The map into the old theory covers exactly when the removed rules did nothing that shared rules can't do. -/
theorem covers_old_iff (c : Change A B) :
    covers (c.span fires).l ↔ ∀ r ∈ c.removed, ∀ s t, fires r s t → fires.Step c.shared s t :=
  c.undo.covers_new_iff

end Change

/-! ## The table -/

namespace Book

variable {Rule : Type u} {State : Type v} {fires : Book Rule State} {A B : Set Rule} {P : State → Prop} {s t : State}

/-- **Adding rules keeps "can".** -/
theorem can_mono (more : A ⊆ B) (can : fires.Can A P s) : fires.Can B P s := by
  obtain ⟨t, run, holds⟩ := can
  exact ⟨t, Reach.mono more run, holds⟩

/-- **Taking rules away keeps "never".** -/
theorem never_anti (less : B ⊆ A) (never : fires.Never A P s) : fires.Never B P s :=
  fun t run => never t (Reach.mono less run)

/-- **Adding rules keeps every positive formula.** -/
theorem positive_mono (more : A ⊆ B) {Atom : Type w} (V : Atom → State → Prop) (φ : PosFormula Atom Unit)
    (holds : fires.PosSat A V φ s) : fires.PosSat B V φ s :=
  positive_kept (Span.grow (Wₗ := ⊤) (Wᵣ := ⊤) (fires.incl more) trivial) (MorphismProperty.id_mem covers _)
    _ _ (fun _ _ h => h) φ s holds

/-- **What shared rules alone can do can still be done**, whatever the change. -/
theorem can_of_shared_rules (c : Change A B) (can : fires.Can c.shared P s) : fires.Can B P s := can_mono c.new can

/-! ### Splitting a rule -/

variable (fires) in
/-- A run of at most `n` steps. -/
def Within (A : Set Rule) : ℕ → State → State → Prop
  | 0, s, t => s = t
  | n + 1, s, t => s = t ∨ ∃ m, fires.Step A s m ∧ Within A n m t

theorem Within.refl : ∀ (n : ℕ) (s : State), fires.Within A n s s
  | 0, _ => rfl
  | _ + 1, _ => .inl rfl

theorem Within.mono_steps {n m : ℕ} (le : n ≤ m) {s t : State} (run : fires.Within A n s t) : fires.Within A m s t := by
  induction n generalizing m s with
  | zero => exact (show s = t from run) ▸ .refl m s
  | succ n ih =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rcases run with rfl | ⟨x, step, rest⟩
      · exact .refl _ _
      · exact .inr ⟨x, step, ih (by omega) rest⟩

theorem Within.trans {n m : ℕ} {s t u : State} (first : fires.Within A n s t) (second : fires.Within A m t u) :
    fires.Within A (n + m) s u := by
  induction n generalizing s with
  | zero => exact (show s = t from first) ▸ (Nat.zero_add m).symm ▸ second
  | succ n ih =>
      rcases first with rfl | ⟨x, step, rest⟩
      · exact second.mono_steps (by omega)
      · rw [Nat.add_right_comm]
        exact .inr ⟨x, step, ih rest⟩

theorem reach_iff_exists_within : fires.Reach A s t ↔ ∃ n, fires.Within A n s t := by
  constructor
  · intro run
    induction run using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head step _ ih =>
        obtain ⟨n, rest⟩ := ih
        exact ⟨n + 1, .inr ⟨_, step, rest⟩⟩
  · rintro ⟨n, run⟩
    induction n generalizing s with
    | zero => exact (show s = t from run) ▸ .refl
    | succ n ih =>
        rcases run with rfl | ⟨x, step, rest⟩
        · exact .refl
        · exact .head step (ih rest)

/-- **Splitting rules keeps "can", in more steps.** If each firing of a removed rule is a run of at most `k` steps of the
new theory, then what took `n` steps takes at most `n * k`. -/
theorem within_of_split (c : Change A B) {k : ℕ} (positive : 1 ≤ k)
    (split : ∀ r ∈ c.removed, ∀ s t, fires r s t → fires.Within B k s t) {n : ℕ} {s t : State}
    (run : fires.Within A n s t) : fires.Within B (n * k) s t := by
  induction n generalizing s with
  | zero => exact (show s = t from run) ▸ .refl _ s
  | succ n ih =>
      rcases run with rfl | ⟨m, step, rest⟩
      · exact .refl _ _
      · have one : fires.Within B k s m := by
          rcases c.step_old_iff.mp step with ⟨r, stays, fired⟩ | ⟨r, goes, fired⟩
          · exact Within.mono_steps positive (.inr ⟨m, ⟨r, c.new stays, fired⟩, rfl⟩)
          · exact split r goes s m fired
        have := one.trans (ih rest)
        rwa [Nat.add_comm, ← Nat.succ_mul] at this

/-! ### No new step at the old states -/

variable (fires A B) in
/-- At the states in `Old` both theories have the same steps, and these stay in `Old`. -/
def SameSteps (Old : State → Prop) : Prop :=
  ∀ ⦃s⦄, Old s → ∀ t, (fires.Step A s t ↔ fires.Step B s t) ∧ (fires.Step A s t → Old t)

variable {Old : State → Prop}

/-- The states in `Old`, with the steps that both theories have there. -/
def SameSteps.span (h : fires.SameSteps A B Old) : Span covers covers (fires.theory A) (fires.theory B) where
  apex := ⟨equalityGSLT {s // Old s} fun s t => fires.Step A s.1 t.1⟩
  l := ⟨Subtype.val, congrArg _, id⟩
  r := ⟨Subtype.val, congrArg _, fun {s t} step => (h s.2 t.1).1.mp step⟩
  wl := fun s t step => ⟨⟨t, (h s.2 t).2 step⟩, step, rfl⟩
  wr := fun s t step => ⟨⟨t, (h s.2 t).2 ((h s.2 t).1.mpr step)⟩, (h s.2 t).1.mpr step, rfl⟩

/-- **Where no step comes and none goes, every modal statement is kept.** -/
theorem sat_iff_of_sameSteps (h : fires.SameSteps A B Old) {Atom : Type w} (V : Atom → State → Prop)
    (φ : Formula Atom Unit) (old : Old s) : fires.Sat A V φ s ↔ fires.Sat B V φ s :=
  formula_iff h.span h.span.wl h.span.wr _ _ (fun _ _ => Iff.rfl) φ ⟨s, old⟩

/-- Where no step comes and none goes, every run gets to `P` in the end before exactly if it does after. -/
theorem eventually_iff_of_sameSteps (h : fires.SameSteps A B Old) (P : State → Prop) (old : Old s) :
    fires.Eventually A P s ↔ fires.Eventually B P s :=
  always_iff h.span h.span.wl h.span.wr (before := fires.observe A P) (after := fires.observe B P)
    (fun _ => Iff.rfl) ⟨s, old⟩

/-- Where no step comes and none goes, the same can happen before and after. -/
theorem can_iff_of_sameSteps (h : fires.SameSteps A B Old) (P : State → Prop) (old : Old s) :
    fires.Can A P s ↔ fires.Can B P s := by
  have inOld : ∀ {t}, fires.Reach A s t → Old t ∧ fires.Reach B s t := by
    intro t run
    induction run with
    | refl => exact ⟨old, .refl⟩
    | tail _ step ih => exact ⟨(h ih.1 _).2 step, ih.2.tail ((h ih.1 _).1.mp step)⟩
  have back : ∀ {t}, fires.Reach B s t → Old t ∧ fires.Reach A s t := by
    intro t run
    induction run with
    | refl => exact ⟨old, .refl⟩
    | tail _ step ih =>
        have step' := (h ih.1 _).1.mpr step
        exact ⟨(h ih.1 _).2 step', ih.2.tail step'⟩
  exact ⟨fun ⟨t, run, holds⟩ => ⟨t, (inOld run).2, holds⟩, fun ⟨t, run, holds⟩ => ⟨t, (back run).2, holds⟩⟩

/-- **Adding rules that give the old states no new step** leaves the steps there as they are. -/
theorem sameSteps_of_growth (more : A ⊆ B) (closed : ∀ r ∈ A, ∀ ⦃s t⦄, fires r s t → Old s → Old t)
    (quiet : ∀ r ∈ B \ A, ∀ ⦃s t⦄, Old s → fires r s t → fires.Step A s t) : fires.SameSteps A B Old := by
  refine fun s old t => ⟨⟨fun step => Step.mono more step, ?_⟩, fun ⟨r, inA, fired⟩ => closed r inA fired old⟩
  rintro ⟨r, inB, fired⟩
  by_cases known : r ∈ A
  · exact ⟨r, known, fired⟩
  · exact quiet r ⟨inB, known⟩ old fired

/-- **Nothing less keeps them all.** If at `s` every statement "`P` holds after each step" that is true of the old theory
is true of the new one, then the new theory has no new step at `s`. -/
theorem no_new_step_iff : (∀ P : State → Prop, (∀ t, fires.Step A s t → P t) → ∀ t, fires.Step B s t → P t) ↔
    ∀ t, fires.Step B s t → fires.Step A s t :=
  ⟨fun kept => kept _ fun _ step => step, fun h _ all t step => all t (h t step)⟩

end Book

#print axioms Book.within_of_split
#print axioms Book.sat_iff_of_sameSteps
#print axioms Book.can_iff_of_sameSteps
#print axioms Change.andThen_assoc

end Mettapedia.GSLT.Dynamics.RuleChange
