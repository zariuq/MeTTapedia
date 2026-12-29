module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Core

/-!
# Transforms in a space

A closed transform denotes the same atom in every frame. Its local frame
belongs to the transform and is opened afresh with the rest of the firing.
An `await` takes its own occurrence, a `whenever` reads it. This is a real
clause of the ordinary firing, including its conflict and freshness tests.

A loose occurrence might unify with a transform without denoting it. Only
the knowledge *before* the firing may decide what acts. On spaces where
every possible match is determined, `step_iff_program` proves that adding
the clauses alone suffices.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (mem_fire)

universe u v w e i
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
  {X : Frames Tm Hom} {O : Type i} {E : Extensions.{u,w,e} Hom}

inductive Mode where
  | await
  | whenever
deriving DecidableEq

/-- A closed description of a transform. The atom can be used in patterns,
under binders, and at any later frame. -/
structure Transform (X : Frames Tm Hom) where
  mode : Mode
  rule : Rule Tm
  atom : (a : Obj) → Tm a
  closed : ∀ {a b : Obj} (σ : Hom a b), X.act σ (atom a) = atom b

/-- The language chooses the descriptions that can be read. In particular
a malformed atom need not have any reading. -/
structure Language (X : Frames Tm Hom) where
  reads : Set (Transform X)
  unique : ∀ ⦃t⦄, t ∈ reads → ∀ ⦃r⦄, r ∈ reads →
    ∀ {a}, X.E (t.atom a) (r.atom a) → t = r

namespace Transform

variable (t : Transform X)

/-- At the head of the corresponding list, before the author's clauses. -/
def stored : Rule Tm :=
  let r := t.rule
  { r with body := match t.mode with
    | .await => {r.body with take := t.atom r.locals :: r.body.take}
    | .whenever => {r.body with read := t.atom r.locals :: r.body.read} }

/-- A row that already denotes this atom, including the case where
earlier equations have determined it. -/
def Known (s : State Tm O) (o : O) : Prop :=
  X.Entails s.knowledge fun b σ => X.E (t.atom b) (X.act σ (s.label o))

theorem literal {s : State Tm O} {o : O} (h : s.label o = t.atom s.frame) : t.Known s o := by
  intro b σ _
  rw [h, t.closed σ]
  exact (X.equivalence _).refl _

/-- In particular an atom with two different possible meanings cannot act. -/
theorem waits {s : State Tm O} {o : O} {b : Obj} {σ τ : Hom s.frame b}
    (first : X.Models σ s.knowledge) (second : X.Models τ s.knowledge)
    (openValue : ¬ X.E (X.act σ (s.label o)) (X.act τ (s.label o))) :
    ¬ t.Known s o := by
  intro known
  exact openValue ((X.equivalence b).trans ((X.equivalence b).symm (known b σ first))
    (known b τ second))

/-- Choices of a transform and of one actual copy of its atom. -/
structure Choice (t : Transform X) (O : Type i) (E : Extensions.{u,w,e} Hom) (a : Obj) where
  own : O
  ext : E.Ext a
  opening : Hom t.rule.locals (E.target ext)
  selection : Selection O
  seen : List (Finset O)

namespace Choice

variable {t} {a : Obj} (c : t.Choice O E a)

/-- The extra dependency is part of the selection. -/
def withOwn : Selection O :=
  match t.mode with
  | .await => {c.selection with taken := c.own :: c.selection.taken}
  | .whenever => {c.selection with read := c.own :: c.selection.read}

def firing : Firing O E ({t.stored} : Program Tm) a :=
  ⟨t.stored, Program.singletonOccurrence _, c.ext, c.opening, c.withOwn, c.seen⟩

/-- The matching choice beside a space. -/
def beside : Firing O E ({t.rule} : Program Tm) a :=
  ⟨t.rule, Program.singletonOccurrence _, c.ext, c.opening, c.selection, c.seen⟩

variable [DecidableEq O] {s : State Tm O} (d : t.Choice O E s.frame)

theorem present (ad : d.firing.Admits X s) : d.own ∈ s.present := by
  cases h : t.mode with
  | await =>
    apply ad.2.1.taken_subset
    simp [firing, withOwn, Selection.commit, h]
  | whenever =>
    apply ad.2.1.kept_subset
    simp [firing, withOwn, Selection.commit, h]

theorem consumed (once : t.mode = .await) (ad : d.firing.Admits X s) :
    d.own ∉ (d.firing.result X s).present := by
  intro still
  rcases mem_fire.mp still with h | h
  · exact h.2 (by simp [firing, withOwn, Selection.commit, once])
  · exact Finset.disjoint_left.mp ad.2.1.fresh h (d.present ad)

theorem persists (stay : t.mode = .whenever) (ad : d.firing.Admits X s) :
    d.own ∈ (d.firing.result X s).present ∧ t.Known (d.firing.result X s) d.own := by
  have kept : d.own ∈ (d.firing.selection.commit (T := Unit)).kept := by
    simp [firing, withOwn, Selection.commit, stay]
  have old := d.present ad
  have fresh : d.own ∉ d.firing.selection.made := by
    intro made
    exact Finset.disjoint_left.mp ad.2.1.fresh (List.mem_toFinset.mpr made) old
  refine ⟨mem_fire.mpr (.inl ⟨old, fun taken => Finset.disjoint_left.mp ad.2.1.apart taken kept⟩), ?_⟩
  intro b σ solved
  rw [d.firing.result_label_other (X := X) fresh]
  have eq := d.firing.read_solved (X := X) (s := s) solved
    (p := X.act d.opening (t.atom t.rule.locals)) (o := d.own)
    (by simp [firing, withOwn, Firing.opened, RuleInstance.map, stored, stay]; exact List.mem_cons_self)
  erw [t.closed d.opening, t.closed σ] at eq
  exact eq

/-- Even without asking whether the occurrence was already determined,
the ordinary firing gives one solution that sees the atom. -/
theorem possible (ad : d.firing.Admits X s) :
    ∃ b, ∃ σ : Hom s.frame b, X.Models σ s.knowledge ∧
      X.E (t.atom b) (X.act σ (s.label d.own)) := by
  obtain ⟨b, σ, solved⟩ := ad.2.2.1
  refine ⟨b, X.comp σ (E.weaken d.ext), d.firing.knowledge_solved solved, ?_⟩
  erw [X.act_comp]
  have eq : X.E (X.act σ (X.act d.opening (t.atom t.rule.locals)))
      (X.act σ (d.firing.row X s d.own)) := by
    cases h : t.mode with
    | await =>
      apply d.firing.take_solved (X := X) (s := s) solved
      simp [firing, withOwn, Firing.opened, RuleInstance.map, stored, h]
      exact List.mem_cons_self
    | whenever =>
      apply d.firing.read_solved (X := X) (s := s) solved
      simp [firing, withOwn, Firing.opened, RuleInstance.map, stored, h]
      exact List.mem_cons_self
  erw [t.closed d.opening, t.closed σ] at eq
  exact eq

end Choice

variable [DecidableEq O] {s s' : State Tm O}

/-- One firing from the space. -/
def Fires (E : Extensions.{u,w,e} Hom) (s s' : State Tm O) : Prop :=
  ∃ d : t.Choice O E s.frame,
    t.Known s d.own ∧ d.firing.Admits X s ∧ d.firing.result X s = s'

/-- The ordinary self-clause obtains every choice, including each copy
when more than one occurrence has the same label. -/
theorem stored_iff :
    Transition X O E ({t.stored} : Program Tm) s s' ↔
      ∃ d : t.Choice O E s.frame, d.firing.Admits X s ∧ d.firing.result X s = s' := by
  constructor
  · rintro ⟨⟨r, site, ext, opening, ⟨taken, read, made⟩, seen⟩, ad, reached⟩
    obtain rfl : t.stored = r := site.2
    cases h : t.mode with
    | await =>
      cases taken with
      | nil =>
        have bad := (show Firing.Admits X s _ from ad).1.2.2.2.1
        simp [stored, h] at bad
      | cons o taken =>
        let d : t.Choice O E s.frame := ⟨o, ext, opening, ⟨taken,read,made⟩, seen⟩
        refine ⟨d, ?_, ?_⟩ <;> simp only [Choice.firing, Choice.withOwn, d, h]
        · exact ad
        · exact reached
    | whenever =>
      cases read with
      | nil =>
        have bad := (show Firing.Admits X s _ from ad).1.2.2.2.2.1
        simp [stored, h] at bad
      | cons o read =>
        let d : t.Choice O E s.frame := ⟨o, ext, opening, ⟨taken,read,made⟩, seen⟩
        refine ⟨d, ?_, ?_⟩ <;> simp only [Choice.firing, Choice.withOwn, d, h]
        · exact ad
        · exact reached
  · rintro ⟨d, ad, reached⟩
    exact ⟨d.firing, ad, reached⟩

end Transform

section Step

variable [DecidableEq O] (L : Language X) (E : Extensions.{u,w,e} Hom) (P : Program Tm)

/-- Ordinary transforms beside the space, and each readable closed
transform guarded by its own occurrence. -/
def program (P : Program Tm) (cache : Set (Transform X)) : Program Tm :=
  P + Program.ofSet (Transform.stored '' cache)

/-- The step with a given set of descriptions. -/
def Step (cache : Set (Transform X)) (s s' : State Tm O) : Prop :=
  Transition X O E P s s' ∨ ∃ t ∈ cache, t.Fires E s s'

def live (L : Language X) (s : State Tm O) : Set (Transform X) :=
  {t | t ∈ L.reads ∧ ∃ o ∈ s.present, t.Known s o}

/-- If there is no transform in the space, exactly the old steps remain. -/
theorem no_acting_atom {s s' : State Tm O} (none : live L s = ∅) :
    Step E P L.reads s s' ↔ Transition X O E P s s' := by
  refine ⟨?_, .inl⟩
  rintro (h | ⟨t, read, d, known, ad, _⟩)
  · exact h
  have h : t ∈ live L s := ⟨read, d.own, d.present ad, known⟩
  rw [none] at h
  exact h.elim

/-- Each row either denotes a particular code already or cannot
acquire that meaning by a possible further choice. -/
def Determined (L : Language X) (s : State Tm O) : Prop :=
  ∀ t ∈ L.reads, ∀ o ∈ s.present, (∃ b, ∃ σ : Hom s.frame b,
    X.Models σ s.knowledge ∧ X.E (t.atom b) (X.act σ (s.label o))) → t.Known s o

theorem step_iff_program {s s' : State Tm O} (closed : Determined L s) :
    Step E P L.reads s s' ↔ Transition X O E (program P L.reads) s s' := by
  rw [transition_iff_exists_mem (program P L.reads)]
  simp only [program, Program.mem_add, Program.mem_ofSet, Set.mem_image]
  constructor
  · rintro (fixed | ⟨t, read, d, _, ad, reached⟩)
    · obtain ⟨r, mem, one⟩ := (transition_iff_exists_mem P s s').mp fixed
      exact ⟨r, .inl mem, one⟩
    · exact ⟨t.stored, .inr ⟨t, read, rfl⟩, d.firing, ad, reached⟩
  · rintro ⟨r, mem | ⟨t, read, rfl⟩, one⟩
    · exact .inl ((transition_iff_exists_mem P s s').mpr ⟨r, mem, one⟩)
    · obtain ⟨d, ad, reached⟩ := t.stored_iff.mp one
      exact .inr ⟨t, read, d, closed t read d.own (d.present ad) (d.possible ad), ad, reached⟩

end Step

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting
