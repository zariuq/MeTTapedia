module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SnapshotGuards

/-!
# Which changes of a solution can a guard see?

A test has two kinds of observations. Equality sees only its two
terms. Each quantified test, count or collection sees exactly which
occurrences match its opened pattern. We can transport these facts
between different target frames. In particular a faithful extension of
a frame preserves a counterexample to a guard.

A pattern that is apart from a row in every instance does not need
that row to be fixed. Both conditions are on terms with the original
language's binding and substitution action.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe u v w z k

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {O : Type z} {E : Extensions.{u,w,k} Hom} {P : Program Tm}
    {X : Frames Tm Hom} {s : State Tm O} {x : E.Ext s.frame}
    {m : Member O E P x} {l : List (Member O E P x)} {b c : Obj}

def Reflects (X : Frames Tm Hom) (j : Hom b c) : Prop :=
  ∀ a d : Tm b, X.E (X.act j a) (X.act j d) → X.E a d

/-- Extend two assignments to one target, preserving all distinctions
of the first. Only the second may be specialized. -/
def Common (X : Frames Tm Hom) : Prop :=
  ∀ a b, ∃ c, ∃ j : Hom a c, Reflects X j ∧ Nonempty (Hom b c)

def TestPattern (X : Frames Tm Hom) (m : Member O E P x) (p : Tm (E.target x)) :=
  (∃ q, Check.predicate q p ∈ (m.firing.opened X).checks) ∨
    (∃ n, Check.count p n ∈ (m.firing.opened X).checks) ∨ p ∈ m.firing.collectOpened X

/-- Relate solutions into possibly different targets using truth values
of comparisons. No comparison across different sorts is required. -/
structure Observes (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) (σ : Hom (E.target y) b) (τ : Hom (E.target y) c) : Prop where
  equal : ∀ a d, Check.equal a d ∈ (m.firing.opened X).checks →
    (X.E (X.act σ a) (X.act σ d) ↔ X.E (X.act τ a) (X.act τ d))
  row : ∀ p, TestPattern X m p → ∀ o ∈ s.present,
    X.E (X.act σ p) (X.act σ (m.firing.row X s o)) ↔
      X.E (X.act τ p) (X.act τ (m.firing.row X s o))

variable {σ : Hom (E.target x) b} {τ : Hom (E.target x) c}

theorem Observes.rows (h : Observes X s m σ τ) {p : Tm (E.target x)}
    (tested : TestPattern X m p) :
    matchesAt X σ (m.firing.row X s) s.present p =
      matchesAt X τ (m.firing.row X s) s.present p := by
  ext o
  rw [mem_matchesAt,mem_matchesAt]
  exact and_congr_right (h.row p tested o)

theorem Observes.holds (h : Observes X s m σ τ) :
    m.firing.Holds X s σ ↔ m.firing.Holds X s τ := by
  unfold Firing.Holds
  apply and_congr
  · refine forall₂_congr fun t inside => ?_
    cases t with
    | equal a d => exact h.equal a d inside
    | predicate q p => exact q.holds_congr (h.row p (.inl ⟨q,inside⟩))
    | count p n =>
      simp only [checkHolds,h.rows (p := p) (.inr (.inl ⟨n,inside⟩))]
  · refine forall₂_congr fun q inside => ?_
    have tested : TestPattern X m q.1 := .inr (.inr (List.of_mem_zip inside).1)
    rw [h.rows tested]

theorem Reflects.observes {j : Hom b c} (h : Reflects X j) :
    Observes X s m (X.comp j σ) σ := by
  have cmp (p r : Tm (E.target x)) :
      X.E (X.act (X.comp j σ) p) (X.act (X.comp j σ) r) ↔
      X.E (X.act σ p) (X.act σ r) := by
    rw [X.act_comp,X.act_comp]
    exact ⟨h _ _,X.preserves j⟩
  exact ⟨fun a d _ => cmp a d,fun p _ o _ => cmp p _⟩

def Fixed (X : Frames Tm Hom) {a : Obj} (t : Tm a) :=
  ∀ b, ∀ σ τ : Hom a b, X.E (X.act σ t) (X.act τ t)

def Apart (X : Frames Tm Hom) {a : Obj} (p r : Tm a) :=
  ∀ b, ∀ σ : Hom a b, ¬ X.E (X.act σ p) (X.act σ r)

/-- All selected rows are rigid. A checked pattern may also rule a
row out prior to learning anything about it. -/
structure Insensitive (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) : Prop where
  uses : ∀ o, o ∈ m.selection.taken ∨ o ∈ m.selection.read → Fixed X (m.firing.row X s o)
  tests : ∀ p, TestPattern X m p → ∀ o ∈ s.present,
    Fixed X (m.firing.row X s o) ∨ Apart X p (m.firing.row X s o)

def Entry (X : Frames Tm Hom) (s : State Tm O) (w : Hom s.frame c) (u v : Hom c b) :=
  ∀ t, s.Mentions t → X.E (X.act u (X.act w t)) (X.act v (X.act w t))

def Local (X : Frames Tm Hom) (m : Member O E P x) (u v : Hom (E.target x) b) :=
  ∀ t ∈ m.rule.terms,
    X.E (X.act u (X.act m.opening t)) (X.act v (X.act m.opening t))

def Compatible (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) (u v : Hom (E.target y) b) :=
  Entry X s (E.weaken y) u v ∨ Insensitive X s m

theorem congruent {p q r t : Tm b} (left : X.E p q) (right : X.E r t) :
    X.E p r ↔ X.E q t :=
  let e := X.equivalence b
  ⟨fun h => e.trans (e.symm left) (e.trans h right),
    fun h => e.trans left (e.trans h (e.symm right))⟩

variable {v : Hom (E.target x) b}

theorem Local.check {check : Check (Tm (E.target x))} (h : Local X m σ v)
    (used : check ∈ (m.firing.opened X).checks) {p : Tm (E.target x)}
    (pos : p ∈ checkTerms check) : X.E (X.act σ p) (X.act v p) := by
  obtain ⟨raw,mem,rfl⟩ := List.mem_map.mp used
  have mapped : p ∈ (checkTerms raw).map (X.act m.opening) := by
    cases raw <;> exact pos
  obtain ⟨src,inside,rfl⟩ := List.mem_map.mp mapped
  apply h
  have : src ∈ m.rule.body.checks.flatMap checkTerms :=
    List.mem_flatMap.mpr ⟨_,mem,inside⟩
  unfold Rule.terms
  simp only [List.mem_append]
  tauto

theorem Local.pattern (h : Local X m σ v) {p} (used : TestPattern X m p) :
    X.E (X.act σ p) (X.act v p) := by
  rcases used with ⟨q,test⟩ | ⟨n,count⟩ | collect
  · exact h.check test (by simp [checkTerms])
  · exact h.check count (by simp [checkTerms])
  · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp collect
    apply h
    exact List.mem_append.mpr (Or.inr mem)

theorem Local.observes (privateTerms : Local X m σ v) (compatible : Compatible X s m σ v) :
    Observes X s m σ v := by
  constructor
  · intro p r used
    exact congruent (privateTerms.check used (by simp [checkTerms]))
      (privateTerms.check used (by simp [checkTerms]))
  · intro p used o present
    have same := privateTerms.pattern used
    rcases compatible with together | free
    · exact congruent same (together _ (.inr (.inr ⟨o,present,rfl⟩)))
    rcases free.tests p used o present with fixed | apart
    · exact congruent same (fixed _ _ _)
    · exact iff_of_false (apart _ σ) (apart _ v)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
