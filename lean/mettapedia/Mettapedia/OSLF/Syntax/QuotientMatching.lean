module

public import Mettapedia.OSLF.Syntax.QuotientInstruments
public import Mettapedia.OSLF.Syntax.ScopedMatching

/-!
# Matching modulo equations at a scoped position

The class semantics imposes no syntactic pattern restriction. On the fragment
supported by the prefix matcher, a complete match on a class is equivalent
to extending a matcher result on some representative. The extension records
all choices for fields that the left side does not constrain.

A representative of a redex and a representative of its surrounding term may
be selected independently. A finite list of representatives suffices exactly
when it covers the solutions, which can be weaker than listing the full class.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.QuotientMatching

open BindingSubstitutionAlgebra BindingEquationQuotientSubstitution

variable {S : Signature} {M K : List (MetaArity S)}
  {Γ Δ Θ : Ctx S} {s b : S.Srt}
  {P : UnpositionedRewrite (withMetas S M)} {E : List (EqAxiom S K)}

namespace Assignment

/-- A pattern determines its result class exactly when changing the match
without changing the source class cannot change the result. The partial graph
has a total realization on the image, including an empty image. -/
theorem deterministic_iff :
    (∀ a b : Assignment E P Γ, a.source = b.source → a.target = b.target) ↔
      (∃! f : Set.range (@source S M K Γ P E) → TermQ E Γ P.sort,
        ∀ a : Assignment E P Γ, f ⟨a.source, a, rfl⟩ = a.target) := by
  constructor
  · intro h
    choose witness hw using (fun x : Set.range (@source S M K Γ P E) => x.property)
    refine ⟨fun x => (witness x).target, fun a => h _ a (hw _), ?_⟩
    intro g hg
    funext x
    exact (congrArg g (Subtype.ext (hw x).symm)).trans (hg _)
  · rintro ⟨g, hg, _⟩ a b e
    exact (hg a).symm.trans ((congrArg g (Subtype.ext e)).trans (hg b))

variable [∀ r : S.Srt, DecidableEq (S.Op r)] [DecidableEq S.Srt]

/-- A result of the literal matcher may leave coordinates open. -/
def ExtendsAt (p : Raw P []) (t : Term S [] P.sort) : Prop :=
  ∃ acc, smatchT emptyMAcc P.lhs t = some acc ∧
    MExtends p.close (ContextualRootEvents.closedBody p.body) acc

theorem extendsAt_iff (supported : MatchingSupportedT [] P.lhs)
    (p : Raw P []) (t : Term S [] P.sort) :
    ExtendsAt p t ↔ p.source = t := by
  unfold ExtendsAt
  rw [smatchT_adequate _ _ _ supported _ _ (MExtends.empty _ _)]
  exact ⟨fun h => p.toClosed.source_eq.symm.trans h, fun h => p.toClosed.source_eq.trans h⟩

/-- Independent of which representative of the assignment we choose.
In general the chosen term representative depends on that assignment. -/
theorem source_iff_match (supported : MatchingSupportedT [] P.lhs)
    (p : Raw P []) (q : TermQ E [] P.sort) :
    (project E p).source = q ↔
      ∃ t, Quotient.mk _ t = q ∧ ExtendsAt p t := by
  rw [source_project]
  constructor
  · intro h
    exact ⟨p.source, h, (extendsAt_iff supported _ _).mpr rfl⟩
  · rintro ⟨t, h, ok⟩
    rw [(extendsAt_iff supported p t).mp ok, h]

/-- Each assignment class has at least one successful literal realization
if and only if it solves the class pattern. -/
theorem source_iff_realized (supported : MatchingSupportedT [] P.lhs)
    (a : Assignment E P []) (q : TermQ E [] P.sort) :
    a.source = q ↔
      ∃ p, project E p = a ∧ ∃ t, Quotient.mk _ t = q ∧ ExtendsAt p t := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := project_surjective a
    exact ⟨p, rfl, (source_iff_match supported _ _).mp h⟩
  · rintro ⟨p, rfl, hp⟩
    exact (source_iff_match supported _ _).mpr hp

/-- A finite family of literal matcher calls. -/
def scan (P : UnpositionedRewrite (withMetas S M)) (ts : List (Term S [] P.sort)) :
    List (MAcc S M P.ctx) :=
  ts.filterMap (smatchT emptyMAcc P.lhs)

def Found (ts : List (Term S [] P.sort)) (a : Assignment E P []) : Prop :=
  ∃ p, project E p = a ∧ ∃ acc ∈ scan P ts,
    MExtends p.close (ContextualRootEvents.closedBody p.body) acc

theorem found_iff (supported : MatchingSupportedT [] P.lhs)
    (ts : List (Term S [] P.sort)) (a : Assignment E P []) :
    Found ts a ↔ ∃ p, project E p = a ∧ p.source ∈ ts := by
  constructor
  · rintro ⟨p, rfl, acc, hm, ha⟩
    obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp hm
    exact ⟨p, rfl, ((extendsAt_iff supported p t).mp ⟨acc, h, ha⟩).symm ▸ ht⟩
  · rintro ⟨p, rfl, hp⟩
    obtain ⟨acc, h, ha⟩ := (extendsAt_iff supported p p.source).mpr rfl
    exact ⟨p, rfl, acc, List.mem_filterMap.mpr ⟨_, hp, h⟩, ha⟩

/-- A list selects representatives of every realizable source fibre over q. -/
def Covers (P : UnpositionedRewrite (withMetas S M))
    (q : TermQ E [] P.sort) (ts : List (Term S [] P.sort)) : Prop :=
  ∀ p : Raw P [], Quotient.mk _ p.source = q →
    ∃ r : Raw P [], project E r = project E p ∧ r.source ∈ ts

theorem scan_exact_iff (supported : MatchingSupportedT [] P.lhs)
    (q : TermQ E [] P.sort) (ts : List (Term S [] P.sort))
    (sound : ∀ t ∈ ts, Quotient.mk _ t = q) :
    (∀ a : Assignment E P [], Found ts a ↔ a.source = q) ↔ Covers P q ts := by
  constructor
  · intro h p hp
    exact (found_iff supported _ _).mp ((h _).mpr ((source_project p).trans hp))
  · intro h a
    rw [found_iff supported]
    constructor
    · rintro ⟨p, rfl, hp⟩
      exact (source_project p).trans (sound _ hp)
    · obtain ⟨p, rfl⟩ := project_surjective a
      rw [source_project]
      exact h p

end Assignment

namespace Firing

variable [∀ r : S.Srt, DecidableEq (S.Op r)] [DecidableEq S.Srt]

/-- Match a listed redex class, read the joint instrument, and return a
residual in the same frame. The literal matcher may use a different
representative of the redex than the one the position list used. -/
theorem reads_iff_match (supported : MatchingSupportedT [] P.lhs)
    (test : Firing E P [] s → Prop) (x y : TermQ E [] s) :
    Reads test x y ↔
      ∃ (L : LinearClass E [] P.sort s) (p : Assignment.Raw P []) (t : Term S [] P.sort),
        DeepPositions.Listed x L.val (Quotient.mk _ t) ∧
        Assignment.ExtendsAt p t ∧ test ⟨Assignment.project E p, L⟩ ∧
        DeepPositions.Listed y L.val (Quotient.mk _ p.target) := by
  constructor
  · rintro ⟨⟨a, L⟩, hs, ht, hu⟩
    obtain ⟨p, rfl⟩ := Assignment.project_surjective a
    refine ⟨L, p, p.source, ?_, (Assignment.extendsAt_iff supported _ _).mpr rfl, ht, ?_⟩
    · apply (DeepPositions.listed_iff_represented _ _ _).mpr
      rw [← Assignment.source_project]
      exact ⟨L.property, hs⟩
    · apply (DeepPositions.listed_iff_represented _ _ _).mpr
      rw [← Assignment.target_project]
      exact ⟨L.property, hu⟩
  · rintro ⟨L, p, t, hs, hm, ht, hu⟩
    have e := (Assignment.extendsAt_iff supported p t).mp hm
    refine ⟨⟨Assignment.project E p, L⟩, ?_, ht, ?_⟩
    · simp only [source, Assignment.source_project, e]
      exact ((DeepPositions.listed_iff_represented _ _ _).mp hs).2
    · simp only [target, Assignment.target_project]
      exact ((DeepPositions.listed_iff_represented _ _ _).mp hu).2

end Firing

end Mettapedia.OSLF.Binding.QuotientMatching

