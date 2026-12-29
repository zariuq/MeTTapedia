module

public import Mettapedia.GSLT.Core.OperationalPullbacks
public import Mettapedia.GSLT.Core.CoveredObservations
public import Mathlib.CategoryTheory.Bicategory.Span.Basic

/-!
# A change of rules is a pair of maps out of what is shared

Somebody changes the rules of a running system: adds one, splits one, replaces one, takes one away. As long as rules
only arrive, the change is a map from the old theory to the new one. When rules also leave, there is no such map. But
the two theories always share a part, and that part has a map into each:

    old  ←  shared  →  new

A state of the shared part is a state of both theories: read by the first map it is a state of the old one, read by the
second a state of the new one. So the second map is also the place where a state is converted, when the new version of a
program writes its states differently. **Growth** (`grow`) is the case in which everything old is shared, **removal**
(`remove`) the case in which everything new is, and each change is a removal followed by a growth (`removeGrow`).

## What is kept is decided by the two maps

A map of theories carries a step to a step, or at least to a run; and it may *cover*: then nothing happens at the image
of a state that does not happen at the state itself.

| old ← shared | shared → new | what the old state had, the new state has | |
|---|---|---|---|
| covers | step to step | what can happen next; every positive formula | `next_kept`, `positive_kept` |
| covers runs | step to run | what can happen | `can_kept` |
| step to step | covers | what holds after each step | `after_each_kept` |
| step to run | covers runs | what never happens | `never_kept` |
| step to step | covers | what happens in the end on every run, if no run is newly stuck | `always_kept_iff` |
| covers | covers | every modal formula; what happens in the end on every run | `formula_iff`, `always_iff` |
| any | any | what can happen by shared steps alone | `can_of_shared` |

The table is symmetric. A change keeps "never" exactly where the change back keeps "can" (`Span.undo`). In a growth the
first map is the identity, which covers, so growth keeps "can"; in a removal the second one is, so removal keeps
"never". The change of a rule for another one is neither, and keeps what its shared runs can do.

## Two changes, one after the other

What two changes share is the pullback of the two shared parts over the theory in the middle. Covers are stable under
pullback, so the class of each map is the same for the whole as for the parts, and the whole keeps what the parts keep.
Composition has units and is associative up to an isomorphism of shared parts that respects both maps: the changes with
maps from two such classes are the arrows of a bicategory (Mathlib's `Span.SpanBicat`). `carries_comp`: an old state is
carried to a new one by the whole when some middle state is carried to by the first part and from by the second.

## Which relations between states come from a change

Exactly the simulations come from a change whose first map covers, and exactly the bisimulations from one in which both
do (`exists_span_iff_simulation`, `exists_span_iff_bisimulation`).

## Literature

* Spans and their composition: J. Bénabou, *Introduction to bicategories*, Lecture Notes in Mathematics 47, 1967. A
  rewriting rule as a span, what goes, what stays, what comes: H. Ehrig, M. Pfender and H. J. Schneider,
  *Graph-grammars: an algebraic approach*, 14th Symposium on Switching and Automata Theory, 1973.
* Simulations: R. Milner, *An algebraic definition of simulation between programs*, IJCAI 1971. Modal formulas:
  M. Hennessy and R. Milner, *Algebraic laws for nondeterminism and concurrency*, Journal of the ACM 32(1), 1985.
  Bisimulations as spans: A. Joyal, M. Nielsen and G. Winskel, *Bisimulation from open maps*, Information and
  Computation 127(2), 1996.
* Running programs that are changed, with a function that converts the old state into a new one: M. Hicks and S. Nettles,
  *Dynamic software updating*, ACM Transactions on Programming Languages and Systems 27(6), 2005; in Erlang the
  callback `code_change/3` (OTP Design Principles, *Release handling*).
-/

@[expose] public section

set_option autoImplicit false

namespace CategoryTheory.Span

variable {C : Type*} [Category* C] {Wₗ Wᵣ : MorphismProperty C} {A B : C}

/-- The change back: the same shared part, read in the other direction. -/
def undo (c : Span Wₗ Wᵣ A B) : Span Wᵣ Wₗ B A := ⟨c.apex, c.r, c.l, c.wr, c.wl⟩

/-- **Growth**: everything old is shared. -/
def grow [Wₗ.ContainsIdentities] (f : A ⟶ B) (h : Wᵣ f) : Span Wₗ Wᵣ A B :=
  ⟨A, 𝟙 A, f, MorphismProperty.id_mem _ _, h⟩

/-- **Removal**: everything new is shared. -/
def remove [Wᵣ.ContainsIdentities] (f : B ⟶ A) (h : Wₗ f) : Span Wₗ Wᵣ A B :=
  ⟨B, f, 𝟙 B, h, MorphismProperty.id_mem _ _⟩

@[simp] theorem undo_undo (c : Span Wₗ Wᵣ A B) : c.undo.undo = c := rfl

end CategoryTheory.Span

open CategoryTheory CategoryTheory.Limits

namespace Mettapedia.GSLT.Dynamics.RuleChange

open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.HennessyMilner (Formula PosFormula)
open Mettapedia.GSLT.InevitableObservation (Inevitable)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

universe u v

/-! ## What runs can do -/

section Runs

variable {Wₗ Wᵣ : MorphismProperty PathTheory.{u}} {A B : PathTheory.{u}} (c : Span Wₗ Wᵣ A B)
  {before : EquationPredicate A.theory} {after : EquationPredicate B.theory}

/-- **What can happen by shared steps alone can still happen**, whatever the change. -/
theorem can_of_shared (same : ∀ s, before (c.l.mapTerm s) → after (c.r.mapTerm s)) {s s' : c.apex.theory.Term}
    (run : c.apex.theory.closure.Step s s') (holds : before (c.l.mapTerm s')) :
    semanticReach B.theory after (c.r.mapTerm s) := by
  obtain ⟨reached, moved, equal⟩ := c.r.mapPath run
  exact ⟨reached, moved, (after.property equal).mpr (same s' holds)⟩

/-- **"Can" is kept** when the map into the old theory covers its runs. -/
theorem can_kept (old : runCovers c.l) (same : ∀ s, before (c.l.mapTerm s) → after (c.r.mapTerm s))
    (s : c.apex.theory.Term) (can : semanticReach A.theory before (c.l.mapTerm s)) :
    semanticReach B.theory after (c.r.mapTerm s) := by
  obtain ⟨last, run, holds⟩ := can
  obtain ⟨s', shared, rfl⟩ := old (show A.theory.closure.Step _ last from ⟨last, run, A.theory.equations.iseqv.refl _⟩)
  exact can_of_shared c same shared holds

/-- **"Never" is kept** when the map into the new theory covers its runs. -/
theorem never_kept (new : runCovers c.r) (same : ∀ s, after (c.r.mapTerm s) → before (c.l.mapTerm s))
    (s : c.apex.theory.Term) (never : ¬ semanticReach A.theory before (c.l.mapTerm s)) :
    ¬ semanticReach B.theory after (c.r.mapTerm s) :=
  fun can => never (can_kept c.undo new same s can)

end Runs

/-! ## What steps can do -/

section Steps

variable {Wₗ Wᵣ : MorphismProperty OperationalTheory.{u}} {A B : OperationalTheory.{u}} (c : Span Wₗ Wᵣ A B)
  {before : EquationPredicate A.theory} {after : EquationPredicate B.theory}

/-- **What can happen next still can**, when the map into the old theory covers. -/
theorem next_kept (old : covers c.l) (same : ∀ s, before (c.l.mapTerm s) → after (c.r.mapTerm s))
    (s : c.apex.theory.Term) (can : semanticDiamond A.theory before (c.l.mapTerm s)) :
    semanticDiamond B.theory after (c.r.mapTerm s) := by
  obtain ⟨t, step, holds⟩ := (gsltDiamond_spec _ _ _).mp can
  obtain ⟨s', shared, rfl⟩ := old step
  exact (gsltDiamond_spec _ _ _).mpr ⟨_, c.r.mapStep shared, same s' holds⟩

/-- **What holds after each step still does**, when the map into the new theory covers. -/
theorem after_each_kept (new : covers c.r) (same : ∀ s, before (c.l.mapTerm s) → after (c.r.mapTerm s))
    (s : c.apex.theory.Term) (all : allNext before (c.l.mapTerm s)) : allNext after (c.r.mapTerm s) := by
  intro t step
  obtain ⟨s', shared, rfl⟩ := new step
  exact same s' (all _ (c.l.mapStep shared))

/-- **Every positive formula is kept** when the map into the old theory covers: what is built from observations by
"and", "or" and "can happen next". -/
theorem positive_kept (old : covers c.l) {Atom : Type v} (V : Atom → EquationPredicate A.theory)
    (W : Atom → EquationPredicate B.theory) (same : ∀ a s, V a (c.l.mapTerm s) → W a (c.r.mapTerm s))
    (φ : PosFormula Atom Unit) :
    ∀ s, (logic V).psat φ (c.l.mapTerm s) → (logic W).psat φ (c.r.mapTerm s) := by
  induction φ with
  | top => exact fun _ _ => trivial
  | bot => exact fun _ holds => holds
  | atom a => exact same a
  | conj _ _ first second => exact fun s holds => ⟨first s holds.1, second s holds.2⟩
  | disj _ _ first second => exact fun s holds => holds.imp (first s) (second s)
  | dia _ _ inner =>
      rintro s ⟨t, step, holds⟩
      obtain ⟨s', shared, rfl⟩ := old step
      exact ⟨_, c.r.mapStep shared, inner s' holds⟩

/-- **Every modal formula is kept, and none is gained**, when both maps cover. -/
theorem formula_iff (old : covers c.l) (new : covers c.r) {Atom : Type v} (V : Atom → EquationPredicate A.theory)
    (W : Atom → EquationPredicate B.theory) (same : ∀ a s, V a (c.l.mapTerm s) ↔ W a (c.r.mapTerm s))
    (φ : Formula Atom Unit) (s : c.apex.theory.Term) :
    (logic V).sat φ (c.l.mapTerm s) ↔ (logic W).sat φ (c.r.mapTerm s) := by
  have pulled : old.toCovered.valuation V = new.toCovered.valuation W :=
    funext fun a => Subtype.ext (funext fun s => propext (same a s))
  exact (old.toCovered.formula_iff V φ s).trans (pulled ▸ (new.toCovered.formula_iff W φ s).symm)

/-- **What happens in the end on every run still does**, when the map into the new theory covers, **exactly if the new
theory is not stuck** before it has happened, at the states where the old theory gets there. -/
theorem always_kept_iff (new : covers c.r) (same : ∀ s, before (c.l.mapTerm s) → after (c.r.mapTerm s)) :
    (∀ s, mustReach before (c.l.mapTerm s) → mustReach after (c.r.mapTerm s)) ↔
      ∀ s, mustReach before (c.l.mapTerm s) → ¬ after (c.r.mapTerm s) → ∃ t, B.theory.Step (c.r.mapTerm s) t := by
  constructor
  · intro kept s must missing
    cases kept s must with
    | hit holds => exact (missing holds).elim
    | progress enabled _ => exact enabled
  · intro goes s must
    have all : ∀ a, Inevitable A.theory.Step before.val a → ∀ s, c.l.mapTerm s = a →
        Inevitable B.theory.Step after.val (c.r.mapTerm s) := by
      intro a must
      induction must with
      | hit holds => rintro s rfl; exact .hit (same s holds)
      | progress enabled rest ih =>
          rintro s rfl
          by_cases done : after (c.r.mapTerm s)
          · exact .hit done
          · refine .progress (goes s (.progress enabled rest) done) fun t step => ?_
            obtain ⟨s', shared, rfl⟩ := new step
            exact ih _ (c.l.mapStep shared) s' rfl
    exact all _ must s rfl

/-- **What happens in the end on every run is the same before and after**, when both maps cover. -/
theorem always_iff (old : covers c.l) (new : covers c.r) (same : ∀ s, before (c.l.mapTerm s) ↔ after (c.r.mapTerm s))
    (s : c.apex.theory.Term) : mustReach before (c.l.mapTerm s) ↔ mustReach after (c.r.mapTerm s) := by
  have pulled : old.toCovered.toOperational.equationMap.pullback before =
      new.toCovered.toOperational.equationMap.pullback after := Subtype.ext (funext fun s => propext (same s))
  exact (old.toCovered.mustReach_iff before s).symm.trans (pulled ▸ new.toCovered.mustReach_iff after s)

end Steps

/-! ## One change after another -/

section Composition

variable {Wₗ Wᵣ : MorphismProperty OperationalTheory.{u}}

/-- The change carries the old state `a` over to the new state `b`. -/
def Carries {A B : OperationalTheory.{u}} (c : Span Wₗ Wᵣ A B) (a : A.theory.Term) (b : B.theory.Term) : Prop :=
  ∃ s, c.l.mapTerm s = a ∧ c.r.mapTerm s = b

theorem carries_undo {A B : OperationalTheory.{u}} (c : Span Wₗ Wᵣ A B) (a : A.theory.Term) (b : B.theory.Term) :
    Carries c.undo b a ↔ Carries c a b := ⟨fun ⟨s, r, l⟩ => ⟨s, l, r⟩, fun ⟨s, l, r⟩ => ⟨s, r, l⟩⟩

variable [Wₗ.IsStableUnderBaseChange] [Wᵣ.IsStableUnderBaseChange] [Wₗ.IsStableUnderComposition]
  [Wᵣ.IsStableUnderComposition]

/-- **The whole carries a state over exactly when the parts do, through some state in the middle.** -/
theorem carries_comp {A B C : OperationalTheory.{u}} (c : Span Wₗ Wᵣ A B) (d : Span Wₗ Wᵣ B C) (a : A.theory.Term)
    (b : C.theory.Term) : Carries (c.comp d) a b ↔ ∃ m, Carries c a m ∧ Carries d m b := by
  constructor
  · rintro ⟨s, rfl, rfl⟩
    have meets : c.r.mapTerm ((pullback.fst c.r d.l).mapTerm s) = d.l.mapTerm ((pullback.snd c.r d.l).mapTerm s) :=
      congrFun (congrArg OperationalTranslation.mapTerm (pullback.condition (f := c.r) (g := d.l))) s
    exact ⟨_, ⟨_, rfl, rfl⟩, ⟨_, meets.symm, rfl⟩⟩
  · rintro ⟨m, ⟨s, rfl, rfl⟩, ⟨s', meets, rfl⟩⟩
    let e := (pairs_isPullback c.r d.l).isoPullback
    have first : e.hom ≫ pullback.fst c.r d.l = pairsFst _ := (pairs_isPullback c.r d.l).isoPullback_hom_fst
    have second : e.hom ≫ pullback.snd c.r d.l = pairsSnd _ := (pairs_isPullback c.r d.l).isoPullback_hom_snd
    let p : (relatedPairs (OneImage c.r d.l)).Term := ⟨(s, s'), meets.symm⟩
    exact ⟨e.hom.mapTerm p, congrArg c.l.mapTerm (congrFun (congrArg OperationalTranslation.mapTerm first) p),
      congrArg d.r.mapTerm (congrFun (congrArg OperationalTranslation.mapTerm second) p)⟩

/-- **Each change is a removal followed by a growth**: first everything goes that is not shared, then everything comes
that is new. -/
noncomputable def removeGrow [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] {A B : OperationalTheory.{u}}
    (c : Span Wₗ Wᵣ A B) : c ≅ (Span.remove c.l c.wl).comp (Span.grow c.r c.wr) :=
  Span.mkIso (asIso (pullback.fst (𝟙 c.apex) (𝟙 c.apex))).symm
    ((IsIso.inv_hom_id_assoc (pullback.fst (𝟙 c.apex) (𝟙 c.apex)) c.l))
    (by
      have same : pullback.snd (𝟙 c.apex) (𝟙 c.apex) = pullback.fst (𝟙 c.apex) (𝟙 c.apex) := by
        simpa using (pullback.condition (f := 𝟙 c.apex) (g := 𝟙 c.apex)).symm
      change inv (pullback.fst (𝟙 c.apex) (𝟙 c.apex)) ≫ pullback.snd (𝟙 c.apex) (𝟙 c.apex) ≫ c.r = c.r
      rw [same]
      exact IsIso.inv_hom_id_assoc _ _)

end Composition

/-- The changes that keep what can happen next, as the arrows of a bicategory: units, and composition up to an
isomorphism of shared parts. -/
noncomputable example : Bicategory (Span.SpanBicat OperationalTheory.{u} covers ⊤) := inferInstance
/-- Those that keep what holds after each step. -/
noncomputable example : Bicategory (Span.SpanBicat OperationalTheory.{u} ⊤ covers) := inferInstance
/-- Those that keep every modal formula. -/
noncomputable example : Bicategory (Span.SpanBicat OperationalTheory.{u} covers covers) := inferInstance
/-- Those that keep what can happen, in as many steps as it takes. -/
noncomputable example : Bicategory (Span.SpanBicat PathTheory.{u} runCovers ⊤) := inferInstance
/-- Those that keep what never happens. -/
noncomputable example : Bicategory (Span.SpanBicat PathTheory.{u} ⊤ runCovers) := inferInstance

/-! ## Simulations -/

section Simulations

variable {A B : OperationalTheory.{u}} (R : A.theory.Term → B.theory.Term → Prop)

/-- **The new theory follows the old one** along `R`: from related states, each step of the old one is answered by a
step of the new one, to related states. -/
def Simulates : Prop := ∀ ⦃a b a'⦄, R a b → A.theory.Step a a' → ∃ b', B.theory.Step b b' ∧ R a' b'

/-- **The simulations are the relations that come from a change whose map into the old theory covers.** -/
theorem exists_span_iff_simulation :
    (∃ c : Span covers ⊤ A B, ∀ a b, Carries c a b ↔ R a b) ↔ Simulates R := by
  constructor
  · rintro ⟨c, same⟩ a b a' related step
    obtain ⟨s, rfl, rfl⟩ := (same a b).mpr related
    obtain ⟨s', shared, rfl⟩ := c.wl step
    exact ⟨_, c.r.mapStep shared, (same _ _).mp ⟨s', rfl, rfl⟩⟩
  · intro follows
    refine ⟨⟨⟨relatedPairs R⟩, pairsFst R, pairsSnd R, ?_, trivial⟩, fun a b => ?_⟩
    · rintro ⟨⟨a, b⟩, related⟩ a' step
      obtain ⟨b', answer, related'⟩ := follows related step
      exact ⟨⟨(a', b'), related'⟩, ⟨step, answer⟩, rfl⟩
    · exact ⟨fun ⟨p, first, second⟩ => first ▸ second ▸ p.2, fun related => ⟨⟨(a, b), related⟩, rfl, rfl⟩⟩

/-- **The bisimulations are the relations that come from a change in which both maps cover.** -/
theorem exists_span_iff_bisimulation :
    (∃ c : Span covers covers A B, ∀ a b, Carries c a b ↔ R a b) ↔
      Simulates R ∧ Simulates (A := B) (B := A) fun b a => R a b := by
  constructor
  · rintro ⟨c, same⟩
    exact ⟨(exists_span_iff_simulation R).mp ⟨⟨c.apex, c.l, c.r, c.wl, trivial⟩, same⟩,
      (exists_span_iff_simulation _).mp ⟨⟨c.apex, c.r, c.l, c.wr, trivial⟩, fun b a =>
        (carries_undo c a b).trans (same a b)⟩⟩
  · rintro ⟨follows, back⟩
    refine ⟨⟨⟨relatedPairs R⟩, pairsFst R, pairsSnd R, ?_, ?_⟩, fun a b => ?_⟩
    · rintro ⟨⟨a, b⟩, related⟩ a' step
      obtain ⟨b', answer, related'⟩ := follows related step
      exact ⟨⟨(a', b'), related'⟩, ⟨step, answer⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, related⟩ b' step
      obtain ⟨a', answer, related'⟩ := back related step
      exact ⟨⟨(a', b'), related'⟩, ⟨answer, step⟩, rfl⟩
    · exact ⟨fun ⟨p, first, second⟩ => first ▸ second ▸ p.2, fun related => ⟨⟨(a, b), related⟩, rfl, rfl⟩⟩

end Simulations

#print axioms can_kept
#print axioms formula_iff
#print axioms always_kept_iff
#print axioms carries_comp
#print axioms removeGrow
#print axioms exists_span_iff_bisimulation

end Mettapedia.GSLT.Dynamics.RuleChange
