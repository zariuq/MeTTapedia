module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Characterization.EveryState

/-!
# Two programs at one state: answering at every configuration a context can reach

`congruent_iff_static_and_same` reduces the congruence of two systems to the static equivalence of their
states and the congruence of the two programs at one state `s`. This module says when the latter holds.

**A reachable configuration** (`Reachable P P' s Q u`): from `s` with no added rules, contexts add rows,
tell equations and add rules one at a time (collected in the bag `Q`), and firings of `P`, `P'` or `Q`
move the state.

* **`congruent_iff_reachable`** (bounded `P`, `P'`): `⟨P, s⟩` and `⟨P', s⟩` are congruent exactly when, at
  every reachable configuration `(Q, u)`, each of `P + Q` and `P' + Q` answers the other's firings at
  `u` with statically equivalent results (`AnswersStaticAt`).
* The direction from answering is `congruent_of_reachable`, for every pair of programs. Its relation
  compares the rules of the programs, not their multiplicities: the congruence does not see
  multiplicities (`congruent_of_support`), and a context adds its rules to the bag on the right.
* With `congruent_iff_static_and_same`: `⟨P, s⟩` and `⟨P', t⟩` are congruent exactly when `s` and `t`
  are statically equivalent and the programs answer each other at every configuration reachable from
  `s` (`congruent_iff_static_and_reachable`).

Only the programs' own firings need answers (`answersStaticAt_add_iff`, `congruent_iff_reachable_own`):
a firing of an added rule is answered by itself. The rules the context adds may answer as well: a
firing of `P` at a reachable state may be answered by a firing of a rule of `Q`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Characterization

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Mettapedia.Logic.LP
open RuleSyntax.Examples (Tm X E x c)
open RuleSyntax.Controls (atoms action)
open AtOneFrame (Sys Cong extendState_eq_self)

/-- **A configuration reachable from `s`**: rules added one at a time, rows added, equations told, and
firings of `P`, `P'` or the added rules. -/
inductive Reachable (P P' : Program.{0, 0, 0} Tm) (s : State Tm ℕ) :
    Program.{0, 0, 0} Tm → State Tm ℕ → Prop
  | start : Reachable P P' s ∅ s
  | rows {Q : Program.{0, 0, 0} Tm} {u : State Tm ℕ} (ids : Finset ℕ) (label : ℕ → Term atoms) :
      Reachable P P' s Q u → Disjoint ids u.present → Reachable P P' s Q (addRows u ids label)
  | tell {Q : Program.{0, 0, 0} Tm} {u : State Tm ℕ} (L : EquationStore (Term atoms)) :
      Reachable P P' s Q u → Reachable P P' s Q (tellState u L)
  | rule {Q : Program.{0, 0, 0} Tm} {u : State Tm ℕ} (r : Rule Tm) :
      Reachable P P' s Q u → Reachable P P' s (Q + {r}) u
  | fire {Q : Program.{0, 0, 0} Tm} {u : State Tm ℕ} (f : Firing ℕ E (P + P' + Q) u.frame) :
      Reachable P P' s Q u → f.Admits X u → Reachable P P' s Q (f.result X u)

/-- **Static answering at one state.** -/
def AnswersStaticAt (P P' : Program Tm) (u : State Tm ℕ) : Prop :=
  ∀ f : Firing ℕ E P u.frame, f.Admits X u →
    ∃ g : Firing ℕ E P' u.frame, g.Admits X u ∧ Static (f.result X u) (g.result X u)

theorem reachable_finite {P P' : Program Tm} {s : State Tm ℕ} {Q : Program Tm} {u : State Tm ℕ}
    (reached : Reachable P P' s Q u) : Q.support.Finite := by
  induction reached with
  | start =>
      rw [Program.support_empty]
      exact Set.finite_empty
  | rows _ _ _ _ ih => exact ih
  | tell _ _ ih => exact ih
  | rule r _ ih =>
      rw [Program.support_add, Program.support_singleton]
      exact ih.union (Set.finite_singleton r)
  | fire _ _ _ ih => exact ih

theorem bounded_add {P Q : Program Tm} (bounded : Bounded P) (finite : Q.support.Finite) :
    Bounded (P + Q) := by
  obtain ⟨B₁, bound₁⟩ := bounded
  obtain ⟨B₂, bound₂⟩ := bounded_of_finite finite
  refine ⟨B₁ + B₂, fun r member t inside k same => ?_⟩
  rcases Program.mem_add.mp member with inP | inQ
  · have small := bound₁ r inP t inside k same
    omega
  · have small := bound₂ r inQ t inside k same
    omega

/-- **Along reachable configurations the two programs stay congruent**, beside the added rules. -/
theorem congruent_of_reachable_config {P P' : Program Tm} (boundP : Bounded P) (boundP' : Bounded P')
    {s : State Tm ℕ} (related : Cong ⟨P, s⟩ ⟨P', s⟩) {Q : Program Tm} {u : State Tm ℕ}
    (reached : Reachable P P' s Q u) : Cong ⟨P + Q, u⟩ ⟨P' + Q, u⟩ := by
  induction reached with
  | start =>
      exact (congruent_of_support (by simp) s).trans (related.trans (congruent_of_support (by simp) s))
  | rows ids label _ apart ih =>
      exact cong_basic_same ih (.rows ids fun _ => label) apart apart
  | tell L _ ih =>
      exact cong_basic_same ih (.tell fun _ => L) (Basic.applies_of_ids_empty rfl _)
        (Basic.applies_of_ids_empty rfl _)
  | @rule Q u r _ ih =>
      exact (congruent_of_support (by simp [Set.union_assoc]) u).trans
        ((ih.addRules {r}).trans (congruent_of_support (by simp [Set.union_assoc]) u))
  | @fire Q u f reached admitted ih =>
      have finite := reachable_finite reached
      have boundLeft := bounded_add boundP finite
      have boundRight := bounded_add boundP' finite
      rcases Program.mem_add.mp f.member with inPP' | inQ
      · rcases Program.mem_add.mp inPP' with inP | inP'
        · -- The left fires; its answer is statically equivalent.
          obtain ⟨j, atJ⟩ := inP
          obtain ⟨T', moved, results⟩ := candidate_congruent.reduces ih
            (reduces_of_admits (f.relocate (Q := P + Q) ⟨Sum.inl j, atJ⟩) admitted)
          obtain ⟨program, g, admittedG, reachedT⟩ := moved
          have reachedT' : g.result X u = T'.state := reachedT
          obtain ⟨TP, Ts⟩ := T'
          simp only at program reachedT'
          subst program reachedT'
          have static := static_of_congruent boundLeft boundRight results
          exact results.trans (congruent_of_static (P' + Q) static).symm
        · -- The right fires.
          obtain ⟨j, atJ⟩ := inP'
          obtain ⟨T', moved, results⟩ := candidate_congruent.reduces ih.symm
            (reduces_of_admits (f.relocate (Q := P' + Q) ⟨Sum.inl j, atJ⟩) admitted)
          obtain ⟨program, g, admittedG, reachedT⟩ := moved
          have reachedT' : g.result X u = T'.state := reachedT
          obtain ⟨TP, Ts⟩ := T'
          simp only at program reachedT'
          subst program reachedT'
          have static := static_of_congruent boundRight boundLeft results
          exact (results.trans (congruent_of_static (P + Q) static).symm).symm
      · -- A rule the context added fires at both sides.
        obtain ⟨j, atJ⟩ := inQ
        obtain ⟨T', moved, results⟩ := candidate_congruent.reduces ih
          (reduces_of_admits (f.relocate (Q := P + Q) ⟨Sum.inr j, atJ⟩) admitted)
        obtain ⟨program, g, admittedG, reachedT⟩ := moved
        have reachedT' : g.result X u = T'.state := reachedT
        obtain ⟨TP, Ts⟩ := T'
        simp only at program reachedT'
        subst program reachedT'
        have static := static_of_congruent boundLeft boundRight results
        exact results.trans (congruent_of_static (P' + Q) static).symm

/-- **The sound direction, for every pair of programs**: answering at every reachable configuration
gives congruence at `s`. The relation relates two systems at a reachable state whose programs have
the rules of `P + Q` and `P' + Q`. -/
theorem congruent_of_reachable {P P' : Program Tm} {s : State Tm ℕ}
    (answers : ∀ Q u, Reachable P P' s Q u →
      AnswersStaticAt (P + Q) (P' + Q) u ∧ AnswersStaticAt (P' + Q) (P + Q) u) :
    Cong ⟨P, s⟩ ⟨P', s⟩ := by
  let R : Sys → Sys → Prop := fun S T => ∃ Q Q₀ u, Q₀ ⊆ Q ∧ Reachable P P' s Q₀ u ∧
    S.state = u ∧ T.state = u ∧
      ((S.program.support = (P + Q).support ∧ T.program.support = (P' + Q).support) ∨
        (S.program.support = (P' + Q).support ∧ T.program.support = (P + Q).support))
  have start : R ⟨P, s⟩ ⟨P', s⟩ :=
    ⟨∅, ∅, s, fun _ inside => inside, .start, rfl, rfl, Or.inl ⟨by simp, by simp⟩⟩
  refine congruent_of_upTo (R := R) ?_ ?_ ?_ ?_ start
  · rintro S T ⟨Q, Q₀, u, sub, reached, onS, onT, orient⟩
    refine ⟨Q, Q₀, u, sub, reached, onT, onS, ?_⟩
    rcases orient with ⟨left, right⟩ | ⟨left, right⟩
    · exact Or.inr ⟨right, left⟩
    · exact Or.inl ⟨right, left⟩
  · rintro S T ⟨Q, Q₀, u, -, -, onS, onT, -⟩ β holds
    rw [onT, ← onS]
    exact holds
  · rintro ⟨SP, Ss⟩ ⟨TP, Ts⟩ ⟨Q, Q₀, u, sub, reached, onS, onT, orient⟩ ⟨S'P, S's⟩
      ⟨programSame, f, admitted, reachedS⟩
    simp only at onS onT orient programSame
    subst Ss Ts S'P
    have reachedS' : f.result X u = S's := reachedS
    subst reachedS'
    -- One orientation at a time: `mine` fires, `other` answers.
    have step : ∀ (mine other : Program Tm),
        ((mine = P ∧ other = P') ∨ (mine = P' ∧ other = P)) →
        AnswersStaticAt (mine + Q₀) (other + Q₀) u →
        SP.support = (mine + Q).support → TP.support = (other + Q).support →
        ∃ T', Reduces X ℕ E ⟨TP, u⟩ T' ∧ UpTo X ℕ E (MayBarb X) R ⟨SP, f.result X u⟩ T' := by
      intro mine other orientation answer onSP onTP
      have inBoth : ∀ {r : Rule Tm}, r ∈ mine → r ∈ P + P' + Q₀ := fun {r} member => by
        rcases orientation with ⟨hm, -⟩ | ⟨hm, -⟩
        · rw [hm] at member
          exact Program.mem_add.mpr (.inl (Program.mem_add.mpr (.inl member)))
        · rw [hm] at member
          exact Program.mem_add.mpr (.inl (Program.mem_add.mpr (.inr member)))
      have inT : ∀ {r : Rule Tm}, r ∈ other + Q → r ∈ TP := fun {r} member => by
        rw [← Program.mem_support, onTP, Program.mem_support]
        exact member
      have fIn : f.rule ∈ mine + Q := by
        rw [← Program.mem_support, ← onSP, Program.mem_support]
        exact f.member
      have relatedNext : ∀ {Q₁ : Program Tm}, Q₁ ⊆ Q → Reachable P P' s Q₁ (f.result X u) →
          R ⟨SP, f.result X u⟩ ⟨TP, f.result X u⟩ := fun sub₁ reached₁ => by
        refine ⟨Q, _, f.result X u, sub₁, reached₁, rfl, rfl, ?_⟩
        rcases orientation with ⟨hm, ho⟩ | ⟨hm, ho⟩
        · rw [hm] at onSP
          rw [ho] at onTP
          exact Or.inl ⟨onSP, onTP⟩
        · rw [hm] at onSP
          rw [ho] at onTP
          exact Or.inr ⟨onSP, onTP⟩
      by_cases known : f.rule ∈ mine + Q₀
      · have known' := known
        obtain ⟨j, atJ⟩ := known'
        obtain ⟨g, admittedG, static⟩ := answer (f.relocate (Q := mine + Q₀) ⟨j, atJ⟩) admitted
        have reachedF : Reachable P P' s Q₀ (f.result X u) := by
          have inAll : f.rule ∈ P + P' + Q₀ := by
            rcases Program.mem_add.mp known with inMine | inQ₀
            · exact inBoth inMine
            · exact Program.mem_add.mpr (.inr inQ₀)
          obtain ⟨k, atK⟩ := inAll
          exact .fire (f.relocate (Q := P + P' + Q₀) ⟨k, atK⟩) reached admitted
        have gIn : g.rule ∈ TP := by
          apply inT
          rcases Program.mem_add.mp g.member with inOther | inQ₀
          · exact Program.mem_add.mpr (.inl inOther)
          · exact Program.mem_add.mpr (.inr (sub inQ₀))
        obtain ⟨k, atK⟩ := gIn
        exact ⟨⟨TP, g.result X u⟩, reduces_of_admits (g.relocate (Q := TP) ⟨k, atK⟩) admittedG,
          ⟨SP, f.result X u⟩, ⟨TP, f.result X u⟩, Congruent.refl _, relatedNext sub reachedF,
          congruent_of_static TP static⟩
      · -- A rule of the context outside what was used so far: fired at both sides alike.
        have inQ : f.rule ∈ Q := by
          rcases Program.mem_add.mp fIn with inMine | inQ
          · exact absurd (Program.mem_add.mpr (.inl inMine)) known
          · exact inQ
        have reachedF : Reachable P P' s (Q₀ + {f.rule}) (f.result X u) :=
          .fire (f.relocate (Q := P + P' + (Q₀ + {f.rule})) ⟨Sum.inr (Sum.inr PUnit.unit), rfl⟩)
            (.rule f.rule reached) admitted
        have sub' : Q₀ + {f.rule} ⊆ Q := fun r member => by
          rcases Program.mem_add.mp member with inQ₀ | isRule
          · exact sub inQ₀
          · rw [Program.mem_singleton.mp isRule]
            exact inQ
        have fInT : f.rule ∈ TP := inT (Program.mem_add.mpr (.inr inQ))
        obtain ⟨k, atK⟩ := fInT
        exact ⟨⟨TP, f.result X u⟩, reduces_of_admits (f.relocate (Q := TP) ⟨k, atK⟩) admitted,
          ⟨SP, f.result X u⟩, ⟨TP, f.result X u⟩, Congruent.refl _, relatedNext sub' reachedF,
          Congruent.refl _⟩
    rcases orient with ⟨onSP, onTP⟩ | ⟨onSP, onTP⟩
    · exact step P P' (Or.inl ⟨rfl, rfl⟩) (answers Q₀ u reached).1 onSP onTP
    · exact step P' P (Or.inr ⟨rfl, rfl⟩) (answers Q₀ u reached).2 onSP onTP
  · rintro ⟨SP, Ss⟩ ⟨TP, Ts⟩ ⟨Q, Q₀, u, sub, reached, onS, onT, orient⟩ c applies
    simp only at onS onT orient
    subst Ss Ts
    refine ⟨1, ?_, ?_⟩
    · rw [Basic.rename_one]
      cases c <;> exact applies
    · rw [Basic.rename_one]
      cases c with
      | rows ids label =>
          exact ⟨Q, Q₀, _, sub, .rows ids (label PUnit.unit) reached applies, rfl, rfl, orient⟩
      | rules added =>
          refine ⟨Q + added, Q₀, u, fun _ inside => Program.mem_add.mpr (.inl (sub inside)), reached,
            rfl, rfl, ?_⟩
          rcases orient with ⟨onSP, onTP⟩ | ⟨onSP, onTP⟩
          · refine .inl ⟨?_, ?_⟩
            · show (SP + added).support = (P + (Q + added)).support
              simp only [Program.support_add, onSP, Set.union_assoc]
            · show (TP + added).support = (P' + (Q + added)).support
              simp only [Program.support_add, onTP, Set.union_assoc]
          · refine .inr ⟨?_, ?_⟩
            · show (SP + added).support = (P' + (Q + added)).support
              simp only [Program.support_add, onSP, Set.union_assoc]
            · show (TP + added).support = (P + (Q + added)).support
              simp only [Program.support_add, onTP, Set.union_assoc]
      | tell equations =>
          exact ⟨Q, Q₀, _, sub, .tell (equations PUnit.unit) reached, rfl, rfl, orient⟩
      | extend extension =>
          refine ⟨Q, Q₀, u, sub, reached, ?_, ?_, orient⟩
          · show extendState X E u (extension u.frame) = u
            rw [extendState_eq_self]
          · show extendState X E u (extension u.frame) = u
            rw [extendState_eq_self]

/-- **Two bounded programs are congruent at a state exactly when they answer each other statically at
every configuration reachable from it.** -/
theorem congruent_iff_reachable {P P' : Program Tm} (boundP : Bounded P) (boundP' : Bounded P')
    (s : State Tm ℕ) :
    Cong ⟨P, s⟩ ⟨P', s⟩ ↔ ∀ Q u, Reachable P P' s Q u →
      AnswersStaticAt (P + Q) (P' + Q) u ∧ AnswersStaticAt (P' + Q) (P + Q) u := by
  refine ⟨fun related Q u reached => ?_, congruent_of_reachable⟩
  have config := congruent_of_reachable_config boundP boundP' related reached
  have finite := reachable_finite reached
  exact ⟨fun f admitted => answers_of_congruent (bounded_add boundP finite)
      (bounded_add boundP' finite) config f admitted,
    fun f admitted => answers_of_congruent (bounded_add boundP' finite)
      (bounded_add boundP finite) config.symm f admitted⟩

/-- **The congruence of systems, explicitly**: for bounded programs, `⟨P, s⟩` and `⟨P', t⟩` are
congruent exactly when `s` and `t` are statically equivalent and the programs answer each other
statically at every configuration reachable from `s`. -/
theorem congruent_iff_static_and_reachable {P P' : Program Tm} (boundP : Bounded P)
    (boundP' : Bounded P') (s t : State Tm ℕ) :
    Cong ⟨P, s⟩ ⟨P', t⟩ ↔ Static s t ∧ ∀ Q u, Reachable P P' s Q u →
      AnswersStaticAt (P + Q) (P' + Q) u ∧ AnswersStaticAt (P' + Q) (P + Q) u := by
  rw [congruent_iff_static_and_same boundP boundP', congruent_iff_reachable boundP boundP']

/-- **Only the program's own firings need answers**: a firing of an added rule is answered by itself. -/
theorem answersStaticAt_add_iff {P P' Q : Program Tm} {u : State Tm ℕ} :
    AnswersStaticAt (P + Q) (P' + Q) u ↔ AnswersStaticAt P (P' + Q) u := by
  constructor
  · intro answers f admitted
    exact answers (f.relocate (Q := P + Q) ⟨Sum.inl f.site, f.rule_site⟩) admitted
  · rintro answers ⟨rule, ⟨i | i, atSite⟩, ext, opening, selection, seen⟩ admitted
    · exact answers ⟨rule, ⟨i, atSite⟩, ext, opening, selection, seen⟩ admitted
    · exact ⟨⟨rule, ⟨Sum.inr i, atSite⟩, ext, opening, selection, seen⟩, admitted, static_refl _⟩

/-- **The general form with only the programs' own firings answered** (bounded `P`, `P'`): each
firing of `P` at a reachable configuration `(Q, u)` is answered statically by `P'` or by a rule the
context added, and each firing of `P'` likewise. -/
theorem congruent_iff_reachable_own {P P' : Program Tm} (boundP : Bounded P) (boundP' : Bounded P')
    (s : State Tm ℕ) :
    Cong ⟨P, s⟩ ⟨P', s⟩ ↔ ∀ Q u, Reachable P P' s Q u →
      AnswersStaticAt P (P' + Q) u ∧ AnswersStaticAt P' (P + Q) u := by
  rw [congruent_iff_reachable boundP boundP' s]
  simp only [answersStaticAt_add_iff]

#print axioms reachable_finite
#print axioms bounded_add
#print axioms congruent_of_reachable_config
#print axioms congruent_of_reachable
#print axioms congruent_iff_reachable
#print axioms congruent_iff_static_and_reachable
#print axioms answersStaticAt_add_iff
#print axioms congruent_iff_reachable_own

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Characterization
