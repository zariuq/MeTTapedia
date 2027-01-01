module

public import Mettapedia.Machines.MixedExecution.Interchangeable

/-!
# Only the order of the alternatives matters

Work is written as a tree. Of two trees with the same alternatives in the same order nobody can tell which is
which: `either` may be grouped in any way, and goals that come after alternatives may as well come after each of
them (`alternatives`, `does_alternatives`).

This is used to compare goals that are done one after the other. `thenAll w ks` is some work, then the goals `k`
after each answer, then the next ones, and so on.

## What is proved

* `StandsFor.regrouped`: work with the same alternatives stands for each other, without any steps.
* `standsFor_by_grouping`: to show that one piece of work stands for another, it is enough to find the
  relation again after each step up to the grouping.
* **`StandsFor.afterBoth`**, `StandsFor.afterEach`, `StandsFor.afterAll`: the goals after some work may be exchanged, if
  after each of its answers the new ones stand for the old ones, *at the moment when the answer comes*. What holds at
  these moments is said by `AnswersWhile`: the work gives answers only while the effects so far satisfy a condition.
* `AnswersWhile.of_kept`, `AnswersWhile.of_oneAnswer`, `Gives.answersAtOnce`: three ways to know that. No effect of
  anybody can end the condition; or the work itself does not end it before its answer, and has at most one; or it
  just gives one answer, and then everything is still as it was.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

attribute [local enat_to_nat_top] add_top

/-- Sums and comparisons of credits, which are numbers or `⊤`. -/
local macro "credits" : tactic => `(tactic| (enat_to_nat <;> omega))

variable {G K B S A E X : Type*}

/-! ## The alternatives of some work -/

/-- **The alternatives of some work, in their order**, each with the goals that come after it. -/
def alternatives : Work G K B S A E X → List (Work G K B S A E X)
  | .andThen w k => (alternatives w).map (.andThen · k)
  | .either w v => alternatives w ++ alternatives v
  | .call g => [.call g]
  | .asked s => [.asked s]
  | .within w b => [.within w b]
  | .answer a => [.answer a]
  | .ends => [.ends]
  | .shows e w => [.shows e w]
  | .cut w => [.cut w]
  | .raises x => [.raises x]

theorem alternatives_ne_nil (w : Work G K B S A E X) : alternatives w ≠ [] := by
  induction w <;> simp_all [alternatives]

/-- What is done next by some alternatives, one after the other: what the first one does. If it has ended, it is the
turn of the others, and a cut drops them. -/
def Does.before (rest : List (Work G K B S A E X)) :
    Does (Work G K B S A E X) A E X → Does (List (Work G K B S A E X)) A E X
  | .works w => .works (alternatives w ++ rest)
  | .shows e w => .shows e (alternatives w ++ rest)
  | .answers a w => .answers a (alternatives w ++ rest)
  | .cuts w => .cuts (alternatives w)
  | .raises x => .raises x
  | .ends => if rest = [] then .ends else .works rest

/-- What is done next by some alternatives. -/
def Program.next (P : Program G K B S A E X) (enter : List E → G → Work G K B S A E X) (past : List E) :
    List (Work G K B S A E X) → Does (List (Work G K B S A E X)) A E X
  | [] => .ends
  | w :: rest => (P.does enter past w).before rest

variable {P : Program G K B S A E X} {enter : List E → G → Work G K B S A E X}

/-- **The next step depends on the alternatives alone**, not on how they are grouped. -/
theorem does_alternatives (past : List E) (w : Work G K B S A E X) :
    (P.does enter past w).map alternatives = P.next enter past (alternatives w) := by
  have single (w : Work G K B S A E X) (one : alternatives w = [w]) :
      (P.does enter past w).map alternatives = P.next enter past (alternatives w) := by
    rw [one]
    simp only [Program.next]
    cases P.does enter past w <;> simp [Does.map, Does.before]
  induction w with
  | andThen w k ih =>
      simp only [alternatives]
      cases parts : alternatives w with
      | nil => exact absurd parts (alternatives_ne_nil w)
      | cons first rest =>
          rw [parts] at ih
          simp only [Program.next, List.map_cons, Program.does] at ih ⊢
          generalize P.does enter past first = d at ih ⊢
          generalize P.does enter past w = d' at ih ⊢
          cases d <;> cases d' <;> simp only [Does.before, Does.map] at ih <;>
            first
            | (split at ih <;> simp_all [Does.before, Does.map, Program.thenGoals, alternatives])
            | simp_all [Does.before, Does.map, Program.thenGoals, alternatives]
  | either w v ih _ =>
      simp only [alternatives]
      cases parts : alternatives w with
      | nil => exact absurd parts (alternatives_ne_nil w)
      | cons first rest =>
          rw [parts] at ih
          have more : alternatives v ≠ [] := alternatives_ne_nil v
          simp only [Program.next, List.cons_append, Program.does] at ih ⊢
          generalize P.does enter past first = d at ih ⊢
          generalize P.does enter past w = d' at ih ⊢
          cases d <;> cases d' <;> simp only [Does.before, Does.map] at ih <;>
            first
            | (split at ih <;> simp_all [Does.before, Does.map, orElse, alternatives])
            | simp_all [Does.before, Does.map, orElse, alternatives]
  | _ => exact single _ rfl

/-! ## The relation up to grouping -/

section UpTo

variable {past : List E} {n : ℕ} {v w w' : Work G K B S A E X}

/-- Quiet steps of some work are quiet steps of the same alternatives in another grouping. -/
theorem Quietly.regrouped {w₁ : Work G K B S A E X} (ran : Quietly (P.does enter past) n w w₁)
    (same : alternatives w = alternatives w') :
    ∃ w₁', Quietly (P.does enter past) n w' w₁' ∧ alternatives w₁ = alternatives w₁' := by
  induction ran generalizing w' with
  | stay _ => exact ⟨w', .stay _, same⟩
  | @step n w w₂ w₁ one _ ih =>
      have both : (P.does enter past w).map alternatives = (P.does enter past w').map alternatives := by
        rw [does_alternatives, does_alternatives, same]
      rw [one] at both
      cases next : P.does enter past w' with
      | works w₂' =>
          rw [next] at both
          obtain ⟨w₁', ran, same₁⟩ := ih (w' := w₂') (Does.works.inj both)
          exact ⟨w₁', .step next ran, same₁⟩
      | _ => rw [next] at both; cases both

/-- What follows some work follows the same alternatives in another grouping, if the relation allows it. -/
theorem Follows.regrouped {R : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop} {k : ℕ∞}
    (allows : ∀ {k past v w w'}, R k past v w → alternatives w = alternatives w' → R k past v w')
    {d : Does (Work G K B S A E X) A E X} (follows : Follows (P.does enter) R k past d w)
    (same : alternatives w = alternatives w') : Follows (P.does enter) R k past d w' := by
  have visible {w₁ w₁' : Work G K B S A E X} (same : alternatives w₁ = alternatives w₁') :
      (P.does enter past w₁).map alternatives = (P.does enter past w₁').map alternatives := by
    rw [does_alternatives, does_alternatives, same]
  cases follows with
  | works ran related paid =>
      obtain ⟨w₁', ran', same'⟩ := ran.regrouped same
      exact .works ran' (allows related same') paid
  | shows ran one related paid =>
      obtain ⟨w₁', ran', same'⟩ := ran.regrouped same
      have both := visible same'
      rw [one] at both
      cases next : P.does enter past w₁' with
      | shows e' w₂ =>
          rw [next] at both
          obtain ⟨rfl, same₂⟩ := Does.shows.inj both
          exact .shows ran' next (allows related same₂) paid
      | _ => rw [next] at both; cases both
  | answers ran one related paid =>
      obtain ⟨w₁', ran', same'⟩ := ran.regrouped same
      have both := visible same'
      rw [one] at both
      cases next : P.does enter past w₁' with
      | answers a' w₂ =>
          rw [next] at both
          obtain ⟨rfl, same₂⟩ := Does.answers.inj both
          exact .answers ran' next (fun later h => allows (related later h) same₂) paid
      | _ => rw [next] at both; cases both
  | cuts ran one related paid =>
      obtain ⟨w₁', ran', same'⟩ := ran.regrouped same
      have both := visible same'
      rw [one] at both
      cases next : P.does enter past w₁' with
      | cuts w₂ =>
          rw [next] at both
          exact .cuts ran' next (allows related (Does.cuts.inj both)) paid
      | _ => rw [next] at both; cases both
  | raises ran one =>
      obtain ⟨w₁', ran', same'⟩ := ran.regrouped same
      have both := visible same'
      rw [one] at both
      cases next : P.does enter past w₁' with
      | raises x' =>
          rw [next] at both
          obtain rfl := Does.raises.inj both
          exact .raises ran' next
      | _ => rw [next] at both; cases both
  | ends ran one =>
      obtain ⟨w₁', ran', same'⟩ := ran.regrouped same
      have both := visible same'
      rw [one] at both
      cases next : P.does enter past w₁' with
      | ends => exact .ends ran' next
      | _ => rw [next] at both; cases both

/-- What a step comes to follows in the same way if the alternatives that are left are grouped in another way. -/
theorem Follows.regrouped_left {other : Way G K B S A E X}
    {R : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop} {k : ℕ∞}
    (allows : ∀ {k past v v' w}, R k past v w → alternatives v = alternatives v' → R k past v' w)
    {d d' : Does (Work G K B S A E X) A E X} (follows : Follows other R k past d w)
    (same : d.map alternatives = d'.map alternatives) : Follows other R k past d' w := by
  cases follows with
  | works ran related paid =>
      cases d' <;> simp only [Does.map, Does.works.injEq, reduceCtorEq] at same
      exact .works ran (allows related same) paid
  | shows ran one related paid =>
      cases d' <;> simp only [Does.map, Does.shows.injEq, reduceCtorEq] at same
      obtain ⟨rfl, same⟩ := same
      exact .shows ran one (allows related same) paid
  | answers ran one related paid =>
      cases d' <;> simp only [Does.map, Does.answers.injEq, reduceCtorEq] at same
      obtain ⟨rfl, same⟩ := same
      exact .answers ran one (fun later h => allows (related later h) same) paid
  | cuts ran one related paid =>
      cases d' <;> simp only [Does.map, Does.cuts.injEq, reduceCtorEq] at same
      exact .cuts ran one (allows related same) paid
  | raises ran one =>
      cases d' <;> simp only [Does.map, Does.raises.injEq, reduceCtorEq] at same
      subst same
      exact .raises ran one
  | ends ran one =>
      cases d' <;> simp only [Does.map, reduceCtorEq] at same
      exact .ends ran one

variable {first : List E → G → Work G K B S A E X}

/-- **To show that one piece of work stands for another**, it is enough to find the relation again after each step up
to the grouping of both. -/
theorem standsFor_by_grouping {R : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop}
    (kept : ∀ ⦃k past v w⦄, R k past v w → Follows (P.does enter)
      (fun k past v w => ∃ v' w', alternatives v = alternatives v' ∧ alternatives w = alternatives w' ∧
        R k past v' w') k past (P.does first past v) w)
    {k : ℕ∞} (related : R k past v w) : StandsFor (P.does first) (P.does enter) k past v w := by
  refine ⟨fun k past v w => ∃ v' w', alternatives v = alternatives v' ∧ alternatives w = alternatives w' ∧
    R k past v' w', ?_, v, w, rfl, rfl, related⟩
  rintro k past v w ⟨v', w', sameLeft, same, related⟩
  have right := (kept related).regrouped
    (fun ⟨u, u', one, two, related⟩ again => ⟨u, u', one, again.symm.trans two, related⟩) same.symm
  exact right.regrouped_left
    (fun ⟨u, u', one, two, related⟩ again => ⟨u, u', again.symm.trans one, two, related⟩)
    (by rw [does_alternatives, does_alternatives, sameLeft])

/-- **The same alternatives stand for each other**, however they are grouped. -/
theorem StandsFor.regrouped {k : ℕ∞} (stands : StandsFor (P.does first) (P.does enter) k past v w)
    (same : alternatives w = alternatives w') : StandsFor (P.does first) (P.does enter) k past v w' := by
  refine standsFor_by_grouping (R := fun k past v w => ∃ w', alternatives w = alternatives w' ∧
    StandsFor (P.does first) (P.does enter) k past v w') ?_ ⟨w, same.symm, stands⟩
  rintro k past v w ⟨w', same, stands⟩
  exact (stands.kept.imp fun related => ⟨_, _, rfl, rfl, _, rfl, related⟩).regrouped
    (fun ⟨u, u', one, two, u'', three, related⟩ again =>
      ⟨u, u', one, again.symm.trans two, u'', three, related⟩) same.symm

/-- The same for the work that stands for another one. -/
theorem StandsFor.regrouped_left {k : ℕ∞} {v' : Work G K B S A E X}
    (stands : StandsFor (P.does first) (P.does enter) k past v w) (same : alternatives v = alternatives v') :
    StandsFor (P.does first) (P.does enter) k past v' w := by
  refine standsFor_by_grouping (R := fun k past v w => ∃ v', alternatives v = alternatives v' ∧
    StandsFor (P.does first) (P.does enter) k past v' w) ?_ ⟨v, same.symm, stands⟩
  rintro k past v w ⟨v', same, stands⟩
  exact (stands.kept.imp fun related => ⟨_, _, rfl, rfl, _, rfl, related⟩).regrouped_left
    (fun ⟨u, u', one, two, u'', three, related⟩ again =>
      ⟨u, u', again.symm.trans one, two, u'', three, related⟩)
    (by rw [does_alternatives, does_alternatives, same])

end UpTo

/-! ## Work that gives answers only while something holds -/

section While

/-- **Some work gives answers only while `Good` holds** of the effects so far: at each of its answers, also at those
that come after others have shown effects in the meantime. -/
def AnswersWhile (step : Way G K B S A E X) (Good : List E → Prop) (past : List E) (w : Work G K B S A E X) :
    Prop :=
  ∃ R : List E → Work G K B S A E X → Prop, (∀ ⦃past w⦄, R past w → match step past w with
    | .works w' => R past w'
    | .shows e w' => R (past ++ [e]) w'
    | .answers _ w' => Good past ∧ ∀ later, past <+: later → R later w'
    | .cuts w' => R past w'
    | .raises _ => True
    | .ends => True) ∧ R past w

/-- **Some work never gives an answer**, whatever others show in the meantime. It may have effects. -/
abbrev NoAnswer (step : Way G K B S A E X) (past : List E) (w : Work G K B S A E X) : Prop :=
  AnswersWhile step (fun _ => False) past w

/-- **Some work has at most one answer, and `Good` still holds then**: before it answers, its own effects do not end
`Good`, and what is left afterwards never answers. -/
def OneAnswer (step : Way G K B S A E X) (Good : List E → Prop) (past : List E) (w : Work G K B S A E X) :
    Prop :=
  ∃ R : List E → Work G K B S A E X → Prop, (∀ ⦃past w⦄, R past w → match step past w with
    | .works w' => R past w'
    | .shows e w' => Good (past ++ [e]) ∧ R (past ++ [e]) w'
    | .answers _ w' => ∀ later, past <+: later → NoAnswer step later w'
    | .cuts w' => R past w'
    | .raises _ => True
    | .ends => True) ∧ R past w

variable {step : Way G K B S A E X} {Good Good' : List E → Prop} {past : List E} {w : Work G K B S A E X}

/-- What is known after a step. -/
theorem AnswersWhile.goes_on (answers : AnswersWhile step Good past w) : match step past w with
    | .works w' => AnswersWhile step Good past w'
    | .shows e w' => AnswersWhile step Good (past ++ [e]) w'
    | .answers _ w' => Good past ∧ ∀ later, past <+: later → AnswersWhile step Good later w'
    | .cuts w' => AnswersWhile step Good past w'
    | .raises _ => True
    | .ends => True := by
  obtain ⟨R, kept, related⟩ := answers
  have next := kept related
  split at next <;> first
    | exact ⟨R, kept, next⟩
    | exact ⟨next.1, fun later h => ⟨R, kept, next.2 later h⟩⟩
    | trivial

theorem AnswersWhile.mono (answers : AnswersWhile step Good past w) (more : ∀ past, Good past → Good' past) :
    AnswersWhile step Good' past w := by
  obtain ⟨R, kept, related⟩ := answers
  refine ⟨R, fun past w related => ?_, related⟩
  have next := kept related
  split at next <;> simp_all

/-- If no effect can end `Good`, all work gives answers only while it holds. -/
theorem AnswersWhile.of_kept (kept : ∀ past e, Good past → Good (past ++ [e])) (good : Good past)
    (w : Work G K B S A E X) : AnswersWhile step Good past w := by
  have stays : ∀ {past later : List E}, past <+: later → Good past → Good later := by
    rintro past _ ⟨es, rfl⟩ good
    induction es generalizing past with
    | nil => simpa using good
    | cons e es ih => simpa using ih (past := past ++ [e]) (kept past e good)
  refine ⟨fun past _ => Good past, fun past w good => ?_, good⟩
  split
  · exact good
  · exact kept _ _ good
  · exact ⟨good, fun later h => stays h good⟩
  · exact good
  · trivial
  · trivial

/-- If nothing is asked, there is nothing to know. -/
theorem AnswersWhile.always (all : ∀ past, Good past) (past : List E) (w : Work G K B S A E X) :
    AnswersWhile step Good past w :=
  .of_kept (fun _ _ _ => all _) (all past) w

/-- **Work with at most one answer that does not end `Good` itself** gives it only while `Good` holds. Nobody can come
in between: others show effects only after an answer. -/
theorem AnswersWhile.of_oneAnswer (good : Good past) (one : OneAnswer step Good past w) :
    AnswersWhile step Good past w := by
  obtain ⟨R, kept, related⟩ := one
  refine ⟨fun past w => Good past ∧ R past w ∨ NoAnswer step past w, ?_, .inl ⟨good, related⟩⟩
  rintro past w (⟨good, related⟩ | none)
  · have next := kept related
    split at next
    · exact .inl ⟨good, next⟩
    · exact .inl next
    · exact ⟨good, fun later h => .inr (next later h)⟩
    · exact .inl ⟨good, next⟩
    · trivial
    · trivial
  · have next := none.goes_on
    split at next
    · exact .inr next
    · exact .inr next
    · exact next.1.elim
    · exact .inr next
    · trivial
    · trivial

/-- What gives known answers does so after each of its quiet steps. -/
theorem Gives.goes_on {as : List A} (gives : Gives step past w as) : match step past w with
    | .works w' => Gives step past w' as
    | .answers a w' => ∃ as', as = a :: as' ∧ ∀ later, past <+: later → Gives step later w' as'
    | .ends => as = []
    | _ => False := by
  cases gives with
  | ends ran stopped =>
      cases ran with
      | stay _ => rw [stopped]
      | step one rest => rw [one]; exact .ends rest stopped
  | answers ran next later =>
      cases ran with
      | stay _ => rw [next]; exact ⟨_, rfl, later⟩
      | step one rest => rw [one]; exact .answers rest next later

/-- **Work that just gives one answer** gives it at the same moment at which it is begun. -/
theorem Gives.answersAtOnce {a : A} (gives : Gives step past w [a]) : AnswersWhile step (· = past) past w := by
  refine ⟨fun past' w => past' = past ∧ Gives step past w [a] ∨ Gives step past' w [], ?_, .inl ⟨rfl, gives⟩⟩
  rintro past' w (⟨rfl, gives⟩ | gives)
  · have next := gives.goes_on
    cases one : step past' w with
    | works w' => rw [one] at next; exact .inl ⟨rfl, next⟩
    | answers b w' =>
        rw [one] at next
        obtain ⟨as', same, later⟩ := next
        obtain ⟨-, rfl⟩ := List.cons.inj same
        exact ⟨rfl, fun past'' h => .inr (later past'' h)⟩
    | shows e w' => rw [one] at next; exact next.elim
    | cuts w' => rw [one] at next; exact next.elim
    | raises x => trivial
    | ends => trivial
  · have next := gives.goes_on
    cases one : step past' w with
    | works w' => rw [one] at next; exact .inr next
    | answers b w' =>
        rw [one] at next
        obtain ⟨as', same, -⟩ := next
        cases same
    | shows e w' => rw [one] at next; exact next.elim
    | cuts w' => rw [one] at next; exact next.elim
    | raises x => trivial
    | ends => trivial

end While

/-! ## Goals after some work -/

/-- **Some work, then the goals of the first of `ks` after each of its answers, then those of the next one**, and so
on. -/
def thenAll (w : Work G K B S A E X) (ks : List K) : Work G K B S A E X := ks.foldl .andThen w

section ThenAll

variable {past : List E} {w w' : Work G K B S A E X}

theorem alternatives_thenAll (w : Work G K B S A E X) (ks : List K) :
    alternatives (thenAll w ks) = (alternatives w).map (thenAll · ks) := by
  induction ks generalizing w with
  | nil => simp [thenAll]
  | cons k ks ih =>
      have := ih (.andThen w k)
      simp only [thenAll, List.foldl_cons] at this ⊢
      rw [this, alternatives, List.map_map]
      rfl

theorem alternatives_thenAll_either (w v : Work G K B S A E X) (ks : List K) :
    alternatives (thenAll (.either w v) ks) = alternatives (.either (thenAll w ks) (thenAll v ks)) := by
  rw [alternatives_thenAll, alternatives, alternatives, alternatives_thenAll, alternatives_thenAll,
    List.map_append]

/-- A step that is no answer goes through. -/
theorem does_thenAll (ks : List K) : match P.does enter past w with
    | .works w' => P.does enter past (thenAll w ks) = .works (thenAll w' ks)
    | .shows e w' => P.does enter past (thenAll w ks) = .shows e (thenAll w' ks)
    | .answers _ _ => True
    | .cuts w' => P.does enter past (thenAll w ks) = .cuts (thenAll w' ks)
    | .raises x => P.does enter past (thenAll w ks) = .raises x
    | .ends => P.does enter past (thenAll w ks) = .ends := by
  induction ks generalizing w with
  | nil => cases one : P.does enter past w <;> simp [thenAll, one]
  | cons k ks ih =>
      have here := ih (w := .andThen w k)
      have first : P.does enter past (.andThen w k) = P.thenGoals k (P.does enter past w) := rfl
      cases one : P.does enter past w <;> rw [first, one] at here <;> trivial

theorem Quietly.thenAll {n : ℕ} (ran : Quietly (P.does enter past) n w w') (ks : List K) :
    Quietly (P.does enter past) n (thenAll w ks) (thenAll w' ks) := by
  induction ks generalizing w w' with
  | nil => exact ran
  | cons k ks ih => exact ih (ran.andThen k)

variable (P) (enter) in
/-- Some work with other goals after it, and what comes of it. -/
inductive Exchanged (Good : List E → Prop) (k₁ : K) (ks₁ : List K) (k₂ : K) (ks₂ : List K) :
    ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop
  | known {j : ℕ∞} {past : List E} {v w : Work G K B S A E X} :
      StandsFor (P.does enter) (P.does enter) j past v w → Exchanged Good k₁ ks₁ k₂ ks₂ j past v w
  | after {j : ℕ∞} {past : List E} {w : Work G K B S A E X} : AnswersWhile (P.does enter) Good past w →
      Exchanged Good k₁ ks₁ k₂ ks₂ j past (MixedExecution.thenAll (.andThen w k₁) ks₁)
        (MixedExecution.thenAll (.andThen w k₂) ks₂)
  | either {i j : ℕ∞} {past : List E} {v w v' w' : Work G K B S A E X} :
      Exchanged Good k₁ ks₁ k₂ ks₂ i past v w →
      (∀ later, past <+: later → Exchanged Good k₁ ks₁ k₂ ks₂ j later v' w') →
        Exchanged Good k₁ ks₁ k₂ ks₂ (i + j) past (.either v v') (.either w w')

theorem exchanged_kept {Good : List E → Prop} {k₁ k₂ : K} {ks₁ ks₂ : List K}
    (each : ∀ ⦃past⦄ a, Good past → StandsFor (P.does enter) (P.does enter) 0 past
      (MixedExecution.thenAll (P.after k₁ a) ks₁) (MixedExecution.thenAll (P.after k₂ a) ks₂))
    ⦃j : ℕ∞⦄ ⦃past : List E⦄ ⦃v w : Work G K B S A E X⦄
    (related : Exchanged P enter Good k₁ ks₁ k₂ ks₂ j past v w) :
    Follows (P.does enter) (fun j past v w => ∃ v' w', alternatives v = alternatives v' ∧
      alternatives w = alternatives w' ∧ Exchanged P enter Good k₁ ks₁ k₂ ks₂ j past v' w') j past
      (P.does enter past v) w := by
  induction related with
  | known stands => exact stands.kept.imp fun related => ⟨_, _, rfl, rfl, .known related⟩
  | @after j past w answers =>
      have next := answers.goes_on
      have through₁ := does_thenAll (P := P) (enter := enter) (past := past) (w := .andThen w k₁) ks₁
      have through₂ := does_thenAll (P := P) (enter := enter) (past := past) (w := .andThen w k₂) ks₂
      have goals : ∀ k, P.does enter past (.andThen w k) = P.thenGoals k (P.does enter past w) := fun _ => rfl
      rw [goals] at through₁ through₂
      cases one : P.does enter past w <;> rw [one] at next through₁ through₂ <;>
        simp only [Program.thenGoals] at next through₁ through₂ <;> rw [through₁]
      · exact .works (k' := j) (.step through₂ (.stay _)) ⟨_, _, rfl, rfl, .after next⟩ le_rfl
      · exact .shows (k' := j) (.stay _) through₂ ⟨_, _, rfl, rfl, .after next⟩ (by credits)
      · exact .works (k' := 0 + j) (.step through₂ (.stay _))
          ⟨_, _, alternatives_thenAll_either _ _ _, alternatives_thenAll_either _ _ _,
            .either (.known (each _ next.1)) fun later h => .after (next.2 later h)⟩ (by credits)
      · exact .cuts (k' := j) (.stay _) through₂ ⟨_, _, rfl, rfl, .after next⟩ (by credits)
      · exact .raises (.stay _) through₂
      · exact .ends (.stay _) through₂
  | @either i j past v w v' w' _ waiting ih _ =>
      simp only [Program.does]
      generalize P.does enter past v = d at ih
      have regroup {w₁ u v₁ : Work G K B S A E X} (same : alternatives w₁ = alternatives u) :
          alternatives (.either w₁ v₁) = alternatives (.either u v₁) := by simp only [alternatives, same]
      cases ih with
      | @works n k' v₁ _ w₁ ran related paid =>
          obtain ⟨u, u', one, two, related⟩ := related
          exact .works (ran.either w') ⟨_, _, regroup one, regroup two, .either related waiting⟩ (by credits)
      | @shows n k' e v₁ _ w₁ w₂ ran one related paid =>
          obtain ⟨u, u', left, right, related⟩ := related
          have next : P.does enter past (.either w₁ w') = .shows e (.either w₂ w') := by
            simp only [Program.does, one, orElse]
          exact .shows (ran.either w') next ⟨_, _, regroup left, regroup right,
            .either related fun later h => waiting later ((List.prefix_append ..).trans h)⟩ (by credits)
      | @answers n k' a v₁ _ w₁ w₂ ran one related paid =>
          have next : P.does enter past (.either w₁ w') = .answers a (.either w₂ w') := by
            simp only [Program.does, one, orElse]
          refine .answers (k' := k' + j) (ran.either w') next (fun later h => ?_) (by credits)
          obtain ⟨u, u', left, right, related⟩ := related later h
          exact ⟨_, _, regroup left, regroup right, .either related fun later' h' => waiting later' (h.trans h')⟩
      | @cuts n k' v₁ _ w₁ w₂ ran one related paid =>
          have next : P.does enter past (.either w₁ w') = .cuts w₂ := by simp only [Program.does, one, orElse]
          exact .cuts (ran.either w') next related (by credits)
      | @raises n x _ w₁ ran one =>
          have next : P.does enter past (.either w₁ w') = .raises x := by simp only [Program.does, one, orElse]
          exact .raises (ran.either w') next
      | @ends n _ w₁ ran one =>
          have next : P.does enter past (.either w₁ w') = .works w' := by simp only [Program.does, one, orElse]
          exact .works ((ran.either w').last next) ⟨v', w', rfl, rfl, waiting past List.prefix_rfl⟩ (by credits)

/-- **The goals after some work may be exchanged for others**, `k₂` and then `ks₂` for `k₁` and then `ks₁`, if after each
answer the ones stand for the others at the moment when the answer comes. `Good` says what holds at these
moments. -/
theorem StandsFor.afterBoth {Good : List E → Prop} {k₁ k₂ : K} {ks₁ ks₂ : List K}
    (answers : AnswersWhile (P.does enter) Good past w)
    (each : ∀ ⦃past⦄ a, Good past → StandsFor (P.does enter) (P.does enter) 0 past
      (MixedExecution.thenAll (P.after k₁ a) ks₁) (MixedExecution.thenAll (P.after k₂ a) ks₂)) :
    StandsFor (P.does enter) (P.does enter) 0 past (MixedExecution.thenAll (.andThen w k₁) ks₁)
      (MixedExecution.thenAll (.andThen w k₂) ks₂) :=
  standsFor_by_grouping (exchanged_kept each) (.after answers)

/-- The same, if one goal stands for several. -/
theorem StandsFor.afterEach {Good : List E → Prop} {k₀ k : K} {ks : List K}
    (answers : AnswersWhile (P.does enter) Good past w)
    (each : ∀ ⦃past⦄ a, Good past → StandsFor (P.does enter) (P.does enter) 0 past (P.after k₀ a)
      (MixedExecution.thenAll (P.after k a) ks)) :
    StandsFor (P.does enter) (P.does enter) 0 past (.andThen w k₀)
      (MixedExecution.thenAll (.andThen w k) ks) :=
  .afterBoth (ks₁ := []) answers each

/-- The same, if several goals stand for one. -/
theorem StandsFor.afterAll {Good : List E → Prop} {k₀ k : K} {ks : List K}
    (answers : AnswersWhile (P.does enter) Good past w)
    (each : ∀ ⦃past⦄ a, Good past → StandsFor (P.does enter) (P.does enter) 0 past
      (MixedExecution.thenAll (P.after k a) ks) (P.after k₀ a)) :
    StandsFor (P.does enter) (P.does enter) 0 past (MixedExecution.thenAll (.andThen w k) ks)
      (.andThen w k₀) :=
  .afterBoth (ks₂ := []) answers each

/-- What stands for some work stands for it with goals after it. -/
theorem StandsFor.thenAll {j : ℕ∞} {v : Work G K B S A E X}
    (stands : StandsFor (P.does enter) (P.does enter) j past v w) (ks : List K) :
    StandsFor (P.does enter) (P.does enter) j past (MixedExecution.thenAll v ks)
      (MixedExecution.thenAll w ks) := by
  induction ks generalizing v w with
  | nil => exact stands
  | cons k ks ih => exact ih (stands.andThen k)

end ThenAll

end Mettapedia.Machines.MixedExecution
