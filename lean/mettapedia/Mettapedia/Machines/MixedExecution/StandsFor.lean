module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Tactic.ENatToNat
public import Mettapedia.Machines.MixedExecution.Goals

/-!
# When one piece of work stands for another

Two people work on the same goal in different ways. Nobody who asks for the answers can tell them apart
if they do the same that can be seen, in the same order: the same effects, the same answers, the same
error, the same end, or no end. This has to be so **also after other goals have run in the meantime**:
what is left after an answer has to do the same whatever effects there have been since
(`Follows.answers`).

`StandsFor` says this step by step, and counts. `StandsFor one other k past v w`: the work `v`, done in
the way `one`, stands for the work `w`, done in the way `other`, after the effects `past`, and has a
credit of `k` steps. A step of `v` costs one unit, and a step of `w` pays one. So `v` cannot work for ever
while `w` comes to something, and it is not slower. **With the credit `⊤` nobody counts.** Then `v` shows
nothing that `w` does not show, and comes to no other end, but it may work for ever where `w` does not.

The counting is not about time. It is what makes it possible to change the way of doing a goal at all
places at once, also inside itself (`Machines.MixedExecution.AnyChoice`). In a similar way D. Sands proves
that a program may be transformed at all places at once if each place becomes an improvement: *Total
correctness by local improvement in the transformation of functional programs*, ACM Transactions on
Programming Languages and Systems 18(2), 1996.

## What is proved

* `StandsFor.kept`: there is a largest relation of this kind, and it is this one.
* `StandsFor.refl`, `StandsFor.trans`: one after the other, and the credits add up.
* **`StandsFor.andThen`, `StandsFor.within`, `StandsFor.either`**: what stands for some work stands for it
  wherever it occurs in a program: before any goals; inside a `once`, a collection, or the call of a
  function that a cut may cut; as an alternative that waits while others run.
* **`StandsFor.goesOnFor`**: if the credit is a number, whole programs go on for each other
  (`Machines.CreditSimulation.GoesOnFor`). So whoever watches sees the same.
* **`StandsFor.shows`, `StandsFor.comes_to`**: with any credit, also `⊤`, the one shows nothing that the
  other does not show, and if it comes to an end, so does the other, having shown the same.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

attribute [local enat_to_nat_top] add_top

/-- Sums and comparisons of credits, which are numbers or `⊤`. -/
local macro "credits" : tactic => `(tactic| (enat_to_nat <;> omega))

variable {G K B S A E X : Type*}

/-! ## Steps that nobody sees -/

/-- `n` steps that nobody sees lead from the one to the other. -/
inductive Quietly (step : Work G K B S A E X → Does (Work G K B S A E X) A E X) :
    ℕ → Work G K B S A E X → Work G K B S A E X → Prop
  | stay (w : Work G K B S A E X) : Quietly step 0 w w
  | step {n : ℕ} {w w₁ w₂ : Work G K B S A E X} :
      step w = .works w₁ → Quietly step n w₁ w₂ → Quietly step (n + 1) w w₂

namespace Quietly

variable {step : Work G K B S A E X → Does (Work G K B S A E X) A E X} {m n : ℕ}
  {u v w : Work G K B S A E X}

theorem trans (first : Quietly step m u v) (second : Quietly step n v w) :
    Quietly step (m + n) u w := by
  induction first with
  | stay _ => rwa [Nat.zero_add]
  | step one _ ih =>
      rw [Nat.add_right_comm]
      exact .step one (ih second)

theorem last (first : Quietly step n u v) (one : step v = .works w) : Quietly step (n + 1) u w :=
  first.trans (.step one (.stay w))

end Quietly

section Inside

variable {P : Program G K B S A E X} {enter : List E → G → Work G K B S A E X} {past : List E} {n : ℕ}
  {v w : Work G K B S A E X}

/-- Steps that nobody sees are made in the same way if goals come after them. -/
theorem Quietly.andThen (k : K) (ran : Quietly (P.does enter past) n v w) :
    Quietly (P.does enter past) n (.andThen v k) (.andThen w k) := by
  induction ran with
  | stay _ => exact .stay _
  | step one _ ih => exact .step (by simp only [Program.does, one, Program.thenGoals]) ih

/-- And in a box. -/
theorem Quietly.within (b : B) (ran : Quietly (P.does enter past) n v w) :
    Quietly (P.does enter past) n (.within v b) (.within w b) := by
  induction ran with
  | stay _ => exact .stay _
  | step one _ ih => exact .step (by simp only [Program.does, one, Program.inBox]) ih

/-- And if another alternative waits. -/
theorem Quietly.either (u : Work G K B S A E X) (ran : Quietly (P.does enter past) n v w) :
    Quietly (P.does enter past) n (.either v u) (.either w u) := by
  induction ran with
  | stay _ => exact .stay _
  | step one _ ih => exact .step (by simp only [Program.does, one, orElse]) ih

end Inside

/-! ## The relation -/

/-- **What `w` has to do after the other one has done `d`**, with a credit of `k` steps: the same, after
some steps that nobody sees, and what is left has to be related again. After an answer it has to be
related at every later moment, whatever effects there have been by then. -/
inductive Follows (other : Way G K B S A E X)
    (R : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop) (k : ℕ∞) (past : List E) :
    Does (Work G K B S A E X) A E X → Work G K B S A E X → Prop
  | works {n : ℕ} {k' : ℕ∞} {v w w' : Work G K B S A E X} : Quietly (other past) n w w' →
      R k' past v w' → k' + 1 ≤ k + n → Follows other R k past (.works v) w
  | shows {n : ℕ} {k' : ℕ∞} {e : E} {v w w₁ w' : Work G K B S A E X} : Quietly (other past) n w w₁ →
      other past w₁ = .shows e w' → R k' (past ++ [e]) v w' → k' ≤ k + n →
        Follows other R k past (.shows e v) w
  | answers {n : ℕ} {k' : ℕ∞} {a : A} {v w w₁ w' : Work G K B S A E X} : Quietly (other past) n w w₁ →
      other past w₁ = .answers a w' → (∀ later, past <+: later → R k' later v w') → k' ≤ k + n →
        Follows other R k past (.answers a v) w
  | cuts {n : ℕ} {k' : ℕ∞} {v w w₁ w' : Work G K B S A E X} : Quietly (other past) n w w₁ →
      other past w₁ = .cuts w' → R k' past v w' → k' ≤ k + n → Follows other R k past (.cuts v) w
  | raises {n : ℕ} {x : X} {w w₁ : Work G K B S A E X} : Quietly (other past) n w w₁ →
      other past w₁ = .raises x → Follows other R k past (.raises x) w
  | ends {n : ℕ} {w w₁ : Work G K B S A E X} : Quietly (other past) n w w₁ →
      other past w₁ = .ends → Follows other R k past .ends w

theorem Follows.imp {other : Way G K B S A E X}
    {R R' : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop}
    (imp : ∀ {k past v w}, R k past v w → R' k past v w) {k : ℕ∞} {past : List E}
    {d : Does (Work G K B S A E X) A E X} {w : Work G K B S A E X} (follows : Follows other R k past d w) :
    Follows other R' k past d w := by
  cases follows with
  | works ran related paid => exact .works ran (imp related) paid
  | shows ran one related paid => exact .shows ran one (imp related) paid
  | answers ran one related paid => exact .answers ran one (fun later h => imp (related later h)) paid
  | cuts ran one related paid => exact .cuts ran one (imp related) paid
  | raises ran one => exact .raises ran one
  | ends ran one => exact .ends ran one

/-- **A relation that is kept**: whatever the one does next, the other does, too, and what is left is
related again. -/
def Kept (one other : Way G K B S A E X)
    (R : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop) : Prop :=
  ∀ ⦃k past v w⦄, R k past v w → Follows other R k past (one past v) w

/-- **The work `v`, done in the way `one`, stands for the work `w`, done in the way `other`**, after the
effects `past`, with a credit of `k` steps. -/
def StandsFor (one other : Way G K B S A E X) (k : ℕ∞) (past : List E) (v w : Work G K B S A E X) : Prop :=
  ∃ R, Kept one other R ∧ R k past v w

namespace StandsFor

variable {one other third : Way G K B S A E X} {k k' : ℕ∞} {past : List E} {u v w : Work G K B S A E X}

/-- It is the largest relation that is kept. -/
theorem kept : Kept one other (StandsFor one other) := fun _ _ _ _ ⟨R, kept, related⟩ =>
  (kept related).imp fun related => ⟨R, kept, related⟩

variable (one) (past) (w) in
/-- Everything stands for itself. -/
theorem refl : StandsFor one one 0 past w w := by
  refine ⟨fun _ _ v w => v = w, ?_, rfl⟩
  rintro k past v _ rfl
  cases next : one past v with
  | works v' => exact .works (k' := k) (.step next (.stay _)) rfl (by credits)
  | shows e v' => exact .shows (k' := k) (.stay _) next rfl (by credits)
  | answers a v' => exact .answers (k' := k) (.stay _) next (fun _ _ => rfl) (by credits)
  | cuts v' => exact .cuts (k' := k) (.stay _) next rfl (by credits)
  | raises x => exact .raises (.stay _) next
  | ends => exact .ends (.stay _) next

/-- More credit does no harm. -/
theorem mono (stands : StandsFor one other k past v w) (more : k ≤ k') :
    StandsFor one other k' past v w := by
  refine ⟨fun k past v w => ∃ k₀ ≤ k, StandsFor one other k₀ past v w, ?_, k, more, stands⟩
  rintro k past v w ⟨k₀, less, stands⟩
  have follows := stands.kept
  generalize one past v = d at follows
  cases follows with
  | works ran related paid => exact .works ran ⟨_, le_rfl, related⟩ (by credits)
  | shows ran one related paid => exact .shows ran one ⟨_, le_rfl, related⟩ (by credits)
  | answers ran one related paid =>
      exact .answers ran one (fun later h => ⟨_, le_rfl, related later h⟩) (by credits)
  | cuts ran one related paid => exact .cuts ran one ⟨_, le_rfl, related⟩ (by credits)
  | raises ran one => exact .raises ran one
  | ends ran one => exact .ends ran one

/-- Steps of the one that nobody sees are followed by the other, and accounted for. -/
theorem quietly (stands : StandsFor one other k past v w) {n : ℕ} {v' : Work G K B S A E X}
    (ran : Quietly (one past) n v v') :
    ∃ (m : ℕ) (w' : Work G K B S A E X) (k' : ℕ∞), Quietly (other past) m w w' ∧
      StandsFor one other k' past v' w' ∧ k' + n ≤ k + m := by
  induction ran generalizing k w with
  | stay _ => exact ⟨0, w, k, .stay w, stands, by credits⟩
  | step next _ ih =>
      have follows := stands.kept
      rw [next] at follows
      cases follows with
      | works ran₁ related paid =>
          obtain ⟨m, w', k', ran₂, stands', paid'⟩ := ih related
          exact ⟨_, w', k', ran₁.trans ran₂, stands', by credits⟩

/-- **One after the other**: the credits add up. -/
theorem trans (first : StandsFor one other k past u v) (second : StandsFor other third k' past v w) :
    StandsFor one third (k + k') past u w := by
  refine ⟨fun k past u w => ∃ v k₁ k₂, StandsFor one other k₁ past u v ∧
    StandsFor other third k₂ past v w ∧ k₁ + k₂ ≤ k, ?_, v, k, k', first, second, le_rfl⟩
  rintro k past u w ⟨v, k₁, k₂, first, second, enough⟩
  have follows := first.kept
  generalize one past u = d at follows
  cases follows with
  | works ran related paid =>
      obtain ⟨m, w', k₃, ran', stands', paid'⟩ := second.quietly ran
      exact .works ran' ⟨_, _, _, related, stands', le_rfl⟩ (by credits)
  | shows ran next related paid =>
      obtain ⟨m, w₁, k₃, ran', stands', paid'⟩ := second.quietly ran
      have follows' := stands'.kept
      rw [next] at follows'
      cases follows' with
      | shows ran'' next' related' paid'' =>
          exact .shows (ran'.trans ran'') next' ⟨_, _, _, related, related', le_rfl⟩ (by credits)
  | answers ran next related paid =>
      obtain ⟨m, w₁, k₃, ran', stands', paid'⟩ := second.quietly ran
      have follows' := stands'.kept
      rw [next] at follows'
      cases follows' with
      | answers ran'' next' related' paid'' =>
          exact .answers (ran'.trans ran'') next'
            (fun later h => ⟨_, _, _, related later h, related' later h, le_rfl⟩) (by credits)
  | cuts ran next related paid =>
      obtain ⟨m, w₁, k₃, ran', stands', paid'⟩ := second.quietly ran
      have follows' := stands'.kept
      rw [next] at follows'
      cases follows' with
      | cuts ran'' next' related' paid'' =>
          exact .cuts (ran'.trans ran'') next' ⟨_, _, _, related, related', le_rfl⟩ (by credits)
  | raises ran next =>
      obtain ⟨m, w₁, k₃, ran', stands', -⟩ := second.quietly ran
      have follows' := stands'.kept
      rw [next] at follows'
      cases follows' with
      | raises ran'' next' => exact .raises (ran'.trans ran'') next'
  | ends ran next =>
      obtain ⟨m, w₁, k₃, ran', stands', -⟩ := second.quietly ran
      have follows' := stands'.kept
      rw [next] at follows'
      cases follows' with
      | ends ran'' next' => exact .ends (ran'.trans ran'') next'

/-- To show it, one may stop where it is known. -/
theorem of_step (follows : Follows other (StandsFor one other) k past (one past v) w) :
    StandsFor one other k past v w := by
  refine ⟨fun k₁ past₁ v₁ w₁ => StandsFor one other k₁ past₁ v₁ w₁ ∨
    k₁ = k ∧ past₁ = past ∧ v₁ = v ∧ w₁ = w, ?_, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  rintro k₁ past₁ v₁ w₁ (stands | ⟨rfl, rfl, rfl, rfl⟩)
  · exact stands.kept.imp .inl
  · exact follows.imp .inl

/-- The other may first make steps that nobody sees. They pay for the credit. -/
theorem before {n : ℕ} {w' : Work G K B S A E X} (ran : Quietly (other past) n w w')
    (stands : StandsFor one other (k + n) past v w') : StandsFor one other k past v w := by
  refine of_step ?_
  have follows := stands.kept
  generalize one past v = d at follows
  cases follows with
  | works ran' related paid => exact .works (ran.trans ran') related (by credits)
  | shows ran' next related paid => exact .shows (ran.trans ran') next related (by credits)
  | answers ran' next related paid => exact .answers (ran.trans ran') next related (by credits)
  | cuts ran' next related paid => exact .cuts (ran.trans ran') next related (by credits)
  | raises ran' next => exact .raises (ran.trans ran') next
  | ends ran' next => exact .ends (ran.trans ran') next

/-- The one may first make steps that nobody sees, on credit. -/
theorem after {n : ℕ} {v' : Work G K B S A E X} (ran : Quietly (one past) n v v')
    (stands : StandsFor one other k past v' w) : StandsFor one other (k + n) past v w := by
  induction ran with
  | stay _ => exact stands.mono (by credits)
  | step next _ ih =>
      refine of_step ?_
      rw [next]
      exact .works (.stay _) (ih stands) (by credits)

end StandsFor

/-! ## Wherever it occurs -/

section Inside

variable {P : Program G K B S A E X} {first second : List E → G → Work G K B S A E X}

variable (P) (first) (second) in
/-- Two pieces of work that differ only in parts that stand for each other. An alternative that waits has
to stand for the other one at every later moment. -/
inductive Alike : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop
  | known {j : ℕ∞} {past : List E} {v w : Work G K B S A E X} :
      StandsFor (P.does first) (P.does second) j past v w → Alike j past v w
  | andThen {j : ℕ∞} {past : List E} {v w : Work G K B S A E X} (k : K) :
      Alike j past v w → Alike j past (.andThen v k) (.andThen w k)
  | within {j : ℕ∞} {past : List E} {v w : Work G K B S A E X} (b : B) :
      Alike j past v w → Alike j past (.within v b) (.within w b)
  | either {i j : ℕ∞} {past : List E} {v w v' w' : Work G K B S A E X} :
      Alike i past v w → (∀ later, past <+: later → Alike j later v' w') →
        Alike (i + j) past (.either v v') (.either w w')

/-- Parts that stand for each other make wholes that do, if every work stands for itself in the two ways
to begin goals. -/
theorem alike_kept (same : ∀ past w, StandsFor (P.does first) (P.does second) 0 past w w) :
    Kept (P.does first) (P.does second) (Alike P first second) := by
  intro j past v w alike
  have goes_on {i : ℕ∞} {past : List E} {v w : Work G K B S A E X} (u : Work G K B S A E X)
      (left : ∀ later, past <+: later → Alike P first second i later v w) :
      Alike P first second i past (.either u v) (.either u w) := by
    have both := Alike.either (.known (same past u)) left
    rwa [zero_add] at both
  induction alike with
  | known stands => exact stands.kept.imp .known
  | @andThen j past v w k _ ih =>
      simp only [Program.does]
      generalize P.does first past v = d at ih
      cases ih with
      | works ran related paid => exact .works (ran.andThen k) (.andThen k related) paid
      | shows ran one related paid =>
          exact .shows (ran.andThen k) (by simp only [Program.does, one, Program.thenGoals])
            (.andThen k related) paid
      | @answers n j' a v' _ w₁ w' ran one related paid =>
          exact .works (k' := j') ((ran.andThen k).last (by
            simp only [Program.does, one, Program.thenGoals]))
              (goes_on _ fun later h => .andThen k (related later h)) (by credits)
      | cuts ran one related paid =>
          exact .cuts (ran.andThen k) (by simp only [Program.does, one, Program.thenGoals])
            (.andThen k related) paid
      | raises ran one =>
          exact .raises (ran.andThen k) (by simp only [Program.does, one, Program.thenGoals])
      | ends ran one =>
          exact .ends (ran.andThen k) (by simp only [Program.does, one, Program.thenGoals])
  | @within j past v w b _ ih =>
      simp only [Program.does]
      generalize P.does first past v = d at ih
      cases ih with
      | works ran related paid => exact .works (ran.within b) (.within b related) paid
      | shows ran one related paid =>
          exact .shows (ran.within b) (by simp only [Program.does, one, Program.inBox])
            (.within b related) paid
      | @answers n j' a v' _ w₁ w' ran one related paid =>
          simp only [Program.inBox]
          have next : P.does second past (.within w₁ b) = .works ((P.answered b a).2.elim
              (P.answered b a).1 fun b' => .either (P.answered b a).1 (.within w' b')) := by
            simp only [Program.does, one, Program.inBox]
          refine .works ((ran.within b).last next) (k' := j') ?_ (by credits)
          cases (P.answered b a).2 with
          | none => exact .known ((same past _).mono zero_le)
          | some b' => exact goes_on _ fun later h => .within b' (related later h)
      | cuts ran one related paid =>
          exact .works ((ran.within b).last (by simp only [Program.does, one, Program.inBox]))
            (.within b related) (by credits)
      | raises ran one =>
          exact .works (k' := 0) ((ran.within b).last (by
            simp only [Program.does, one, Program.inBox])) (.known (same past _)) (by credits)
      | ends ran one =>
          exact .works (k' := 0) ((ran.within b).last (by
            simp only [Program.does, one, Program.inBox])) (.known (same past _)) (by credits)
  | @either i j past v w v' w' _ waiting ih _ =>
      simp only [Program.does]
      generalize P.does first past v = d at ih
      cases ih with
      | works ran related paid =>
          exact .works (ran.either w') (.either related waiting) (by credits)
      | shows ran one related paid =>
          exact .shows (ran.either w') (by simp only [Program.does, one, orElse])
            (.either related fun later h => waiting later ((List.prefix_append ..).trans h))
            (by credits)
      | answers ran one related paid =>
          exact .answers (ran.either w') (by simp only [Program.does, one, orElse])
            (fun later h => .either (related later h) fun later' h' => waiting later' (h.trans h'))
            (by credits)
      | cuts ran one related paid =>
          exact .cuts (ran.either w') (by simp only [Program.does, one, orElse]) related (by credits)
      | raises ran one => exact .raises (ran.either w') (by simp only [Program.does, one, orElse])
      | ends ran one =>
          exact .works ((ran.either w').last (by simp only [Program.does, one, orElse]))
            (waiting past List.prefix_rfl) (by credits)

namespace StandsFor

variable {enter : List E → G → Work G K B S A E X} {i j : ℕ∞} {past : List E}
  {v w v' w' : Work G K B S A E X}

theorem of_alike (alike : Alike P enter enter j past v w) :
    StandsFor (P.does enter) (P.does enter) j past v w :=
  ⟨_, alike_kept fun past w => .refl _ past w, alike⟩

/-- **Whatever goals come after it.** -/
theorem andThen (stands : StandsFor (P.does enter) (P.does enter) j past v w) (k : K) :
    StandsFor (P.does enter) (P.does enter) j past (.andThen v k) (.andThen w k) :=
  .of_alike (.andThen k (.known stands))

/-- **Whatever box stands around it**: a `once`, a collection, somebody who catches errors, a call in
which a cut acts. -/
theorem within (stands : StandsFor (P.does enter) (P.does enter) j past v w) (b : B) :
    StandsFor (P.does enter) (P.does enter) j past (.within v b) (.within w b) :=
  .of_alike (.within b (.known stands))

/-- **As one of two alternatives.** The one that waits has to stand for the other at every later moment,
since there may be effects before its turn comes. -/
theorem either (stands : StandsFor (P.does enter) (P.does enter) i past v w)
    (waiting : ∀ later, past <+: later → StandsFor (P.does enter) (P.does enter) j later v' w') :
    StandsFor (P.does enter) (P.does enter) (i + j) past (.either v v') (.either w w') :=
  .of_alike (.either (.known stands) fun later h => .known (waiting later h))

end StandsFor

end Inside

/-! ## Whole programs -/

section Whole

variable {one other : Way G K B S A E X}
  {R : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop}

/-- Two programs that have shown the same, with work that is related. -/
def Level (R : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop) (k : ℕ∞)
    (c c' : Stand G K B S A E X) : Prop :=
  c.shown = c'.shown ∧ c.error = c'.error ∧ R k (effects c.shown) c.todo c'.todo

variable (one) (other) in
theorem Level.seen {k : ℕ∞} {c c' : Stand G K B S A E X} (level : Level R k c c') :
    (machineOf one).seen c = (machineOf other).seen c' :=
  congrArg₂ Prod.mk level.1 level.2.1

/-- Steps that nobody sees are steps of the whole program. -/
theorem Quietly.run {shown : List (Shown A E)} {n : ℕ} {w w' : Work G K B S A E X}
    (ran : Quietly (other (effects shown)) n w w') (error : Option X) :
    (machineOf other).run n ⟨shown, w, error⟩ = some ⟨shown, w', error⟩ := by
  induction ran with
  | stay _ => rfl
  | step next _ ih =>
      rw [Machine.run_succ]
      simp only [machineOf, next, Stand.after, Option.bind_some]
      exact ih

/-- A step of the one is some steps of the other, and they are accounted for. -/
theorem Kept.next (kept : Kept one other R) (ended : ∀ past, R 0 past .ends .ends) {k : ℕ∞}
    {c c' c₁ : Stand G K B S A E X} (level : Level R k c c') (next : (machineOf one).next c = some c₁) :
    ∃ (n : ℕ) (c₁' : Stand G K B S A E X) (k' : ℕ∞), (machineOf other).run n c' = some c₁' ∧
      Level R k' c₁ c₁' ∧ k' + 1 ≤ k + n := by
  obtain ⟨shown, v, error⟩ := c
  obtain ⟨_, w, _⟩ := c'
  obtain ⟨rfl, rfl, related⟩ := level
  have follows := kept related
  simp only [machineOf] at next
  dsimp only at follows
  generalize one (effects shown) v = d at follows next
  have moves {n : ℕ} {w₁ : Work G K B S A E X} {c' : Stand G K B S A E X}
      (ran : Quietly (other (effects shown)) n w w₁)
      (after : Stand.after shown error (other (effects shown) w₁) = some c') :
      (machineOf other).run (n + 1) ⟨shown, w, error⟩ = some c' :=
    Machine.run_trans (ran.run error) ((Machine.run_one ..).trans after)
  cases follows with
  | @works n k' v' _ w' ran related paid =>
      obtain rfl := Option.some.inj next
      exact ⟨n, ⟨shown, w', error⟩, k', ran.run error, ⟨rfl, rfl, related⟩, paid⟩
  | @shows n k' e v' _ w₁ w' ran one related paid =>
      obtain rfl := Option.some.inj next
      refine ⟨n + 1, ⟨shown ++ [.effect e], w', error⟩, k', moves ran (by rw [one]; rfl),
        ⟨rfl, rfl, ?_⟩, by credits⟩
      rw [effects_append]
      exact related
  | @answers n k' a v' _ w₁ w' ran one related paid =>
      obtain rfl := Option.some.inj next
      refine ⟨n + 1, ⟨shown ++ [.answer a], w', error⟩, k', moves ran (by rw [one]; rfl),
        ⟨rfl, rfl, ?_⟩, by credits⟩
      rw [effects_append]
      exact related _ (List.prefix_append ..)
  | @cuts n k' v' _ w₁ w' ran one related paid =>
      obtain rfl := Option.some.inj next
      exact ⟨n + 1, ⟨shown, w', error⟩, k', moves ran (by rw [one]; rfl), ⟨rfl, rfl, related⟩,
        by credits⟩
  | @raises n x _ w₁ ran one =>
      obtain rfl := Option.some.inj next
      exact ⟨n + 1, ⟨shown, .ends, some x⟩, 0, moves ran (by rw [one]; rfl), ⟨rfl, rfl, ended _⟩,
        by credits⟩
  | ends _ _ => cases next

/-- If the one has come to an end, the other comes to it, too, without showing anything more. -/
theorem Kept.stop (kept : Kept one other R) {k : ℕ∞} {c c' : Stand G K B S A E X} (level : Level R k c c')
    (stopped : (machineOf one).next c = none) :
    ∃ n c₁', (machineOf other).run n c' = some c₁' ∧ (machineOf other).next c₁' = none ∧
      (machineOf other).seen c₁' = (machineOf other).seen c' := by
  obtain ⟨shown, v, error⟩ := c
  obtain ⟨_, w, _⟩ := c'
  obtain ⟨rfl, rfl, related⟩ := level
  have follows := kept related
  simp only [machineOf] at stopped
  dsimp only at follows
  generalize one (effects shown) v = d at follows stopped
  cases follows with
  | @ends n _ w₁ ran one =>
      exact ⟨n, ⟨shown, w₁, error⟩, ran.run error, by simp only [machineOf, one, Stand.after], rfl⟩
  | _ => cases stopped

/-- **Whole programs go on for each other** if a relation between their work is kept, and the credits are
numbers. -/
theorem level_simulates (kept : Kept one other R) (ended : ∀ past, R 0 past .ends .ends) :
    Simulates (machineOf one) (machineOf other) 1 fun (k : ℕ) => Level R k where
  seen := Level.seen one other
  next := by
    intro k c c' c₁ level next
    obtain ⟨n, c₁', k', ran, level', paid⟩ := kept.next ended level next
    obtain ⟨k₁, rfl, -⟩ := ENat.le_natCast_iff.mp
      (show k' ≤ ((k + n : ℕ) : ℕ∞) from (by credits))
    exact ⟨n, c₁', k₁, ran, level', by
      rw [Nat.one_mul]
      exact_mod_cast paid⟩
  stop level stopped := kept.stop level stopped

/-- Every state of the one is matched by one to which the other comes, whatever the credit. -/
theorem Kept.follows (kept : Kept one other R) (ended : ∀ past, R 0 past .ends .ends) {n : ℕ} {k : ℕ∞}
    {c c' c₁ : Stand G K B S A E X} (level : Level R k c c')
    (ran : (machineOf one).run n c = some c₁) :
    ∃ m c₁' k', (machineOf other).run m c' = some c₁' ∧ Level R k' c₁ c₁' := by
  induction n generalizing k c c' with
  | zero => cases ran; exact ⟨0, c', k, rfl, level⟩
  | succ n ih =>
      obtain ⟨c₂, next, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨m, c₂', k₂, ran₁, level₁, -⟩ := kept.next ended level next
      obtain ⟨m', c₁', k', ran₂, level'⟩ := ih level₁ rest
      exact ⟨m + m', c₁', k', Machine.run_trans ran₁ ran₂, level'⟩

/-- **Nothing is shown that the other does not show**, whatever the credit. -/
theorem Kept.sees (kept : Kept one other R) (ended : ∀ past, R 0 past .ends .ends) {k : ℕ∞}
    {c c' : Stand G K B S A E X} (level : Level R k c c') {q : List (Shown A E) × Option X → Prop}
    (sees : (machineOf one).Sees c q) : (machineOf other).Sees c' q := by
  obtain ⟨n, c₁, ran, holds⟩ := sees
  obtain ⟨m, c₁', k', ran', level'⟩ := kept.follows ended level ran
  exact ⟨m, c₁', ran', level'.seen one other ▸ holds⟩

/-- **If the one comes to an end, the other comes to the same end**, whatever the credit. -/
theorem Kept.ends (kept : Kept one other R) (ended : ∀ past, R 0 past .ends .ends) {k : ℕ∞}
    {c c' : Stand G K B S A E X} (level : Level R k c c') {q : List (Shown A E) × Option X → Prop}
    (ends : (machineOf one).Ends c q) : (machineOf other).Ends c' q := by
  obtain ⟨n, c₁, ran, stopped, holds⟩ := ends
  obtain ⟨m, c₁', k', ran', level'⟩ := kept.follows ended level ran
  obtain ⟨m', c₂, ran'', stopped', seen⟩ := kept.stop level' stopped
  refine ⟨m + m', c₂, Machine.run_trans ran' ran'', stopped', ?_⟩
  rw [seen]
  exact level'.seen one other ▸ holds

variable {P : Program G K B S A E X} {first second : List E → G → Work G K B S A E X}

/-- The end stands for the end. -/
theorem StandsFor.ended (past : List E) :
    StandsFor (P.does first) (P.does second) 0 past .ends .ends := by
  refine ⟨fun _ _ v w => v = .ends ∧ w = .ends, ?_, rfl, rfl⟩
  rintro k past _ _ ⟨rfl, rfl⟩
  exact .ends (.stay _) rfl

namespace StandsFor

variable {shown : List (Shown A E)} {v w : Work G K B S A E X}

/-- **What stands for some work may take its place in a whole program**, if the credit is a number: from
then on the two programs show the same effects and answers in the same order, stop with the same error,
and one of them runs for ever if and only if the other does (`Machines.CreditSimulation.GoesOnFor`). -/
theorem goesOnFor {k : ℕ} (stands : StandsFor (P.does first) (P.does second) k (effects shown) v w)
    (error : Option X) :
    GoesOnFor (P.machine first) (P.machine second) 1 k ⟨shown, v, error⟩ ⟨shown, w, error⟩ :=
  (level_simulates StandsFor.kept StandsFor.ended).goesOnFor ⟨rfl, rfl, stands⟩

/-- **Without counting**: everything that the one shows, the other shows, too, in the same order. -/
theorem shows {k : ℕ∞} (stands : StandsFor (P.does first) (P.does second) k (effects shown) v w)
    {error : Option X} {q : List (Shown A E) × Option X → Prop}
    (sees : (P.machine first).Sees ⟨shown, v, error⟩ q) :
    (P.machine second).Sees ⟨shown, w, error⟩ q :=
  have kept : Kept (P.does first) (P.does second) (StandsFor _ _) := StandsFor.kept
  kept.sees StandsFor.ended (c := ⟨shown, v, error⟩) (c' := ⟨shown, w, error⟩) ⟨rfl, rfl, stands⟩ sees

/-- **Without counting**: if the one comes to an end, the other comes to the same end. -/
theorem comes_to {k : ℕ∞} (stands : StandsFor (P.does first) (P.does second) k (effects shown) v w)
    {error : Option X} {q : List (Shown A E) × Option X → Prop}
    (ends : (P.machine first).Ends ⟨shown, v, error⟩ q) :
    (P.machine second).Ends ⟨shown, w, error⟩ q :=
  have kept : Kept (P.does first) (P.does second) (StandsFor _ _) := StandsFor.kept
  kept.ends StandsFor.ended (c := ⟨shown, v, error⟩) (c' := ⟨shown, w, error⟩) ⟨rfl, rfl, stands⟩ ends

end StandsFor

end Whole

end Mettapedia.Machines.MixedExecution
