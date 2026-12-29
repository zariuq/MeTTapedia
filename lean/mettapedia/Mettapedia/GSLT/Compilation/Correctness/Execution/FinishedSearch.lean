module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationMaps

/-!
# What a finished search has shown

"These are all steps from this point" and "these two points are different" say that something has no derivation. A
search shows this when it has come to its end. It asks for the premises of an inference one after the other, and it
keeps what it finds. It has ended when each inference for something that was asked has been tried: the first premise
was asked, the next one if those before it were found, and the conclusion was kept if all of them were (`Finished`).
Then all that can be derived among the judgments that were asked has been found (`Finished.complete`). For a search that
was cut off this fails (`Controls.cut_off`).

A question can leave a place open, as "which `y` with `x ~> y`" does. It asks for every judgment of this form, so the
set of the judgments that were asked can be infinite.

For a compiled definition a finished search shows

* all steps from a point, up to the equations (`Program.coverage_of_finished`),
* that two points are different (`Program.different_of_finished`),
* that a judgment or a path does not hold (`Program.absent_of_finished`).

These are the answers on which a proof of `□ φ`, of a negated `◇ φ` and of a negated equation rests. For the inferences
of `Hosting.Premises` the tables with this property are `KeptAnswers`, and with `not` they are `AbsentAnswers`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.InferenceTheory

universe u

variable {S : InferenceTheory.{u}} {assumed : S.Judgment → Prop} {asked found : Set S.Judgment}

/-- **A search that has come to its end.** `asked` are the judgments for which it was asked, and `found` is what it
kept. -/
structure Finished (S : InferenceTheory.{u}) (assumed : S.Judgment → Prop) (asked found : Set S.Judgment) : Prop where
  sound : ∀ x ∈ found, S.Derives assumed x
  assumptions : ∀ x ∈ asked, assumed x → x ∈ found
  premises : ∀ {x : S.Judgment} {before after : List S.Judgment} {p : S.Judgment}, S.rule x (before ++ p :: after) →
    x ∈ asked → (∀ q ∈ before, q ∈ found) → p ∈ asked
  conclusions : ∀ {x : S.Judgment} {ps : List S.Judgment}, S.rule x ps → x ∈ asked → (∀ p ∈ ps, p ∈ found) → x ∈ found

/-- **Among the judgments that were asked, what can be derived has been found.** -/
theorem Finished.complete (ended : Finished S assumed asked found) {x : S.Judgment} (derived : S.Derives assumed x)
    (there : x ∈ asked) : x ∈ found := by
  induction derived with
  | hyp here => exact ended.assumptions _ there here
  | @infer x ps rule _ each =>
    have along : ∀ (after before : List S.Judgment), ps = before ++ after → (∀ q ∈ before, q ∈ found) →
        ∀ q ∈ after, q ∈ found := by
      intro after
      induction after with
      | nil => exact fun _ _ _ _ no => (List.not_mem_nil no).elim
      | cons p rest ih =>
        intro before split earlier
        have here : p ∈ found := each p (by rw [split]; simp) (ended.premises (split ▸ rule) there earlier)
        have later := ih (before ++ [p]) (by rw [split]; simp) (by
          intro q mem
          rcases List.mem_append.mp mem with mem | mem
          · exact earlier q mem
          · exact List.mem_singleton.mp mem ▸ here)
        intro q mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact here
        · exact later q mem
    exact ended.conclusions rule there (along ps [] rfl (by simp))

/-- What was asked and not found has no derivation. -/
theorem Finished.absent (ended : Finished S assumed asked found) {x : S.Judgment} (there : x ∈ asked)
    (none : x ∉ found) : ¬ S.Derives assumed x := fun derived => none (ended.complete derived there)

theorem Finished.found_iff (ended : Finished S assumed asked found) {x : S.Judgment} (there : x ∈ asked) :
    x ∈ found ↔ S.Derives assumed x := ⟨ended.sound x, fun derived => ended.complete derived there⟩

namespace Controls

/-- `n + 1` follows from `n`, and `0` needs nothing. -/
def counting : InferenceTheory where
  Judgment := ℕ
  rule x ps := (x = 0 ∧ ps = []) ∨ ∃ n, x = n + 1 ∧ ps = [n]

/-- A search for `2` that has asked for `2` and `1` and was then cut off has found nothing, and `2` has a derivation. It
has not ended: `0` was not asked. -/
theorem cut_off : counting.Holds (2 : ℕ) ∧ ¬ Finished counting (fun _ => False) ({2, 1} : Set ℕ) (∅ : Set ℕ) := by
  have zero : counting.Holds (0 : ℕ) := .infer (ps := []) (.inl ⟨rfl, rfl⟩) (by simp)
  have one : counting.Holds (1 : ℕ) := .infer (ps := [(0 : ℕ)]) (.inr ⟨0, rfl, rfl⟩)
    fun _ mem => List.mem_singleton.mp mem ▸ zero
  have two : counting.Holds (2 : ℕ) := .infer (ps := [(1 : ℕ)]) (.inr ⟨1, rfl, rfl⟩)
    fun _ mem => List.mem_singleton.mp mem ▸ one
  exact ⟨two, fun ended => ended.complete two (.inl rfl)⟩

end Controls

end Mettapedia.GSLT.InferenceTheory

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open DependentJudgments

variable {P : Program} {asked found : Set P.Claim}

/-- A search for the claims of a definition that has come to its end. -/
abbrev Finished (P : Program) (asked found : Set P.Claim) : Prop :=
  InferenceTheory.Finished P.system (fun _ => False) asked found

/-- A judgment or a path that was asked and not found does not hold. -/
theorem absent_of_finished (ended : P.Finished asked found) {q : P.Claim} (there : q ∈ asked) (none : q ∉ found) :
    ¬ P.closed q := fun closed => ended.absent there none ((P.closed_iff q).mp closed)

/-- **Two points are different** if a finished search for the equation between them has not found it. -/
theorem different_of_finished (ended : P.Finished asked found) {x y : P.State} {q : P.Claim}
    (kind : Motion.observe q.val = .equation x.val y.val) (there : q ∈ asked) (none : q ∉ found) :
    ¬ P.sourceGraph.Equiv x y := fun same => absent_of_finished ended there none ((P.law_iff q kind).mp same)

/-- **These are all steps from a point.** Let a finished search have asked for the steps from every point that equals
`x`, and let each step that it found end at a point that equals one of the list. Then each step from `x` does. -/
theorem coverage_of_finished (ended : P.Finished asked found) {x : P.State} {rows : List P.State}
    (all : ∀ (q : P.Claim) (a b : P.State), P.sourceGraph.Equiv x a → Motion.observe q.val = .step a.val b.val →
      q ∈ asked)
    (ends : ∀ q ∈ found, ∀ a b : P.State, P.sourceGraph.Equiv x a → Motion.observe q.val = .step a.val b.val →
      ∃ z ∈ rows, P.sourceGraph.Equiv b z) : P.coverage x rows := by
  refine (P.coverage_iff x rows).mpr ?_
  rintro y ⟨a, b, first, ⟨q, seen, closed⟩, last⟩
  have step := (P.view_step q a b).mp seen
  obtain ⟨z, inside, same⟩ := ends q (ended.complete ((P.closed_iff q).mp closed) (all q a b first step)) a b first step
  exact ⟨z, inside, P.sourceGraph.equations.iseqv.trans (P.sourceGraph.equations.iseqv.symm last) same⟩

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
