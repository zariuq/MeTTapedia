module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.LaterStages
public import Mettapedia.GSLT.Compilation.Correctness.Execution.GivenProofs
public import Mettapedia.GSLT.Compilation.Correctness.IndFiringModal
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ProvedInequalities

/-!
# When a recorded answer is an answer at the receiver

A recorded answer to a modal question names what it rests on: single steps, points that are different, and lists of all
steps from a point. A map of languages sends each of these to the receiver, and there it is checked again. The record
arrives exactly when each of them holds there (`arrives_iff`). An accepted map sends a step to a path. So the record can
fail to arrive in these ways.

* **A step is erased**: the map identifies its ends. The record arrives exactly when the receiver has a step from this
  point to itself (`erased_iff`). It says nothing about `◇ φ`, but it shows `φ` at the point (`erased_answer`).
* **A step is expanded** into a path of `k` steps. Then the record shows `φ` after `k` steps (`after_steps`). To the
  question whether any step is possible the answer stays yes (`some_step`), and so for each property that holds where a
  point with this property can still be reached (`first_step_answers`).
* **A difference is lost.** If a formula denies that two points are equal, the record arrives exactly when their images
  are different. If an inference asks for `x /= y`, the proof of a step that uses it cannot arrive when the images of
  `x` and `y` are one value (`condition_lost`).
* **There are new steps.** A list of all steps arrives exactly when each step of the receiver is the image of one in the
  list. Otherwise `□ φ` at the receiver asks for `φ` after the new steps, and for nothing more (`box_remaining`).

In each case the question itself can be asked at the receiver, and both answers are possible. Two questions are settled
in advance: `□ ⊤` is always answered with yes, and `◇ ⊤` is after an expansion. A formula without negation and without
`□` always keeps its truth if `◇` means at the receiver that some path leads there (`path_answer`).

`DeclaredModalTransport` has an example from checked definitions for each of the four: `obstruction_erased_step`,
`obstruction_expanded_step`, `obstruction_collapsed_freshness` and `obstruction_growing_coverage_redex`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.RecordedAnswers

open Mettapedia.GSLT.IndexedOperational (allNext)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate EquationRespectingMap)
open LocalModal
open ModalReceipts (Readings Supplied Covers Receipt point)

universe u v

/-! ### One recorded step -/

section Steps

variable {T : GSLT.{u}} {a b : T.Term} {Atom : Type v} (V : Atom → EquationPredicate T) {φ : LocalFormula Atom}

/-- **An erased step.** If the map identifies the ends of a recorded step, the record is a step at the receiver exactly
when the receiver has a step from this point to itself. -/
theorem erased_iff (same : T.Equiv a b) : T.Step a b ↔ T.Step a a :=
  ⟨fun go => T.rewrites_resp_right go (T.equations.iseqv.symm same), fun go => T.rewrites_resp_right go same⟩

/-- What the record of an erased step shows is `φ` at the point itself. -/
theorem erased_answer (same : T.Equiv a b) (holds : sat T V φ b) : sat T V φ a := (sat_resp T V φ same).mpr holds

/-- If nothing leaves the point, the answer to `◇ φ` is no. -/
theorem nothing_leaves (rest : ∀ y, ¬ T.Step a y) : ¬ sat T V (.dia φ) a := fun ⟨y, go, _⟩ => rest y go

/-- **An expanded step.** If the image of a recorded step is a path of `k` steps, the record shows `φ` after `k` steps.
For `k = 0` the step is erased, for `k = 1` it is kept. -/
theorem after_steps {k : ℕ} (path : StepIn T k a b) (holds : sat T V φ b) : sat T V (LocalFormula.dia^[k] φ) a := by
  induction k generalizing a with
  | zero => obtain rfl : b = a := path; exact holds
  | succ k ih =>
    obtain ⟨z, go, rest⟩ := path
    rw [Function.iterate_succ_apply']
    exact ⟨z, go, ih rest⟩

/-- After an expansion the answer to the question whether any step is possible stays yes. -/
theorem some_step {k : ℕ} (path : StepIn T (k + 1) a b) : sat T V (.dia .top) a := by
  obtain ⟨z, go, _⟩ := path
  exact ⟨z, go, trivial⟩

/-- After an expansion `◇` keeps the answer yes for each property that holds wherever a point with this property can
still be reached. -/
theorem first_step_answers {W : EquationPredicate T} (back : ∀ y z, T.Step y z → W z → W y) {k : ℕ}
    (path : StepIn T (k + 1) a b) (holds : W b) : ∃ z, T.Step a z ∧ W z := by
  have along : ∀ {k : ℕ} {z : T.Term}, StepIn T k z b → W z := by
    intro k
    induction k with
    | zero => intro z (path : b = z); exact path ▸ holds
    | succ k ih => rintro z ⟨w, go, rest⟩; exact back z w go (ih rest)
  obtain ⟨z, go, rest⟩ := path
  exact ⟨z, go, along rest⟩

/-- The answer to `□ ⊤` is always yes. -/
theorem all_steps_top : sat T V (.box .top) a := fun _ _ => trivial

end Steps

/-! ### New steps -/

/-- **What a longer list of steps leaves to show.** Let `W` hold at the image of each recorded step. Then `□ W` holds at
the receiver exactly when `W` holds after each step that is not the image of a recorded one. -/
theorem box_remaining {S : GSLT.{u}} {T : GSLT.{v}} (f : S.Term → T.Term) (W : EquationPredicate T) {x : S.Term}
    (old : ∀ y, S.Step x y → W (f y)) :
    allNext W (f x) ↔ ∀ z, T.Step (f x) z → (∀ y, S.Step x y → ¬ T.Equiv (f y) z) → W z := by
  constructor
  · exact fun all z go _ => all z go
  · intro new z go
    by_cases known : ∃ y, S.Step x y ∧ T.Equiv (f y) z
    · obtain ⟨y, step, same⟩ := known
      exact (W.property same).mp (old y step)
    · exact new z go fun y step same => known ⟨y, step, same⟩

/-! ### A whole record -/

section Records

variable {S T : GSLT.{0}} (m : EquationRespectingMap S T) {A : Readings.{0, u} S S.Term} {B : Readings.{0, v} T S.Term}

/-- **A recorded answer arrives exactly when what it rests on holds at the receiver**: the points that it tells apart
have different images, each step is a step there, and each list of steps is complete there. A record of an equation
always arrives. The selection `keep` may leave out steps of a list whose images are not needed. -/
theorem arrives_iff (atSource : ∀ t x, A.valuation t x ↔ S.Equiv x t)
    (atReceiver : ∀ t y, B.valuation t y ↔ T.Equiv y (m.toFun t)) (supply : Supplied B) (keep : Receipt.Selector A)
    (uses : List (Receipt.Use A)) :
    Nonempty (Receipt.Images m B keep uses) ↔
      (∀ {t x} (l : A.Literal t x false), .literal l ∈ uses → ¬ T.Equiv (m.toFun x) (m.toFun t)) ∧
      (∀ {x} (e : A.Edge x), .edge e ∈ uses → T.Step (m.toFun x) (m.toFun (A.target e))) ∧
      (∀ z rows closed, .coverage z rows closed ∈ uses → ∀ y, T.Step (m.toFun z) y →
        ∃ e ∈ rows.filter keep, T.Equiv y (m.toFun (A.target e))) := by
  refine (Receipt.images_iff m supply keep uses).trans (and_congr_left fun _ => ?_)
  constructor
  · intro kept t x l mem same
    have here := (A.valid l).mp ((kept l mem).mpr ((atReceiver t _).mpr same))
    cases here
  · intro apart t x b l mem
    rw [atSource, atReceiver]
    refine ⟨m.map_equiv, fun same => ?_⟩
    cases b with
    | true => exact (atSource t x).mp ((A.valid l).mpr rfl)
    | false => exact (apart l mem same).elim

variable {m}

/-- A record that rests on a difference does not arrive if the two images are equal. -/
theorem difference_lost (atReceiver : ∀ t y, B.valuation t y ↔ T.Equiv y (m.toFun t)) {keep : Receipt.Selector A}
    {uses : List (Receipt.Use A)} {t x : S.Term} (l : A.Literal t x false) (mem : .literal l ∈ uses)
    (same : T.Equiv (m.toFun x) (m.toFun t)) : ¬ Nonempty (Receipt.Images m B keep uses) := by
  rintro ⟨images⟩
  have here := (B.valid (images.literal l mem)).mp ((atReceiver t _).mpr same)
  cases here

/-- A record that rests on an erased step does not arrive if the receiver has no step from the point to itself. -/
theorem step_lost {keep : Receipt.Selector A} {uses : List (Receipt.Use A)} {x : S.Term} (e : A.Edge x)
    (mem : .edge e ∈ uses) (same : T.Equiv (m.toFun x) (m.toFun (A.target e)))
    (still : ¬ T.Step (m.toFun x) (m.toFun x)) : ¬ Nonempty (Receipt.Images m B keep uses) := by
  rintro ⟨images⟩
  obtain ⟨d, ends⟩ := images.edge e mem
  exact still ((erased_iff same).mp (ends ▸ B.checked d))

/-- A record that rests on a list of all steps does not arrive if the receiver has a step to a point which is not the
image of one in the list. -/
theorem list_lost {keep : Receipt.Selector A} {uses : List (Receipt.Use A)} {z : S.Term} {rows : List (A.Edge z)}
    {closed : Covers A rows} (mem : .coverage z rows closed ∈ uses) {y : T.Term} (go : T.Step (m.toFun z) y)
    (new : ∀ e ∈ rows, ¬ T.Equiv y (m.toFun (A.target e))) : ¬ Nonempty (Receipt.Images m B keep uses) := by
  rintro ⟨images⟩
  obtain ⟨e, inside, same⟩ := images.cover z rows closed mem y go
  exact new e (List.mem_of_mem_filter inside) same

end Records

/-! ### Checked definitions -/

section Programs

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.FamilyInterpretation
open DependentJudgments IndCompiler.Contextual
open FamilyReading.Receiving (ActionOf KeepsDisplays)
open ConservativeGrowth (displayGraph)
open RuleExecution (accepts HasImages)
open Program (Reading)

variable {A B : Program} (a : ActionOf A B)

variable {a} in
/-- **What always arrives.** An accepted map may send a step to a path, or to nothing. Then the question whether some
path leads there keeps its answer. So a formula without negation and without `□` keeps its truth, if `◇` is read in this
way at the receiver. Points are compared by the equations and by the way in which they are written. -/
theorem path_answer {R : Reading B} (path : Positive.Preserves a R) (written : KeepsDisplays a)
    {φ : PointFormula (displayGraph A)} (possible : φ.isExistentialPositive) {x : A.State}
    (holds : satPoint (displayGraph A) φ x) :
    satPoint (Positive.shown (.any B)) (φ.map a.state) (a.state x) := by
  refine transport_point_existentialPositive (S := displayGraph A) (T := Positive.shown (.any B)) (f := a.state)
    possible (fun _ _ _ same => written.equation path same) (fun _ _ y go => ?_) holds
  obtain ⟨u, v, first, edge, last⟩ := go
  exact ⟨a.state u, a.state v, written.equation path first, R.path (path.step ⟨u, v, .refl _, edge, .refl _⟩),
    written.equation path last⟩

/-- **A condition that is lost.** Let a given proof use the inequality `x /= y`. If the images of `x` and `y` are one
value, no images of the inferences carry this proof to the receiver. -/
theorem condition_lost {goal : A.Claim} {lines : A.code.Lines} (given : accepts A.system A.read [] goal lines)
    {q : A.Claim} {l : Option A.Label} (line : (q, l) ∈ lines) {n : ℕ} {Γ : Context n}
    {hs : List (Call A.root.judgments n)} {t x y : Term n} (form : q.val = ⟨n, Γ, hs, .apart t x y⟩)
    (same : Motion.Display.Related B.root (ConstantExpansion.expand a.val.symbols x)
      (ConstantExpansion.expand a.val.symbols y)) :
    ¬ ∃ image, HasImages (S := A.system) (T := B.system) A.read B.read a.claim image lines := by
  rintro ⟨image, images⟩
  have derived := RuleExecution.provable_of_images B.presents (RuleExecution.accepts_line A.read given line) images
  have closed : B.closed (a.claim q) := (B.closed_iff _).mpr
    ((InferenceTheory.Translation.id B.system).derives (fun _ no => (List.not_mem_nil no).elim) derived)
  obtain ⟨q, typed⟩ := q
  obtain rfl := form
  exact Program.inequality_sound (P := B) closed same

end Programs

end Mettapedia.GSLT.Compilation.Correctness.Observations.RecordedAnswers
