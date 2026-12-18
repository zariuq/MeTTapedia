module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Toolkit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Outcomes
public import Mathlib.Logic.Hydra
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.FrameLaws

/-!
# Prediction systems: exact observations of every interleaving

In the shared-world semantics the alternatives of a configuration interleave: after a choice either
alternative may move next, and every move that opens a scope takes it from the shared counter. A run is
therefore not one schedule, and a claim about *every* run needs an invariant that does not fix one.

**Declared observations** (`Observation`). An observation of a configuration is valued in a commutative
monoid. It has a part read from the shared world and a part contributed by each finished live
alternative (`Observation.read`). The answer bags of `SharedWorld.Outcomes` are one instance
(`answers`, `read_answers`); answers paired with any count read from the world are another
(`withWorld`, `read_withWorld`).

**Prediction systems** (`PredictionSystem`). Every live alternative stands at a position that predicts
what it will still contribute to the observation, with a rank. The system must satisfy four conditions:

* every move conserves the observation made plus the predictions, gives every alternative it makes a
  smaller rank, and leaves only dead alternatives besides;
* an alternative short of its end can move;
* a finished alternative contributes exactly its prediction;
* positioned alternatives are live.

**The theorems.** Let a configuration's live alternatives predict `G`. Then:

* every step lowers the ranks in the multiset order (`PredictionSystem.At.step`, `Relation.CutExpand`),
  so **every run is finite** (`PredictionSystem.acc`, `PredictionSystem.no_infinite_run`);
* every quiescent run observes exactly `G` (`PredictionSystem.Predicts.observed`);
* some run is quiescent (`PredictionSystem.terminates`).

Hence the observed set is exactly `{G}` (`PredictionSystem.outcomes`).

**Composition.** Exact predictions compose through the frame rule (`FrameLaws.move_plug`,
`FrameLaws.move_unplug`). A hand-off system (`HandoffSystem`) is a prediction system for a computation
in which a finished alternative contributes nothing itself: plugged into a continuation, it stands at a
position of the continuation's system, with the same prediction and a bounded rank. Its composite is a
prediction system for the computation plugged into the continuation (`HandoffSystem.compose`), so a
composite observes exactly the sum of what the continuation makes of each result
(`HandoffSystem.outcomes_plug`). A family of systems extends by entry positions leading into it
(`PredictionSystem.extend`). Hand-offs compose openly too (`OpenHandoff`): a computation handing off into
an open hand-off composes with it into one (`OpenHandoff.then`), open hand-offs extend by entry positions
(`OpenHandoff.extend`), and an open hand-off into a prediction system is a hand-off system
(`OpenHandoff.close`).

**Scoped systems.** Positions independent of the world cannot know that a newly opened name is fresh.
A scoped system (`ScopedSystem`) gives each position a floor and needs its moves only in worlds whose
scope counter has reached it; every move keeps or raises the counter (`move_scope_mono`), so the floors
of the other alternatives stay reached. The same theorems hold: every run is finite
(`ScopedSystem.acc`), some run is quiescent (`ScopedSystem.terminates`), the observation is exact
(`ScopedSystem.outcomes`, `ScopedSystem.outcomes_paused`). Every prediction system is a scoped one with
floors zero (`PredictionSystem.toScoped`), and back (`ScopedSystem.toPlain`). Scoped systems compose like
plain ones: a scoped hand-off (`ScopedHandoff`) hands a finished alternative to a continuation position
whose floor is at most its own, and composes into a scoped system (`ScopedHandoff.compose`); scoped
systems extend by entry positions (`ScopedSystem.extend`). Nothing in the composition depends on the world, so effects on the world
and every interleaving are included.

**Positions indexed by the world.** A world-indexed system (`WorldSystem`) lets a position depend on
the world in which it is held. Each move is handled from the world it starts in, and it must keep the
positions of the alternatives beside it, with their predictions and ranks, in the world it leaves: this
is the footprint condition, that no move of a positioned alternative invalidates what the others
predict. Under it the same theorems hold (`WorldSystem.At.step`, `WorldSystem.acc`,
`WorldSystem.terminates`, `WorldSystem.outcomes`, `WorldSystem.answer_outcomes`). Scoped systems are
the case in which a position reads the world only through its scope counter (`ScopedSystem.toWorld`,
`ScopedSystem.toWorld_predicts`). The footprint condition follows from a rely condition: positions kept
by every change of world that a relation allows, and moves that make only such changes
(`WorldSystem.ofRely`). Under a common rely condition, systems compose with their continuations
(`RelySystem`, `RelyHandoff`, `RelyHandoff.compose`, `RelyHandoff.outcomes_plug`): what the computation
writes, the continuation's positions tolerate, and conversely. Systems under a common rely condition also
compose in parallel (`RelySystem.union`): alternatives that tolerate each other's moves are exact together.
Finished alternatives stand under every rely condition (`finishedSystem`), so after an edit of the world
only the unfinished alternatives need positions in the edited world, and the finished keep their answers
(`RelySystem.outcomes_with_finished`). A world-independent system whose moves write no space stands under
the rely condition that spaces are unchanged (`PredictionSystem.toRely`).

**Trace counts versus correlations.** The theorem needs the observation to be a sum over alternatives
in a *commutative* monoid, with each move's contribution fixed by the moving alternative alone. Counts
of writes or of answers qualify. An observation that correlates alternatives, such as which
alternative received which value from a shared counter, does not, and then no prediction system can
exist for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.PositionSystems

open Elaboration Toolkit FrameLaws

open scoped Classical

variable {D : Discipline MSig [] ()} {Q : Program mkeys [] () D.Ty} {supply : ℕ → MClosed}

/-! ## Steps, answers and dead alternatives -/

theorem step_live_cases {C₀ C : Config mkeys [] () D.Ty} (step : Step D Q supply C₀ C) :
    ∃ w w' b rest bs, C₀ = ⟨w, b ::ₘ rest⟩ ∧ C = ⟨w', bs + rest⟩ ∧ Solvable b.store ∧
      Move D Q supply w b w' bs := by
  cases step with
  | move w w' b rest bs live moved => exact ⟨w, w', b, rest, bs, rfl, rfl, live, moved⟩

/-- Answers are read alternative by alternative. -/
theorem answers_add (w : World mkeys [] ()) (A B : Multiset (Branch mkeys [] () D.Ty)) :
    Config.answers (D := D) (⟨w, A + B⟩ : Config mkeys [] () D.Ty) =
      Config.answers (D := D) (⟨w, A⟩ : Config mkeys [] () D.Ty) +
        Config.answers (D := D) (⟨w, B⟩ : Config mkeys [] () D.Ty) := by
  simp only [Config.answers, Multiset.filter_add, Multiset.map_add]

theorem answers_of_dead {w : World mkeys [] ()} (dead : Multiset (Branch mkeys [] () D.Ty))
    (all : ∀ b ∈ dead, ¬ Solvable b.store) :
    Config.answers (D := D) (⟨w, dead⟩ : Config mkeys [] () D.Ty) = 0 := by
  induction dead using Multiset.induction_on with
  | empty => exact answers_zero
  | cons b rest ih =>
      rw [answers_cons_dead (D := D) (all b (Multiset.mem_cons_self _ _))]
      exact ih fun c member => all c (Multiset.mem_cons_of_mem member)

theorem answers_cons_unfinished {w : World mkeys [] ()} {b : Branch mkeys [] () D.Ty}
    {rest : Multiset (Branch mkeys [] () D.Ty)} (unfinished : ¬ Branch.Finished (D := D) b) :
    Config.answers (D := D) (⟨w, b ::ₘ rest⟩ : Config mkeys [] () D.Ty) =
      Config.answers (D := D) (⟨w, rest⟩ : Config mkeys [] () D.Ty) := by
  simp [Config.answers, unfinished]

/-! ## Declared observations -/

/-- **A declared observation**, valued in a commutative monoid: a part read from the shared world, and
a part contributed by each finished live alternative. -/
structure Observation (D : Discipline MSig [] ()) (M : Type) [AddCommMonoid M] where
  world : World mkeys [] () → M
  finished : Branch mkeys [] () D.Ty → M

section Observations

variable {M : Type} [AddCommMonoid M]

/-- What one alternative contributes: its part if it is finished and live, nothing otherwise. -/
noncomputable def Observation.part (obs : Observation D M) (b : Branch mkeys [] () D.Ty) : M :=
  if Branch.Finished (D := D) b ∧ Solvable b.store then obs.finished b else 0

/-- **The observation of a configuration.** -/
noncomputable def Observation.read (obs : Observation D M) (C : Config mkeys [] () D.Ty) : M :=
  obs.world C.world + (C.branches.map obs.part).sum

theorem Observation.part_dead (obs : Observation D M) {b : Branch mkeys [] () D.Ty}
    (dead : ¬ Solvable b.store) : obs.part b = 0 := by
  simp [Observation.part, dead]

theorem Observation.part_unfinished (obs : Observation D M) {b : Branch mkeys [] () D.Ty}
    (unfinished : ¬ Branch.Finished (D := D) b) : obs.part b = 0 := by
  simp [Observation.part, unfinished]

theorem Observation.part_finished (obs : Observation D M) {b : Branch mkeys [] () D.Ty}
    (finished : Branch.Finished (D := D) b) (live : Solvable b.store) : obs.part b = obs.finished b := by
  simp [Observation.part, finished, live]

/-- The answer bags are a declared observation. -/
noncomputable def answers : Observation D (Multiset (Set MClosed)) :=
  ⟨fun _ => 0, fun b => {Branch.answer (D := D) b}⟩

theorem read_answers (C : Config mkeys [] () D.Ty) :
    (answers (D := D)).read C = Config.answers (D := D) C := by
  obtain ⟨w, B⟩ := C
  simp only [Observation.read]
  induction B using Multiset.induction_on with
  | empty => simp [answers, answers_zero]
  | cons b rest ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, add_left_comm, ih]
      by_cases live : Solvable b.store
      · by_cases finished : Branch.Finished (D := D) b
        · rw [Observation.part_finished _ finished live, answers_cons_finished (D := D) finished live]
          rfl
        · rw [Observation.part_unfinished _ finished, zero_add, answers_cons_unfinished finished]
      · rw [Observation.part_dead _ live, zero_add, answers_cons_dead (D := D) live]

/-- Answers paired with a count read from the shared world. -/
noncomputable def withWorld (ω : World mkeys [] () → ℕ) : Observation D (Multiset (Set MClosed) × ℕ) :=
  ⟨fun w => (0, ω w), fun b => ({Branch.answer (D := D) b}, 0)⟩

theorem read_withWorld (ω : World mkeys [] () → ℕ) (C : Config mkeys [] () D.Ty) :
    (withWorld (D := D) ω).read C = (Config.answers (D := D) C, ω C.world) := by
  obtain ⟨w, B⟩ := C
  simp only [Observation.read]
  induction B using Multiset.induction_on with
  | empty => simp [withWorld, answers_zero]
  | cons b rest ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, add_left_comm, ih]
      by_cases live : Solvable b.store
      · by_cases finished : Branch.Finished (D := D) b
        · rw [Observation.part_finished _ finished live, answers_cons_finished (D := D) finished live]
          simp [withWorld]
        · rw [Observation.part_unfinished _ finished, zero_add, answers_cons_unfinished finished]
      · rw [Observation.part_dead _ live, zero_add, answers_cons_dead (D := D) live]

end Observations

/-! ## Futures -/

/-- Bags of alternatives at positions, with the sum of what they predict and their ranks. -/
inductive Futures {M : Type} [AddCommMonoid M] (Pos : Branch mkeys [] () D.Ty → M → ℕ → Prop) :
    Multiset (Branch mkeys [] () D.Ty) → M → Multiset ℕ → Prop
  | zero : Futures Pos 0 0 0
  | cons {b L p P r R} : Pos b p r → Futures Pos L P R → Futures Pos (b ::ₘ L) (p + P) (r ::ₘ R)

section FuturesLemmas

variable {M : Type} [AddCommMonoid M] {Pos : Branch mkeys [] () D.Ty → M → ℕ → Prop}

theorem Futures.single {b : Branch mkeys [] () D.Ty} {p r} (pos : Pos b p r) : Futures Pos {b} p {r} := by
  simpa using Futures.cons pos Futures.zero

theorem Futures.pair {b c : Branch mkeys [] () D.Ty} {p q r s} (first : Pos b p r) (second : Pos c q s) :
    Futures Pos {b, c} (p + q) {r, s} :=
  Futures.cons first (Futures.single second)

theorem Futures.add {L L' : Multiset (Branch mkeys [] () D.Ty)} {P P' R R'} (first : Futures Pos L P R)
    (second : Futures Pos L' P' R') : Futures Pos (L + L') (P + P') (R + R') := by
  induction first with
  | zero => simpa using second
  | cons pos _ ih => simpa [Multiset.cons_add, add_assoc] using Futures.cons pos ih

/-- An empty bag of alternatives predicts nothing. -/
theorem Futures.eq_zero {L : Multiset (Branch mkeys [] () D.Ty)} {P R} (futures : Futures Pos L P R) (empty : L = 0) :
    P = 0 := by
  induction futures with
  | zero => rfl
  | cons _ _ _ => exact absurd empty Multiset.cons_ne_zero

/-- A single alternative with futures stands at a position with the whole prediction. -/
theorem Futures.singleton_inv {b : Branch mkeys [] () D.Ty} {P R} (futures : Futures Pos {b} P R) :
    ∃ r, Pos b P r := by
  generalize hL : ({b} : Multiset (Branch mkeys [] () D.Ty)) = L at futures
  induction futures with
  | zero => exact absurd hL (Multiset.singleton_ne_zero _)
  | @cons c L p P r R pos rest _ =>
      obtain ⟨rfl, rfl⟩ := (Multiset.singleton_eq_cons_iff _).mp hL
      rw [rest.eq_zero rfl, add_zero]
      exact ⟨r, pos⟩

/-- An alternative of a bag with futures carries its own prediction and rank, and the rest the rest. -/
theorem Futures.extract {L : Multiset (Branch mkeys [] () D.Ty)} {P R} (futures : Futures Pos L P R)
    {b : Branch mkeys [] () D.Ty} (member : b ∈ L) :
    ∃ p P' r R', Pos b p r ∧ Futures Pos (L.erase b) P' R' ∧ P = p + P' ∧ R = r ::ₘ R' := by
  induction futures with
  | zero => exact absurd member (Multiset.notMem_zero _)
  | @cons c L p P r R pos rest ih =>
      by_cases same : b = c
      · subst same
        exact ⟨p, P, r, R, pos, by simpa using rest, rfl, rfl⟩
      · obtain ⟨q, P', s, R', posb, restb, rfl, rfl⟩ := ih ((Multiset.mem_cons.mp member).resolve_left same)
        refine ⟨q, p + P', s, r ::ₘ R', posb, ?_, by abel, Multiset.cons_swap _ _ _⟩
        rw [Multiset.erase_cons_tail_of_mem]
        · exact Futures.cons pos restb
        · exact (Multiset.mem_cons.mp member).resolve_left same

end FuturesLemmas

/-! ## Prediction systems -/

/-- **A prediction system** for a program and a declared observation: every live alternative stands at
a position predicting what it will still contribute, with a rank. Moves conserve observation made plus
predictions, lower the rank of every alternative they make, and leave only dead alternatives besides;
an alternative short of its end can move; a finished alternative contributes its prediction. -/
structure PredictionSystem (D : Discipline MSig [] ()) (Q : Program mkeys [] () D.Ty)
    (supply : ℕ → MClosed) {M : Type} [AddCommMonoid M] (obs : Observation D M) where
  Pos : Branch mkeys [] () D.Ty → M → ℕ → Prop
  live : ∀ {b p r}, Pos b p r → Solvable b.store
  move : ∀ {b p r w w' bs}, Pos b p r → Move D Q supply w b w' bs →
    ∃ L dead P R, bs = L + dead ∧ Futures Pos L P R ∧ obs.world w' + P = obs.world w + p ∧
      (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {b p r}, Pos b p r → ¬ Branch.Finished (D := D) b → ∀ w,
    ∃ w' bs, Move D Q supply w b w' bs
  answer : ∀ {b p r}, Pos b p r → Branch.Finished (D := D) b → p = obs.finished b

section Predictions

variable {M : Type} [AddCommMonoid M] {obs : Observation D M}

/-- The live alternatives of a configuration stand at positions with ranks `R`; the observation made
so far plus their predictions is `G`. -/
def PredictionSystem.At (sys : PredictionSystem D Q supply obs) (G : M) (R : Multiset ℕ)
    (C : Config mkeys [] () D.Ty) : Prop :=
  ∃ L dead P, C.branches = L + dead ∧ Futures sys.Pos L P R ∧ obs.world C.world + P = G ∧
    ∀ d ∈ dead, ¬ Solvable d.store

/-- The configuration's alternatives predict the observation `G`. -/
def PredictionSystem.Predicts (sys : PredictionSystem D Q supply obs) (G : M)
    (C : Config mkeys [] () D.Ty) : Prop :=
  ∃ R, sys.At G R C

/-- **Every step conserves the prediction and lowers the ranks**: one rank is replaced by finitely
many smaller ones. -/
theorem PredictionSystem.At.step {sys : PredictionSystem D Q supply obs} {G R}
    {C C' : Config mkeys [] () D.Ty} (here : sys.At G R C) (step : Step D Q supply C C') :
    ∃ R', sys.At G R' C' ∧ Relation.CutExpand (· < ·) R' R := by
  obtain ⟨L, dead, P, hC, futures, count, deadAll⟩ := here
  obtain ⟨w, w', b, rest, bs, rfl, rfl, live, moved⟩ := step_live_cases step
  change b ::ₘ rest = L + dead at hC
  have member : b ∈ L + dead := hC ▸ Multiset.mem_cons_self b rest
  have inL : b ∈ L := by
    rcases Multiset.mem_add.mp member with h | h
    · exact h
    · exact absurd live (deadAll b h)
  obtain ⟨p, Prest, rb, Rrest, pos, restFutures, rfl, rfl⟩ := futures.extract inL
  obtain ⟨liveBs, deadBs, Pb, Rb, rfl, liveFutures, conserved, smaller, deadBsAll⟩ := sys.move pos moved
  have restEq : rest = L.erase b + dead := by
    have := congrArg (fun M => M.erase b) hC
    simp only [Multiset.erase_cons_head] at this
    rw [this, Multiset.erase_add_left_pos _ inL]
  refine ⟨Rb + Rrest, ⟨liveBs + L.erase b, deadBs + dead, Pb + Prest, ?_, liveFutures.add restFutures, ?_, ?_⟩,
    Rb, rb, smaller, ?_⟩
  · show liveBs + deadBs + rest = _
    rw [restEq]
    abel
  · change obs.world w' + (Pb + Prest) = G
    change obs.world w + (p + Prest) = G at count
    rw [← count, ← add_assoc, conserved, add_assoc]
  · intro d member
    rcases Multiset.mem_add.mp member with h | h
    · exact deadBsAll d h
    · exact deadAll d h
  · rw [← Multiset.singleton_add]
    abel

theorem PredictionSystem.Predicts.runs {sys : PredictionSystem D Q supply obs} {G}
    {C C' : Config mkeys [] () D.Ty} (inv : sys.Predicts G C) (run : Runs D Q supply C C') :
    sys.Predicts G C' := by
  induction run with
  | refl => exact inv
  | tail _ step ih =>
      obtain ⟨R, here⟩ := ih
      obtain ⟨R', there, -⟩ := here.step step
      exact ⟨R', there⟩

theorem rank_wf : WellFounded (Relation.CutExpand (· < · : ℕ → ℕ → Prop)) :=
  WellFounded.cutExpand (hr := wellFounded_lt)

/-- **Every run from a predicted configuration is finite**: the converse of the step relation is
accessible there. -/
theorem PredictionSystem.acc (sys : PredictionSystem D Q supply obs) {G} (R : Multiset ℕ)
    {C : Config mkeys [] () D.Ty} (here : sys.At G R C) :
    Acc (fun C' C => Step D Q supply C C') C := by
  induction R using rank_wf.induction generalizing C with
  | h R ih =>
      refine Acc.intro C fun C' step => ?_
      obtain ⟨R', there, smaller⟩ := here.step step
      exact ih R' smaller there

/-- **No infinite run** starts from a predicted configuration. -/
theorem PredictionSystem.no_infinite_run (sys : PredictionSystem D Q supply obs) {G}
    {C : Config mkeys [] () D.Ty} (inv : sys.Predicts G C) :
    ¬ ∃ f : ℕ → Config mkeys [] () D.Ty, f 0 = C ∧ ∀ n, Step D Q supply (f n) (f (n + 1)) := by
  rintro ⟨f, rfl, steps⟩
  obtain ⟨R, here⟩ := inv
  have key : ∀ x, Acc (fun C' C => Step D Q supply C C') x → ∀ n, f n = x → False := by
    intro x accessible
    induction accessible with
    | intro x _ ih =>
        intro n same
        have next : Step D Q supply x (f (n + 1)) := by
          rw [← same]
          exact steps n
        exact ih (f (n + 1)) next (n + 1) rfl
  exact key (f 0) (sys.acc R here) 0 rfl

/-- **Some run is quiescent.** -/
theorem PredictionSystem.terminates (sys : PredictionSystem D Q supply obs) {G} (R : Multiset ℕ)
    {C : Config mkeys [] () D.Ty} (here : sys.At G R C) :
    ∃ C', Runs D Q supply C C' ∧ Config.Quiescent (D := D) Q supply C' := by
  induction R using rank_wf.induction generalizing C with
  | h R ih =>
      by_cases quiet : Config.Quiescent (D := D) Q supply C
      · exact ⟨C, .refl, quiet⟩
      · have moving : ∃ b ∈ C.branches, Solvable b.store ∧ ∃ w' bs, Move D Q supply C.world b w' bs := by
          by_contra none
          apply quiet
          intro b member live w' bs moved
          exact none ⟨b, member, live, w', bs, moved⟩
        obtain ⟨b, member, live, w', bs, moved⟩ := moving
        obtain ⟨rest, split⟩ := Multiset.exists_cons_of_mem member
        have step : Step D Q supply C ⟨w', bs + rest⟩ :=
          Step.of_eq (w := C.world) split rfl live moved
        obtain ⟨R', there, smaller⟩ := here.step step
        obtain ⟨C', run, quiescent⟩ := ih R' smaller there
        exact ⟨C', .head step run, quiescent⟩

theorem PredictionSystem.futures_read (sys : PredictionSystem D Q supply obs)
    {L : Multiset (Branch mkeys [] () D.Ty)} {P R} (futures : Futures sys.Pos L P R)
    (finished : ∀ b ∈ L, Branch.Finished (D := D) b) : (L.map obs.part).sum = P := by
  induction futures with
  | zero => simp
  | @cons b L p P r R pos rest ih =>
      have fin := finished b (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.sum_cons, obs.part_finished fin (sys.live pos), ← sys.answer pos fin,
        ih fun c member => finished c (Multiset.mem_cons_of_mem member)]

/-- **A quiescent configuration observes its prediction.** -/
theorem PredictionSystem.Predicts.observed {sys : PredictionSystem D Q supply obs} {G}
    {C : Config mkeys [] () D.Ty} (inv : sys.Predicts G C)
    (quiescent : Config.Quiescent (D := D) Q supply C) : obs.read C = G := by
  obtain ⟨w, B⟩ := C
  obtain ⟨R, L, dead, P, hC, futures, count, deadAll⟩ := inv
  change B = L + dead at hC
  subst hC
  have finished : ∀ b ∈ L, Branch.Finished (D := D) b := by
    intro b member
    by_contra unfinished
    obtain ⟨p, P', r, R', pos, _, _, _⟩ := futures.extract member
    obtain ⟨w', bs, moved⟩ := sys.progress pos unfinished w
    exact quiescent b (Multiset.mem_add.mpr (.inl member)) (sys.live pos) w' bs moved
  have deadZero : (dead.map obs.part).sum = 0 := by
    rw [Multiset.map_congr rfl fun d member => obs.part_dead (deadAll d member)]
    simp
  change obs.world w + ((L + dead).map obs.part).sum = G
  rw [Multiset.map_add, Multiset.sum_add, sys.futures_read futures finished, deadZero, add_zero]
  exact count

/-- The observations of the quiescent runs. -/
def Observed (D : Discipline MSig [] ()) (Q : Program mkeys [] () D.Ty) (supply : ℕ → MClosed)
    (obs : Observation D M) (C₀ : Config mkeys [] () D.Ty) : Set M :=
  {m | ∃ C, Runs D Q supply C₀ C ∧ Config.Quiescent (D := D) Q supply C ∧ obs.read C = m}

/-- **Exact observation**: when the alternatives of a configuration predict `G`, every quiescent run
observes `G`, some run is quiescent, and no run is infinite (`PredictionSystem.no_infinite_run`). -/
theorem PredictionSystem.outcomes (sys : PredictionSystem D Q supply obs) {G}
    {C : Config mkeys [] () D.Ty} (inv : sys.Predicts G C) : Observed D Q supply obs C = {G} := by
  ext m
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨C', run, quiescent, rfl⟩
    exact (inv.runs run).observed quiescent
  · rintro rfl
    obtain ⟨R, here⟩ := id inv
    obtain ⟨C', run, quiescent⟩ := sys.terminates R here
    exact ⟨C', run, quiescent, (inv.runs run).observed quiescent⟩

/-- The alternative of a query predicts the observation of its configuration. -/
theorem PredictionSystem.predicts_initial (sys : PredictionSystem D Q supply obs) {p r}
    {spaces : MClosed → Multiset (Row mkeys [] ())} {q : Comp mkeys [] () D.Ty}
    (pos : sys.Pos ⟨[], .eval q, [], []⟩ p r) :
    sys.Predicts (obs.world ⟨0, 0, spaces⟩ + p) (Config.initial spaces q) := by
  refine ⟨{r}, _, 0, p, ?_, Futures.single pos, rfl, by simp⟩
  exact (add_zero _).symm

end Predictions

/-! ## The answer observation: outcome sets -/

/-- **Exact outcome sets** from a prediction system for the answers. -/
theorem PredictionSystem.answer_outcomes (sys : PredictionSystem D Q supply (answers (D := D))) {G}
    {C : Config mkeys [] () D.Ty} (inv : sys.Predicts G C) : SharedWorld.Outcomes D Q supply C = {G} := by
  rw [← sys.outcomes inv]
  ext A
  constructor
  · rintro ⟨C', run, quiescent, rfl⟩
    exact ⟨C', run, quiescent, read_answers C'⟩
  · rintro ⟨C', run, quiescent, rfl⟩
    exact ⟨C', run, quiescent, (read_answers C').symm⟩

/-- **The answers of a paused alternative**: a configuration whose live alternative stands at a position
predicting `p`, beside dead ones, answers exactly `p` on every run, in whatever world. -/
theorem PredictionSystem.outcomes_paused (sys : PredictionSystem D Q supply (answers (D := D)))
    {b : Branch mkeys [] () D.Ty} {p : Multiset (Set MClosed)} {r : ℕ} (pos : sys.Pos b p r) (w : World mkeys [] ())
    {dead : Multiset (Branch mkeys [] () D.Ty)} (deadAll : ∀ d ∈ dead, ¬ Solvable d.store) :
    SharedWorld.Outcomes D Q supply ⟨w, b ::ₘ dead⟩ = {p} :=
  sys.answer_outcomes ⟨{r}, {b}, dead, p, (Multiset.singleton_add _ _).symm, Futures.single pos, zero_add p, deadAll⟩

/-- A query's alternative predicts the answers of its configuration. -/
theorem PredictionSystem.predicts_answers (sys : PredictionSystem D Q supply (answers (D := D))) {G r}
    {spaces : MClosed → Multiset (Row mkeys [] ())} {q : Comp mkeys [] () D.Ty}
    (pos : sys.Pos ⟨[], .eval q, [], []⟩ G r) : sys.Predicts G (Config.initial spaces q) := by
  have start := sys.predicts_initial (spaces := spaces) pos
  simpa [answers] using start

/-- **A prediction system for the answers**, from moves that conserve the predicted answers. -/
def PredictionSystem.ofAnswers (Pos : Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → Prop)
    (live : ∀ {b G r}, Pos b G r → Solvable b.store)
    (move : ∀ {b G r w w' bs}, Pos b G r → Move D Q supply w b w' bs →
      ∃ L dead R, bs = L + dead ∧ Futures Pos L G R ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store)
    (progress : ∀ {b G r}, Pos b G r → ¬ Branch.Finished (D := D) b → ∀ w,
      ∃ w' bs, Move D Q supply w b w' bs)
    (answer : ∀ {b G r}, Pos b G r → Branch.Finished (D := D) b → G = {Branch.answer (D := D) b}) :
    PredictionSystem D Q supply (answers (D := D)) where
  Pos := Pos
  live := live
  move := fun pos moved => by
    obtain ⟨L, dead, R, split, futures, smaller, deadAll⟩ := move pos moved
    exact ⟨L, dead, _, R, split, futures, rfl, smaller, deadAll⟩
  progress := progress
  answer := answer

/-! ## Answers with a world count -/

/-- Bags of alternatives at positions predicting answers and a count still to come, with ranks. -/
inductive CountFutures (Pos : Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → ℕ → Prop) :
    Multiset (Branch mkeys [] () D.Ty) → Multiset (Set MClosed) → ℕ → Multiset ℕ → Prop
  | zero : CountFutures Pos 0 0 0 0
  | cons {b L G H e E r R} : Pos b G e r → CountFutures Pos L H E R →
      CountFutures Pos (b ::ₘ L) (G + H) (e + E) (r ::ₘ R)

theorem CountFutures.single {Pos : Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → ℕ → Prop}
    {b : Branch mkeys [] () D.Ty} {G e r} (pos : Pos b G e r) : CountFutures Pos {b} G e {r} := by
  simpa using CountFutures.cons pos CountFutures.zero

theorem CountFutures.toFutures {Pos : Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → ℕ → Prop}
    {L : Multiset (Branch mkeys [] () D.Ty)} {G E R} (futures : CountFutures Pos L G E R) :
    Futures (fun b p r => Pos b p.1 p.2 r) L (G, E) R := by
  induction futures with
  | zero => exact Futures.zero
  | cons pos _ ih => exact Futures.cons (p := (_, _)) pos ih

/-- **A prediction system for the answers and a world count**, from moves that conserve the predicted
answers and the count made plus the count to come. -/
def PredictionSystem.ofCount (ω : World mkeys [] () → ℕ)
    (Pos : Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → ℕ → Prop)
    (live : ∀ {b G e r}, Pos b G e r → Solvable b.store)
    (move : ∀ {b G e r w w' bs}, Pos b G e r → Move D Q supply w b w' bs →
      ∃ L dead E R, bs = L + dead ∧ CountFutures Pos L G E R ∧ ω w' + E = ω w + e ∧
        (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store)
    (progress : ∀ {b G e r}, Pos b G e r → ¬ Branch.Finished (D := D) b → ∀ w,
      ∃ w' bs, Move D Q supply w b w' bs)
    (answer : ∀ {b G e r}, Pos b G e r → Branch.Finished (D := D) b →
      G = {Branch.answer (D := D) b} ∧ e = 0) :
    PredictionSystem D Q supply (withWorld (D := D) ω) where
  Pos := fun b p r => Pos b p.1 p.2 r
  live := fun pos => live pos
  move := fun {b p r w w' bs} pos moved => by
    obtain ⟨G, e⟩ := p
    obtain ⟨L, dead, E, R, split, futures, counted, smaller, deadAll⟩ := move pos moved
    refine ⟨L, dead, (G, E), R, split, futures.toFutures, ?_, smaller, deadAll⟩
    show ((0 : Multiset (Set MClosed)) + G, ω w' + E) = (0 + G, ω w + e)
    rw [counted]
  progress := fun pos unfinished w => progress pos unfinished w
  answer := fun pos finished => by
    obtain ⟨answered, none⟩ := answer pos finished
    exact Prod.ext answered none

/-- The answers and the world count of the quiescent runs. -/
def CountOutcomes (D : Discipline MSig [] ()) (Q : Program mkeys [] () D.Ty) (supply : ℕ → MClosed)
    (ω : World mkeys [] () → ℕ) (C₀ : Config mkeys [] () D.Ty) : Set (Multiset (Set MClosed) × ℕ) :=
  {p | ∃ C, Runs D Q supply C₀ C ∧ Config.Quiescent (D := D) Q supply C ∧
    Config.answers (D := D) C = p.1 ∧ ω C.world = p.2}

/-- **Exact answers and world counts** from a prediction system for them. -/
theorem PredictionSystem.count_outcomes {ω : World mkeys [] () → ℕ}
    (sys : PredictionSystem D Q supply (withWorld (D := D) ω)) {G}
    {C : Config mkeys [] () D.Ty} (inv : sys.Predicts G C) : CountOutcomes D Q supply ω C = {G} := by
  rw [← sys.outcomes inv]
  ext ⟨A, n⟩
  constructor
  · rintro ⟨C', run, quiescent, answered, counted⟩
    refine ⟨C', run, quiescent, ?_⟩
    rw [read_withWorld]
    exact Prod.ext answered counted
  · rintro ⟨C', run, quiescent, read⟩
    rw [read_withWorld] at read
    exact ⟨C', run, quiescent, congrArg Prod.fst read, congrArg Prod.snd read⟩

/-- **A query issued in any world**: its alternative predicts the world's part plus its own. -/
theorem PredictionSystem.predicts_root {M : Type} [AddCommMonoid M] {obs : Observation D M}
    (sys : PredictionSystem D Q supply obs) {p r} (w : World mkeys [] ()) {q : Comp mkeys [] () D.Ty}
    (pos : sys.Pos ⟨[], .eval q, [], []⟩ p r) :
    sys.Predicts (obs.world w + p) ⟨w, {⟨[], .eval q, [], []⟩}⟩ := by
  refine ⟨{r}, _, 0, p, ?_, Futures.single pos, rfl, by simp⟩
  exact (add_zero _).symm

/-- A query issued in any world predicts its answers, and the world's count plus its own. -/
theorem PredictionSystem.predicts_count_root {ω : World mkeys [] () → ℕ}
    (sys : PredictionSystem D Q supply (withWorld (D := D) ω)) {G e r} (w : World mkeys [] ())
    {q : Comp mkeys [] () D.Ty} (pos : sys.Pos ⟨[], .eval q, [], []⟩ (G, e) r) :
    sys.Predicts (G, ω w + e) ⟨w, {⟨[], .eval q, [], []⟩}⟩ := by
  have start := sys.predicts_root w pos
  simpa [withWorld] using start

/-- A query's alternative predicts the answers and the count of its configuration. -/
theorem PredictionSystem.predicts_count {ω : World mkeys [] () → ℕ}
    (sys : PredictionSystem D Q supply (withWorld (D := D) ω)) {G e r}
    {spaces : MClosed → Multiset (Row mkeys [] ())} {q : Comp mkeys [] () D.Ty}
    (pos : sys.Pos ⟨[], .eval q, [], []⟩ (G, e) r) :
    sys.Predicts (G, ω ⟨0, 0, spaces⟩ + e) (Config.initial spaces q) := by
  have start := sys.predicts_initial (spaces := spaces) pos
  simpa [withWorld] using start

/-! ## Composition: handing finished alternatives to a continuation -/

section Composition

variable {M : Type} [AddCommMonoid M] {obs : Observation D M}

/-- **Futures carry over** along a map of alternatives that sends each position to a position of rank
below a bound. -/
theorem Futures.transport {Pos Pos' : Branch mkeys [] () D.Ty → M → ℕ → Prop}
    {g : Branch mkeys [] () D.Ty → Branch mkeys [] () D.Ty} {bound : ℕ}
    {L : Multiset (Branch mkeys [] () D.Ty)} {P : M} {R : Multiset ℕ} (futures : Futures Pos L P R)
    (each : ∀ {b p s}, Pos b p s → s ∈ R → ∃ s', Pos' (g b) p s' ∧ s' < bound) :
    ∃ R', Futures Pos' (L.map g) P R' ∧ ∀ s' ∈ R', s' < bound := by
  induction futures with
  | zero => exact ⟨0, by rw [Multiset.map_zero]; exact Futures.zero, by simp⟩
  | @cons b L p P r R pos rest ih =>
      obtain ⟨s', pos', below⟩ := each pos (Multiset.mem_cons_self _ _)
      obtain ⟨R', rest', belowAll⟩ := ih fun pos member => each pos (Multiset.mem_cons_of_mem member)
      refine ⟨s' ::ₘ R', ?_, ?_⟩
      · rw [Multiset.map_cons]
        exact Futures.cons pos' rest'
      · intro t member
        rcases Multiset.mem_cons.mp member with rfl | member
        · exact below
        · exact belowAll t member

/-- **Extending a family of prediction systems by entry positions** whose moves lead to entry positions
or into the family, with smaller ranks. -/
def PredictionSystem.extend {ι : Type} (sys : ι → PredictionSystem D Q supply obs)
    (E : Branch mkeys [] () D.Ty → M → ℕ → Prop) (live : ∀ {b p r}, E b p r → Solvable b.store)
    (move : ∀ {b p r w w' bs}, E b p r → Move D Q supply w b w' bs →
      ∃ L dead P R, bs = L + dead ∧ Futures (fun b p r => E b p r ∨ ∃ i, (sys i).Pos b p r) L P R ∧
        obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store)
    (progress : ∀ {b p r}, E b p r → ¬ Branch.Finished (D := D) b → ∀ w,
      ∃ w' bs, Move D Q supply w b w' bs)
    (answer : ∀ {b p r}, E b p r → Branch.Finished (D := D) b → p = obs.finished b) :
    PredictionSystem D Q supply obs where
  Pos b p r := E b p r ∨ ∃ i, (sys i).Pos b p r
  live := by
    rintro b p r (pos | ⟨i, pos⟩)
    · exact live pos
    · exact (sys i).live pos
  move := by
    rintro b p r w w' bs (pos | ⟨i, pos⟩) moved
    · exact move pos moved
    · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := (sys i).move pos moved
      obtain ⟨R', futures', ranks'⟩ :=
        futures.transport (Pos' := fun b p r => E b p r ∨ ∃ i, (sys i).Pos b p r) (g := id) (bound := r)
          fun {b' p' s} pos' member => ⟨s, .inr ⟨i, pos'⟩, ranks s member⟩
      rw [Multiset.map_id] at futures'
      exact ⟨L, dead, P, R', rfl, futures', count, ranks', deadAll⟩
  progress := by
    rintro b p r (pos | ⟨i, pos⟩) unfinished w
    · exact progress pos unfinished w
    · exact (sys i).progress pos unfinished w
  answer := by
    rintro b p r (pos | ⟨i, pos⟩) finished
    · exact answer pos finished
    · exact (sys i).answer pos finished

/-- An unfinished alternative plugged into a continuation is unfinished. -/
theorem plug_unfinished {sfx : List (Frame mkeys [] () D.Ty)} {b : Branch mkeys [] () D.Ty}
    (unfinished : ¬ Branch.Finished (D := D) b) : ¬ Branch.Finished (D := D) (plug sfx b) := by
  obtain ⟨K, f, fs, ps⟩ := b
  cases f with
  | refused v T => exact unfinished
  | eval c =>
      rintro ⟨-, t, focus⟩
      cases focus
  | value u =>
      rintro ⟨empty, -⟩
      exact unfinished ⟨(List.append_eq_nil_iff.mp empty).1, u, rfl⟩

/-- A move of an unfinished alternative plugged into a continuation is a move of the alternative,
plugged. -/
theorem move_of_plug {sfx : List (Frame mkeys [] () D.Ty)} {b : Branch mkeys [] () D.Ty}
    {w w' : World mkeys [] ()} {bs' : Multiset (Branch mkeys [] () D.Ty)}
    (unfinished : ¬ Branch.Finished (D := D) b) (moved : Move D Q supply w (plug sfx b) w' bs') :
    ∃ bs, Move D Q supply w b w' bs ∧ bs' = bs.map (plug sfx) := by
  obtain ⟨K, f, fs, ps⟩ := b
  cases f with
  | refused v T => exact (refused_no_move moved).elim
  | eval c => exact move_unplug (f := .eval c) (sfx := sfx) (fun _ h => by cases h) moved
  | value u => exact move_unplug (f := .value u) (sfx := sfx) (fun _ _ empty => unfinished ⟨empty, u, rfl⟩) moved

/-- **A prediction system up to a hand-off.** Like a prediction system, except that a finished
alternative contributes nothing itself: plugged into the continuation `sfx`, it stands at a position of
the continuation's system `cont`, with the same prediction and a rank at most `B`. -/
structure HandoffSystem (cont : PredictionSystem D Q supply obs) (sfx : List (Frame mkeys [] () D.Ty))
    (B : ℕ) where
  Pos : Branch mkeys [] () D.Ty → M → ℕ → Prop
  live : ∀ {b p r}, Pos b p r → Solvable b.store
  move : ∀ {b p r w w' bs}, Pos b p r → Move D Q supply w b w' bs →
    ∃ L dead P R, bs = L + dead ∧ Futures Pos L P R ∧ obs.world w' + P = obs.world w + p ∧
      (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {b p r}, Pos b p r → ¬ Branch.Finished (D := D) b → ∀ w,
    ∃ w' bs, Move D Q supply w b w' bs
  handoff : ∀ {b p r}, Pos b p r → Branch.Finished (D := D) b → ∃ rc ≤ B, cont.Pos (plug sfx b) p rc

/-- The positions of the composite: an unfinished alternative of the computation plugged into the
continuation, ranked above every rank of the continuation, or a position of the continuation of rank
at most `B`. -/
def HandoffSystem.CompositePos {cont : PredictionSystem D Q supply obs} {sfx : List (Frame mkeys [] () D.Ty)}
    {B : ℕ} (h : HandoffSystem cont sfx B) (b : Branch mkeys [] () D.Ty) (p : M) (r : ℕ) : Prop :=
  (∃ b₀ r₀, b = plug sfx b₀ ∧ h.Pos b₀ p r₀ ∧ ¬ Branch.Finished (D := D) b₀ ∧ r = r₀ + 1 + B) ∨
    (cont.Pos b p r ∧ r ≤ B)

/-- **Composition of prediction systems**: a system for a computation that hands its finished
alternatives to a system for its continuation gives a prediction system for the computation plugged
into the continuation. -/
def HandoffSystem.compose {cont : PredictionSystem D Q supply obs} {sfx : List (Frame mkeys [] () D.Ty)}
    {B : ℕ} (h : HandoffSystem cont sfx B) : PredictionSystem D Q supply obs where
  Pos := h.CompositePos
  live := by
    rintro b p r (⟨b₀, r₀, rfl, pos, -, -⟩ | ⟨pos, -⟩)
    · rw [plug_store]
      exact h.live pos
    · exact cont.live pos
  move := by
    rintro b p r w w' bs (⟨b₀, r₀, rfl, pos, unfinished, rfl⟩ | ⟨pos, bounded⟩) moved
    · obtain ⟨bs₀, inner, rfl⟩ := move_of_plug unfinished moved
      obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := h.move pos inner
      obtain ⟨R', futures', ranks'⟩ := futures.transport (Pos' := h.CompositePos) (g := plug sfx)
        (bound := r₀ + 1 + B) fun {b' p' s} pos' member => by
          by_cases finished : Branch.Finished (D := D) b'
          · obtain ⟨rc, le, posc⟩ := h.handoff pos' finished
            exact ⟨rc, .inr ⟨posc, le⟩, by omega⟩
          · have lower := ranks s member
            exact ⟨s + 1 + B, .inl ⟨b', s, rfl, pos', finished, rfl⟩, by omega⟩
      refine ⟨L.map (plug sfx), dead.map (plug sfx), P, R', Multiset.map_add _ _ _, futures', count,
        ranks', ?_⟩
      intro d member
      obtain ⟨d₀, member₀, rfl⟩ := Multiset.mem_map.mp member
      rw [plug_store]
      exact deadAll d₀ member₀
    · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := cont.move pos moved
      obtain ⟨R', futures', ranks'⟩ := futures.transport (Pos' := h.CompositePos) (g := id) (bound := r)
        fun {b' p' s} pos' member => by
          have lower := ranks s member
          exact ⟨s, .inr ⟨pos', by omega⟩, lower⟩
      rw [Multiset.map_id] at futures'
      exact ⟨L, dead, P, R', rfl, futures', count, ranks', deadAll⟩
  progress := by
    rintro b p r (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) unfinishedB w
    · obtain ⟨w', bs, moved⟩ := h.progress pos unfinished w
      exact ⟨w', _, move_plug sfx moved⟩
    · exact cont.progress pos unfinishedB w
  answer := by
    rintro b p r (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) finished
    · exact absurd finished (plug_unfinished unfinished)
    · exact cont.answer pos finished

/-- **Exact observation of a composite**: an alternative of the computation at a position predicting
`p`, plugged into the continuation, with any observation `m` already made, observes exactly
`obs.world w + p` on every quiescent run. -/
theorem HandoffSystem.outcomes_plug {cont : PredictionSystem D Q supply obs}
    {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ} (h : HandoffSystem cont sfx B) {b : Branch mkeys [] () D.Ty}
    {p : M} {r : ℕ} (pos : h.Pos b p r) (w : World mkeys [] ()) :
    Observed D Q supply obs ⟨w, {plug sfx b}⟩ = {obs.world w + p} := by
  apply h.compose.outcomes
  by_cases finished : Branch.Finished (D := D) b
  · obtain ⟨rc, le, posc⟩ := h.handoff pos finished
    exact ⟨{rc}, {plug sfx b}, 0, p, (add_zero _).symm,
      Futures.single (Pos := h.compose.Pos) (.inr ⟨posc, le⟩), rfl, by simp⟩
  · exact ⟨{r + 1 + B}, {plug sfx b}, 0, p, (add_zero _).symm,
      Futures.single (Pos := h.compose.Pos) (.inl ⟨b, r, rfl, pos, finished, rfl⟩), rfl, by simp⟩

/-! ## Open hand-offs: continuations that are themselves open -/

/-- **An open hand-off system**: a hand-off system whose finished alternatives, plugged into the
continuation `sfx`, stand at positions of any target, not necessarily of a prediction system. -/
structure OpenHandoff (target : Branch mkeys [] () D.Ty → M → ℕ → Prop) (sfx : List (Frame mkeys [] () D.Ty))
    (B : ℕ) where
  Pos : Branch mkeys [] () D.Ty → M → ℕ → Prop
  live : ∀ {b p r}, Pos b p r → Solvable b.store
  move : ∀ {b p r w w' bs}, Pos b p r → Move D Q supply w b w' bs →
    ∃ L dead P R, bs = L + dead ∧ Futures Pos L P R ∧ obs.world w' + P = obs.world w + p ∧
      (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {b p r}, Pos b p r → ¬ Branch.Finished (D := D) b → ∀ w,
    ∃ w' bs, Move D Q supply w b w' bs
  handoff : ∀ {b p r}, Pos b p r → Branch.Finished (D := D) b → ∃ rc ≤ B, target (plug sfx b) p rc

/-- An open hand-off into the positions of a prediction system is a hand-off system. -/
def OpenHandoff.close {cont : PredictionSystem D Q supply obs} {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ}
    (h : OpenHandoff (Q := Q) (supply := supply) (obs := obs) cont.Pos sfx B) : HandoffSystem cont sfx B :=
  ⟨h.Pos, h.live, h.move, h.progress, h.handoff⟩

/-- **Sequential composition of open hand-offs**: a computation handing off into the positions of a
second open hand-off, below `sfx₁`, composes with it into an open hand-off to the second's target. -/
def OpenHandoff.then {target : Branch mkeys [] () D.Ty → M → ℕ → Prop} {sfx₁ sfx₂ : List (Frame mkeys [] () D.Ty)}
    {B₁ B₂ : ℕ} (second : OpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx₂ B₂)
    (first : OpenHandoff (Q := Q) (supply := supply) (obs := obs) second.Pos sfx₁ B₁) :
    OpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx₂ B₂ where
  Pos b p r := (∃ b₀ r₀, b = plug sfx₁ b₀ ∧ first.Pos b₀ p r₀ ∧ ¬ Branch.Finished (D := D) b₀ ∧ r = r₀ + 1 + B₁) ∨
    (second.Pos b p r ∧ r ≤ B₁)
  live := by
    rintro b p r (⟨b₀, r₀, rfl, pos, -, -⟩ | ⟨pos, -⟩)
    · rw [plug_store]
      exact first.live pos
    · exact second.live pos
  move := by
    rintro b p r w w' bs (⟨b₀, r₀, rfl, pos, unfinished, rfl⟩ | ⟨pos, bounded⟩) moved
    · obtain ⟨bs₀, inner, rfl⟩ := move_of_plug unfinished moved
      obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := first.move pos inner
      obtain ⟨R', futures', ranks'⟩ := futures.transport
        (Pos' := fun b p r => (∃ b₀ r₀, b = plug sfx₁ b₀ ∧ first.Pos b₀ p r₀ ∧ ¬ Branch.Finished (D := D) b₀ ∧
          r = r₀ + 1 + B₁) ∨ (second.Pos b p r ∧ r ≤ B₁))
        (g := plug sfx₁) (bound := r₀ + 1 + B₁) fun {b' p' s} pos' member => by
          by_cases finished : Branch.Finished (D := D) b'
          · obtain ⟨rc, le, posc⟩ := first.handoff pos' finished
            exact ⟨rc, .inr ⟨posc, le⟩, by omega⟩
          · have lower := ranks s member
            exact ⟨s + 1 + B₁, .inl ⟨b', s, rfl, pos', finished, rfl⟩, by omega⟩
      refine ⟨L.map (plug sfx₁), dead.map (plug sfx₁), P, R', Multiset.map_add _ _ _, futures', count, ranks', ?_⟩
      intro d member
      obtain ⟨d₀, member₀, rfl⟩ := Multiset.mem_map.mp member
      rw [plug_store]
      exact deadAll d₀ member₀
    · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := second.move pos moved
      obtain ⟨R', futures', ranks'⟩ := futures.transport
        (Pos' := fun b p r => (∃ b₀ r₀, b = plug sfx₁ b₀ ∧ first.Pos b₀ p r₀ ∧ ¬ Branch.Finished (D := D) b₀ ∧
          r = r₀ + 1 + B₁) ∨ (second.Pos b p r ∧ r ≤ B₁))
        (g := id) (bound := r) fun {b' p' s} pos' member => by
          have lower := ranks s member
          exact ⟨s, .inr ⟨pos', by omega⟩, lower⟩
      rw [Multiset.map_id] at futures'
      exact ⟨L, dead, P, R', rfl, futures', count, ranks', deadAll⟩
  progress := by
    rintro b p r (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) unfinishedB w
    · obtain ⟨w', bs, moved⟩ := first.progress pos unfinished w
      exact ⟨w', _, move_plug sfx₁ moved⟩
    · exact second.progress pos unfinishedB w
  handoff := by
    rintro b p r (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) finished
    · exact absurd finished (plug_unfinished unfinished)
    · exact second.handoff pos finished

/-- **Extending a family of open hand-offs by entry positions** whose moves lead to entry positions or
into the family, with smaller ranks. Entry positions are unfinished. -/
def OpenHandoff.extend {target : Branch mkeys [] () D.Ty → M → ℕ → Prop} {sfx : List (Frame mkeys [] () D.Ty)}
    {B : ℕ} {ι : Type} (sys : ι → OpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx B)
    (E : Branch mkeys [] () D.Ty → M → ℕ → Prop) (live : ∀ {b p r}, E b p r → Solvable b.store)
    (move : ∀ {b p r w w' bs}, E b p r → Move D Q supply w b w' bs →
      ∃ L dead P R, bs = L + dead ∧ Futures (fun b p r => E b p r ∨ ∃ i, (sys i).Pos b p r) L P R ∧
        obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store)
    (progress : ∀ {b p r}, E b p r → ∀ w, ∃ w' bs, Move D Q supply w b w' bs)
    (unfinished : ∀ {b p r}, E b p r → ¬ Branch.Finished (D := D) b) :
    OpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx B where
  Pos b p r := E b p r ∨ ∃ i, (sys i).Pos b p r
  live := by
    rintro b p r (pos | ⟨i, pos⟩)
    · exact live pos
    · exact (sys i).live pos
  move := by
    rintro b p r w w' bs (pos | ⟨i, pos⟩) moved
    · exact move pos moved
    · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := (sys i).move pos moved
      obtain ⟨R', futures', ranks'⟩ :=
        futures.transport (Pos' := fun b p r => E b p r ∨ ∃ i, (sys i).Pos b p r) (g := id) (bound := r)
          fun {b' p' s} pos' member => ⟨s, .inr ⟨i, pos'⟩, ranks s member⟩
      rw [Multiset.map_id] at futures'
      exact ⟨L, dead, P, R', rfl, futures', count, ranks', deadAll⟩
  progress := by
    rintro b p r (pos | ⟨i, pos⟩) unfinishedB w
    · exact progress pos w
    · exact (sys i).progress pos unfinishedB w
  handoff := by
    rintro b p r (pos | ⟨i, pos⟩) finished
    · exact absurd finished (unfinished pos)
    · exact (sys i).handoff pos finished

end Composition

/-! ## Scoped prediction systems: positions that may assume a fresh scope counter -/

section Scoped

variable {M : Type} [AddCommMonoid M] {obs : Observation D M}

/-- **Moves never lower the scope counter.** -/
theorem move_scope_mono {w w' : World mkeys [] ()} {b : Branch mkeys [] () D.Ty}
    {bs : Multiset (Branch mkeys [] () D.Ty)} (moved : Move D Q supply w b w' bs) : w.scope ≤ w'.scope := by
  cases moved <;> simp [World.fresh]

theorem Futures.mono {Pos Pos' : Branch mkeys [] () D.Ty → M → ℕ → Prop}
    (weaker : ∀ {b p r}, Pos b p r → Pos' b p r) {L : Multiset (Branch mkeys [] () D.Ty)} {P : M} {R : Multiset ℕ}
    (futures : Futures Pos L P R) : Futures Pos' L P R := by
  induction futures with
  | zero => exact Futures.zero
  | cons pos _ ih => exact Futures.cons (weaker pos) ih

/-- **A scoped prediction system**: every position carries a floor, and its moves need only be handled
in worlds whose scope counter has reached the floor. Every move keeps or raises the counter
(`move_scope_mono`), so the floors of the alternatives that do not move stay reached. -/
structure ScopedSystem (D : Discipline MSig [] ()) (Q : Program mkeys [] () D.Ty) (supply : ℕ → MClosed)
    {M : Type} [AddCommMonoid M] (obs : Observation D M) where
  Pos : Branch mkeys [] () D.Ty → M → ℕ → ℕ → Prop
  live : ∀ {b p r f}, Pos b p r f → Solvable b.store
  move : ∀ {b p r f w w' bs}, Pos b p r f → f ≤ w.scope → Move D Q supply w b w' bs →
    ∃ L dead P R, bs = L + dead ∧ Futures (fun b p r => ∃ f', f' ≤ w'.scope ∧ Pos b p r f') L P R ∧
      obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {b p r f}, Pos b p r f → ¬ Branch.Finished (D := D) b → ∀ w, f ≤ w.scope →
    ∃ w' bs, Move D Q supply w b w' bs
  answer : ∀ {b p r f}, Pos b p r f → Branch.Finished (D := D) b → p = obs.finished b

/-- The positions whose floor the scope counter `s` has reached. -/
def ScopedSystem.Reached (sys : ScopedSystem D Q supply obs) (s : ℕ) (b : Branch mkeys [] () D.Ty) (p : M)
    (r : ℕ) : Prop :=
  ∃ f, f ≤ s ∧ sys.Pos b p r f

def ScopedSystem.At (sys : ScopedSystem D Q supply obs) (G : M) (R : Multiset ℕ) (C : Config mkeys [] () D.Ty) :
    Prop :=
  ∃ L dead P, C.branches = L + dead ∧ Futures (sys.Reached C.world.scope) L P R ∧ obs.world C.world + P = G ∧
    ∀ d ∈ dead, ¬ Solvable d.store

def ScopedSystem.Predicts (sys : ScopedSystem D Q supply obs) (G : M) (C : Config mkeys [] () D.Ty) : Prop :=
  ∃ R, sys.At G R C

theorem ScopedSystem.At.step {sys : ScopedSystem D Q supply obs} {G R} {C C' : Config mkeys [] () D.Ty}
    (here : sys.At G R C) (step : Step D Q supply C C') : ∃ R', sys.At G R' C' ∧ Relation.CutExpand (· < ·) R' R := by
  obtain ⟨L, dead, P, hC, futures, count, deadAll⟩ := here
  obtain ⟨w, w', b, rest, bs, rfl, rfl, live, moved⟩ := step_live_cases step
  change b ::ₘ rest = L + dead at hC
  have member : b ∈ L + dead := hC ▸ Multiset.mem_cons_self b rest
  have inL : b ∈ L := by
    rcases Multiset.mem_add.mp member with h | h
    · exact h
    · exact absurd live (deadAll b h)
  obtain ⟨p, Prest, rb, Rrest, ⟨f, reached, pos⟩, restFutures, rfl, rfl⟩ := futures.extract inL
  obtain ⟨liveBs, deadBs, Pb, Rb, rfl, liveFutures, conserved, smaller, deadBsAll⟩ := sys.move pos reached moved
  have raised := move_scope_mono moved
  have restFutures' : Futures (sys.Reached w'.scope) (L.erase b) Prest Rrest :=
    restFutures.mono fun ⟨f', le, pos'⟩ => ⟨f', le.trans raised, pos'⟩
  have restEq : rest = L.erase b + dead := by
    have := congrArg (fun M => M.erase b) hC
    simp only [Multiset.erase_cons_head] at this
    rw [this, Multiset.erase_add_left_pos _ inL]
  refine ⟨Rb + Rrest, ⟨liveBs + L.erase b, deadBs + dead, Pb + Prest, ?_, liveFutures.add restFutures', ?_, ?_⟩,
    Rb, rb, smaller, ?_⟩
  · show liveBs + deadBs + rest = _
    rw [restEq]
    abel
  · change obs.world w' + (Pb + Prest) = G
    change obs.world w + (p + Prest) = G at count
    rw [← count, ← add_assoc, conserved, add_assoc]
  · intro d member
    rcases Multiset.mem_add.mp member with h | h
    · exact deadBsAll d h
    · exact deadAll d h
  · rw [← Multiset.singleton_add]
    abel

theorem ScopedSystem.Predicts.runs {sys : ScopedSystem D Q supply obs} {G} {C C' : Config mkeys [] () D.Ty}
    (inv : sys.Predicts G C) (run : Runs D Q supply C C') : sys.Predicts G C' := by
  induction run with
  | refl => exact inv
  | tail _ step ih =>
      obtain ⟨R, here⟩ := ih
      obtain ⟨R', there, -⟩ := here.step step
      exact ⟨R', there⟩

/-- **Every run from a predicted configuration is finite.** -/
theorem ScopedSystem.acc (sys : ScopedSystem D Q supply obs) {G} (R : Multiset ℕ) {C : Config mkeys [] () D.Ty}
    (here : sys.At G R C) : Acc (fun C' C => Step D Q supply C C') C := by
  induction R using rank_wf.induction generalizing C with
  | h R ih =>
      refine Acc.intro C fun C' step => ?_
      obtain ⟨R', there, smaller⟩ := here.step step
      exact ih R' smaller there

/-- **Some run is quiescent.** -/
theorem ScopedSystem.terminates (sys : ScopedSystem D Q supply obs) {G} (R : Multiset ℕ)
    {C : Config mkeys [] () D.Ty} (here : sys.At G R C) :
    ∃ C', Runs D Q supply C C' ∧ Config.Quiescent (D := D) Q supply C' := by
  induction R using rank_wf.induction generalizing C with
  | h R ih =>
      by_cases quiet : Config.Quiescent (D := D) Q supply C
      · exact ⟨C, .refl, quiet⟩
      · have moving : ∃ b ∈ C.branches, Solvable b.store ∧ ∃ w' bs, Move D Q supply C.world b w' bs := by
          by_contra none
          apply quiet
          intro b member live w' bs moved
          exact none ⟨b, member, live, w', bs, moved⟩
        obtain ⟨b, member, live, w', bs, moved⟩ := moving
        obtain ⟨rest, split⟩ := Multiset.exists_cons_of_mem member
        have step : Step D Q supply C ⟨w', bs + rest⟩ := Step.of_eq (w := C.world) split rfl live moved
        obtain ⟨R', there, smaller⟩ := here.step step
        obtain ⟨C', run, quiescent⟩ := ih R' smaller there
        exact ⟨C', .head step run, quiescent⟩

theorem ScopedSystem.futures_read (sys : ScopedSystem D Q supply obs) {s : ℕ}
    {L : Multiset (Branch mkeys [] () D.Ty)} {P R} (futures : Futures (sys.Reached s) L P R)
    (finished : ∀ b ∈ L, Branch.Finished (D := D) b) : (L.map obs.part).sum = P := by
  induction futures with
  | zero => simp
  | @cons b L p P r R pos rest ih =>
      obtain ⟨f, -, pos⟩ := pos
      have fin := finished b (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.sum_cons, obs.part_finished fin (sys.live pos), ← sys.answer pos fin,
        ih fun c member => finished c (Multiset.mem_cons_of_mem member)]

/-- **A quiescent configuration observes its prediction.** -/
theorem ScopedSystem.Predicts.observed {sys : ScopedSystem D Q supply obs} {G} {C : Config mkeys [] () D.Ty}
    (inv : sys.Predicts G C) (quiescent : Config.Quiescent (D := D) Q supply C) : obs.read C = G := by
  obtain ⟨w, B⟩ := C
  obtain ⟨R, L, dead, P, hC, futures, count, deadAll⟩ := inv
  change B = L + dead at hC
  subst hC
  have finished : ∀ b ∈ L, Branch.Finished (D := D) b := by
    intro b member
    by_contra unfinished
    obtain ⟨p, P', r, R', ⟨f, reached, pos⟩, _, _, _⟩ := futures.extract member
    obtain ⟨w', bs, moved⟩ := sys.progress pos unfinished w reached
    exact quiescent b (Multiset.mem_add.mpr (.inl member)) (sys.live pos) w' bs moved
  have deadZero : (dead.map obs.part).sum = 0 := by
    rw [Multiset.map_congr rfl fun d member => obs.part_dead (deadAll d member)]
    simp
  change obs.world w + ((L + dead).map obs.part).sum = G
  rw [Multiset.map_add, Multiset.sum_add, sys.futures_read futures finished, deadZero, add_zero]
  exact count

/-- **Exact observation**, for scoped systems. -/
theorem ScopedSystem.outcomes (sys : ScopedSystem D Q supply obs) {G} {C : Config mkeys [] () D.Ty}
    (inv : sys.Predicts G C) : Observed D Q supply obs C = {G} := by
  ext m
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨C', run, quiescent, rfl⟩
    exact (inv.runs run).observed quiescent
  · rintro rfl
    obtain ⟨R, here⟩ := id inv
    obtain ⟨C', run, quiescent⟩ := sys.terminates R here
    exact ⟨C', run, quiescent, (inv.runs run).observed quiescent⟩

/-- **Every prediction system is a scoped one**, with every floor zero. -/
def PredictionSystem.toScoped (sys : PredictionSystem D Q supply obs) : ScopedSystem D Q supply obs where
  Pos b p r f := sys.Pos b p r ∧ f = 0
  live := fun ⟨pos, _⟩ => sys.live pos
  move := by
    rintro b p r f w w' bs ⟨pos, rfl⟩ - moved
    obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := sys.move pos moved
    exact ⟨L, dead, P, R, rfl, futures.mono fun pos' => ⟨0, Nat.zero_le _, pos', rfl⟩, count, ranks, deadAll⟩
  progress := fun ⟨pos, _⟩ unfinished w _ => sys.progress pos unfinished w
  answer := fun ⟨pos, _⟩ finished => sys.answer pos finished

/-- **A scoped system whose floors are all zero is a prediction system**: the lifting `toScoped` is
reversible. -/
def ScopedSystem.toPlain (sys : ScopedSystem D Q supply obs) (zero : ∀ {b p r f}, sys.Pos b p r f → f = 0) :
    PredictionSystem D Q supply obs where
  Pos b p r := sys.Pos b p r 0
  live := sys.live
  move := by
    intro b p r w w' bs pos moved
    obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := sys.move pos (Nat.zero_le _) moved
    refine ⟨L, dead, P, R, rfl, futures.mono ?_, count, ranks, deadAll⟩
    rintro b' p' r' ⟨f', -, pos'⟩
    rw [← zero pos']
    exact pos'
  progress := fun pos unfinished w => sys.progress pos unfinished w (Nat.zero_le _)
  answer := sys.answer

theorem PredictionSystem.toScoped_toPlain (sys : PredictionSystem D Q supply obs) {b : Branch mkeys [] () D.Ty} {p : M}
    {r : ℕ} : (sys.toScoped.toPlain fun pos => pos.2).Pos b p r ↔ sys.Pos b p r :=
  ⟨fun pos => pos.1, fun pos => ⟨pos, rfl⟩⟩

end Scoped

/-! ## Scoped hand-offs and their composition -/

section ScopedComposition

variable {M : Type} [AddCommMonoid M] {obs : Observation D M}

/-- **A scoped hand-off system**: positions with floors, whose finished alternatives, plugged into the
continuation `sfx`, stand at positions of the scoped continuation `cont` whose floor is at most their
own, with the same prediction and a rank at most `B`. -/
structure ScopedHandoff (cont : ScopedSystem D Q supply obs) (sfx : List (Frame mkeys [] () D.Ty)) (B : ℕ) where
  Pos : Branch mkeys [] () D.Ty → M → ℕ → ℕ → Prop
  live : ∀ {b p r f}, Pos b p r f → Solvable b.store
  move : ∀ {b p r f w w' bs}, Pos b p r f → f ≤ w.scope → Move D Q supply w b w' bs →
    ∃ L dead P R, bs = L + dead ∧ Futures (fun b p r => ∃ f', f' ≤ w'.scope ∧ Pos b p r f') L P R ∧
      obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {b p r f}, Pos b p r f → ¬ Branch.Finished (D := D) b → ∀ w, f ≤ w.scope →
    ∃ w' bs, Move D Q supply w b w' bs
  handoff : ∀ {b p r f}, Pos b p r f → Branch.Finished (D := D) b →
    ∃ rc ≤ B, ∃ fc ≤ f, cont.Pos (plug sfx b) p rc fc

/-- The positions of the scoped composite. -/
def ScopedHandoff.CompositePos {cont : ScopedSystem D Q supply obs} {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ}
    (h : ScopedHandoff cont sfx B) (b : Branch mkeys [] () D.Ty) (p : M) (r f : ℕ) : Prop :=
  (∃ b₀ r₀, b = plug sfx b₀ ∧ h.Pos b₀ p r₀ f ∧ ¬ Branch.Finished (D := D) b₀ ∧ r = r₀ + 1 + B) ∨
    (cont.Pos b p r f ∧ r ≤ B)

/-- **Composition of scoped systems**: a scoped hand-off composes with its scoped continuation. -/
def ScopedHandoff.compose {cont : ScopedSystem D Q supply obs} {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ}
    (h : ScopedHandoff cont sfx B) : ScopedSystem D Q supply obs where
  Pos := h.CompositePos
  live := by
    rintro b p r f (⟨b₀, r₀, rfl, pos, -, -⟩ | ⟨pos, -⟩)
    · rw [plug_store]
      exact h.live pos
    · exact cont.live pos
  move := by
    rintro b p r f w w' bs (⟨b₀, r₀, rfl, pos, unfinished, rfl⟩ | ⟨pos, bounded⟩) reached moved
    · obtain ⟨bs₀, inner, rfl⟩ := move_of_plug unfinished moved
      obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := h.move pos reached inner
      obtain ⟨R', futures', ranks'⟩ := futures.transport
        (Pos' := fun b p r => ∃ f', f' ≤ w'.scope ∧ h.CompositePos b p r f') (g := plug sfx)
        (bound := r₀ + 1 + B) fun {b' p' s} ⟨f', le, pos'⟩ member => by
          by_cases finished : Branch.Finished (D := D) b'
          · obtain ⟨rc, leB, fc, leF, posc⟩ := h.handoff pos' finished
            exact ⟨rc, ⟨fc, leF.trans le, .inr ⟨posc, leB⟩⟩, by omega⟩
          · have lower := ranks s member
            exact ⟨s + 1 + B, ⟨f', le, .inl ⟨b', s, rfl, pos', finished, rfl⟩⟩, by omega⟩
      refine ⟨L.map (plug sfx), dead.map (plug sfx), P, R', Multiset.map_add _ _ _, futures', count, ranks', ?_⟩
      intro d member
      obtain ⟨d₀, member₀, rfl⟩ := Multiset.mem_map.mp member
      rw [plug_store]
      exact deadAll d₀ member₀
    · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := cont.move pos reached moved
      obtain ⟨R', futures', ranks'⟩ := futures.transport
        (Pos' := fun b p r => ∃ f', f' ≤ w'.scope ∧ h.CompositePos b p r f') (g := id) (bound := r)
        fun {b' p' s} ⟨f', le, pos'⟩ member => by
          have lower := ranks s member
          exact ⟨s, ⟨f', le, .inr ⟨pos', by omega⟩⟩, lower⟩
      rw [Multiset.map_id] at futures'
      exact ⟨L, dead, P, R', rfl, futures', count, ranks', deadAll⟩
  progress := by
    rintro b p r f (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) unfinishedB w reached
    · obtain ⟨w', bs, moved⟩ := h.progress pos unfinished w reached
      exact ⟨w', _, move_plug sfx moved⟩
    · exact cont.progress pos unfinishedB w reached
  answer := by
    rintro b p r f (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) finished
    · exact absurd finished (plug_unfinished unfinished)
    · exact cont.answer pos finished

/-- **Extending a family of scoped systems by entry positions** whose moves lead to entry positions or
into the family. -/
def ScopedSystem.extend {ι : Type} (sys : ι → ScopedSystem D Q supply obs)
    (E : Branch mkeys [] () D.Ty → M → ℕ → ℕ → Prop) (live : ∀ {b p r f}, E b p r f → Solvable b.store)
    (move : ∀ {b p r f w w' bs}, E b p r f → f ≤ w.scope → Move D Q supply w b w' bs →
      ∃ L dead P R, bs = L + dead ∧
        Futures (fun b p r => ∃ f', f' ≤ w'.scope ∧ (E b p r f' ∨ ∃ i, (sys i).Pos b p r f')) L P R ∧
        obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store)
    (progress : ∀ {b p r f}, E b p r f → ¬ Branch.Finished (D := D) b → ∀ w, f ≤ w.scope →
      ∃ w' bs, Move D Q supply w b w' bs)
    (answer : ∀ {b p r f}, E b p r f → Branch.Finished (D := D) b → p = obs.finished b) :
    ScopedSystem D Q supply obs where
  Pos b p r f := E b p r f ∨ ∃ i, (sys i).Pos b p r f
  live := by
    rintro b p r f (pos | ⟨i, pos⟩)
    · exact live pos
    · exact (sys i).live pos
  move := by
    rintro b p r f w w' bs (pos | ⟨i, pos⟩) reached moved
    · exact move pos reached moved
    · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := (sys i).move pos reached moved
      refine ⟨L, dead, P, R, rfl, futures.mono ?_, count, ranks, deadAll⟩
      rintro b' p' r' ⟨f', le, pos'⟩
      exact ⟨f', le, .inr ⟨i, pos'⟩⟩
  progress := by
    rintro b p r f (pos | ⟨i, pos⟩) unfinished w reached
    · exact progress pos unfinished w reached
    · exact (sys i).progress pos unfinished w reached
  answer := by
    rintro b p r f (pos | ⟨i, pos⟩) finished
    · exact answer pos finished
    · exact (sys i).answer pos finished

/-- **A scoped open hand-off**: a scoped hand-off whose finished alternatives, plugged into `sfx`, stand
at positions of any scoped target whose floor is at most their own, not necessarily of a scoped system. -/
structure ScopedOpenHandoff (target : Branch mkeys [] () D.Ty → M → ℕ → ℕ → Prop)
    (sfx : List (Frame mkeys [] () D.Ty)) (B : ℕ) where
  Pos : Branch mkeys [] () D.Ty → M → ℕ → ℕ → Prop
  live : ∀ {b p r f}, Pos b p r f → Solvable b.store
  move : ∀ {b p r f w w' bs}, Pos b p r f → f ≤ w.scope → Move D Q supply w b w' bs →
    ∃ L dead P R, bs = L + dead ∧ Futures (fun b p r => ∃ f', f' ≤ w'.scope ∧ Pos b p r f') L P R ∧
      obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {b p r f}, Pos b p r f → ¬ Branch.Finished (D := D) b → ∀ w, f ≤ w.scope →
    ∃ w' bs, Move D Q supply w b w' bs
  handoff : ∀ {b p r f}, Pos b p r f → Branch.Finished (D := D) b →
    ∃ rc ≤ B, ∃ fc ≤ f, target (plug sfx b) p rc fc

/-- A scoped open hand-off into the positions of a scoped system is a scoped hand-off. -/
def ScopedOpenHandoff.close {cont : ScopedSystem D Q supply obs} {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ}
    (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := obs) cont.Pos sfx B) : ScopedHandoff cont sfx B :=
  ⟨h.Pos, h.live, h.move, h.progress, h.handoff⟩

/-- **Sequential composition of scoped open hand-offs**: a computation handing off into the positions of a
second scoped open hand-off, below `sfx₁`, composes with it into one to the second's target. -/
def ScopedOpenHandoff.then {target : Branch mkeys [] () D.Ty → M → ℕ → ℕ → Prop}
    {sfx₁ sfx₂ : List (Frame mkeys [] () D.Ty)} {B₁ B₂ : ℕ}
    (second : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx₂ B₂)
    (first : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := obs) second.Pos sfx₁ B₁) :
    ScopedOpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx₂ B₂ where
  Pos b p r f := (∃ b₀ r₀, b = plug sfx₁ b₀ ∧ first.Pos b₀ p r₀ f ∧ ¬ Branch.Finished (D := D) b₀ ∧
    r = r₀ + 1 + B₁) ∨ (second.Pos b p r f ∧ r ≤ B₁)
  live := by
    rintro b p r f (⟨b₀, r₀, rfl, pos, -, -⟩ | ⟨pos, -⟩)
    · rw [plug_store]
      exact first.live pos
    · exact second.live pos
  move := by
    rintro b p r f w w' bs (⟨b₀, r₀, rfl, pos, unfinished, rfl⟩ | ⟨pos, bounded⟩) reached moved
    · obtain ⟨bs₀, inner, rfl⟩ := move_of_plug unfinished moved
      obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := first.move pos reached inner
      obtain ⟨R', futures', ranks'⟩ := futures.transport
        (Pos' := fun b p r => ∃ f', f' ≤ w'.scope ∧ ((∃ b₀ r₀, b = plug sfx₁ b₀ ∧ first.Pos b₀ p r₀ f' ∧
          ¬ Branch.Finished (D := D) b₀ ∧ r = r₀ + 1 + B₁) ∨ (second.Pos b p r f' ∧ r ≤ B₁)))
        (g := plug sfx₁) (bound := r₀ + 1 + B₁) fun {b' p' s} ⟨f', le, pos'⟩ member => by
          by_cases finished : Branch.Finished (D := D) b'
          · obtain ⟨rc, leB, fc, leF, posc⟩ := first.handoff pos' finished
            exact ⟨rc, ⟨fc, leF.trans le, .inr ⟨posc, leB⟩⟩, by omega⟩
          · have lower := ranks s member
            exact ⟨s + 1 + B₁, ⟨f', le, .inl ⟨b', s, rfl, pos', finished, rfl⟩⟩, by omega⟩
      refine ⟨L.map (plug sfx₁), dead.map (plug sfx₁), P, R', Multiset.map_add _ _ _, futures', count, ranks', ?_⟩
      intro d member
      obtain ⟨d₀, member₀, rfl⟩ := Multiset.mem_map.mp member
      rw [plug_store]
      exact deadAll d₀ member₀
    · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := second.move pos reached moved
      obtain ⟨R', futures', ranks'⟩ := futures.transport
        (Pos' := fun b p r => ∃ f', f' ≤ w'.scope ∧ ((∃ b₀ r₀, b = plug sfx₁ b₀ ∧ first.Pos b₀ p r₀ f' ∧
          ¬ Branch.Finished (D := D) b₀ ∧ r = r₀ + 1 + B₁) ∨ (second.Pos b p r f' ∧ r ≤ B₁)))
        (g := id) (bound := r) fun {b' p' s} ⟨f', le, pos'⟩ member => by
          have lower := ranks s member
          exact ⟨s, ⟨f', le, .inr ⟨pos', by omega⟩⟩, lower⟩
      rw [Multiset.map_id] at futures'
      exact ⟨L, dead, P, R', rfl, futures', count, ranks', deadAll⟩
  progress := by
    rintro b p r f (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) unfinishedB w reached
    · obtain ⟨w', bs, moved⟩ := first.progress pos unfinished w reached
      exact ⟨w', _, move_plug sfx₁ moved⟩
    · exact second.progress pos unfinishedB w reached
  handoff := by
    rintro b p r f (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) finished
    · exact absurd finished (plug_unfinished unfinished)
    · exact second.handoff pos finished

/-- **Extending a family of scoped open hand-offs by entry positions** whose moves lead to entry positions
or into the family. Entry positions are unfinished. -/
def ScopedOpenHandoff.extend {target : Branch mkeys [] () D.Ty → M → ℕ → ℕ → Prop}
    {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ} {ι : Type}
    (sys : ι → ScopedOpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx B)
    (E : Branch mkeys [] () D.Ty → M → ℕ → ℕ → Prop) (live : ∀ {b p r f}, E b p r f → Solvable b.store)
    (move : ∀ {b p r f w w' bs}, E b p r f → f ≤ w.scope → Move D Q supply w b w' bs →
      ∃ L dead P R, bs = L + dead ∧
        Futures (fun b p r => ∃ f', f' ≤ w'.scope ∧ (E b p r f' ∨ ∃ i, (sys i).Pos b p r f')) L P R ∧
        obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store)
    (progress : ∀ {b p r f}, E b p r f → ∀ w, f ≤ w.scope → ∃ w' bs, Move D Q supply w b w' bs)
    (unfinished : ∀ {b p r f}, E b p r f → ¬ Branch.Finished (D := D) b) :
    ScopedOpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx B where
  Pos b p r f := E b p r f ∨ ∃ i, (sys i).Pos b p r f
  live := by
    rintro b p r f (pos | ⟨i, pos⟩)
    · exact live pos
    · exact (sys i).live pos
  move := by
    rintro b p r f w w' bs (pos | ⟨i, pos⟩) reached moved
    · exact move pos reached moved
    · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := (sys i).move pos reached moved
      refine ⟨L, dead, P, R, rfl, futures.mono ?_, count, ranks, deadAll⟩
      rintro b' p' r' ⟨f', le, pos'⟩
      exact ⟨f', le, .inr ⟨i, pos'⟩⟩
  progress := by
    rintro b p r f (pos | ⟨i, pos⟩) unfinishedB w reached
    · exact progress pos w reached
    · exact (sys i).progress pos unfinishedB w reached
  handoff := by
    rintro b p r f (pos | ⟨i, pos⟩) finished
    · exact absurd finished (unfinished pos)
    · exact (sys i).handoff pos finished

end ScopedComposition

/-- **The answers of a paused alternative, for scoped systems**: a configuration whose live alternative
stands at a position whose floor its world has reached answers exactly the prediction. -/
theorem ScopedSystem.outcomes_paused (sys : ScopedSystem D Q supply (answers (D := D)))
    {b : Branch mkeys [] () D.Ty} {p : Multiset (Set MClosed)} {r f : ℕ} (pos : sys.Pos b p r f)
    (w : World mkeys [] ()) (reached : f ≤ w.scope) {dead : Multiset (Branch mkeys [] () D.Ty)}
    (deadAll : ∀ d ∈ dead, ¬ Solvable d.store) :
    SharedWorld.Outcomes D Q supply ⟨w, b ::ₘ dead⟩ = {p} := by
  have exact := sys.outcomes (G := p) (C := ⟨w, b ::ₘ dead⟩)
    ⟨{r}, {b}, dead, p, (Multiset.singleton_add _ _).symm, Futures.single ⟨f, reached, pos⟩, zero_add p, deadAll⟩
  rw [← exact]
  ext A
  constructor
  · rintro ⟨C', run, quiescent, rfl⟩
    exact ⟨C', run, quiescent, read_answers C'⟩
  · rintro ⟨C', run, quiescent, rfl⟩
    exact ⟨C', run, quiescent, (read_answers C').symm⟩

/-! ## World-indexed prediction systems -/

section WorldSystems

variable {M : Type} [AddCommMonoid M] {obs : Observation D M}

/-- **A world-indexed prediction system**: a position may depend on the world in which the alternative
holding it stands. A move is handled from the world it starts in, and it must keep the positions of the
alternatives beside it, with the same predictions and ranks, in the world it leaves: no move of a
positioned alternative invalidates what the others predict. This is the footprint condition: what one
alternative writes lies outside what the others' predictions read. Scoped systems are the case in which a
position depends on the world only through its scope counter (`ScopedSystem.toWorld`). -/
structure WorldSystem (D : Discipline MSig [] ()) (Q : Program mkeys [] () D.Ty) (supply : ℕ → MClosed)
    {M : Type} [AddCommMonoid M] (obs : Observation D M) where
  Pos : World mkeys [] () → Branch mkeys [] () D.Ty → M → ℕ → Prop
  live : ∀ {w b p r}, Pos w b p r → Solvable b.store
  move : ∀ {w b p r w' bs rest P' R'}, Pos w b p r → Futures (Pos w) rest P' R' → Move D Q supply w b w' bs →
    ∃ L dead P R, bs = L + dead ∧ Futures (Pos w') L P R ∧ Futures (Pos w') rest P' R' ∧
      obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {w b p r}, Pos w b p r → ¬ Branch.Finished (D := D) b → ∃ w' bs, Move D Q supply w b w' bs
  answer : ∀ {w b p r}, Pos w b p r → Branch.Finished (D := D) b → p = obs.finished b

def WorldSystem.At (sys : WorldSystem D Q supply obs) (G : M) (R : Multiset ℕ) (C : Config mkeys [] () D.Ty) :
    Prop :=
  ∃ L dead P, C.branches = L + dead ∧ Futures (sys.Pos C.world) L P R ∧ obs.world C.world + P = G ∧
    ∀ d ∈ dead, ¬ Solvable d.store

def WorldSystem.Predicts (sys : WorldSystem D Q supply obs) (G : M) (C : Config mkeys [] () D.Ty) : Prop :=
  ∃ R, sys.At G R C

theorem WorldSystem.At.step {sys : WorldSystem D Q supply obs} {G R} {C C' : Config mkeys [] () D.Ty}
    (here : sys.At G R C) (step : Step D Q supply C C') : ∃ R', sys.At G R' C' ∧ Relation.CutExpand (· < ·) R' R := by
  obtain ⟨L, dead, P, hC, futures, count, deadAll⟩ := here
  obtain ⟨w, w', b, rest, bs, rfl, rfl, live, moved⟩ := step_live_cases step
  change b ::ₘ rest = L + dead at hC
  have member : b ∈ L + dead := hC ▸ Multiset.mem_cons_self b rest
  have inL : b ∈ L := by
    rcases Multiset.mem_add.mp member with h | h
    · exact h
    · exact absurd live (deadAll b h)
  obtain ⟨p, Prest, rb, Rrest, pos, restFutures, rfl, rfl⟩ := futures.extract inL
  obtain ⟨liveBs, deadBs, Pb, Rb, rfl, liveFutures, restFutures', conserved, smaller, deadBsAll⟩ :=
    sys.move pos restFutures moved
  have restEq : rest = L.erase b + dead := by
    have := congrArg (fun M => M.erase b) hC
    simp only [Multiset.erase_cons_head] at this
    rw [this, Multiset.erase_add_left_pos _ inL]
  refine ⟨Rb + Rrest, ⟨liveBs + L.erase b, deadBs + dead, Pb + Prest, ?_, liveFutures.add restFutures', ?_, ?_⟩,
    Rb, rb, smaller, ?_⟩
  · show liveBs + deadBs + rest = _
    rw [restEq]
    abel
  · change obs.world w' + (Pb + Prest) = G
    change obs.world w + (p + Prest) = G at count
    rw [← count, ← add_assoc, conserved, add_assoc]
  · intro d member
    rcases Multiset.mem_add.mp member with h | h
    · exact deadBsAll d h
    · exact deadAll d h
  · rw [← Multiset.singleton_add]
    abel

theorem WorldSystem.Predicts.runs {sys : WorldSystem D Q supply obs} {G} {C C' : Config mkeys [] () D.Ty}
    (inv : sys.Predicts G C) (run : Runs D Q supply C C') : sys.Predicts G C' := by
  induction run with
  | refl => exact inv
  | tail _ step ih =>
      obtain ⟨R, here⟩ := ih
      obtain ⟨R', there, -⟩ := here.step step
      exact ⟨R', there⟩

/-- **Every run from a configuration predicted by a world-indexed system is finite.** -/
theorem WorldSystem.acc (sys : WorldSystem D Q supply obs) {G} (R : Multiset ℕ) {C : Config mkeys [] () D.Ty}
    (here : sys.At G R C) : Acc (fun C' C => Step D Q supply C C') C := by
  induction R using rank_wf.induction generalizing C with
  | h R ih =>
      refine Acc.intro C fun C' step => ?_
      obtain ⟨R', there, smaller⟩ := here.step step
      exact ih R' smaller there

theorem WorldSystem.terminates (sys : WorldSystem D Q supply obs) {G} (R : Multiset ℕ)
    {C : Config mkeys [] () D.Ty} (here : sys.At G R C) :
    ∃ C', Runs D Q supply C C' ∧ Config.Quiescent (D := D) Q supply C' := by
  induction R using rank_wf.induction generalizing C with
  | h R ih =>
      by_cases quiet : Config.Quiescent (D := D) Q supply C
      · exact ⟨C, .refl, quiet⟩
      · have moving : ∃ b ∈ C.branches, Solvable b.store ∧ ∃ w' bs, Move D Q supply C.world b w' bs := by
          by_contra none
          apply quiet
          intro b member live w' bs moved
          exact none ⟨b, member, live, w', bs, moved⟩
        obtain ⟨b, member, live, w', bs, moved⟩ := moving
        obtain ⟨rest, split⟩ := Multiset.exists_cons_of_mem member
        have step : Step D Q supply C ⟨w', bs + rest⟩ := Step.of_eq (w := C.world) split rfl live moved
        obtain ⟨R', there, smaller⟩ := here.step step
        obtain ⟨C', run, quiescent⟩ := ih R' smaller there
        exact ⟨C', .head step run, quiescent⟩

theorem WorldSystem.futures_read (sys : WorldSystem D Q supply obs) {w : World mkeys [] ()}
    {L : Multiset (Branch mkeys [] () D.Ty)} {P R} (futures : Futures (sys.Pos w) L P R)
    (finished : ∀ b ∈ L, Branch.Finished (D := D) b) : (L.map obs.part).sum = P := by
  induction futures with
  | zero => simp
  | @cons b L p P r R pos rest ih =>
      have fin := finished b (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons, Multiset.sum_cons, obs.part_finished fin (sys.live pos), ← sys.answer pos fin,
        ih fun c member => finished c (Multiset.mem_cons_of_mem member)]

theorem WorldSystem.Predicts.observed {sys : WorldSystem D Q supply obs} {G} {C : Config mkeys [] () D.Ty}
    (inv : sys.Predicts G C) (quiescent : Config.Quiescent (D := D) Q supply C) : obs.read C = G := by
  obtain ⟨w, B⟩ := C
  obtain ⟨R, L, dead, P, hC, futures, count, deadAll⟩ := inv
  change B = L + dead at hC
  subst hC
  have finished : ∀ b ∈ L, Branch.Finished (D := D) b := by
    intro b member
    by_contra unfinished
    obtain ⟨p, P', r, R', pos, _, _, _⟩ := futures.extract member
    obtain ⟨w', bs, moved⟩ := sys.progress pos unfinished
    exact quiescent b (Multiset.mem_add.mpr (.inl member)) (sys.live pos) w' bs moved
  have deadZero : (dead.map obs.part).sum = 0 := by
    rw [Multiset.map_congr rfl fun d member => obs.part_dead (deadAll d member)]
    simp
  change obs.world w + ((L + dead).map obs.part).sum = G
  rw [Multiset.map_add, Multiset.sum_add, sys.futures_read futures finished, deadZero, add_zero]
  exact count

/-- **Exact observation, indexed by the world**: when the alternatives of a configuration stand at
positions of a world-indexed system in its world, predicting `G` in all, every quiescent run observes `G`,
some run is quiescent, and every run is finite. -/
theorem WorldSystem.outcomes (sys : WorldSystem D Q supply obs) {G} {C : Config mkeys [] () D.Ty}
    (inv : sys.Predicts G C) : Observed D Q supply obs C = {G} := by
  ext m
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨C', run, quiescent, rfl⟩
    exact (inv.runs run).observed quiescent
  · rintro rfl
    obtain ⟨R, here⟩ := id inv
    obtain ⟨C', run, quiescent⟩ := sys.terminates R here
    exact ⟨C', run, quiescent, (inv.runs run).observed quiescent⟩

/-- **World-indexed systems from a rely condition**: positions are kept by every change of world that the
relation `rely` allows, and every move of a positioned alternative makes such a change (its guarantee).
Then no move invalidates the positions beside it. -/
def WorldSystem.ofRely (rely : World mkeys [] () → World mkeys [] () → Prop)
    (Pos : World mkeys [] () → Branch mkeys [] () D.Ty → M → ℕ → Prop)
    (live : ∀ {w b p r}, Pos w b p r → Solvable b.store)
    (stable : ∀ {w w' b p r}, rely w w' → Pos w b p r → Pos w' b p r)
    (move : ∀ {w b p r w' bs}, Pos w b p r → Move D Q supply w b w' bs → rely w w' ∧
      ∃ L dead P R, bs = L + dead ∧ Futures (Pos w') L P R ∧
        obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store)
    (progress : ∀ {w b p r}, Pos w b p r → ¬ Branch.Finished (D := D) b → ∃ w' bs, Move D Q supply w b w' bs)
    (answer : ∀ {w b p r}, Pos w b p r → Branch.Finished (D := D) b → p = obs.finished b) :
    WorldSystem D Q supply obs where
  Pos := Pos
  live := live
  move := by
    intro w b p r w' bs rest P' R' pos restFutures moved
    obtain ⟨guarantee, L, dead, P, R, split, futures, conserved, smaller, deadAll⟩ := move pos moved
    exact ⟨L, dead, P, R, split, futures, restFutures.mono fun pos' => stable guarantee pos', conserved, smaller,
      deadAll⟩
  progress := progress
  answer := answer

/-- **Every scoped system is a world-indexed one**: a position is held in a world whose scope counter
has reached its floor. The alternatives that do not move keep their positions because every move keeps or
raises the counter (`move_scope_mono`). -/
def ScopedSystem.toWorld (sys : ScopedSystem D Q supply obs) : WorldSystem D Q supply obs where
  Pos w b p r := sys.Reached w.scope b p r
  live := fun ⟨_, _, pos⟩ => sys.live pos
  move := by
    rintro w b p r w' bs rest P' R' ⟨f, reached, pos⟩ restFutures moved
    obtain ⟨L, dead, P, R, rfl, futures, conserved, smaller, deadAll⟩ := sys.move pos reached moved
    exact ⟨L, dead, P, R, rfl, futures,
      restFutures.mono fun ⟨f', le, pos'⟩ => ⟨f', le.trans (move_scope_mono moved), pos'⟩, conserved, smaller, deadAll⟩
  progress := fun ⟨_, reached, pos⟩ unfinished => sys.progress pos unfinished _ reached
  answer := fun ⟨_, _, pos⟩ finished => sys.answer pos finished

/-- What a scoped system predicts, its world-indexed system predicts. -/
theorem ScopedSystem.toWorld_predicts {sys : ScopedSystem D Q supply obs} {G} {C : Config mkeys [] () D.Ty}
    (inv : sys.Predicts G C) : sys.toWorld.Predicts G C := inv

/-- **Exact outcome sets** from a world-indexed system for the answers. -/
theorem WorldSystem.answer_outcomes (sys : WorldSystem D Q supply (answers (D := D))) {G}
    {C : Config mkeys [] () D.Ty} (inv : sys.Predicts G C) : SharedWorld.Outcomes D Q supply C = {G} := by
  rw [← sys.outcomes inv]
  ext A
  constructor
  · rintro ⟨C', run, quiescent, rfl⟩
    exact ⟨C', run, quiescent, read_answers C'⟩
  · rintro ⟨C', run, quiescent, rfl⟩
    exact ⟨C', run, quiescent, (read_answers C').symm⟩

end WorldSystems

/-! ## Systems under a rely condition, and their composition -/

section RelySystems

variable {M : Type} [AddCommMonoid M] {obs : Observation D M}

/-- **A prediction system under a rely condition**: positions indexed by the world, kept by every change of
world that the relation `rely` allows, and every move of a positioned alternative makes such a change. -/
structure RelySystem (D : Discipline MSig [] ()) (Q : Program mkeys [] () D.Ty) (supply : ℕ → MClosed)
    {M : Type} [AddCommMonoid M] (obs : Observation D M) (rely : World mkeys [] () → World mkeys [] () → Prop) where
  Pos : World mkeys [] () → Branch mkeys [] () D.Ty → M → ℕ → Prop
  live : ∀ {w b p r}, Pos w b p r → Solvable b.store
  stable : ∀ {w w' b p r}, rely w w' → Pos w b p r → Pos w' b p r
  move : ∀ {w b p r w' bs}, Pos w b p r → Move D Q supply w b w' bs → rely w w' ∧
    ∃ L dead P R, bs = L + dead ∧ Futures (Pos w') L P R ∧
      obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {w b p r}, Pos w b p r → ¬ Branch.Finished (D := D) b → ∃ w' bs, Move D Q supply w b w' bs
  answer : ∀ {w b p r}, Pos w b p r → Branch.Finished (D := D) b → p = obs.finished b

/-- The world-indexed system of a system under a rely condition. -/
def RelySystem.toWorld {rely : World mkeys [] () → World mkeys [] () → Prop}
    (sys : RelySystem D Q supply obs rely) : WorldSystem D Q supply obs :=
  WorldSystem.ofRely rely sys.Pos sys.live sys.stable sys.move sys.progress sys.answer

/-- **A hand-off under a rely condition**: a computation whose positions obey the rely condition of a
continuation's system, and whose finished alternatives, plugged into the continuation `sfx`, stand at the
continuation's positions in the same world, with ranks at most `B`. -/
structure RelyHandoff {rely : World mkeys [] () → World mkeys [] () → Prop} (cont : RelySystem D Q supply obs rely)
    (sfx : List (Frame mkeys [] () D.Ty)) (B : ℕ) where
  Pos : World mkeys [] () → Branch mkeys [] () D.Ty → M → ℕ → Prop
  live : ∀ {w b p r}, Pos w b p r → Solvable b.store
  stable : ∀ {w w' b p r}, rely w w' → Pos w b p r → Pos w' b p r
  move : ∀ {w b p r w' bs}, Pos w b p r → Move D Q supply w b w' bs → rely w w' ∧
    ∃ L dead P R, bs = L + dead ∧ Futures (Pos w') L P R ∧
      obs.world w' + P = obs.world w + p ∧ (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store
  progress : ∀ {w b p r}, Pos w b p r → ¬ Branch.Finished (D := D) b → ∃ w' bs, Move D Q supply w b w' bs
  handoff : ∀ {w b p r}, Pos w b p r → Branch.Finished (D := D) b → ∃ rc ≤ B, cont.Pos w (plug sfx b) p rc

/-- The positions of the composite under a rely condition. -/
def RelyHandoff.CompositePos {rely : World mkeys [] () → World mkeys [] () → Prop} {cont : RelySystem D Q supply obs rely}
    {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ} (h : RelyHandoff cont sfx B) (w : World mkeys [] ())
    (b : Branch mkeys [] () D.Ty) (p : M) (r : ℕ) : Prop :=
  (∃ b₀ r₀, b = plug sfx b₀ ∧ h.Pos w b₀ p r₀ ∧ ¬ Branch.Finished (D := D) b₀ ∧ r = r₀ + 1 + B) ∨
    (cont.Pos w b p r ∧ r ≤ B)

/-- **Composition under a rely condition**: a hand-off composes with its continuation into a system under
the same rely condition. This is the closure of world-indexed predictions under continuations: what the
computation writes, the continuation's positions tolerate, and conversely. -/
def RelyHandoff.compose {rely : World mkeys [] () → World mkeys [] () → Prop} {cont : RelySystem D Q supply obs rely}
    {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ} (h : RelyHandoff cont sfx B) : RelySystem D Q supply obs rely where
  Pos := h.CompositePos
  live := by
    rintro w b p r (⟨b₀, r₀, rfl, pos, -, -⟩ | ⟨pos, -⟩)
    · rw [plug_store]
      exact h.live pos
    · exact cont.live pos
  stable := by
    rintro w w' b p r rel (⟨b₀, r₀, rfl, pos, unfinished, rfl⟩ | ⟨pos, bounded⟩)
    · exact .inl ⟨b₀, r₀, rfl, h.stable rel pos, unfinished, rfl⟩
    · exact .inr ⟨cont.stable rel pos, bounded⟩
  move := by
    rintro w b p r w' bs (⟨b₀, r₀, rfl, pos, unfinished, rfl⟩ | ⟨pos, bounded⟩) moved
    · obtain ⟨bs₀, inner, rfl⟩ := move_of_plug unfinished moved
      obtain ⟨guarantee, L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := h.move pos inner
      obtain ⟨R', futures', ranks'⟩ := futures.transport (Pos' := h.CompositePos w') (g := plug sfx)
        (bound := r₀ + 1 + B) fun {b' p' s} pos' member => by
          by_cases finished : Branch.Finished (D := D) b'
          · obtain ⟨rc, leB, posc⟩ := h.handoff pos' finished
            exact ⟨rc, .inr ⟨posc, leB⟩, by omega⟩
          · have lower := ranks s member
            exact ⟨s + 1 + B, .inl ⟨b', s, rfl, pos', finished, rfl⟩, by omega⟩
      refine ⟨guarantee, L.map (plug sfx), dead.map (plug sfx), P, R', Multiset.map_add _ _ _, futures', count,
        ranks', ?_⟩
      intro d member
      obtain ⟨d₀, member₀, rfl⟩ := Multiset.mem_map.mp member
      rw [plug_store]
      exact deadAll d₀ member₀
    · obtain ⟨guarantee, L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := cont.move pos moved
      obtain ⟨R', futures', ranks'⟩ := futures.transport (Pos' := h.CompositePos w') (g := id) (bound := r)
        fun {b' p' s} pos' member => by
          have lower := ranks s member
          exact ⟨s, .inr ⟨pos', by omega⟩, lower⟩
      rw [Multiset.map_id] at futures'
      exact ⟨guarantee, L, dead, P, R', rfl, futures', count, ranks', deadAll⟩
  progress := by
    rintro w b p r (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) unfinishedB
    · obtain ⟨w', bs, moved⟩ := h.progress pos unfinished
      exact ⟨w', _, move_plug sfx moved⟩
    · exact cont.progress pos unfinishedB
  answer := by
    rintro w b p r (⟨b₀, r₀, rfl, pos, unfinished, -⟩ | ⟨pos, -⟩) finished
    · exact absurd finished (plug_unfinished unfinished)
    · exact cont.answer pos finished

/-- **A plugged computation observes what its hand-off predicts**: an alternative at a position of a
hand-off under a rely condition, plugged into the continuation, is observed exactly as predicted, from the
world in which it holds its position. -/
theorem RelyHandoff.outcomes_plug {rely : World mkeys [] () → World mkeys [] () → Prop}
    {cont : RelySystem D Q supply obs rely} {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ}
    (h : RelyHandoff cont sfx B) {w : World mkeys [] ()} {b : Branch mkeys [] () D.Ty} {p : M} {r : ℕ}
    (pos : h.Pos w b p r) : Observed D Q supply obs ⟨w, {plug sfx b}⟩ = {obs.world w + p} := by
  apply h.compose.toWorld.outcomes
  by_cases finished : Branch.Finished (D := D) b
  · obtain ⟨rc, le, posc⟩ := h.handoff pos finished
    exact ⟨{rc}, {plug sfx b}, 0, p, (add_zero _).symm,
      Futures.single (Pos := h.compose.toWorld.Pos w) (.inr ⟨posc, le⟩), rfl, by simp⟩
  · exact ⟨{r + 1 + B}, {plug sfx b}, 0, p, (add_zero _).symm,
      Futures.single (Pos := h.compose.toWorld.Pos w) (.inl ⟨b, r, rfl, pos, finished, rfl⟩), rfl, by simp⟩

/-- **Alternatives that tolerate each other's moves compose in parallel**: under a common rely condition,
the positions of two systems together form a system, so a configuration whose alternatives stand at
positions of either is predicted exactly. -/
def RelySystem.union {rely : World mkeys [] () → World mkeys [] () → Prop}
    (first second : RelySystem D Q supply obs rely) : RelySystem D Q supply obs rely where
  Pos w b p r := first.Pos w b p r ∨ second.Pos w b p r
  live := by
    rintro w b p r (pos | pos)
    · exact first.live pos
    · exact second.live pos
  stable := by
    rintro w w' b p r rel (pos | pos)
    · exact .inl (first.stable rel pos)
    · exact .inr (second.stable rel pos)
  move := by
    rintro w b p r w' bs (pos | pos) moved
    · obtain ⟨guarantee, L, dead, P, R, split, futures, count, ranks, deadAll⟩ := first.move pos moved
      exact ⟨guarantee, L, dead, P, R, split, futures.mono fun pos' => .inl pos', count, ranks, deadAll⟩
    · obtain ⟨guarantee, L, dead, P, R, split, futures, count, ranks, deadAll⟩ := second.move pos moved
      exact ⟨guarantee, L, dead, P, R, split, futures.mono fun pos' => .inr pos', count, ranks, deadAll⟩
  progress := by
    rintro w b p r (pos | pos) unfinished
    · exact first.progress pos unfinished
    · exact second.progress pos unfinished
  answer := by
    rintro w b p r (pos | pos) finished
    · exact first.answer pos finished
    · exact second.answer pos finished

/-- **Every hand-off under a rely condition, plugged, stands in its composite**, beside any other
positions of systems under the same rely condition. -/
theorem RelyHandoff.compose_pos {rely : World mkeys [] () → World mkeys [] () → Prop}
    {cont : RelySystem D Q supply obs rely} {sfx : List (Frame mkeys [] () D.Ty)} {B : ℕ}
    (h : RelyHandoff cont sfx B) {w : World mkeys [] ()} {b : Branch mkeys [] () D.Ty} {p : M} {r : ℕ}
    (pos : h.Pos w b p r) : ∃ r', h.compose.Pos w (plug sfx b) p r' := by
  by_cases finished : Branch.Finished (D := D) b
  · obtain ⟨rc, le, posc⟩ := h.handoff pos finished
    exact ⟨rc, .inr ⟨posc, le⟩⟩
  · exact ⟨r + 1 + B, .inl ⟨b, r, rfl, pos, finished, rfl⟩⟩

/-- **Finished alternatives stand under every rely condition**: a finished live alternative never moves
(`finished_no_move`) and contributes its answer, whatever the world. -/
def finishedSystem (rely : World mkeys [] () → World mkeys [] () → Prop) :
    RelySystem D Q supply (answers (D := D)) rely where
  Pos _ b p r := Branch.Finished (D := D) b ∧ Solvable b.store ∧ p = {Branch.answer (D := D) b} ∧ r = 0
  live := fun pos => pos.2.1
  stable := fun _ pos => pos
  move := by
    rintro w ⟨K, focus, frames, ps⟩ p r w' bs ⟨⟨rfl, t, rfl⟩, -, -, -⟩ moved
    exact (finished_no_move moved).elim
  progress := fun pos unfinished => absurd pos.1 unfinished
  answer := fun pos _ => pos.2.2.1

theorem finished_futures (rely : World mkeys [] () → World mkeys [] () → Prop) (w : World mkeys [] ())
    (F : Multiset (Branch mkeys [] () D.Ty)) (finished : ∀ b ∈ F, Branch.Finished (D := D) b ∧ Solvable b.store) :
    Futures ((finishedSystem (Q := Q) (supply := supply) rely).Pos w) F
      (F.map fun b => ({Branch.answer (D := D) b} : Multiset (Set MClosed))).sum (F.map fun _ => 0) := by
  induction F using Multiset.induction_on with
  | empty => simpa using Futures.zero
  | cons b F ih =>
      have head := finished b (Multiset.mem_cons_self _ _)
      simpa using Futures.cons (Pos := (finishedSystem (Q := Q) (supply := supply) rely).Pos w)
        ⟨head.1, head.2, rfl, rfl⟩ (ih fun c member => finished c (Multiset.mem_cons_of_mem member))

/-- **Keeping finished outputs and revalidating the rest is exact**: when the unfinished alternatives of
a configuration stand, in its world, at positions of a system under a rely condition, predicting `G`, and
the other alternatives are finished and live, every run answers `G` together with the finished answers.
So after an edit of the world, only the unfinished alternatives need positions in the edited world. -/
theorem RelySystem.outcomes_with_finished {rely : World mkeys [] () → World mkeys [] () → Prop}
    (sys : RelySystem D Q supply (answers (D := D)) rely) {w : World mkeys [] ()}
    {U F : Multiset (Branch mkeys [] () D.Ty)} {G : Multiset (Set MClosed)} {R : Multiset ℕ}
    (futures : Futures (sys.Pos w) U G R) (finished : ∀ b ∈ F, Branch.Finished (D := D) b ∧ Solvable b.store) :
    SharedWorld.Outcomes D Q supply ⟨w, U + F⟩ =
      {G + (F.map fun b => ({Branch.answer (D := D) b} : Multiset (Set MClosed))).sum} :=
  (sys.union (finishedSystem rely)).toWorld.answer_outcomes
    ⟨R + F.map (fun _ => 0), U + F, 0, _, (add_zero _).symm,
      (futures.mono fun pos => .inl pos).add ((finished_futures rely w F finished).mono fun pos => .inr pos),
      by simp [answers], by simp⟩

/-- **A world-independent system under the rely condition that spaces are unchanged**, when none of its
moves changes a space: its positions hold in every world. -/
def PredictionSystem.toRely (sys : PredictionSystem D Q supply obs)
    (keeps : ∀ {b p r w w' bs}, sys.Pos b p r → Move D Q supply w b w' bs → w'.spaces = w.spaces) :
    RelySystem D Q supply obs (fun w w' => w'.spaces = w.spaces) where
  Pos _ b p r := sys.Pos b p r
  live := sys.live
  stable := fun _ pos => pos
  move := fun pos moved => ⟨keeps pos moved, sys.move pos moved⟩
  progress := fun pos unfinished => sys.progress pos unfinished _
  answer := sys.answer

end RelySystems

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.PositionSystems
