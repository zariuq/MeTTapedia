module

public import Mettapedia.GSLT.Dynamics.InteractiveReports

/-!
# Identifying a disturbance by observing its effects on later questions

Two initially independent fair bits. Address zero reads A. Any other
address reads B; only the invasive instrument also flips A. We count
the four equiprobable seeds rather than manipulate rounded probabilities.
The client can choose its next action on the basis of any earlier reply.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.InterventionParity

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree InteractiveReports

abbrev Seed := Bool × Bool

def flip (b : Bool) (s : Seed) : Seed := (if b then !s.1 else s.1, s.2)

def device (invasive : Bool) : Instrument Seed := fun i s =>
  if i = 0 then (s, s.1) else (flip invasive s, s.2)

/-- A is false and B is true. -/
def actions (log : Tape) := log.map (fun entry => decide (entry.1 ≠ 0))

/-- Did any A occur after a number of B probes of the given parity? -/
def saw : Bool → List Bool → Bool
  | _, [] => false
  | p, false :: tail => !p || saw p tail
  | p, true :: tail => saw (!p) tail

def crosses (w : List Bool) := saw false w && saw true w

theorem flip_twice (p : Bool) (s : Seed) : flip p (flip p s) = s := by
  cases p <;> simp [flip]

theorem flip_switch (p : Bool) (s : Seed) : flip true (flip p s) = flip (!p) s := by
  cases p <;> simp [flip]

/-- On a one-colour path, changing the initial hidden bit absorbs all
disturbances. This coupling may depend on the observed path. -/
theorem couple (log : Tape) (s : Seed) (p : Bool)
    (miss : saw (!p) (actions log) = false) :
    Fits (device true) (flip p s) log ↔ Fits (device false) s log := by
  induction log generalizing p with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨i, b⟩ := pair
    by_cases h : i = 0
    · simp [actions, h, saw] at miss
      obtain ⟨rfl, m⟩ := miss
      simp only [Fits, device, h, ↓reduceIte]
      exact and_congr Iff.rfl (ih false m)
    · simp [actions, h, saw] at miss
      have m : saw (!(!p)) (actions tail) = false := by simpa [actions] using miss
      simp only [Fits, device, h, ↓reduceIte, flip_switch]
      exact and_congr Iff.rfl (ih (!p) m)

theorem shared_reply {log : Tape} {s t : Seed}
    (pass : Fits (device false) s log) (act : Fits (device true) t log)
    {p : Bool} (atParity : saw p (actions log) = true) :
    s.1 = (flip p t).1 := by
  induction log generalizing p t with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨i, b⟩ := pair
    by_cases h : i = 0
    · simp [actions, h, saw] at atParity
      simp only [Fits, device, h, ↓reduceIte] at pass act
      rcases atParity with rfl | later
      · exact pass.1.trans act.1.symm
      · exact ih pass.2 act.2 later
    · simp [actions, h, saw] at atParity
      simp only [Fits, device, h, ↓reduceIte] at pass act
      have he := ih pass.2 act.2 (p := !p) atParity
      cases p <;> simpa [flip] using he

theorem shared_misses {log : Tape} {s t : Seed}
    (pass : Fits (device false) s log) (act : Fits (device true) t log) :
    crosses (actions log) = false := by
  by_contra h
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false h)
  have impossible := (shared_reply pass act l).symm.trans (shared_reply pass act r)
  simp [flip] at impossible

variable {W : Type}

/-- Report likelihood multiplied by four under the independent fair prior. -/
def seeds (active : Bool) (d : DecisionTree W) (log : Tape) :=
  Finset.univ.filter (fun s => transcript (device active) d s = log)

theorem mem_seeds {s : Seed} {active : Bool} {d : DecisionTree W} {log : Tape} :
    s ∈ seeds active d log ↔ (∃ w, d.Derives log w) ∧ Fits (device active) s log := by
  simp only [seeds, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    have proof := transcript_sound (device active) d s
    exact ⟨⟨_, proof.1⟩, proof.2⟩
  · rintro ⟨⟨a, ha⟩, fits⟩
    exact ((transcript_iff ..).mpr ⟨ha, fits⟩).1

theorem equal_counts (d : DecisionTree W) (log : Tape)
    (miss : crosses (actions log) = false) :
    (seeds false d log).card = (seeds true d log).card := by
  obtain ⟨p, hp⟩ : ∃ p, saw (!p) (actions log) = false := by
    cases h : saw true (actions log)
    · exact ⟨false, h⟩
    · exact ⟨true, by simpa [crosses, h] using miss⟩
  have paired (s : Seed) : flip p s ∈ seeds true d log ↔ s ∈ seeds false d log := by
    rw [mem_seeds, mem_seeds, couple log s p hp]
  apply Finset.card_bij (fun s _ => flip p s)
  · exact fun s sm => (paired s).mpr sm
  · intro s _ t _ he
    simpa only [flip_twice] using congrArg (flip p) he
  · intro s hs
    exact ⟨flip p s, (paired _).mp (by rwa [flip_twice]), flip_twice p s⟩

/-- Characterization for any adaptive binary-response client. A parity
difference in an *unreachable* script is not an experiment. -/
theorem distinguish_iff (d : DecisionTree W) (log : Tape) :
    (seeds false d log).card ≠ (seeds true d log).card ↔
      crosses (actions log) = true ∧ ∃ b s, transcript (device b) d s = log := by
  constructor
  · intro ne
    refine ⟨Bool.eq_true_of_not_eq_false (fun h => ne (equal_counts d log h)), ?_⟩
    by_contra absent
    have empty (b) : seeds b d log = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun s hs => absent ⟨b, s, (Finset.mem_filter.mp hs).2⟩
    exact ne (by rw [empty, empty])
  · rintro ⟨cross, b, s, eq⟩ same
    have pos : (seeds b d log).Nonempty :=
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩⟩
    have both : (seeds false d log).Nonempty ∧ (seeds true d log).Nonempty := by
      simp only [← Finset.card_pos, same, and_self]
      cases b
      · exact same ▸ Finset.card_pos.mpr pos
      · exact Finset.card_pos.mpr pos
    obtain ⟨⟨_, l⟩, _, r⟩ := both
    exact Bool.false_ne_true
      ((shared_misses (mem_seeds.mp l).2 (mem_seeds.mp r).2).symm.trans cross)

/-- The unique shortest action pattern, even for an adaptive observer.
A plan with two intervening B's cancels the effect. -/
theorem first_pattern (w : List Bool) (bound : w.length ≤ 3) :
    crosses w = true ↔ w = [false,true,false] := by
  match w with
  | [] => decide
  | [a] => cases a <;> decide
  | [a,b] => cases a <;> cases b <;> decide
  | [a,b,c] => cases a <;> cases b <;> cases c <;> decide
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at bound; omega

theorem no_shorter (d : DecisionTree W) (log : Tape) (bound : log.length ≤ 2) :
    (seeds false d log).card = (seeds true d log).card := by
  by_contra ne
  have len : (actions log).length ≤ 2 := by simpa [actions] using bound
  have eq := (first_pattern _ (by omega : (actions log).length ≤ 3)).mp
    ((distinguish_iff d log).mp ne).1
  simp [eq] at len

def plan : List Bool → DecisionTree Bool
  | [] => .answer true
  | b::w => .query b.toNat (plan w) (plan w)

theorem plan_actions (w : List Bool) (b : Bool) (s : Seed) :
    actions (transcript (device b) (plan w) s) = w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    simp only [plan, transcript, ite_self]
    change decide (i.toNat ≠ 0) :: actions (transcript _ (plan w) _) = _
    rw [ih]
    cases i <;> rfl

theorem plan_iff (w : List Bool) :
    (∃ log, (seeds false (plan w) log).card ≠ (seeds true (plan w) log).card) ↔
      crosses w = true := by
  constructor
  · rintro ⟨log, dist⟩
    obtain ⟨cross,b,s,rfl⟩ := (distinguish_iff _ _).mp dist
    rwa [plan_actions] at cross
  · intro cross
    refine ⟨_, (distinguish_iff _ _).mpr ⟨?_, false, (false,false), rfl⟩⟩
    rwa [plan_actions]

theorem cancellation (log : Tape) :
    (seeds false (plan [false,true,true,false]) log).card =
      (seeds true (plan [false,true,true,false]) log).card :=
  by_contra fun ne => Bool.false_ne_true
    ((plan_iff _).mp ⟨log, ne⟩)

/-- The decision bit is whether A changed. Retaining the first reply in
the continuation is essential to this test. -/
def identify : DecisionTree Bool :=
  let check (a : Bool) : DecisionTree Bool := .query 0 (.answer a) (.answer (!a))
  let disturb (a : Bool) := DecisionTree.query 1 (check a) (check a)
  .query 0 (disturb false) (disturb true)

theorem identifies (b : Bool) (s : Seed) :
    (interact (device b) identify s).2 = b ∧
    actions (transcript (device b) identify s) = [false,true,false] := by
  obtain ⟨a,c⟩ := s
  cases b <;> cases a <;> cases c <;> exact ⟨rfl,rfl⟩

theorem same_initial_snapshot (s : Seed) :
    snapshot (device false) s = snapshot (device true) s := by
  funext i
  cases i <;> rfl

end Mettapedia.GSLT.Dynamics.InterventionParity
