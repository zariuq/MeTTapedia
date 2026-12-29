module

public import Mettapedia.Logic.WorldModel.DefiniteViews.ReflectedOrder

/-!
# Laws that are taken back

A source may correct itself: a law that was told can be taken back later.  What is taken back is named by the
step at which it was told, so the same sentence can come from several steps and each of them is taken back by
itself.  The laws that *stand* at a stage are those told before it and not taken back since.

* `standingAt_tell`, `standingAt_takeBack`, `standingAt_nothing`: what stands is computed step by step from the
  past.  So a step that names no earlier law has no effect, and nobody can forbid a law before it is told.  If every
  withdrawal names an earlier step, this is the same as "told, and taken back nowhere" (`standing_eq_of_forward`).
* `standingOfSources`: withdrawal by source is something else.  It ends everything that the source has said so far
  (`Control.occurrence_and_source_differ`), and agrees with the other one if every step is its own source
  (`standingOfSources_named`).
* `exists_agent_of_few_withdrawals`: one agent settles on every source that takes back at most `k` laws,
  if the laws that stand can be satisfied at every stage, and its final view fits every finite part of the laws that
  stand in the end.  With at most `k` withdrawals the answer to a yes/no question `q` changes at most
  `(k + 1) * 2 ^ q + k` times.  A source that first says the opposite and only then takes back what it said before is not
  covered: in between nothing satisfies it.
* `no_agent_for_all_withdrawals`: if infinitely many laws may be taken back no agent succeeds, even
  if every law speaks about one question only, is taken back at most once, and the laws that stand in
  the end can be satisfied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter

universe uW uL uA

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA}

/-- One step of a source that may take laws back. -/
inductive Step (Law : Type uL) : Type uL
  | tell (law : Law)
  /-- take back what was told at this step -/
  | takeBack (told : ℕ)
  | nothing

/-- The laws that stand after a finite history, each with the step at which it was told: not taken back by a later
step. -/
def standingAt (steps : List (Step Law)) : Set (ℕ × Law) :=
  {told | steps[told.1]? = some (Step.tell told.2) ∧ ∀ j, told.1 < j → steps[j]? ≠ some (Step.takeBack told.1)}

/-- The laws that stand after a finite history. -/
def standing (steps : List (Step Law)) : Set Law := Prod.snd '' standingAt steps

/-- The laws that are told at some step and never taken back afterwards. -/
def standingInTheEnd (e : ℕ → Step Law) : Set Law :=
  {law | ∃ i, e i = .tell law ∧ ∀ j, i < j → e j ≠ .takeBack i}

theorem mem_standing {steps : List (Step Law)} {law : Law} : law ∈ standing steps ↔
    ∃ i, steps[i]? = some (Step.tell law) ∧ ∀ j, i < j → steps[j]? ≠ some (Step.takeBack i) :=
  ⟨fun ⟨⟨i, _⟩, told, same⟩ => ⟨i, same ▸ told⟩, fun ⟨i, told⟩ => ⟨(i, law), told, rfl⟩⟩

@[simp] theorem standingAt_nil : standingAt ([] : List (Step Law)) = ∅ := by
  ext; simp [standingAt]

/-- What a new last step does to what stands. -/
private theorem mem_standingAt_append {steps : List (Step Law)} {step : Step Law} {i : ℕ} {law : Law} :
    (i, law) ∈ standingAt (steps ++ [step]) ↔
      ((i, law) ∈ standingAt steps ∧ step ≠ Step.takeBack i) ∨ (i = steps.length ∧ step = Step.tell law) := by
  simp only [standingAt, mem_ofPred_eq]
  rcases lt_trichotomy i steps.length with less | rfl | more
  · rw [List.getElem?_append_left less]
    refine ⟨fun ⟨told, kept⟩ => Or.inl ⟨⟨told, fun j late => ?_⟩, fun taken => ?_⟩, ?_⟩
    · by_cases inside : j < steps.length
      · have := kept j late
        rwa [List.getElem?_append_left inside] at this
      · rw [List.getElem?_eq_none (not_lt.mp inside)]
        simp
    · exact kept steps.length less (by rw [List.getElem?_append_right le_rfl]; simp [taken])
    · rintro (⟨⟨told, kept⟩, other⟩ | ⟨same, _⟩)
      · refine ⟨told, fun j late => ?_⟩
        rcases lt_trichotomy j steps.length with inside | rfl | outside
        · rw [List.getElem?_append_left inside]
          exact kept j late
        · rw [List.getElem?_append_right le_rfl]
          simpa using other
        · rw [List.getElem?_eq_none (by simpa using outside)]
          simp
      · exact absurd same less.ne
  · rw [List.getElem?_append_right le_rfl, List.getElem?_eq_none le_rfl]
    refine ⟨fun ⟨told, _⟩ => Or.inr ⟨rfl, by simpa using told⟩, ?_⟩
    rintro (⟨⟨told, _⟩, _⟩ | ⟨_, rfl⟩)
    · exact absurd told (by simp)
    · refine ⟨by simp, fun j late => ?_⟩
      rw [List.getElem?_eq_none (by simpa using late)]
      simp
  · rw [List.getElem?_eq_none (by simpa using more), List.getElem?_eq_none more.le]
    refine ⟨fun ⟨told, _⟩ => absurd told (by simp), ?_⟩
    rintro (⟨⟨told, _⟩, _⟩ | ⟨same, _⟩)
    · exact absurd told (by simp)
    · exact absurd same more.ne'

/-- A law that is told stands from then on, under the number of its step. -/
theorem standingAt_tell (steps : List (Step Law)) (law : Law) :
    standingAt (steps ++ [.tell law]) = insert (steps.length, law) (standingAt steps) := by
  ext ⟨i, other⟩
  rw [mem_standingAt_append, mem_insert_iff, Prod.mk.injEq, Step.tell.injEq]
  constructor
  · rintro (⟨old, _⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr old
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | old)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨old, by simp⟩

/-- A withdrawal ends what was told at just that step, and nothing if no law of that step stands. -/
theorem standingAt_takeBack (steps : List (Step Law)) (i : ℕ) :
    standingAt (steps ++ [.takeBack i]) = {told ∈ standingAt steps | told.1 ≠ i} := by
  ext ⟨k, law⟩
  rw [mem_standingAt_append]
  simp [eq_comm]

@[simp] theorem standingAt_nothing (steps : List (Step Law)) :
    standingAt (steps ++ [.nothing]) = standingAt steps := by
  ext ⟨k, law⟩
  rw [mem_standingAt_append]
  simp

/-- Every withdrawal names an earlier step. -/
def Forward (steps : List (Step Law)) : Prop := ∀ j i, steps[j]? = some (Step.takeBack i) → i < j

/-- If every withdrawal names an earlier step, a law stands when it was told and is taken back nowhere. -/
theorem standing_eq_of_forward {steps : List (Step Law)} (forward : Forward steps) :
    standing steps = {law | ∃ i, steps[i]? = some (Step.tell law) ∧ Step.takeBack i ∉ steps} := by
  ext law
  rw [mem_standing]
  refine exists_congr fun i => and_congr_right fun _ => ⟨fun kept taken => ?_, fun kept j _ taken => ?_⟩
  · obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp taken
    exact kept j (forward j i here) here
  · exact kept (List.mem_iff_getElem?.mpr ⟨j, taken⟩)

theorem mem_standing_history {e : ℕ → Step Law} {n : ℕ} {law : Law} :
    law ∈ standing (history e n) ↔ ∃ i < n, e i = .tell law ∧ ∀ j < n, i < j → e j ≠ .takeBack i := by
  have entry (i : ℕ) (step : Step Law) : (history e n)[i]? = some step ↔ i < n ∧ e i = step := by
    rw [List.getElem?_eq_some_iff]
    simp [history]
  simp only [mem_standing, entry, ne_eq, not_and, and_assoc]
  exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun kept j less late => kept j late less, fun kept j late less => kept j less late⟩

/-- A law that stands in the end stands from the step after it was told. -/
theorem eventually_mem_standing {e : ℕ → Step Law} {law : Law} (final : law ∈ standingInTheEnd e) :
    ∀ᶠ n in atTop, law ∈ standing (history e n) := by
  obtain ⟨i, told, kept⟩ := final
  exact (eventually_gt_atTop i).mono fun n later =>
    mem_standing_history.mpr ⟨i, later, told, fun j _ late => kept j late⟩

/-! ### Withdrawal by source -/

/-- A step of several sources.  A source is taken back as a whole. -/
inductive SourcedStep (Source : Type*) (Law : Type uL) : Type _
  | tell (source : Source) (law : Law)
  | withdraw (source : Source)
  | nothing

/-- The laws whose source has not been withdrawn since they were told.  A source that speaks again after its
withdrawal is heard again. -/
def standingOfSources {Source : Type*} (steps : List (SourcedStep Source Law)) : Set Law :=
  {law | ∃ (i : ℕ) (s : Source), steps[i]? = some (SourcedStep.tell s law) ∧
    ∀ j, i < j → steps[j]? ≠ some (SourcedStep.withdraw s)}

/-- Every step as its own source. -/
def named (steps : List (Step Law)) : List (SourcedStep ℕ Law) :=
  steps.mapIdx fun i step => match step with
    | .tell law => .tell i law
    | .takeBack k => .withdraw k
    | .nothing => .nothing

/-- If every step is its own source, the two ways to take back agree. -/
theorem standingOfSources_named (steps : List (Step Law)) : standingOfSources (named steps) = standing steps := by
  have tell (i s : ℕ) (law : Law) :
      (named steps)[i]? = some (SourcedStep.tell s law) ↔ s = i ∧ steps[i]? = some (Step.tell law) := by
    rw [named, List.getElem?_mapIdx]
    cases here : steps[i]? with
    | none => simp
    | some step => cases step <;> simp [eq_comm]
  have back (j s : ℕ) : (named steps)[j]? = some (SourcedStep.withdraw s) ↔ steps[j]? = some (Step.takeBack s) := by
    rw [named, List.getElem?_mapIdx]
    cases here : steps[j]? with
    | none => simp
    | some step => cases step <;> simp
  ext law
  rw [mem_standing]
  simp only [standingOfSources, mem_ofPred_eq, tell, back, ne_eq]
  exact ⟨fun ⟨i, _, ⟨rfl, told⟩, kept⟩ => ⟨_, told, kept⟩, fun ⟨i, told, kept⟩ => ⟨i, i, ⟨rfl, told⟩, kept⟩⟩

/-- The stages at which a law is taken back. -/
def withdrawals (e : ℕ → Step Law) : Set ℕ := {n | ∃ i, e n = .takeBack i}

/-- Between withdrawals the standing laws only grow. -/
theorem standing_subset_of_not_withdrawal {e : ℕ → Step Law} {n : ℕ} (steady : n ∉ withdrawals e) :
    standing (history e n) ⊆ standing (history e (n + 1)) := by
  intro law member
  obtain ⟨i, less, told, kept⟩ := mem_standing_history.mp member
  refine mem_standing_history.mpr ⟨i, by omega, told, fun j before late taken => ?_⟩
  by_cases last : j = n
  · exact steady ⟨i, last ▸ taken⟩
  · exact kept j (by omega) late taken

/-! ## A bounded number of withdrawals -/

section Few

variable (N : Numbering A) (Sat : World → Law → Prop) (ask : World → ∀ q, A q) [∀ q, Nonempty (A q)]

/-- The agent that gives the first view possible under the laws that stand at present. -/
noncomputable def firstPossibleNow : Agent (Step Law) A := fun steps =>
  firstView N (fun _ => True) (ask '' TheoryModel.models Sat (standing steps))

variable {N Sat ask}

/-- **With at most `k` withdrawals one agent settles**, on a view that fits every finite part of the laws
standing in the end, and the price grows only by the factor `k + 1`. -/
theorem settles_firstPossibleNow {e : ℕ → Step Law} {k : ℕ} (few : (withdrawals e).encard ≤ k)
    (possible : ∀ n, (TheoryModel.models Sat (standing (history e n))).Nonempty) :
    ∃ v, Settles (run (firstPossibleNow N Sat ask) e) v ∧
      (∀ (laws : Finset Law) (m : ℕ), (laws : Set Law) ⊆ standingInTheEnd e →
        ∃ w, (∀ law ∈ laws, Sat w law) ∧ ∀ q < m, ask w q = v q) ∧
      ∀ q, price (run (firstPossibleNow N Sat ask) e) q ≤
        ((k + 1) * ((N.size q - 1) * ∏ i ∈ Finset.range q, N.size i) + k : ℕ) := by
  have cheap (q : ℕ) : price (run (firstPossibleNow N Sat ask) e) q ≤
      ((k + 1) * ((N.size q - 1) * ∏ i ∈ Finset.range q, N.size i) + k : ℕ) := by
    have bound := price_firstView_le_of_drops (N := N) (B := fun _ => True) (q := q) few
      (K := fun n => ask '' TheoryModel.models Sat (standing (history e n)))
      (fun n steady => image_mono (TheoryModel.models_anti (standing_subset_of_not_withdrawal steady)))
      (fun n => (possible n).image ask) trivial
    simp only [ways, ite_true] at bound
    exact bound
  obtain ⟨v, settles⟩ := exists_settles_of_price_ne_top fun q =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (cheap q)
  refine ⟨v, settles, fun laws m final => ?_, cheap⟩
  have stand : ∀ᶠ n in atTop, ∀ law ∈ laws, law ∈ standing (history e n) :=
    (Filter.eventually_all_finset _).mpr fun law member => eventually_mem_standing (final member)
  have agree : ∀ᶠ n in atTop, ∀ q ∈ Finset.range m, run (firstPossibleNow N Sat ask) e n q = v q :=
    (Filter.eventually_all_finset _).mpr fun q _ => settles q
  obtain ⟨n, holds, same⟩ := (stand.and agree).exists
  obtain ⟨_, ⟨w, member, rfl⟩, near⟩ :=
    exists_agrees_firstView (N := N) (B := fun _ => True) ((possible n).image ask) m
  exact ⟨w, fun law inside => member (holds law inside),
    fun q less => (near q less trivial).trans (same q (Finset.mem_range.mpr less))⟩

/-- One agent for all sources with finitely many withdrawals; it need not know their number. -/
theorem exists_agent_of_few_withdrawals (N : Numbering A) (Sat : World → Law → Prop)
    (ask : World → ∀ q, A q) :
    ∃ agent : Agent (Step Law) A, ∀ (e : ℕ → Step Law) (k : ℕ), (withdrawals e).encard ≤ k →
      (∀ n, (TheoryModel.models Sat (standing (history e n))).Nonempty) →
        ∃ v, Settles (run agent e) v ∧
          (∀ (laws : Finset Law) (m : ℕ), (laws : Set Law) ⊆ standingInTheEnd e →
            ∃ w, (∀ law ∈ laws, Sat w law) ∧ ∀ q < m, ask w q = v q) ∧
          ∀ q, price (run agent e) q ≤
            ((k + 1) * ((N.size q - 1) * ∏ i ∈ Finset.range q, N.size i) + k : ℕ) :=
  ⟨firstPossibleNow N Sat ask, fun _ _ few possible => settles_firstPossibleNow few possible⟩

end Few

/-! ## An unbounded number of withdrawals -/

section Unbounded

/-- What the opponent says next.  If a law stands and the agent has come to agree with it, take it back;
if no law stands, tell the opposite of the agent's present answer; otherwise wait. -/
def object (answer : Bool) (at_ : ℕ) : Option (ℕ × Bool) → Step Bool × Option (ℕ × Bool)
  | none => (.tell !answer, some (at_, !answer))
  | some (i, b) => if answer = b then (.takeBack i, none) else (.nothing, some (i, b))

/-- What was said so far, and the law that stands. -/
def dispute (agent : List (Step Bool) → Bool) : ℕ → List (Step Bool) × Option (ℕ × Bool)
  | 0 => ([], none)
  | n + 1 =>
    let last := dispute agent n
    let next := object (agent last.1) n last.2
    (last.1 ++ [next.1], next.2)

/-- The source of this opponent. -/
def disputeSource (agent : List (Step Bool) → Bool) (n : ℕ) : Step Bool :=
  (object (agent (dispute agent n).1) n (dispute agent n).2).1

variable {agent : List (Step Bool) → Bool}

theorem history_disputeSource (n : ℕ) : history (disputeSource agent) n = (dispute agent n).1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ, ih]; rfl

theorem dispute_succ (n : ℕ) : (dispute agent (n + 1)).2 =
    (object (agent (history (disputeSource agent) n)) n (dispute agent n).2).2 := by
  rw [history_disputeSource]
  rfl

theorem disputeSource_eq (n : ℕ) : disputeSource agent n =
    (object (agent (history (disputeSource agent) n)) n (dispute agent n).2).1 := by
  rw [history_disputeSource]
  rfl

/-- How the dispute stands before step `n`. -/
structure Disputed (agent : List (Step Bool) → Bool) (n : ℕ) : Prop where
  /-- a law is taken back only after it was told -/
  later : ∀ j < n, ∀ i, disputeSource agent j = .takeBack i → i < j
  /-- the standing law was told and has not been taken back -/
  stands : ∀ i b, (dispute agent n).2 = some (i, b) →
    i < n ∧ disputeSource agent i = .tell b ∧ ∀ j < n, disputeSource agent j ≠ .takeBack i
  /-- all other laws have been taken back -/
  others : ∀ i < n, ∀ b, disputeSource agent i = .tell b →
    (∃ j < n, disputeSource agent j = .takeBack i) ∨ (dispute agent n).2 = some (i, b)

theorem disputed (n : ℕ) : Disputed agent n := by
  induction n with
  | zero => exact ⟨by simp, by simp [dispute], by simp⟩
  | succ n ih =>
    have said := disputeSource_eq (agent := agent) n
    have now := dispute_succ (agent := agent) n
    cases before : (dispute agent n).2 with
    | none =>
      rw [before] at said now
      simp only [object] at said now
      refine ⟨fun j less i taken => ?_, fun i b stands => ?_, fun i less b told => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
        · exact ih.later j earlier i taken
        · rw [said] at taken
          exact absurd taken (by simp)
      · rw [now] at stands
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj stands)
        refine ⟨Nat.lt_succ_self _, said, fun j less taken => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
        · exact absurd (ih.later j earlier _ taken) (by omega)
        · rw [said] at taken
          exact absurd taken (by simp)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
        · rcases ih.others i earlier b told with ⟨j, less', taken⟩ | stands
          · exact Or.inl ⟨j, by omega, taken⟩
          · rw [before] at stands
            exact absurd stands (by simp)
        · rw [said] at told
          exact Or.inr (now.trans (by rw [Step.tell.inj told]))
    | some law =>
      obtain ⟨i₀, b₀⟩ := law
      obtain ⟨less₀, told₀, kept₀⟩ := ih.stands i₀ b₀ before
      rw [before] at said now
      by_cases agree : agent (history (disputeSource agent) n) = b₀
      · simp only [object, agree, ite_true] at said now
        refine ⟨fun j less i taken => ?_, fun i b stands => ?_, fun i less b told => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
          · exact ih.later j earlier i taken
          · rw [said] at taken
            exact Step.takeBack.inj taken ▸ less₀
        · rw [now] at stands
          exact absurd stands (by simp)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
          · rcases ih.others i earlier b told with ⟨j, less', taken⟩ | stands
            · exact Or.inl ⟨j, by omega, taken⟩
            · rw [before] at stands
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj stands)
              exact Or.inl ⟨n, Nat.lt_succ_self n, said⟩
          · rw [said] at told
            exact absurd told (by simp)
      · simp only [object, agree, ite_false] at said now
        refine ⟨fun j less i taken => ?_, fun i b stands => ?_, fun i less b told => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
          · exact ih.later j earlier i taken
          · rw [said] at taken
            exact absurd taken (by simp)
        · rw [now] at stands
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj stands)
          refine ⟨by omega, told₀, fun j less taken => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
          · exact kept₀ j earlier taken
          · rw [said] at taken
            exact absurd taken (by simp)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
          · rcases ih.others i earlier b told with ⟨j, less', taken⟩ | stands
            · exact Or.inl ⟨j, by omega, taken⟩
            · exact Or.inr (now.trans (before.symm.trans stands))
          · rw [said] at told
            exact absurd told (by simp)

/-- A law is taken back only while it stands. -/
theorem dispute_of_takeBack {j i : ℕ} (taken : disputeSource agent j = .takeBack i) :
    ∃ b, (dispute agent j).2 = some (i, b) := by
  have said := disputeSource_eq (agent := agent) j
  rw [taken] at said
  cases held : (dispute agent j).2 with
  | none =>
    rw [held] at said
    exact absurd said (by simp [object])
  | some law =>
    obtain ⟨i₀, b₀⟩ := law
    rw [held] at said
    simp only [object] at said
    split at said
    · exact ⟨b₀, by rw [Step.takeBack.inj said]⟩
    · exact absurd said (by simp)

/-- **With infinitely many withdrawals no agent succeeds**, computable or not, even on a single
question.  Every law here says "the answer to question 0 is `b`".  No law is taken back twice, and the
laws that stand in the end can be satisfied; but whatever answer the agent settles on, a law that
stands in the end contradicts it. -/
theorem no_agent_for_all_withdrawals (agent : List (Step Bool) → Bool) :
    ∃ e : ℕ → Step Bool,
      (∀ i j j', e j = .takeBack i → e j' = .takeBack i → j = j') ∧
      (∃ answer, ∀ b ∈ standingInTheEnd e, answer = b) ∧
      ∀ answer, (∀ᶠ n in atTop, agent (history e n) = answer) → ∃ b ∈ standingInTheEnd e, answer ≠ b := by
  refine ⟨disputeSource agent, fun i j j' taken taken' => ?_, ?_, fun answer settles => ?_⟩
  · have once {j j' : ℕ} (taken : disputeSource agent j = .takeBack i)
        (taken' : disputeSource agent j' = .takeBack i) (less : j < j') : False := by
      obtain ⟨b, stands⟩ := dispute_of_takeBack taken'
      exact ((disputed j').stands i b stands).2.2 j less taken
    rcases lt_trichotomy j j' with less | same | less
    · exact (once taken taken' less).elim
    · exact same
    · exact (once taken' taken less).elim
  · -- two laws cannot both stand in the end: the second is told only when the first was taken back
    have single {i i' : ℕ} {b b' : Bool} (told : disputeSource agent i = .tell b)
        (kept : ∀ j, i < j → disputeSource agent j ≠ .takeBack i) (told' : disputeSource agent i' = .tell b')
        (less : i < i') : False := by
      rcases (disputed i').others i less b told with ⟨j, before, taken⟩ | stands
      · exact kept j ((disputed i').later j before i taken) taken
      · have said := disputeSource_eq (agent := agent) i'
        rw [told', stands] at said
        simp only [object] at said
        split at said <;> exact absurd said (by simp)
    by_cases some_law : ∃ b, b ∈ standingInTheEnd (disputeSource agent)
    · obtain ⟨b, i, told, kept⟩ := some_law
      refine ⟨b, ?_⟩
      rintro b' ⟨i', told', kept'⟩
      rcases lt_trichotomy i i' with less | rfl | less
      · exact (single told kept told' less).elim
      · exact Step.tell.inj (told.symm.trans told')
      · exact (single told' kept' told less).elim
    · exact ⟨true, fun b member => (some_law ⟨b, member⟩).elim⟩
  · obtain ⟨start, constant⟩ := eventually_atTop.mp settles
    -- at some stage a law contradicting the final answer stands
    have reached : ∃ n ≥ start, ∃ i b, (dispute agent n).2 = some (i, b) ∧ answer ≠ b := by
      have tell (n : ℕ) (late : start ≤ n) (nothing : (dispute agent n).2 = none) :
          (dispute agent (n + 1)).2 = some (n, !answer) := by
        rw [dispute_succ, nothing, constant n late]
        rfl
      have different : answer ≠ !answer := by cases answer <;> decide
      cases held : (dispute agent start).2 with
      | none => exact ⟨start + 1, by omega, start, !answer, tell start le_rfl held, different⟩
      | some law =>
        obtain ⟨i, b⟩ := law
        by_cases agree : answer = b
        · have gone : (dispute agent (start + 1)).2 = none := by
            rw [dispute_succ, held, constant start le_rfl]
            simp [object, agree]
          exact ⟨start + 2, by omega, start + 1, !answer, tell (start + 1) (by omega) gone, different⟩
        · exact ⟨start, le_rfl, i, b, held, agree⟩
    obtain ⟨n, late, i, b, stands, contradicts⟩ := reached
    -- and then it stands for ever
    have forever (m : ℕ) (after : n ≤ m) : (dispute agent m).2 = some (i, b) := by
      induction m, after using Nat.le_induction with
      | base => exact stands
      | succ m after ih =>
        rw [dispute_succ, ih, constant m (late.trans after)]
        simp [object, contradicts]
    refine ⟨b, ⟨i, ((disputed n).stands i b stands).2.1, fun j _ taken => ?_⟩, contradicts⟩
    exact ((disputed (max n (j + 1))).stands i b (forever _ (le_max_left _ _))).2.2 j
      ((Nat.lt_succ_self j).trans_le (le_max_right _ _)) taken

end Unbounded

/-! ## Controls -/

namespace Control

/-- A withdrawal that names a later step does not forbid the law that is told there. -/
theorem no_veto_on_the_future :
    standing [Step.takeBack 1, .tell true] = {true} ∧
      ¬ ∃ i, [Step.takeBack 1, .tell true][i]? = some (Step.tell true) ∧
        Step.takeBack i ∉ [Step.takeBack 1, .tell true] := by
  constructor
  · ext law
    rw [mem_standing]
    constructor
    · rintro ⟨i, told, _⟩
      match i with
      | 0 => simp at told
      | 1 => simpa using told.symm
      | i + 2 => simp at told
    · rintro rfl
      refine ⟨1, rfl, fun j late => ?_⟩
      match j with
      | j + 2 => simp
  · rintro ⟨i, told, kept⟩
    match i with
    | 0 => simp at told
    | 1 => simp at kept
    | i + 2 => simp at told

/-- The same law told twice: one step is taken back, and the law still stands; the source is withdrawn, and it does
not. -/
theorem occurrence_and_source_differ :
    true ∈ standing [Step.tell true, .tell true, .takeBack 0] ∧
      true ∉ standingOfSources [SourcedStep.tell () true, .tell () true, .withdraw ()] := by
  constructor
  · refine mem_standing.mpr ⟨1, rfl, fun j late => ?_⟩
    match j with
    | 2 => simp
    | j + 3 => simp
  · rintro ⟨i, _, told, kept⟩
    match i with
    | 0 => exact kept 2 (by decide) rfl
    | 1 => exact kept 2 (by decide) rfl
    | 2 => simp at told
    | i + 3 => simp at told

end Control

end Mettapedia.Logic.WorldModel.DefiniteViews
