module

public import Mettapedia.Logic.WorldModel.DefiniteViews.ReflectedOrder
public import Mathlib.Data.Fintype.Pi

/-!
# The exact price against a source that reacts

A source may choose each law after seeing what the agent answered (`sourceOf`).  Since agents are
arbitrary functions of what they were told, this is a source like any other, and the bounds of
`ReflectedOrder` hold for it.  This module proves that they cannot be improved.

* `exists_patient_opponent`, `exists_opponent`: for every `m` there is one opponent for all agents.  It
  excludes, again and again, just the way in which the agent answers the first `m` questions at the moment,
  as long as another way is left.  If the agent leaves some of them undecided, it waits.  An agent that settles on a coherent view must have gone through all ways, so it changed at
  least one time less than there are ways: `2 ^ m - 1` times for yes/no questions.  Since this opponent
  only looks at the answers, tossing coins gains nothing against it.
* `exact_price`: together with the agent of `ReflectedOrder` this is exact, for the sum of the prices
  of the first `m` questions.  For yes/no questions no single price of that agent can be lowered without
  raising another one (`no_better_profile`).

The quantifiers matter.  One agent serves all sources; every agent meets a source that makes it pay.
In a single fixed world nobody has to pay: `exists_agent_of_satisfiable`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter
open Mettapedia.Logic.WorldModel.OpenEnded
open Mettapedia.Logic.WorldModel.FiniteEvidence

universe uW uL uA

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA}

/-! ## Sources that react -/

/-- What has been said after `n` steps when each law is chosen from the history. -/
def play (reply : List Law → Law) : ℕ → List Law
  | 0 => []
  | n + 1 => play reply n ++ [reply (play reply n)]

/-- **The source of a partner who reacts**: each law is chosen from the history, and so from all
answers that a given agent has given. -/
def sourceOf (reply : List Law → Law) (n : ℕ) : Law := reply (play reply n)

theorem history_sourceOf (reply : List Law → Law) (n : ℕ) :
    history (sourceOf reply) n = play reply n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ, ih]; rfl

/-! ## Forcing -/

/-- A sequence that takes many values changes often. -/
theorem encard_range_le {α : Type*} (s : ℕ → α) :
    (range s).encard ≤ {n | s (n + 1) ≠ s n}.encard + 1 := by
  classical
  have covered : range s ⊆ insert (s 0) ((fun n => s (n + 1)) '' {n | s (n + 1) ≠ s n}) := by
    rintro _ ⟨k, rfl⟩
    by_cases first : s k = s 0
    · exact Or.inl first
    refine Or.inr ?_
    have occurs : ∃ j, s j = s k := ⟨k, rfl⟩
    have positive : Nat.find occurs ≠ 0 := fun zero => first (by
      have := Nat.find_spec occurs
      rw [zero] at this
      exact this.symm)
    obtain ⟨n, next⟩ := Nat.exists_eq_succ_of_ne_zero positive
    have found : s (n + 1) = s k := by
      have := Nat.find_spec occurs
      rwa [next] at this
    have before : s n ≠ s k := Nat.find_min occurs (by omega)
    exact ⟨n, fun same => before (same ▸ found), found⟩
  calc (range s).encard ≤ (insert (s 0) ((fun n => s (n + 1)) '' {n | s (n + 1) ≠ s n})).encard :=
        encard_le_encard covered
    _ ≤ ((fun n => s (n + 1)) '' {n | s (n + 1) ≠ s n}).encard + 1 := encard_insert_le _ _
    _ ≤ {n | s (n + 1) ≠ s n}.encard + 1 := by gcongr; exact encard_image_le _ _

/-- The first `m` answers of a view. -/
def beginning (m : ℕ) (v : ∀ q, A q) : ∀ i : Fin m, A i := fun i => v i

theorem beginning_ne_iff {m : ℕ} {v v' : ∀ q, A q} :
    beginning m v ≠ beginning m v' ↔ ∃ q < m, v q ≠ v' q := by
  rw [Ne, funext_iff, not_forall]
  exact ⟨fun ⟨i, differ⟩ => ⟨i, i.isLt, differ⟩, fun ⟨q, less, differ⟩ => ⟨⟨q, less⟩, differ⟩⟩

/-- Every change of the first `m` answers is a change of one of them. -/
theorem encard_changes_beginning_le (r : ℕ → ∀ q, A q) (m : ℕ) :
    {n | beginning m (r (n + 1)) ≠ beginning m (r n)}.encard ≤ ∑ q ∈ Finset.range m, price r q := by
  have covered : {n | beginning m (r (n + 1)) ≠ beginning m (r n)} ⊆
      ⋃ q ∈ Finset.range m, {n | r (n + 1) q ≠ r n q} := by
    intro n changed
    obtain ⟨q, less, differ⟩ := beginning_ne_iff.mp changed
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨q, less, differ⟩
  refine (encard_le_encard covered).trans ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    refine (encard_union_le _ _).trans (add_le_add_right ?_ _)
    exact ih (by
      intro n changed
      obtain ⟨q, less, differ⟩ := beginning_ne_iff.mp changed
      simp only [mem_iUnion, Finset.mem_range]
      exact ⟨q, less, differ⟩)

section Forcing

variable {Sat : World → Law → Prop} {ask : World → ∀ q, A q} {m : ℕ}

/-- The source that arises when an opponent, who sees the laws told so far and the present answers of the
agent, chooses the next law. -/
def against (opponent : List Law → (∀ q, A q) → Law) (agent : Agent Law A) : ℕ → Law :=
  sourceOf fun laws => opponent laws (agent laws)

theorem against_eq (opponent : List Law → (∀ q, A q) → Law) (agent : Agent Law A) (n : ℕ) :
    against opponent agent n =
      opponent (history (against opponent agent) n) (run agent (against opponent agent) n) := by
  rw [run, against, history_sourceOf]
  rfl

/-- The first `m` answers are given, as `p`; none of them is left undecided. -/
def Holds (m : ℕ) (view : ∀ q, Option (A q)) (p : ∀ i : Fin m, A i) : Prop := ∀ i : Fin m, view i = some (p i)

open Classical in
/-- Wait until the first `m` questions are answered, and exclude these answers as long as another way to
answer is left. -/
noncomputable def contrary (exclude : (∀ i : Fin m, A i) → Law) (nothing : Law) (laws : List Law)
    (view : ∀ q, Option (A q)) : Law :=
  if held : ∃ p, Holds m view p ∧ ∃ other ≠ p, exclude other ∉ laws then exclude held.choose else nothing

/-- **Waiting does not help who has to decide some day.**  Suppose the laws can exclude each way of answering
the first `m` questions, and each way occurs in some world.  Then one opponent, who only looks at the laws
told so far and at the present answers, produces against every agent that may leave questions undecided a
satisfiable source on which the agent, if it settles on answers to all questions that are coherent, has
given every way of answering the first `m` questions at some time. -/
theorem exists_patient_opponent [Finite (∀ i : Fin m, A i)]
    (occurs : ∀ p : ∀ i : Fin m, A i, ∃ w, beginning m (ask w) = p)
    (exclude : (∀ i : Fin m, A i) → Law) (excludes : ∀ w p, Sat w (exclude p) ↔ beginning m (ask w) ≠ p)
    (nothing : Law) (idle : ∀ w, Sat w nothing) [Nonempty World] :
    ∃ opponent : List Law → (∀ q, Option (A q)) → Law, ∀ agent : Agent Law fun q => Option (A q),
      Satisfiable Sat (against opponent agent) ∧
        ∀ v : ∀ q, A q, Settles (run agent (against opponent agent)) (fun q => some (v q)) →
          Coherent Sat ask (against opponent agent) v →
            ∀ p, ∃ n, Holds m (run agent (against opponent agent) n) p := by
  classical
  have := Fintype.ofFinite (∀ i : Fin m, A i)
  refine ⟨contrary exclude nothing, fun agent => ?_⟩
  set L : ℕ → Law := against (contrary exclude nothing) agent with hL
  have told (n : ℕ) : L n = contrary exclude nothing (history L n) (run agent L n) :=
    against_eq _ _ n
  have unique {n : ℕ} {p p' : ∀ i : Fin m, A i} (here : Holds m (run agent L n) p)
      (there : Holds m (run agent L n) p') : p = p' :=
    funext fun i => Option.some.inj ((here i).symm.trans (there i))
  -- what is excluded determines the way
  have apart {p p' : ∀ i : Fin m, A i} (same : exclude p = exclude p') : p = p' := by
    obtain ⟨w, answers⟩ := occurs p
    have violated : ¬ Sat w (exclude p') := same ▸ fun holds => (excludes w p).mp holds answers
    rw [excludes, not_not] at violated
    exact answers.symm.trans violated
  -- a law of the source is empty or excludes the answers of that moment
  have only (n : ℕ) (p : ∀ i : Fin m, A i) (same : L n = exclude p) : Holds m (run agent L n) p := by
    rw [told] at same
    unfold contrary at same
    split at same
    · rename_i held
      exact apart same ▸ held.choose_spec.1
    · obtain ⟨w, answers⟩ := occurs p
      exact absurd (same ▸ idle w) fun holds => (excludes w p).mp holds answers
  -- some way of answering is left at every stage
  have left (n : ℕ) : ∃ p, exclude p ∉ history L n := by
    induction n with
    | zero =>
      obtain ⟨w⟩ := ‹Nonempty World›
      exact ⟨beginning m (ask w), by simp⟩
    | succ n ih =>
      by_cases held : ∃ p, Holds m (run agent L n) p ∧ ∃ other ≠ p, exclude other ∉ history L n
      · obtain ⟨p, here, other, different, absent⟩ := held
        refine ⟨other, fun member => ?_⟩
        rw [history_succ, List.mem_append, List.mem_singleton] at member
        rcases member with member | same
        · exact absent member
        · exact different (unique (only n other same.symm) here)
      · obtain ⟨p, absent⟩ := ih
        refine ⟨p, fun member => ?_⟩
        rw [history_succ, List.mem_append, List.mem_singleton] at member
        rcases member with member | same
        · exact absent member
        · have silent : L n = nothing := by
            rw [told]
            exact dite_eq_right held
          obtain ⟨w, answers⟩ := occurs p
          have holds : Sat w (exclude p) := by
            rw [same, silent]
            exact idle w
          exact (excludes w p).mp holds answers
  -- and so some way is never excluded
  have survivor : ∃ p, ∀ n, exclude p ≠ L n := by
    by_contra none
    push Not at none
    choose stage excluded using none
    obtain ⟨p, absent⟩ := left (Finset.univ.sup stage + 1)
    exact absent (mem_history.mpr
      ⟨stage p, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p)), (excluded p).symm⟩)
  refine ⟨?_, fun v settles coherent p => ?_⟩
  · obtain ⟨p, never⟩ := survivor
    obtain ⟨w, answers⟩ := occurs p
    refine ⟨w, fun n => ?_⟩
    by_cases held : ∃ p, Holds m (run agent L n) p ∧ ∃ other ≠ p, exclude other ∉ history L n
    · have chosen : L n = exclude held.choose := by
        rw [told]
        exact dite_eq_left held
      rw [chosen, excludes, answers]
      exact fun same => never n (by rw [chosen, ← same])
    · have silent : L n = nothing := by
        rw [told]
        exact dite_eq_right held
      rw [silent]
      exact idle w
  · obtain ⟨w, all, rfl⟩ := coherent
    have final : ∀ᶠ n in atTop, Holds m (run agent L n) (beginning m (ask w)) :=
      Filter.eventually_all.mpr fun i => settles i
    obtain ⟨n, here⟩ := final.exists
    by_cases same : p = beginning m (ask w)
    · exact ⟨n, same ▸ here⟩
    -- at that stage nothing else is left, so every other way was held and excluded before
    have excluded : exclude p ∈ history L n := by
      by_contra absent
      have held : ∃ p, Holds m (run agent L n) p ∧ ∃ other ≠ p, exclude other ∉ history L n :=
        ⟨_, here, p, same, absent⟩
      have chosen : L n = exclude (beginning m (ask w)) := by
        rw [told, unique here held.choose_spec.1]
        exact dite_eq_left held
      have := all n
      rw [chosen, excludes] at this
      exact this rfl
    obtain ⟨i, _, excluded⟩ := mem_history.mp excluded
    exact ⟨i, only i p excluded⟩

/-- **One opponent makes every agent pay.**  Under the same assumptions one opponent, who only looks at the
laws told so far and at the present answers, produces against every definite agent a satisfiable source on
which the agent, if it settles on a coherent view, changes its answers to the first `m` questions at least
one time less than there are ways to answer them. -/
theorem exists_opponent [Fintype (∀ i : Fin m, A i)]
    (occurs : ∀ p : ∀ i : Fin m, A i, ∃ w, beginning m (ask w) = p)
    (exclude : (∀ i : Fin m, A i) → Law) (excludes : ∀ w p, Sat w (exclude p) ↔ beginning m (ask w) ≠ p)
    (nothing : Law) (idle : ∀ w, Sat w nothing) [Nonempty World] :
    ∃ opponent : List Law → (∀ q, A q) → Law, ∀ agent : Agent Law A,
      Satisfiable Sat (against opponent agent) ∧
        ∀ v, Settles (run agent (against opponent agent)) v →
          Coherent Sat ask (against opponent agent) v →
            ((Fintype.card (∀ i : Fin m, A i) : ℕ) : ℕ∞) ≤
              {n | beginning m (run agent (against opponent agent) (n + 1)) ≠
                beginning m (run agent (against opponent agent) n)}.encard + 1 := by
  obtain ⟨opponent, forces⟩ := exists_patient_opponent (Sat := Sat) (ask := ask) occurs exclude excludes nothing idle
  refine ⟨fun laws view => opponent laws fun q => some (view q), fun agent => ?_⟩
  obtain ⟨satisfiable, all⟩ := forces fun laws q => some (agent laws q)
  refine ⟨satisfiable, fun v settles coherent => ?_⟩
  let L : ℕ → Law := against (fun laws view => opponent laws fun q => some (view q)) agent
  have onto : range (fun n => beginning m (run agent L n)) = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, holds⟩ := all v (fun q => (settles q).mono fun n same => congrArg some same) coherent p
    exact ⟨n, funext fun i => Option.some.inj (holds i)⟩
  have := encard_range_le fun n => beginning m (run agent L n)
  rwa [onto, Set.encard_univ, ENat.card_eq_coe_fintype_card] at this

end Forcing

/-! ## Laws that exclude one way to answer the first questions -/

/-- A law about answer sequences: it excludes one way to answer the first questions, or says
nothing. -/
inductive Exclusion (A : ℕ → Type uA) : Type uA
  | first {m : ℕ} (p : ∀ i : Fin m, A i)
  | nothing

/-- The sequences that satisfy an exclusion. -/
def Exclusion.Holds (x : ∀ q, A q) : Exclusion A → Prop
  | @first _ m p => beginning m x ≠ p
  | nothing => True

/-- Exclusions are refuted by finitely many answers. -/
theorem Exclusion.finitelyRefutable (law : Exclusion A) :
    FinitelyRefutable (questionObservation (id : (∀ q, A q) → ∀ q, A q)) fun x => Holds x law := by
  intro x violated
  cases law with
  | nothing => exact absurd trivial violated
  | @first m p =>
    refine ⟨m, fun y same holds => holds ?_⟩
    have violated : beginning m x = p := not_not.mp violated
    rw [← violated]
    exact funext fun i => (questionObservation_eq_iff id m y x).mp same i i.isLt

/-- **The exact price** of coherent answers to the first `m` questions, when question `i` has `a i`
possible answers: one agent pays at most `∏ i < m, a i - 1` on every satisfiable source, and every
agent that settles coherently on all of them pays that much on some source.  For yes/no questions
the number is `2 ^ m - 1`. -/
theorem exact_price [∀ q, Fintype (A q)] [∀ q, Nonempty (A q)] (m : ℕ) :
    (∃ agent : Agent (Exclusion A) A, ∀ L, Satisfiable Exclusion.Holds L →
      ∃ v, Settles (run agent L) v ∧ Coherent Exclusion.Holds id L v ∧
        ∑ q ∈ Finset.range m, price (run agent L) q ≤ (∏ i ∈ Finset.range m, Fintype.card (A i) - 1 : ℕ)) ∧
    ∀ agent : Agent (Exclusion A) A, ∃ L, Satisfiable Exclusion.Holds L ∧
      ∀ v, Settles (run agent L) v → Coherent Exclusion.Holds id L v →
        (∏ i ∈ Finset.range m, Fintype.card (A i) - 1 : ℕ) ≤ ∑ q ∈ Finset.range m, price (run agent L) q := by
  classical
  constructor
  · obtain ⟨agent, good⟩ := exists_agent_coherent (Numbering.ofFintype A) Exclusion.Holds id
      limitsRealized_id Exclusion.finitelyRefutable
    refine ⟨agent, fun L satisfiable => ?_⟩
    obtain ⟨v, settles, coherent, cheap⟩ := good L satisfiable.soFar
    refine ⟨v, settles, coherent, ?_⟩
    calc ∑ q ∈ Finset.range m, price (run agent L) q
        ≤ ∑ q ∈ Finset.range m, (((Fintype.card (A q) - 1) *
            ∏ i ∈ Finset.range q, Fintype.card (A i) : ℕ) : ℕ∞) := Finset.sum_le_sum fun q _ => cheap q
      _ = ((∑ q ∈ Finset.range m, (Fintype.card (A q) - 1) *
            ∏ i ∈ Finset.range q, Fintype.card (A i) : ℕ) : ℕ∞) := (Nat.cast_sum _ _).symm
      _ = _ := by
        have := sum_prices (Numbering.ofFintype A) (fun q => Fintype.card_pos) m
        simp only [ways, ite_true] at this
        exact congrArg _ this
  · intro agent
    obtain ⟨opponent, good⟩ := exists_opponent (A := A) (Sat := Exclusion.Holds) (ask := id) (m := m)
      (fun p => ⟨fun q => if less : q < m then p ⟨q, less⟩ else Classical.arbitrary _,
        funext fun i => by simp [beginning]⟩)
      Exclusion.first (fun _ _ => Iff.rfl) Exclusion.nothing fun _ => trivial
    obtain ⟨satisfiable, forced⟩ := good agent
    refine ⟨against opponent agent, satisfiable, fun v settles coherent => ?_⟩
    have many := (forced v settles coherent).trans
      (add_le_add_left (encard_changes_beginning_le (run agent _) m) 1)
    have count : Fintype.card (∀ i : Fin m, A i) = ∏ i ∈ Finset.range m, Fintype.card (A i) := by
      rw [Fintype.card_pi, Finset.prod_range]
    rw [count] at many
    rw [ENat.natCast_sub, Nat.cast_one]
    exact tsub_le_iff_right.mpr many

/-- For yes/no questions the exact price of the first `m` answers is `2 ^ m - 1`. -/
theorem exact_price_yes_no (m : ℕ) :
    (∃ agent : Agent (Exclusion fun _ => Bool) fun _ => Bool, ∀ L, Satisfiable Exclusion.Holds L →
      ∃ v, Settles (run agent L) v ∧ Coherent Exclusion.Holds id L v ∧
        ∑ q ∈ Finset.range m, price (run agent L) q ≤ (2 ^ m - 1 : ℕ)) ∧
    ∀ agent : Agent (Exclusion fun _ => Bool) fun _ => Bool, ∃ L, Satisfiable Exclusion.Holds L ∧
      ∀ v, Settles (run agent L) v → Coherent Exclusion.Holds id L v →
        (2 ^ m - 1 : ℕ) ≤ ∑ q ∈ Finset.range m, price (run agent L) q := by
  simpa using exact_price (A := fun _ => Bool) m

/-- **What the number `2 ^ q` means for a single question.**  Any one question can be made cheap, by asking it
first.  But an agent that settles coherently on every satisfiable source, and never pays more than `2 ^ q` for
any question `q`, pays exactly `2 ^ q` for each of them, on some source. -/
theorem no_better_profile (agent : Agent (Exclusion fun _ => Bool) fun _ => Bool)
    (coherent : ∀ L, Satisfiable Exclusion.Holds L →
      ∃ v, Settles (run agent L) v ∧ Coherent Exclusion.Holds id L v)
    (cheap : ∀ L, Satisfiable Exclusion.Holds L → ∀ q, price (run agent L) q ≤ (2 ^ q : ℕ)) (q : ℕ) :
    ∃ L, Satisfiable Exclusion.Holds L ∧ price (run agent L) q = (2 ^ q : ℕ) := by
  obtain ⟨L, satisfiable, forced⟩ := (exact_price_yes_no (q + 1)).2 agent
  obtain ⟨v, settles, final⟩ := coherent L satisfiable
  refine ⟨L, satisfiable, le_antisymm (cheap L satisfiable q) ?_⟩
  have total := forced v settles final
  by_contra less
  rw [not_le] at less
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt less)
  rw [← hp] at less
  have less' : p < 2 ^ q := by exact_mod_cast less
  have before : ∑ i ∈ Finset.range q, price (run agent L) i ≤ ((2 ^ q - 1 : ℕ) : ℕ∞) := by
    calc ∑ i ∈ Finset.range q, price (run agent L) i
        ≤ ∑ i ∈ Finset.range q, ((2 ^ i : ℕ) : ℕ∞) := Finset.sum_le_sum fun i _ => cheap L satisfiable i
      _ = ((∑ i ∈ Finset.range q, 2 ^ i : ℕ) : ℕ∞) := (Nat.cast_sum _ _).symm
      _ = _ := by rw [Nat.geomSum_eq le_rfl]; norm_num
  rw [Finset.sum_range_succ, ← hp] at total
  have both : 2 ^ (q + 1) - 1 ≤ 2 ^ q - 1 + p := by exact_mod_cast total.trans (add_le_add_left before _)
  have positive : 0 < 2 ^ q := by positivity
  rw [pow_succ] at both
  omega

end Mettapedia.Logic.WorldModel.DefiniteViews
