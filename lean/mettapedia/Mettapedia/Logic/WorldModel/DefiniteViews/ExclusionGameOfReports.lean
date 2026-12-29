module

public import Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGameOfACrowd

/-!
# The game of exclusion when facts arrive as reports

Somebody hears reports from `n` members of a group and takes a picture to be ruled out as soon as `q` of them have said
so.  At most `f` members are liars, who may say anything at any time, and at most `u` members are out of reach.  The
others report only what is true.

* `no_lie_gets_in`: if `f < q`, the true picture is never ruled out.  So whatever the liars say, the listener is in a
  game of exclusion: it is forced to change at most `N - 1` times (`forced_by_reports_le`), and at most `H N - 1` times
  on average if it tries the pictures in a random order and hides the present one, even if the liars see every picture
  that it gave up (`forced_by_reports_hidden_le`).  A crowd of listeners that spreads out pays no more than its usual
  price (`crowd_by_reports_le`).
* `nobody_can_block`: if `q ≤ n - f - u`, what all others report gets in, without the liars and those out of reach.
* `exists_quorum_iff`: there is a `q` for both exactly if `n ≥ 2 * f + u + 1`.  A quorum that is large enough for an
  agreement, `n + f < 2 * q`, is large enough here (`lt_of_agreement`).
* `liars_choose`: if `q ≤ f`, the liars decide alone what the listener ends up with.
* `timing_is_left`: a quorum does not take the choice of the moment away.  One member who says only what is true, but
  each thing at the moment of its choice, can do all that a source of true facts can do.  So the prices above are exact:
  the listener whose picture is seen pays `N - 1` (`timing_moves_one`), every toss at least `H N - 1`
  (`timing_moves_a_toss`), and a crowd the price of a crowd (`timing_moves_a_crowd`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGame

open Finset

universe u v

variable {α : Type u} [Fintype α] [DecidableEq α] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The pictures that `q` members or more report as ruled out. -/
def accepted (q : ℕ) (reports : ι → Finset α) : Finset α := {x | q ≤ #{member | x ∈ reports member}}

omit [DecidableEq ι] in
theorem mem_accepted {q : ℕ} {reports : ι → Finset α} {x : α} :
    x ∈ accepted q reports ↔ q ≤ #{member | x ∈ reports member} := by simp [accepted]

/-! ## Which reports get in -/

omit [DecidableEq ι] in
/-- **No lie gets in** if the quorum is larger than the number of liars: somebody in it is honest. -/
theorem no_lie_gets_in {q : ℕ} {liars : Finset ι} (enough : #liars < q) {truth : α} {reports : ι → Finset α}
    (honest : ∀ member ∉ liars, truth ∉ reports member) : truth ∉ accepted q reports := by
  rw [mem_accepted, not_le]
  refine lt_of_le_of_lt (card_le_card fun member mem => ?_) enough
  by_contra not_liar
  exact honest member not_liar (mem_filter.mp mem).2

/-- **Nobody can block** what all others report, if the quorum can do without the liars and those out of reach. -/
theorem nobody_can_block {q : ℕ} {liars away : Finset ι} (enough : q + #liars + #away ≤ Fintype.card ι) {x : α}
    {reports : ι → Finset α} (reported : ∀ member, member ∉ liars → member ∉ away → x ∈ reports member) :
    x ∈ accepted q reports := by
  rw [mem_accepted]
  have others : (liars ∪ away)ᶜ ⊆ ({member | x ∈ reports member} : Finset ι) := by
    intro member mem
    rw [mem_compl, mem_union, not_or] at mem
    exact mem_filter.mpr ⟨mem_univ _, reported member mem.1 mem.2⟩
  have := card_le_card others
  rw [card_compl] at this
  have := card_union_le liars away
  omega

/-- There is such a quorum exactly if the group has `2 * f + u + 1` members or more. -/
theorem exists_quorum_iff {n f u : ℕ} : (∃ q, f < q ∧ q + f + u ≤ n) ↔ 2 * f + u + 1 ≤ n :=
  ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨f + 1, by omega, by omega⟩⟩

/-- A quorum for an agreement has two conditions: any two quorums share an honest member, and one quorum can do without
the liars and those out of reach.  It is always large enough for reports. -/
theorem lt_of_agreement {n f u q : ℕ} (overlap : n + f < 2 * q) (available : q + f + u ≤ n) : 2 * f + u < q := by omega

/-- An agreement asks for more members: `3 * f + 2 * u + 1`. -/
theorem exists_agreement_iff {n f u : ℕ} :
    (∃ q, n + f < 2 * q ∧ q + f + u ≤ n) ↔ 3 * f + 2 * u + 1 ≤ n :=
  ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨n - f - u, by omega, by omega⟩⟩

/-! ## What the liars can still do -/

omit [DecidableEq ι] in
/-- With a quorum larger than the number of liars, the listener is in a consistent game, whatever the liars say. -/
theorem consistent_reports {q : ℕ} {liars : Finset ι} (enough : #liars < q) {truth : α} {reports : ℕ → ι → Finset α}
    (honest : ∀ round, ∀ member ∉ liars, truth ∉ reports round member) :
    Consistent fun round => accepted q (reports round) :=
  Consistent.of_survivor fun round => no_lie_gets_in enough (honest round)

omit [DecidableEq ι] in
/-- Liars cannot force more changes than true facts can. -/
theorem forced_by_reports_le {q : ℕ} {liars : Finset ι} (enough : #liars < q) {truth : α} {reports : ℕ → ι → Finset α}
    (honest : ∀ round, ∀ member ∉ liars, truth ∉ reports round member) {rule : List (Finset α) → α} (sound : Sound rule)
    (rounds : ℕ) : forced rule (fun round => accepted q (reports round)) rounds ≤ Fintype.card α - 1 :=
  forced_le sound (consistent_reports enough honest) rounds

omit [DecidableEq ι] in
/-- **A quorum and a hidden toss together.**  Let all members watch the listener, see every picture that was given up,
and choose by that what they say and when.  Whatever the liars do, somebody who tries the pictures in a random order and
does not show the present one is forced to change at most `H N - 1` times on average. -/
theorem forced_by_reports_hidden_le [Nonempty α] {q : ℕ} {liars : Finset ι} (enough : #liars < q) {truth : α}
    {reports : Seen α → ι → Finset α} (honest : ∀ before, ∀ member ∉ liars, truth ∉ reports before member)
    (rounds : ℕ) :
    average (fun order =>
        (forced (firstBy order) (against (fun before => accepted q (reports before)) (firstBy order)) rounds : ℚ)) ≤
      harmonic (Fintype.card α) - 1 :=
  watched_le (source := fun before => accepted q (reports before))
    (fun order => Consistent.of_survivor (x := truth) fun n =>
      no_lie_gets_in enough (honest (seen _ (firstBy order) n))) rounds

omit [DecidableEq ι] in
/-- **A quorum and a crowd together.**  A crowd that hears these reports, hides nothing and spreads out pays no more
than the price of a crowd. -/
theorem crowd_by_reports_le [Nonempty α] {β : Type*} [Fintype β] [DecidableEq β] {q : ℕ} {liars : Finset ι}
    (enough : #liars < q) {truth : α} {reports : ℕ → ι → Finset α}
    (honest : ∀ round, ∀ member ∉ liars, truth ∉ reports round member) (rounds : ℕ) :
    (moves (fun (listener : β) facts => spread facts listener) (fun round => accepted q (reports round)) rounds : ℚ) ≤
      crowdPrice (Fintype.card β) (Fintype.card α) :=
  spread_pays_no_more (consistent_reports enough honest) rounds

/-- **With too small a quorum the liars choose.**  They can have every picture ruled out except one of their choice,
while all others are silent. -/
theorem liars_choose {q : ℕ} {liars : Finset ι} (enough : q ≤ #liars) (chosen : α) :
    ∃ reports : ι → Finset α, (∀ member ∉ liars, reports member = ∅) ∧ (0 < q → accepted q reports = {chosen}ᶜ) := by
  refine ⟨fun member => if member ∈ liars then {chosen}ᶜ else ∅, fun member not_liar => ite_eq_right not_liar, ?_⟩
  intro positive
  ext x
  rw [mem_accepted, mem_compl, mem_singleton]
  constructor
  · intro many same
    obtain ⟨member, mem⟩ := card_pos.mp (positive.trans_le many)
    rw [mem_filter] at mem
    have := mem.2
    split_ifs at this <;> simp [same] at this
  · intro other
    refine enough.trans (card_le_card fun member liar => mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rw [ite_eq_left liar]
    simpa using other

/-- Nobody lies, `early` have reported all that is false from the beginning, and only `last` can still report. -/
structure LastVoice (early : Finset ι) (last : ι) (truth : α) (reports : ℕ → ι → Finset α) : Prop where
  honest : ∀ round member, truth ∉ reports round member
  others : ∀ round, ∀ member ≠ last, reports round member = if member ∈ early then {truth}ᶜ else ∅

/-- **What a quorum leaves over is the choice of the moment.**  Let `q - 1` members have reported all that is false from
the beginning.  One more member, who also says only what is true, then decides alone what is accepted and when.  It can
carry out every plan that a source of true facts can carry out. -/
theorem timing_is_left {q : ℕ} {early : Finset ι} (almost : #early + 1 = q) {last : ι} (another : last ∉ early)
    {plan : ℕ → Finset α} (consistent : Consistent plan) :
    ∃ (truth : α) (reports : ℕ → ι → Finset α), LastVoice early last truth reports ∧
      (fun round => accepted q (reports round)) = plan := by
  obtain ⟨truth, survives⟩ := consistent.exists_survivor
  let reports (round : ℕ) (member : ι) : Finset α :=
    if member = last then plan round else if member ∈ early then {truth}ᶜ else ∅
  refine ⟨truth, reports, ⟨?_, ?_⟩, ?_⟩
  · intro round member
    simp only [reports]
    split_ifs
    · exact survives round
    · simp
    · simp
  · intro round member not_last
    simp only [reports, ite_eq_right not_last]
  -- the early members and the last one are just enough
  · ext round x
    rw [mem_accepted]
    constructor
    · intro many
      by_contra not_now
      have : ({member | x ∈ reports round member} : Finset ι) ⊆ early := by
        intro member mem
        rw [mem_filter] at mem
        by_contra late
        have := mem.2
        simp only [reports] at this
        split_ifs at this with is_last
        · exact not_now this
        · simp at this
      have := card_le_card this
      omega
    · intro now
      have false_picture : x ≠ truth := fun same => survives round (same ▸ now)
      have : insert last early ⊆ ({member | x ∈ reports round member} : Finset ι) := by
        intro member mem
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [reports]
        rcases mem_insert.mp mem with rfl | mem
        · rwa [ite_eq_left rfl]
        · rw [ite_eq_right (show member ≠ last from fun is_last => another (is_last ▸ mem)), ite_eq_left mem]
          simpa using false_picture
      have := card_le_card this
      rw [card_insert_of_notMem another] at this
      omega

/-- The last voice forces `N - 1` changes on a listener whose picture it sees or can predict. -/
theorem timing_moves_one [Nonempty α] {q : ℕ} {early : Finset ι} (almost : #early + 1 = q) {last : ι}
    (another : last ∉ early) {rule : List (Finset α) → α} (sound : Sound rule) :
    ∃ (truth : α) (reports : ℕ → ι → Finset α), LastVoice early last truth reports ∧
      forced rule (fun round => accepted q (reports round)) (Fintype.card α - 1) = Fintype.card α - 1 := by
  obtain ⟨consistent, all⟩ := chase_forces sound
  obtain ⟨truth, reports, voice, same⟩ := timing_is_left almost another consistent
  exact ⟨truth, reports, voice, by rw [same]; exact all⟩

/-- Whatever coins a listener tosses, the last voice forces `H N - 1` changes on average, without seeing anything. -/
theorem timing_moves_a_toss [Nonempty α] {q : ℕ} {early : Finset ι} (almost : #early + 1 = q) {last : ι}
    (another : last ∉ early) {Ω : Type*} [Fintype Ω] {chance : Ω → ℚ} (total : ∑ o, chance o = 1)
    {rule : Ω → List (Finset α) → α} (sound : ∀ o, Sound (rule o)) :
    ∃ (truth : α) (reports : ℕ → ι → Finset α), LastVoice early last truth reports ∧
      harmonic (Fintype.card α) - 1 ≤
        ∑ o, chance o * forced (rule o) (fun round => accepted q (reports round)) (Fintype.card α - 1) := by
  obtain ⟨order, price⟩ := no_toss_does_better total sound
  obtain ⟨truth, reports, voice, same⟩ := timing_is_left almost another (consistent_inOrder order)
  exact ⟨truth, reports, voice, by rw [same]; exact price⟩

/-- The last voice makes a crowd that hides nothing pay the whole price of a crowd. -/
theorem timing_moves_a_crowd [Nonempty α] {q : ℕ} {early : Finset ι} (almost : #early + 1 = q) {last : ι}
    (another : last ∉ early) {β : Type*} [Fintype β] {hold : β → List (Finset α) → α}
    (sound : ∀ listener, Sound (hold listener)) :
    ∃ (truth : α) (reports : ℕ → ι → Finset α), LastVoice early last truth reports ∧
      crowdPrice (Fintype.card β) (Fintype.card α) ≤
        moves hold (fun round => accepted q (reports round)) (Fintype.card α - 1) := by
  obtain ⟨plan, consistent, price⟩ := crowd_pays sound
  obtain ⟨truth, reports, voice, same⟩ := timing_is_left almost another consistent
  exact ⟨truth, reports, voice, by rw [same]; exact price⟩

end Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGame
