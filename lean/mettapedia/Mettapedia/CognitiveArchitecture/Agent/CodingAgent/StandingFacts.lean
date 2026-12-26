module

public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.StoredPrefixes

/-!
# Facts that change while an agent works

Beside its conversation an agent is told how things stand: the time, its goals, the state of its
projects, what it may do. Such facts change while it works. They can be shown anew at the end of
every request and dropped in the next, or they can be said in the conversation and left standing
there. `StoredPrefixes` says what either way costs with a prefix cache. This file says what has to
be said, and which way is cheaper.

**What has to be said.** A reader takes the last thing said about a fact for its value. It is right
at every step exactly if each fact is said at the beginning, whenever it has changed, and whenever
the conversation is begun anew, as after a fold of its older part into a summary (`right_iff`).
Nothing has to be repeated in between. Two of the three conditions are easily forgotten:

* a fact that stood in the part that was folded and has not changed since is lost until it changes
  (`lost_after_fresh`);
* that a fact no longer holds is a change as well. Silence can mean one thing only (`readable_iff`,
  `one_silence`): where facts are shown anew in every request it means that there is nothing to
  show, and where they are said once it means that nothing has changed. A layout that is silent in
  both cases can be read by nobody.

A long fact, such as the instructions an agent works by, is said by its differences. Saying every
part that has changed, whole and under its heading, can be read (`parts_readable`), and is silent
exactly if nothing has changed (`parts_silent_iff`). Saying which lines are new and which are gone
cannot: a line that was moved, or is said twice, goes unnoticed (`lines_not_readable`).

**What it costs.** `SameWork` is one piece of work under both layouts, with the same answers and
the same events between them; every piece of work has both (`exists_sameWork`). With the prices
`hit` for an item that is served and `miss` for one that is read again:

* a tail that is dropped costs, beside its own length, the last answer at every step: `miss - hit`
  for each of its items, however short the tail is (`SameWork.tail_costs_the_answer`). This holds
  for providers that keep answers with their requests;
* keeping adds the reading of all that was stated so far, at the price `hit`, and the new
  statements. It saves the reading of the last answer and of the tail, at the price `miss`. The
  sums of the two decide (`SameWork.keep_pays_iff`, and `SameWork.keep_pays_iff_of_requests` for
  providers that keep no answers);
* in a steady stretch of `n` steps without a fold the cost of keeping grows with the square of `n`,
  its benefit with `n`. So how much may be new at every step falls with the length of the stretch
  (`pays_iff`). Facts that do not change are never cheaper to repeat (`pays_of_unchanged`), facts
  that change are, once a stretch is long enough (`not_pays_of_long`);
* an agent that works without end folds its conversation whenever it has grown by some `R`. In the
  long run what stays is then not read more than what does not, since the conversation always grows
  to the same size. It brings the next fold sooner instead (`keep_pays_between_folds`). So how much
  may be new at every step does not fall with the length of the work, and at the prices of the
  examples it is about two thirds of the facts;
* a fact that is wholly new at every step is never cheaper to keep where answers are not kept
  (`not_pays_of_new`, `not_pays_between_folds_of_new`);
* of all ways to keep some facts and to repeat others, the best is one of two: repeat nothing, or
  decide each fact by itself (`best_mix`, `best_price`). In between there is nothing to win, since
  the first repeated fact already costs the answers.

Assumed is that the answers are the same under both layouts. Whether a model works better with a
fact at the end of the request than further up is an empirical question outside this file.
`right_iff` allows for saying a fact again whenever one likes, and the sums then count it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.Agent.CodingAgent.StandingFacts

open StoredPrefixes Finset

universe u v w

/-! ## When a fact has to be said -/

section Saying

variable {ι : Type u} {β : Type v} [DecidableEq ι]
variable (value : ℕ → ι → β) (said : ℕ → Finset ι) (fresh : ℕ → Prop) [DecidablePred fresh]

/-- What somebody who reads the conversation takes the fact `x` to be at step `i`: the last thing
said about it. Step `i` says the facts in `said i`, with the values they have. At a `fresh` step
the conversation is begun anew, and what was said before is no longer in it. -/
def known : ℕ → ι → Option β
  | 0, x => if x ∈ said 0 then some (value 0 x) else none
  | i + 1, x =>
    if x ∈ said (i + 1) then some (value (i + 1) x)
    else if fresh (i + 1) then none else known i x

/-- The reader is right at every step about every fact. -/
def Right : Prop := ∀ i x, known value said fresh i x = some (value i x)

/-- **When a fact has to be said**: at the beginning, after the conversation was begun anew, and
when it has changed. Nothing less keeps the reader right, and nothing more is needed. -/
theorem right_iff :
    Right value said fresh ↔
      (∀ x, x ∈ said 0) ∧
        ∀ i x, (fresh (i + 1) ∨ value (i + 1) x ≠ value i x) → x ∈ said (i + 1) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun i x hx => ?_⟩
    · by_contra hn
      have := h 0 x
      simp [known, hn] at this
    · by_contra hn
      have hs := h (i + 1) x
      simp only [known, hn, ite_false] at hs
      rcases hx with hf | hv
      · simp [hf] at hs
      · split at hs
        · simp at hs
        · rw [h i x] at hs
          exact hv (Option.some.inj hs).symm
  · rintro ⟨h0, hs⟩ i
    induction i with
    | zero => intro x; simp [known, h0 x]
    | succ i ih =>
      intro x
      by_cases hx : x ∈ said (i + 1)
      · simp [known, hx]
      · have hn := mt (hs i x) hx
        rw [not_or, not_not] at hn
        simp [known, hx, hn.1, ih x, hn.2]

/-- A fact that is not said when the conversation is begun anew is lost to the reader until it is
said again. -/
theorem lost_after_fresh {i : ℕ} {x : ι} (hf : fresh (i + 1)) (hx : x ∉ said (i + 1)) :
    ∀ n, (∀ j, i + 1 < j → j ≤ i + 1 + n → x ∉ said j) → known value said fresh (i + 1 + n) x = none
  | 0, _ => by simp [known, hx, hf]
  | n + 1, hn => by
    have h1 := hn (i + 1 + n + 1) (by omega) (by omega)
    have h2 := lost_after_fresh hf hx n fun j hj hj' => hn j hj (by omega)
    show known value said fresh (i + 1 + n + 1) x = none
    simp [known, h1, h2]

/-- **What can be read at all.** Let `say v v'` be what is said of a fact that had the value `v`
and now has the value `v'`, with `none` where nothing is said. Somebody who knows the old value can
tell the new one, whatever it is, exactly if no two new values are treated alike. -/
theorem readable_iff {β : Type u} {ω : Type v} [Nonempty β] (say : β → β → Option ω) :
    (∃ read : β → Option ω → β, ∀ v v', read v (say v v') = v') ↔
      ∀ v, Function.Injective (say v) := by
  constructor
  · rintro ⟨read, h⟩ v a b hab
    rw [← h v a, hab, h v b]
  · intro h
    exact ⟨fun v => Function.invFun (say v), fun v => Function.leftInverse_invFun (h v)⟩

/-- **Silence can mean one thing only**: that nothing has changed, or that the fact no longer
holds, but not both. -/
theorem one_silence {β : Type u} {ω : Type v} {say : β → β → Option ω}
    {read : β → Option ω → β} (h : ∀ v v', read v (say v v') = v') {v a b : β}
    (ha : say v a = none) (hb : say v b = none) : a = b := by
  rw [← h v a, ha, ← hb, h v b]

/-! ### Long facts, said by their differences -/

/-- What changed in a fact that consists of parts, each under its heading: every part that differs,
as it is now. -/
def parts {κ : Type u} {γ : Type v} [DecidableEq γ] (v v' : κ → γ) : κ → Option γ :=
  fun h => if v' h = v h then none else some (v' h)

/-- **Whoever knows the old parts and is told those that changed knows the new ones.** -/
theorem parts_readable {κ : Type u} {γ : Type v} [DecidableEq γ] (v v' : κ → γ) :
    (fun h => (parts v v' h).getD (v h)) = v' := by
  funext h
  by_cases hh : v' h = v h <;> simp [parts, hh]

/-- Nothing is told exactly if nothing has changed. -/
theorem parts_silent_iff {κ : Type u} {γ : Type v} [DecidableEq γ] (v v' : κ → γ) :
    (∀ h, parts v v' h = none) ↔ v' = v := by
  simp [parts, funext_iff]

/-- What changed in a text if it is compared by the lines that occur in it: the new ones, and those
that are gone. -/
def lines {γ : Type u} [DecidableEq γ] (v v' : List γ) : List γ × List γ :=
  (v'.filter (· ∉ v), v.filter (· ∉ v'))

/-- **The new text cannot be read from that**: where a text has two different lines, exchanging them
is told like no change at all. -/
theorem lines_not_readable {γ : Type u} [DecidableEq γ] [Nontrivial γ]
    (read : List γ → List γ × List γ → List γ) : ∃ v v', read v (lines v v') ≠ v' := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne γ
  by_contra h
  push Not at h
  have same := h [a, b] [a, b]
  have moved := h [a, b] [b, a]
  have : lines [a, b] [a, b] = lines [a, b] [b, a] := by simp [lines]
  rw [this, moved] at same
  simp [hab.symm] at same

end Saying

/-! ## What it costs to keep a statement, and to repeat it -/

section Costs

variable {α : Type w} [DecidableEq α]

/-- One piece of work under two layouts. The answers and what came between them are the same.
`kept` says facts by the way and leaves them where they were said: `stated i` at step `i`. `rep`
shows the facts in a tail at the end of each request and drops it in the next. -/
structure SameWork (kept rep : Run α) (conv tail came stated : ℕ → List α) : Prop where
  first : kept.request 0 = conv 0 ++ stated 0
  kept_extends : kept.Extends fun i => came i ++ stated (i + 1)
  rep_drops : rep.Drops conv tail came
  answers : ∀ i, kept.answer i = rep.answer i

variable {kept rep : Run α} {conv tail came stated : ℕ → List α}

omit [DecidableEq α] in
/-- The kept conversation is the bare one with everything that was ever stated. -/
theorem SameWork.request_length (h : SameWork kept rep conv tail came stated) (i : ℕ) :
    (kept.request i).length = (conv i).length + ∑ j ∈ range (i + 1), (stated j).length := by
  induction i with
  | zero => simp [h.first]
  | succ i ih =>
    rw [h.kept_extends i, sum_range_succ, Run.exchange, h.rep_drops.goes_on i, ← h.answers i]
    simp only [List.length_append, ih]
    omega

/-- A step of the kept layout with a provider that keeps whole exchanges. -/
theorem SameWork.cost_kept (h : SameWork kept rep conv tail came stated) (pr : Prices)
    {store : List (List α)} {i : ℕ} (ho : kept.Honest store (i + 1))
    (hk : kept.exchange i ∈ store) :
    cost pr store (kept.request (i + 1)) =
      pr.hit * ((conv i).length + ∑ j ∈ range (i + 1), (stated j).length + (rep.answer i).length) +
        pr.miss * ((came i).length + (stated (i + 1)).length) := by
  have hp := h.kept_extends.paid_eq ho hk
  have hs := served_add_paid store (kept.request (i + 1))
  have hl : (kept.request (i + 1)).length =
      (kept.request i).length + (kept.answer i).length + (came i ++ stated (i + 1)).length := by
    rw [h.kept_extends i, Run.exchange]
    simp only [List.length_append]
  rw [h.request_length i, h.answers i] at hl
  have hserved : served store (kept.request (i + 1)) =
      (conv i).length + ∑ j ∈ range (i + 1), (stated j).length + (rep.answer i).length := by omega
  rw [cost, hserved, hp, List.length_append]

/-- A step of the kept layout with a provider that keeps requests but no answers. -/
theorem SameWork.cost_kept_of_requests (h : SameWork kept rep conv tail came stated) (pr : Prices)
    {store : List (List α)} {i : ℕ} (ho : ∀ u ∈ store, ∃ j < i + 1, u <+: kept.request j)
    (hk : kept.request i ∈ store) :
    cost pr store (kept.request (i + 1)) =
      pr.hit * ((conv i).length + ∑ j ∈ range (i + 1), (stated j).length) +
        pr.miss * ((rep.answer i).length + (came i).length + (stated (i + 1)).length) := by
  have hp := h.kept_extends.paid_of_requests ho hk
  have hs := served_add_paid store (kept.request (i + 1))
  have hl : (kept.request (i + 1)).length =
      (kept.request i).length + (kept.answer i).length + (came i ++ stated (i + 1)).length := by
    rw [h.kept_extends i, Run.exchange]
    simp only [List.length_append]
  rw [h.request_length i] at hl
  rw [h.answers i] at hl hp
  have hserved : served store (kept.request (i + 1)) =
      (conv i).length + ∑ j ∈ range (i + 1), (stated j).length := by omega
  rw [cost, hserved, hp, List.length_append, Nat.add_assoc]

/-- A step of the repeating layout, with a provider that was asked to keep the bare conversation.
-/
theorem SameWork.cost_repeated (h : SameWork kept rep conv tail came stated) (pr : Prices)
    {store : List (List α)} {i : ℕ} (ho : rep.Honest store (i + 1)) (hk : conv i ∈ store) :
    cost pr store (rep.request (i + 1)) =
      pr.hit * (conv i).length +
        pr.miss * ((rep.answer i).length + (came i).length + (tail (i + 1)).length) := by
  have hp := h.rep_drops.paid_eq ho hk
  have hs := served_add_paid store (rep.request (i + 1))
  have hl := h.rep_drops.request_length i
  have hserved : served store (rep.request (i + 1)) = (conv i).length := by omega
  rw [cost, hserved, hp]

/-! ### Every piece of work has both layouts -/

/-- The conversation without any facts. -/
def bare (c₀ : List α) (answer came : ℕ → List α) : ℕ → List α
  | 0 => c₀
  | i + 1 => bare c₀ answer came i ++ answer i ++ came i

/-- The requests of the kept layout. -/
def keptRequest (c₀ : List α) (answer came stated : ℕ → List α) : ℕ → List α
  | 0 => c₀ ++ stated 0
  | i + 1 => keptRequest c₀ answer came stated i ++ answer i ++ (came i ++ stated (i + 1))

omit [DecidableEq α] in
/-- For any beginning, answers, events, statements and tails there is the work under both layouts.
-/
theorem exists_sameWork (c₀ : List α) (answer came stated tail : ℕ → List α)
    (hd : ∀ i, ∃ v a t s, tail i = v :: t ∧ answer i = a :: s ∧ v ≠ a) :
    SameWork ⟨keptRequest c₀ answer came stated, answer⟩
      ⟨fun i => bare c₀ answer came i ++ tail i, answer⟩
      (bare c₀ answer came) tail came stated where
  first := rfl
  kept_extends := fun _ => rfl
  rep_drops := ⟨fun _ => rfl, fun _ => rfl, hd⟩
  answers := fun _ => rfl

omit [DecidableEq α] in
/-- What a provider keeps that was asked to keep the bare conversation beside everything whole. -/
theorem SameWork.marked_honest (h : SameWork kept rep conv tail came stated) (i : ℕ) :
    rep.Honest (conv i :: rep.whole (i + 1)) (i + 1) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · refine ⟨i, by omega, ?_⟩
    rw [Run.exchange, h.rep_drops.request i, List.append_assoc]
    exact List.prefix_append _ _
  · exact rep.whole_honest (i + 1) u hu

/-! ### The whole stretch -/

theorem sum_le_iff {A B C D : ℕ → ℕ} (h : ∀ i, A i + D i = B i + C i) (n : ℕ) :
    ∑ i ∈ range n, A i ≤ ∑ i ∈ range n, B i ↔ ∑ i ∈ range n, C i ≤ ∑ i ∈ range n, D i := by
  have : ∑ i ∈ range n, A i + ∑ i ∈ range n, D i = ∑ i ∈ range n, B i + ∑ i ∈ range n, C i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => h i
  omega

/-- **When keeping is cheaper.** Over `n` steps the kept layout costs no more than the repeating
one exactly if what it adds costs no more than what it saves. It adds, at every step, the reading
from the store of all that was stated so far and of the last answer, and the new statements. It
saves reading the last answer and the tail at full price. -/
theorem SameWork.keep_pays_iff (h : SameWork kept rep conv tail came stated) (pr : Prices)
    {S S' : ℕ → List (List α)}
    (ho : ∀ i, kept.Honest (S i) (i + 1)) (hk : ∀ i, kept.exchange i ∈ S i)
    (ho' : ∀ i, rep.Honest (S' i) (i + 1)) (hk' : ∀ i, conv i ∈ S' i) (n : ℕ) :
    ∑ i ∈ range n, cost pr (S i) (kept.request (i + 1)) ≤
        ∑ i ∈ range n, cost pr (S' i) (rep.request (i + 1)) ↔
      ∑ i ∈ range n,
          (pr.hit * (∑ j ∈ range (i + 1), (stated j).length + (rep.answer i).length) +
            pr.miss * (stated (i + 1)).length) ≤
        ∑ i ∈ range n, pr.miss * ((rep.answer i).length + (tail (i + 1)).length) := by
  refine sum_le_iff (fun i => ?_) n
  rw [h.cost_kept pr (ho i) (hk i), h.cost_repeated pr (ho' i) (hk' i)]
  ring

/-- The comparison for the two stores that such a provider has at every step. -/
theorem SameWork.keep_pays_iff_whole (h : SameWork kept rep conv tail came stated) (pr : Prices)
    (n : ℕ) :
    ∑ i ∈ range n, cost pr (kept.whole (i + 1)) (kept.request (i + 1)) ≤
        ∑ i ∈ range n, cost pr (conv i :: rep.whole (i + 1)) (rep.request (i + 1)) ↔
      ∑ i ∈ range n,
          (pr.hit * (∑ j ∈ range (i + 1), (stated j).length + (rep.answer i).length) +
            pr.miss * (stated (i + 1)).length) ≤
        ∑ i ∈ range n, pr.miss * ((rep.answer i).length + (tail (i + 1)).length) :=
  h.keep_pays_iff pr (fun i => kept.whole_honest (i + 1))
    (fun i => (kept.mem_whole).mpr ⟨i, by omega, .inr rfl⟩) h.marked_honest
    (fun _ => List.mem_cons_self ..) n

/-- The same with a provider that keeps requests but no answers. Both layouts then read the last
answer at full price, and keeping saves the tail alone. -/
theorem SameWork.keep_pays_iff_of_requests (h : SameWork kept rep conv tail came stated)
    (pr : Prices) {S S' : ℕ → List (List α)}
    (ho : ∀ i, ∀ u ∈ S i, ∃ j < i + 1, u <+: kept.request j) (hk : ∀ i, kept.request i ∈ S i)
    (ho' : ∀ i, rep.Honest (S' i) (i + 1)) (hk' : ∀ i, conv i ∈ S' i) (n : ℕ) :
    ∑ i ∈ range n, cost pr (S i) (kept.request (i + 1)) ≤
        ∑ i ∈ range n, cost pr (S' i) (rep.request (i + 1)) ↔
      ∑ i ∈ range n, (pr.hit * ∑ j ∈ range (i + 1), (stated j).length +
          pr.miss * (stated (i + 1)).length) ≤
        ∑ i ∈ range n, pr.miss * (tail (i + 1)).length := by
  refine sum_le_iff (fun i => ?_) n
  rw [h.cost_kept_of_requests pr (ho i) (hk i), h.cost_repeated pr (ho' i) (hk' i)]
  ring

/-- **The shortest tail costs the last answer.** Beside its own length, a tail that is dropped,
even of one item, costs at every step the difference between reading the last answer again and
having it served. The comparison is with the same work in which nothing is said. -/
theorem SameWork.tail_costs_the_answer (h : SameWork kept rep conv tail came fun _ => [])
    (pr : Prices) {store store' : List (List α)} {i : ℕ}
    (ho : kept.Honest store (i + 1)) (hk : kept.exchange i ∈ store)
    (ho' : rep.Honest store' (i + 1)) (hk' : conv i ∈ store') :
    cost pr store (kept.request (i + 1)) + (pr.miss - pr.hit) * (rep.answer i).length +
        pr.miss * (tail (i + 1)).length =
      cost pr store' (rep.request (i + 1)) := by
  rw [h.cost_kept pr ho hk, h.cost_repeated pr ho' hk']
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le pr.le
  rw [hd]
  simp only [List.length_nil, sum_const_zero, Nat.add_zero, Nat.add_sub_cancel_left]
  ring

end Costs

/-! ## A steady stretch -/

/-- What keeping adds and what it saves over `n` steps, where all facts together have the size `f`,
`c` of it is said again at every step because it changed, and the provider holds `w` items of every
answer. -/
def Pays (pr : Prices) (f c w n : ℕ) : Prop :=
  ∑ i ∈ range n, (pr.hit * (f + i * c + w) + pr.miss * c) ≤ ∑ _i ∈ range n, pr.miss * (w + f)

/-- **The length of a stretch decides.** What was stated is read again at every later step, so the
price of keeping grows with the square of the stretch, and its benefit only with the stretch.
Keeping pays exactly if the part that is new at every step is small enough against all that would
be read again, and the longer the stretch, the smaller it has to be. -/
theorem pays_iff (pr : Prices) (f c w : ℕ) {n : ℕ} (hn : 0 < n) :
    Pays pr f c w n ↔
      c * (pr.hit * (n - 1) + 2 * pr.miss) ≤ 2 * (pr.miss - pr.hit) * (f + w) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le pr.le
  have hs : ∑ i ∈ range n, (pr.hit * (f + i * c + w) + pr.miss * c) =
      n * (pr.hit * (f + w) + pr.miss * c) + pr.hit * c * ∑ i ∈ range n, i := by
    rw [mul_sum, ← smul_eq_mul n, ← card_range n, ← sum_const, card_range, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hg : (∑ i ∈ range n, i) * 2 = n * (n - 1) := sum_range_id_mul_two n
  have hl : 2 * (n * (pr.hit * (f + w) + pr.miss * c) + pr.hit * c * ∑ i ∈ range n, i) =
      n * (c * (pr.hit * (n - 1) + 2 * pr.miss) + 2 * pr.hit * (f + w)) := by
    calc _ = 2 * (n * (pr.hit * (f + w) + pr.miss * c)) +
          pr.hit * c * ((∑ i ∈ range n, i) * 2) := by ring
      _ = _ := by rw [hg]; ring
  have hr : 2 * (n * (pr.miss * (w + f))) =
      n * (2 * (pr.miss - pr.hit) * (f + w) + 2 * pr.hit * (f + w)) := by
    rw [hd, Nat.add_sub_cancel_left]
    ring
  unfold Pays
  rw [hs, sum_const, card_range, smul_eq_mul, ← Nat.mul_le_mul_left_iff (Nat.two_pos), hl, hr,
    Nat.mul_le_mul_left_iff hn, Nat.add_le_add_iff_right]

/-- Facts that do not change are never cheaper to repeat. -/
theorem pays_of_unchanged (pr : Prices) (f w n : ℕ) : Pays pr f 0 w n := by
  refine sum_le_sum fun i _ => ?_
  have := Nat.mul_le_mul_right (f + w) pr.le
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [Nat.add_comm w f]
  exact this

/-- A fact that is new at every step, such as a clock, is never cheaper to keep if the provider
holds no answers. -/
theorem not_pays_of_new (pr : Prices) (hh : 0 < pr.hit) {f n : ℕ} (hf : 0 < f) (hn : 0 < n) :
    ¬ Pays pr f f 0 n := by
  rw [pays_iff pr f f 0 hn, not_le, Nat.add_zero, Nat.mul_comm f]
  refine Nat.mul_lt_mul_of_pos_right ?_ hf
  have := pr.le
  omega

/-- Where anything changes at every step, repeating is cheaper in a stretch that is long enough. -/
theorem not_pays_of_long (pr : Prices) (hh : 0 < pr.hit) (f w : ℕ) {c n : ℕ} (hc : 0 < c)
    (hn : 2 * (pr.miss - pr.hit) * (f + w) < n) : ¬ Pays pr f c w n := by
  rw [pays_iff pr f c w (by omega), not_le]
  have h1 : n - 1 ≤ pr.hit * (n - 1) := Nat.le_mul_of_pos_left _ hh
  have h2 : pr.hit * (n - 1) + 2 * pr.miss ≤ c * (pr.hit * (n - 1) + 2 * pr.miss) :=
    Nat.le_mul_of_pos_left _ hc
  have := pr.le
  omega

/-! ## Work without end -/

/-- One round of an agent that works without end. After a fold `b` items are served at the first
step and `x` more at every later one. Every step reads `p` items at full price, and after `n` steps
the conversation is folded, at the price `F`. These are the prices of requests of steady sizes
(`SameWork.round_kept`, `SameWork.round_repeated`). -/
def round (pr : Prices) (b x p F n : ℕ) : ℕ :=
  ∑ i ∈ range n, (pr.hit * (b + i * x) + pr.miss * p) + F

theorem round_eq (pr : Prices) (b x p F n : ℕ) :
    2 * round pr b x p F n =
      n * (2 * (pr.hit * b + pr.miss * p) + pr.hit * x * (n - 1)) + 2 * F := by
  have hs : ∑ i ∈ range n, (pr.hit * (b + i * x) + pr.miss * p) =
      n * (pr.hit * b + pr.miss * p) + pr.hit * x * ∑ i ∈ range n, i := by
    rw [mul_sum, ← smul_eq_mul n, ← card_range n, ← sum_const, card_range, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hg : (∑ i ∈ range n, i) * 2 = n * (n - 1) := sum_range_id_mul_two n
  unfold round
  rw [hs]
  calc _ = n * (2 * (pr.hit * b + pr.miss * p)) +
        pr.hit * x * ((∑ i ∈ range n, i) * 2) + 2 * F := by ring
    _ = _ := by rw [hg]; ring

section Rounds

variable {α : Type w} [DecidableEq α] {kept rep : Run α} {conv tail came stated : ℕ → List α}

/-- The prices of the requests of the kept layout, where all answers have the size `a`, what comes
between them `m`, the facts at the beginning `f` and what is new of them at each step `c`, are
those of a round. -/
theorem SameWork.round_kept (h : SameWork kept rep conv tail came stated) (pr : Prices)
    {S : ℕ → List (List α)} (ho : ∀ i, kept.Honest (S i) (i + 1)) (hk : ∀ i, kept.exchange i ∈ S i)
    {B f a m c : ℕ} (hB : (conv 0).length = B) (hf : (stated 0).length = f)
    (ha : ∀ i, (rep.answer i).length = a) (hm : ∀ i, (came i).length = m)
    (hc : ∀ i, (stated (i + 1)).length = c) (F n : ℕ) :
    ∑ i ∈ range n, cost pr (S i) (kept.request (i + 1)) + F =
      round pr (B + f + a) (a + m + c) (m + c) F n := by
  have hconv : ∀ i, (conv i).length = B + i * (a + m) := by
    intro i
    induction i with
    | zero => simp [hB]
    | succ i ih =>
      rw [h.rep_drops.goes_on i, List.length_append, List.length_append, ih, ha, hm, Nat.succ_mul]
      omega
  have hst : ∀ i, ∑ j ∈ range (i + 1), (stated j).length = f + i * c := by
    intro i
    induction i with
    | zero => simp [hf]
    | succ i ih => rw [sum_range_succ, ih, hc, Nat.succ_mul, Nat.add_assoc]
  unfold round
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [h.cost_kept pr (ho i) (hk i), hconv, hst, ha, hm, hc]
  ring

/-- So are those of the repeating layout. -/
theorem SameWork.round_repeated (h : SameWork kept rep conv tail came stated) (pr : Prices)
    {S : ℕ → List (List α)} (ho : ∀ i, rep.Honest (S i) (i + 1)) (hk : ∀ i, conv i ∈ S i)
    {B f a m : ℕ} (hB : (conv 0).length = B) (hf : ∀ i, (tail (i + 1)).length = f)
    (ha : ∀ i, (rep.answer i).length = a) (hm : ∀ i, (came i).length = m) (F n : ℕ) :
    ∑ i ∈ range n, cost pr (S i) (rep.request (i + 1)) + F =
      round pr B (a + m) (a + m + f) F n := by
  have hconv : ∀ i, (conv i).length = B + i * (a + m) := by
    intro i
    induction i with
    | zero => simp [hB]
    | succ i ih =>
      rw [h.rep_drops.goes_on i, List.length_append, List.length_append, ih, ha, hm, Nat.succ_mul]
      omega
  unfold round
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [h.cost_repeated pr (ho i) (hk i), hconv, ha, hm, hf]

end Rounds

/-- **Where the conversation is folded, what stays costs folds and not reading.** A fold is made
whenever the conversation has grown by `R`. Every step adds `a` items and reads `m` of them at full
price.

If the facts are repeated, a step reads the last answer and the facts as well, and a round has `n'`
steps. If they are kept, all of them are said anew after a fold, which costs their reading and
takes up room. A step then reads what is new, `c`, which stays, and a round has `n` steps.

The two sides compare the price of a step on the average. Divided by `2 * n * R`, the condition
says that `c * (miss + F / R - hit / 2) + f * (miss + F / R) / n` is at most
`(miss - hit) * w + (miss - hit / 2) * f`. The conversation always grows to the same size, so what
is kept does not make it longer on the average. It makes the rounds shorter. -/
theorem keep_pays_between_folds (pr : Prices) {a c w m f B F R n n' : ℕ} (hR : 0 < R)
    (hn0 : 0 < n) (hn : f + n * (a + c) = R) (hn' : n' * a = R) :
    n' * round pr (B + f + w) (a + c) (m + c) (F + pr.miss * f) n ≤
        n * round pr B a (w + m + f) F n' ↔
      n * (2 * c * (pr.miss * R + F) + pr.hit * R * (f + 2 * w)) + 2 * f * (pr.miss * R + F) ≤
        n * (2 * pr.miss * R * (w + f) + pr.hit * R * c) := by
  have hn0' : 0 < n' := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hn'
    omega
  have h1 := round_eq pr (B + f + w) (a + c) (m + c) (F + pr.miss * f) n
  have h2 := round_eq pr B a (w + m + f) F n'
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1 h2
  generalize round pr (B + f + w) (a + c) (m + c) (F + pr.miss * f) (k + 1) = x at h1 ⊢
  generalize round pr B a (w + m + f) F (k' + 1) = y at h2 ⊢
  generalize pr.hit = h at h1 h2 ⊢
  generalize pr.miss = r at h1 h2 ⊢
  zify at h1 h2 hn hn' hR ⊢
  have key : (R : ℤ) * (2 * ((k + 1) * y - (k' + 1) * x)) = (k' + 1) *
      ((k + 1) * (2 * r * R * (w + f) + h * R * c) -
        ((k + 1) * (2 * c * (r * R + F) + h * R * (f + 2 * w)) + 2 * f * (r * R + F))) := by
    linear_combination (R : ℤ) * (k + 1) * h2 - (R : ℤ) * (k' + 1) * h1 -
      (R * (k' + 1) * h * k - (2 * F - h * R) * (k' + 1)) * hn +
      (R * (k + 1) * h * k' - (2 * F - h * R) * (k + 1)) * hn'
  have hk : (0 : ℤ) < k' + 1 := by positivity
  constructor
  · intro hle
    have h3 : (0 : ℤ) ≤ (k' + 1) * ((k + 1) * (2 * r * R * (w + f) + h * R * c) -
        ((k + 1) * (2 * c * (r * R + F) + h * R * (f + 2 * w)) + 2 * f * (r * R + F))) := by
      rw [← key]
      exact mul_nonneg hR.le (by linarith)
    have := nonneg_of_mul_nonneg_right h3 hk
    linarith
  · intro hle
    have h3 : (0 : ℤ) ≤ (R : ℤ) * (2 * ((k + 1) * y - (k' + 1) * x)) := by
      rw [key]
      exact mul_nonneg hk.le (by linarith)
    have := nonneg_of_mul_nonneg_right h3 hR
    linarith

/-- A fact that is new at every step is cheaper to repeat here as well, if the provider holds no
answers. -/
theorem not_pays_between_folds_of_new (pr : Prices) (hp : 0 < pr.miss) {a f m B F R n n' : ℕ}
    (hf : 0 < f) (hR : 0 < R) (hn0 : 0 < n) (hn : f + n * (a + f) = R) (hn' : n' * a = R) :
    n * round pr B a (0 + m + f) F n' <
      n' * round pr (B + f + 0) (a + f) (m + f) (F + pr.miss * f) n := by
  rw [← not_le, keep_pays_between_folds pr hR hn0 hn hn', not_le]
  have h1 : 0 < f * (pr.miss * R) := Nat.mul_pos hf (Nat.mul_pos hp hR)
  nlinarith [Nat.zero_le (n * f * F), Nat.zero_le (f * F)]

/-! ## Some facts kept, others repeated -/

section Mix

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The price of repeating the facts in `R` and keeping the others: `k x` for a kept fact, `r x`
for a repeated one, and once `a`, the reading of the answers, if anything is repeated at all. -/
def mixed (k r : ι → ℕ) (a : ℕ) (R : Finset ι) : ℕ :=
  ∑ x, (if x ∈ R then r x else k x) + if R = ∅ then 0 else a

/-- **Two candidates are enough.** Either nothing is repeated, or each fact is decided by itself.
No other mixture is cheaper than the better of these two. -/
theorem best_mix (k r : ι → ℕ) (a : ℕ) (R : Finset ι) :
    min (mixed k r a ∅) (mixed k r a (univ.filter fun x => r x < k x)) ≤ mixed k r a R := by
  by_cases hR : R = ∅
  · subst hR
    exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    unfold mixed
    have h1 : ∑ x, (if x ∈ univ.filter (fun x => r x < k x) then r x else k x) ≤
        ∑ x, (if x ∈ R then r x else k x) := by
      refine sum_le_sum fun x _ => ?_
      simp only [mem_filter, mem_univ, true_and]
      split <;> split <;> omega
    have h2 : (if univ.filter (fun x => r x < k x) = ∅ then 0 else a) ≤ a := by split <;> omega
    rw [ite_eq_right hR]
    omega

/-- The same for a whole stretch of `n` steps. The sizes of the conversation, of the answers and of
what came between them are given. Fact `x` has the size `size x i` at step `i` and is said there
where `new x i`. The facts in `R` are repeated in a tail, the others are kept. If anything is
repeated, the answers are read again; if nothing is, they are served. -/
structure Facts (ι : Type u) where
  size : ι → ℕ → ℕ
  new : ι → ℕ → Bool

/-- What is said of the fact `x` at step `i`, if it is kept. -/
def Facts.says (F : Facts ι) (x : ι) (i : ℕ) : ℕ := if F.new x i then F.size x i else 0

/-- The price of the stretch. -/
def price (pr : Prices) (conv answer came : ℕ → ℕ) (F : Facts ι) (n : ℕ) (R : Finset ι) : ℕ :=
  ∑ i ∈ range n,
    (pr.hit * (conv i + ∑ j ∈ range (i + 1), ∑ x ∈ Rᶜ, F.says x j +
        if R = ∅ then answer i else 0) +
      pr.miss * ((if R = ∅ then 0 else answer i) + came i + ∑ x ∈ Rᶜ, F.says x (i + 1) +
        ∑ x ∈ R, F.size x (i + 1)))

/-- The share of a kept fact: all that was said of it so far is served at every step, and what is
said anew is read. -/
def keepShare (pr : Prices) (F : Facts ι) (n : ℕ) (x : ι) : ℕ :=
  ∑ i ∈ range n, (pr.hit * ∑ j ∈ range (i + 1), F.says x j + pr.miss * F.says x (i + 1))

/-- The share of a repeated fact. -/
def repeatShare (pr : Prices) (F : Facts ι) (n : ℕ) (x : ι) : ℕ :=
  ∑ i ∈ range n, pr.miss * F.size x (i + 1)

theorem price_eq (pr : Prices) (conv answer came : ℕ → ℕ) (F : Facts ι) (n : ℕ) (R : Finset ι) :
    price pr conv answer came F n R =
      ∑ i ∈ range n, (pr.hit * (conv i + answer i) + pr.miss * came i) +
        mixed (keepShare pr F n) (repeatShare pr F n)
          (∑ i ∈ range n, (pr.miss - pr.hit) * answer i) R := by
  have hk : ∑ x ∈ Rᶜ, keepShare pr F n x =
      ∑ i ∈ range n, (pr.hit * ∑ j ∈ range (i + 1), ∑ x ∈ Rᶜ, F.says x j +
        pr.miss * ∑ x ∈ Rᶜ, F.says x (i + 1)) := by
    unfold keepShare
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib, mul_sum (s := Rᶜ), ← mul_sum, sum_comm]
  have hr : ∑ x ∈ R, repeatShare pr F n x =
      ∑ i ∈ range n, pr.miss * ∑ x ∈ R, F.size x (i + 1) := by
    unfold repeatShare
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  have hs : ∑ x, (if x ∈ R then repeatShare pr F n x else keepShare pr F n x) =
      ∑ x ∈ R, repeatShare pr F n x + ∑ x ∈ Rᶜ, keepShare pr F n x := by
    rw [← sum_add_sum_compl R]
    congr 1
    · exact sum_congr rfl fun x hx => by simp [hx]
    · exact sum_congr rfl fun x hx => by simp [mem_compl.mp hx]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le pr.le
  unfold mixed price
  rw [hs, hk, hr]
  by_cases hR : R = ∅
  · simp only [hR, ite_true, sum_empty, Nat.mul_zero, sum_const_zero, Nat.zero_add, Nat.add_zero,
      compl_empty]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp only [hR, ite_false, Nat.add_zero]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd, Nat.add_sub_cancel_left]
    ring

/-- **How to choose.** Compare two layouts: the one that repeats nothing, and the one that repeats
the facts whose own share is smaller repeated. One of them is the cheapest of all. -/
theorem best_price (pr : Prices) (conv answer came : ℕ → ℕ) (F : Facts ι) (n : ℕ) (R : Finset ι) :
    min (price pr conv answer came F n ∅)
        (price pr conv answer came F n
          (univ.filter fun x => repeatShare pr F n x < keepShare pr F n x)) ≤
      price pr conv answer came F n R := by
  rw [price_eq, price_eq, price_eq pr conv answer came F n R]
  have := best_mix (keepShare pr F n) (repeatShare pr F n)
    (∑ i ∈ range n, (pr.miss - pr.hit) * answer i) R
  omega

end Mix

/-!
## Numbers

`Pays pr f c w n`: facts of size `f`, of which `c` is new at every step, answers of size `w` that
the provider keeps, `n` steps.
-/

section Examples

/-- A fact that held at the first step and no longer holds at the second. If that is not said, the
reader still has the old value, -/
example : known (fun i (_ : Unit) => if i = 0 then some 7 else none)
    (fun i => if i = 0 then {()} else ∅) (fun _ => False) 1 () = some (some 7) := by decide

/-- and if it is said, the right one. -/
example : known (fun i (_ : Unit) => if i = 0 then some 7 else none)
    (fun _ => {()}) (fun _ => False) 1 () = some none := by decide

/-- A short line that is new at every step, answers of 962 items, and prices of 1 and 50. The lines
may stay in the conversation for 1472 steps before repeating would have been cheaper. -/
example : Pays ⟨1, 50, by decide⟩ 64 64 962 1472 ∧ ¬ Pays ⟨1, 50, by decide⟩ 64 64 962 1473 := by
  rw [pays_iff _ _ _ _ (by norm_num), pays_iff _ _ _ _ (by norm_num)]
  decide

/-- Facts of 3500 items of which a tenth is new at every step, no answers kept, and prices of 1 and
10: keeping pays for 161 steps and no longer, -/
example : Pays ⟨1, 10, by decide⟩ 3500 350 0 161 ∧ ¬ Pays ⟨1, 10, by decide⟩ 3500 350 0 162 := by
  rw [pays_iff _ _ _ _ (by norm_num), pays_iff _ _ _ _ (by norm_num)]
  decide

/-- and for 1781 steps if a hundredth is new. -/
example : Pays ⟨1, 10, by decide⟩ 3500 35 0 1781 ∧ ¬ Pays ⟨1, 10, by decide⟩ 3500 35 0 1782 := by
  rw [pays_iff _ _ _ _ (by norm_num), pays_iff _ _ _ _ (by norm_num)]
  decide

/-- The other way round: in a stretch of 240 steps without a fold and at these prices, at most 69
items in a thousand may be new at every step. -/
example : Pays ⟨1, 10, by decide⟩ 1000 69 0 240 ∧ ¬ Pays ⟨1, 10, by decide⟩ 1000 70 0 240 := by
  rw [pays_iff _ _ _ _ (by norm_num), pays_iff _ _ _ _ (by norm_num)]
  decide

/-- Where the conversation is folded it is another matter. Say it is folded at 500000 items to
108000, so that it grows by 392000, 875 at a step, and again prices of 1 and 10. A fold costs
1983000: the conversation served, a question of 300 and the remaining 108000 items read, and a
summary of 8000 written at 50 an item. Then of 3500 items 2233 may be new at every step, for as
long as the work goes on, -/
example (B : ℕ) :
    448 * round ⟨1, 10, by decide⟩ (B + 3500 + 0) (875 + 2233) (875 + 2233)
        (1983000 + 10 * 3500) 125 ≤
      125 * round ⟨1, 10, by decide⟩ B 875 (0 + 875 + 3500) 1983000 448 := by
  rw [keep_pays_between_folds ⟨1, 10, by decide⟩ (R := 392000) (by decide) (by decide) (by decide)
    (by decide)]
  decide

/-- but not 2625. -/
example (B : ℕ) :
    ¬ 448 * round ⟨1, 10, by decide⟩ (B + 3500 + 0) (875 + 2625) (875 + 2625)
        (1983000 + 10 * 3500) 111 ≤
      111 * round ⟨1, 10, by decide⟩ B 875 (0 + 875 + 3500) 1983000 448 := by
  rw [keep_pays_between_folds ⟨1, 10, by decide⟩ (R := 392000) (by decide) (by decide) (by decide)
    (by decide)]
  decide

/-- Two facts, of which the first is cheaper repeated. If the answers are dear, it is kept all the
same; if they cost nothing, it is repeated. -/
example :
    mixed ![5, 1] ![2, 4] 9 ∅ < mixed ![5, 1] ![2, 4] 9 {0} ∧
      mixed ![5, 1] ![2, 4] 0 {0} < mixed ![5, 1] ![2, 4] 0 ∅ := by decide

end Examples

end Mettapedia.CognitiveArchitecture.Agent.CodingAgent.StandingFacts
