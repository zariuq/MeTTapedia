module

public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.StoredPrefixes

/-!
# Asking for a summary of a conversation

When a conversation grows towards the window of a model, its older part is folded into a summary
that a model writes. The request for that summary can be a request of its own: new instructions,
and the older part told again. Or it can be the next message of the conversation itself: the same
beginning, the same tools, everything as it stands, and the question at the end. Independently
built agents have come to the second form. This file says what it is worth, what it depends on, and
where it fails.

With a prefix cache (`StoredPrefixes`) and prices `hit` for a served and `miss` for a read item:

* the next message pays `miss` for its own words alone (`paid_next`), a request of its own for all
  it tells again (`paid_other_start`). With questions of the same length the next message is
  cheaper exactly if `hit * |whole conversation| ≤ miss * |older part|` (`next_le_iff`), which
  holds for every usual pair of prices, as the older part is most of the conversation;
* the beginning has to be the same to the item. If the request leaves the tools out, because a
  summary needs none, it pays for everything behind the gap (`paid_left_out`). If its first item is
  another, because the model is asked for another degree of effort and is told so at the beginning,
  it pays for everything (`paid_other_start`). No provider can make up for either (`paid_ge`);
* it goes on from the whole conversation. A question about the older part alone is served only
  where the provider still holds a sequence that ends there. One that holds the conversation as it
  now stands serves it nothing (`served_newest_only`);
* if the provider holds nothing any more, as after a long pause, the next message is the dearer
  way, by the newer part that it sends along and no more (`cost_next_cold`);
* it needs room: the question and the summary have to fit behind the conversation. If the summary
  is asked for as soon as the conversation is longer than `T`, and a step adds at most `g`, there
  is always room exactly if `T + g + |question| + |summary| ≤ window` (`room_iff`). A conversation
  that has already outgrown the window cannot be summarized this way. It has to be told again in
  parts.

Before asking one can shorten old results in place, which needs no model. That is not free: what
stands behind the first shortened result is read again. Per item of room made it is cheaper than a
fold only if it removes a large share of the conversation (`trim_pays_iff`), about three quarters
of it at the prices of the example below. So trimming first is a choice for what the reader keeps,
not for the price.

`CachePrefix.uncached_rewrite_after_head` covers what comes after a fold: the summary and the part
that was kept are read once at full price, behind a beginning that is still served.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.Agent.CodingAgent.SummaryRequest

open StoredPrefixes
open CachePrefix (lcp lcp_append_left)

universe u

variable {α : Type u} [DecidableEq α]

/-! ## What a request about the conversation shares with it -/

/-- Everything the store holds is a beginning of the conversation `c`. -/
def Of (store : List (List α)) (c : List α) : Prop := ∀ u ∈ store, u <+: c

/-- No provider serves more than what a request has in common with the conversation from the first
item on. -/
theorem paid_ge {store : List (List α)} {c : List α} (h : Of store c) (r : List α) :
    r.length - lcp c r ≤ paid store r := by
  have := served_le_of_lcp (n := lcp c r) fun u hu => ⟨c, h u hu, le_rfl⟩
  unfold paid
  omega

/-- **Asked as the next message.** A request that goes on from the conversation pays for its own
words alone. -/
theorem paid_next {store : List (List α)} {c : List α} (h : Of store c) (hc : c ∈ store)
    (q : List α) : paid store (c ++ q) = q.length := by
  have h1 := le_served hc (List.prefix_append c q)
  have h2 : served store (c ++ q) ≤ c.length := served_le fun u hu _ => (h u hu).length_le
  unfold paid
  rw [List.length_append]
  omega

/-- **Asked in other words from the start.** A request whose first item is another pays for all of
itself, however much of the conversation it tells again. -/
theorem paid_other_start {store : List (List α)} {a b : α} {c r : List α}
    (h : Of store (a :: c)) (hab : a ≠ b) : paid store (b :: r) = r.length + 1 := by
  refine le_antisymm (Nat.sub_le _ _) ?_
  have := paid_ge h (b :: r)
  simpa [lcp, hab] using this

/-- **With a part left out.** If the request leaves out a block near the beginning, such as the
descriptions of the tools, it pays for everything behind the gap. -/
theorem paid_left_out {store : List (List α)} {s rest q : List α} {a b : α} {t r : List α}
    (h : Of store (s ++ (a :: t) ++ rest)) (hr : rest ++ q = b :: r) (hab : a ≠ b) :
    rest.length + q.length ≤ paid store (s ++ rest ++ q) := by
  have := paid_ge h (s ++ rest ++ q)
  rw [List.append_assoc, List.append_assoc, hr, lcp_append_left] at this
  have hl : (rest ++ q).length = r.length + 1 := by rw [hr]; rfl
  simp only [List.length_append] at hl
  simp only [lcp, List.cons_append, hab, ite_false, List.length_append, List.length_cons] at this
  rw [List.append_assoc, hr]
  omega

/-- A provider that holds the conversation only as it stands now serves a request about an older
part of it nothing, unless the request goes on from all of it. -/
theorem served_newest_only {c r : List α} (h : ¬ c <+: r) : served [c] r = 0 := by
  simp [served, h]

/-! ## The two prices -/

/-- The price of asking for the summary as the next message. -/
theorem cost_next (pr : Prices) {store : List (List α)} {c : List α} (h : Of store c)
    (hc : c ∈ store) (q : List α) :
    cost pr store (c ++ q) = pr.hit * c.length + pr.miss * q.length := by
  have h1 := paid_next h hc q
  have h2 := served_add_paid store (c ++ q)
  rw [List.length_append] at h2
  have h3 : served store (c ++ q) = c.length := by omega
  rw [cost, h3, h1]

/-- The price of asking in other words from the start. -/
theorem cost_other_start (pr : Prices) {store : List (List α)} {a b : α} {c r : List α}
    (h : Of store (a :: c)) (hab : a ≠ b) : cost pr store (b :: r) = pr.miss * (r.length + 1) := by
  have h1 := paid_other_start (r := r) h hab
  have h2 := served_add_paid store (b :: r)
  rw [List.length_cons] at h2
  have h3 : served store (b :: r) = 0 := by omega
  rw [cost, h3, h1]
  omega

/-- **When the next message is the cheaper way to ask.** The conversation is `old ++ new`, and the
summary is wanted for `old`. Told again in a request of its own, `old` is read at full price. As
the next message the question has the whole conversation before it, at the price of the store. With
questions of the same length the next message is cheaper exactly if `hit * |old ++ new|` is at most
`miss * |old|`. -/
theorem next_le_iff (pr : Prices) {store : List (List α)} {a b : α} {c old new q q' : List α}
    (hcon : a :: c = old ++ new) (h : Of store (a :: c)) (hc : a :: c ∈ store) (hab : a ≠ b)
    (hq : q.length = (b :: q').length) :
    cost pr store ((a :: c) ++ q) ≤ cost pr store (b :: (q' ++ old)) ↔
      pr.hit * (old ++ new).length ≤ pr.miss * old.length := by
  rw [cost_next pr h hc q, cost_other_start pr h hab, hcon, hq]
  simp only [List.length_append, List.length_cons]
  constructor <;> intro hle <;> nlinarith

/-- If the provider no longer holds anything, the next message costs more than the request of its
own, but only by the newer part, which it sends along. -/
theorem cost_next_cold (pr : Prices) {b : α} {old new q q' : List α}
    (hq : q.length = (b :: q').length) :
    cost pr [] (old ++ new ++ q) = cost pr [] (b :: (q' ++ old)) + pr.miss * new.length := by
  simp only [cost, served, paid, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, List.length_append,
    List.length_cons, hq]
  ring

/-! ## Room for the question and the answer -/

/-- **Where the threshold has to be.** The summary is asked for as soon as the conversation is
longer than `T`. It grows by at most `g` a step, the question has the length `q`, the summary at
most `s`, and the window holds `W`. There is always room exactly if `T + g + q + s ≤ W`. -/
theorem room_iff {T g q s W : ℕ} (hg : 0 < g) :
    (∀ z : ℕ → ℕ, z 0 ≤ T → (∀ i, z (i + 1) ≤ z i + g) →
        ∀ i, (∀ j < i, z j ≤ T) → T < z i → z i + q + s ≤ W) ↔
      T + g + q + s ≤ W := by
  constructor
  · intro h
    have h1 := h (fun i => T + i * g) (by simp)
      (fun i => by show T + (i + 1) * g ≤ T + i * g + g; rw [Nat.succ_mul]; omega) 1
      (fun j hj => by obtain rfl : j = 0 := by omega
                      simp)
      (by show T < T + 1 * g; omega)
    simpa using h1
  · intro h z h0 hz i hj hi
    cases i with
    | zero => omega
    | succ i =>
      have := hz i
      have := hj i (by omega)
      omega

/-! ## Trimming before asking -/

/-- A fold of a conversation of length `T`: the summary (at most `s` long, `out` an item) is asked
for as the next message with a question of length `q`, and the next request reads it and the `keep`
newest items at full price. -/
def foldCost (pr : Prices) (out T q s keep : ℕ) : ℕ :=
  pr.hit * T + pr.miss * q + out * s + pr.miss * (s + keep)

/-- Shortening old results in place needs no model. But what stands behind the first shortened one
is read again: of `T` items the `T - cut` that stay, if the first stands near the beginning. -/
def trimCost (pr : Prices) (T cut : ℕ) : ℕ := pr.miss * (T - cut)

/-- **What trimming has to remove.** Per item of room made, trimming `cut` items is cheaper than a
fold exactly if `cut` is at least the share `miss * room / (fold + miss * room)` of the
conversation, where `room = T - s - keep` is what the fold makes. -/
theorem trim_pays_iff (pr : Prices) (out : ℕ) {T q s keep cut : ℕ} (hcut : cut ≤ T) :
    trimCost pr T cut * (T - s - keep) ≤ foldCost pr out T q s keep * cut ↔
      pr.miss * (T - s - keep) * T ≤
        (foldCost pr out T q s keep + pr.miss * (T - s - keep)) * cut := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcut
  unfold trimCost
  rw [Nat.add_sub_cancel_left]
  constructor <;> intro h <;> nlinarith

/-! ## Numbers -/

section Examples

/-- The conversation is `1 2 3 4 5 6`, where `1` is the beginning and `2` the tools, and `9` is the
question. As the next message it pays for itself, -/
example : paid [[1, 2, 3, 4, 5, 6]] [1, 2, 3, 4, 5, 6, 9] = 1 := by decide

/-- without the tools for everything behind them, -/
example : paid [[1, 2, 3, 4, 5, 6], [1]] [1, 3, 4, 5, 6, 9] = 5 := by decide

/-- and about the first four items alone for all of them, unless a sequence that ends there is
held. -/
example : paid [[1, 2, 3, 4, 5, 6]] [1, 2, 3, 4, 9] = 5 ∧
    paid [[1, 2, 3, 4], [1, 2, 3, 4, 5, 6]] [1, 2, 3, 4, 9] = 1 := by decide

/-- Prices of 1, 50 and 200 for served, read and written items, a conversation of 800000 items of
which the newest 160000 are kept, a question of 300 and a summary of 8000: trimming is cheaper than
a fold, per item of room, from 596016 trimmed items on. -/
example :
    trimCost ⟨1, 50, by decide⟩ 800000 596016 * (800000 - 8000 - 160000) ≤
        foldCost ⟨1, 50, by decide⟩ 200 800000 300 8000 160000 * 596016 ∧
      ¬ trimCost ⟨1, 50, by decide⟩ 800000 596015 * (800000 - 8000 - 160000) ≤
        foldCost ⟨1, 50, by decide⟩ 200 800000 300 8000 160000 * 596015 := by decide

end Examples

end Mettapedia.CognitiveArchitecture.Agent.CodingAgent.SummaryRequest
