module

public import Mettapedia.CognitiveArchitecture.Agent.CodingAgent.CachePrefix

/-!
# Prefix caches that keep whole requests

`CachePrefix` counts what an ideal prefix cache serves: everything up to the first changed item. A
provider holds less than that. It keeps some sequences it has read, whole, and serves a request
from the longest kept sequence that the request begins with. Typically it keeps a request when it
has read it, and the request with its answer when it has written that. Some providers also keep a
sequence at every `q`-th item, or where the request carries a mark.

So two layouts of the same conversation, both with a stable beginning, can cost very different
amounts. In one, every request begins with everything that passed before it (`Run.Extends`). In the
other, every request ends with a tail that the next one drops, such as the time and the state of
the work at that moment (`Run.Drops`).

A store is a list of sequences, `served store r` is the length of the longest one that `r` begins
with, and `paid store r` is the rest of `r`. A store is `Honest` before step `i` if it holds
nothing but beginnings of what has passed. Sequences kept from other conversations are left out:
they can serve the standing text alone, and the longer sequences of this conversation serve that
too.

Proved:

* requests that begin with everything before them pay for what came since and for nothing else
  (`Run.Extends.paid_eq`), and no provider can ask for less (`Run.Extends.paid_ge`). Over a whole
  run each item is read at full price once and the answers never (`Run.Extends.total`). The last
  request contains all earlier ones (`Run.Extends.request_prefix`);
* a provider that keeps requests but no answers reads the last answer once more
  (`Run.Extends.paid_of_requests`). So does every provider if the answer is not sent back as it was
  written, from the first item on that is another (`Run.paid_retold`);
* if requests end with a tail that the next one drops, every provider, however much it keeps, reads
  the whole last answer again at full price, with what came since and the new tail
  (`Run.Drops.paid_ge`). That is attained where the conversation without its tail was kept
  (`Run.Drops.paid_eq`), and up to `q` items where a sequence is kept at every `q`-th item
  (`Run.Drops.paid_lt_of_cuts`);
* a provider that keeps whole requests and whole exchanges alone serves such a conversation nothing
  (`Run.Drops.served_whole`), and the price of the run grows with the square of its length
  (`Run.Drops.total_whole`), although every request has nearly all of its items in common with the
  one before.

Items stand for tokens, or for messages or blocks where the provider compares those. How long a
sequence is kept, and the least length that is kept, are outside the model: both can only raise the
price.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.Agent.CodingAgent.StoredPrefixes

open CachePrefix (lcp lcp_append_left lcp_nil_left)

universe u

variable {α : Type u} [DecidableEq α]

/-! ## What a store serves -/

/-- The length of the longest stored sequence that the request `r` begins with. -/
def served : List (List α) → List α → ℕ
  | [], _ => 0
  | u :: store, r => if u <+: r then max u.length (served store r) else served store r

/-- What is read again at full price. -/
def paid (store : List (List α)) (r : List α) : ℕ := r.length - served store r

theorem le_served {store : List (List α)} {r u : List α} (hu : u ∈ store) (h : u <+: r) :
    u.length ≤ served store r := by
  induction store with
  | nil => simp at hu
  | cons w store ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [served, h]
    · have := ih hu
      unfold served
      split <;> omega

theorem served_le {store : List (List α)} {r : List α} {n : ℕ}
    (h : ∀ u ∈ store, u <+: r → u.length ≤ n) : served store r ≤ n := by
  induction store with
  | nil => simp [served]
  | cons w store ih =>
    have := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    unfold served
    split
    · rename_i hw
      exact max_le (h w (List.mem_cons_self ..) hw) this
    · exact this

theorem served_le_length (store : List (List α)) (r : List α) : served store r ≤ r.length :=
  served_le fun _ _ h => h.length_le

theorem served_add_paid (store : List (List α)) (r : List α) :
    served store r + paid store r = r.length := by
  have := served_le_length store r
  unfold paid
  omega

/-- Prices per item: `hit` for an item served from the store, `miss` for one read again. -/
structure Prices where
  hit : ℕ
  miss : ℕ
  le : hit ≤ miss

/-- The price of a request. -/
def cost (pr : Prices) (store : List (List α)) (r : List α) : ℕ :=
  pr.hit * served store r + pr.miss * paid store r

/-- A common prefix is no longer than the longest one. -/
theorem length_le_lcp {u p r : List α} (hp : u <+: p) (hr : u <+: r) : u.length ≤ lcp p r := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hr
  rw [lcp_append_left]
  omega

/-- More stored sequences serve at least as much. -/
theorem served_mono {store store' : List (List α)} (h : ∀ u ∈ store, u ∈ store') (r : List α) :
    served store r ≤ served store' r :=
  served_le fun u hu hp => le_served (h u hu) hp

/-- What a store serves is bounded by the longest common prefix with the sequences whose beginnings
it holds. -/
theorem served_le_of_lcp {store : List (List α)} {r : List α} {n : ℕ}
    (h : ∀ u ∈ store, ∃ p, u <+: p ∧ lcp p r ≤ n) : served store r ≤ n := by
  refine served_le fun u hu hr => ?_
  obtain ⟨p, hp, hn⟩ := h u hu
  exact (length_le_lcp hp hr).trans hn

/-! ## Runs -/

/-- An agent at work: step `i` sends `request i` and gets `answer i`. -/
structure Run (α : Type u) where
  request : ℕ → List α
  answer : ℕ → List α

namespace Run

variable (x : Run α)

/-- What passed at step `i`: the request and the answer to it. -/
def exchange (i : ℕ) : List α := x.request i ++ x.answer i

/-- Before step `i` a provider can hold nothing but beginnings of what has passed. -/
def Honest (store : List (List α)) (i : ℕ) : Prop := ∀ u ∈ store, ∃ j < i, u <+: x.exchange j

/-- The store of a provider that keeps every request whole, and every request with its answer. -/
def whole : ℕ → List (List α)
  | 0 => []
  | i + 1 => x.request i :: x.exchange i :: whole i

omit [DecidableEq α] in
theorem mem_whole {i : ℕ} {u : List α} :
    u ∈ x.whole i ↔ ∃ j < i, u = x.request j ∨ u = x.exchange j := by
  induction i with
  | zero => simp [whole]
  | succ i ih =>
    simp only [whole, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact ⟨i, by omega, .inl h⟩
      · exact ⟨i, by omega, .inr h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact .inr (.inr ⟨j, hj, h⟩)
      · rcases h with h | h
        · exact .inl h
        · exact .inr (.inl h)

omit [DecidableEq α] in
theorem whole_honest (i : ℕ) : x.Honest (x.whole i) i := by
  intro u hu
  obtain ⟨j, hj, rfl | rfl⟩ := (x.mem_whole).mp hu
  · exact ⟨j, hj, List.prefix_append _ _⟩
  · exact ⟨j, hj, List.prefix_rfl⟩

/-! ## Requests that begin with everything before them -/

/-- Each request begins with everything that passed at the step before, and goes on with what came
since. -/
def Extends (came : ℕ → List α) : Prop := ∀ i, x.request (i + 1) = x.exchange i ++ came i

variable {x} {came : ℕ → List α}

omit [DecidableEq α] in
theorem Extends.exchange_prefix (h : x.Extends came) {i j : ℕ} (hij : i ≤ j) :
    x.exchange i <+: x.exchange j := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih =>
    refine ih.trans ⟨came j ++ x.answer (j + 1), ?_⟩
    rw [exchange, exchange, h j, exchange]
    simp

omit [DecidableEq α] in
/-- Every earlier request stands unchanged at the beginning of a later one, so the last request
shows all that were sent. -/
theorem Extends.request_prefix (h : x.Extends came) {i j : ℕ} (hij : i ≤ j) :
    x.request i <+: x.request j := by
  rcases Nat.lt_or_eq_of_le hij with hij | rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [h (i + k)]
    exact ((List.prefix_append _ _).trans (h.exchange_prefix (Nat.le_add_right i k))).trans
      (List.prefix_append _ _)
  · exact List.prefix_rfl

theorem Extends.served_le (h : x.Extends came) {store : List (List α)} {i : ℕ}
    (ho : x.Honest store (i + 1)) (r : List α) : served store r ≤ (x.exchange i).length := by
  refine StoredPrefixes.served_le fun u hu _ => ?_
  obtain ⟨j, hj, hp⟩ := ho u hu
  exact hp.length_le.trans (h.exchange_prefix (Nat.lt_succ_iff.mp hj)).length_le

/-- What came since is read at full price by every provider. -/
theorem Extends.paid_ge (h : x.Extends came) {store : List (List α)} {i : ℕ}
    (ho : x.Honest store (i + 1)) : (came i).length ≤ paid store (x.request (i + 1)) := by
  have := h.served_le ho (x.request (i + 1))
  have hl : (x.request (i + 1)).length = (x.exchange i).length + (came i).length := by
    rw [h i, List.length_append]
  unfold paid
  omega

/-- **Nothing but what came since.** If the provider has kept the exchange before, a request that
begins with it pays for what came since and for nothing else: not for the answer either. -/
theorem Extends.paid_eq (h : x.Extends came) {store : List (List α)} {i : ℕ}
    (ho : x.Honest store (i + 1)) (hk : x.exchange i ∈ store) :
    paid store (x.request (i + 1)) = (came i).length := by
  refine le_antisymm ?_ (h.paid_ge ho)
  have hp : x.exchange i <+: x.request (i + 1) := by rw [h i]; exact List.prefix_append _ _
  have := le_served hk hp
  have hl : (x.request (i + 1)).length = (x.exchange i).length + (came i).length := by
    rw [h i, List.length_append]
  unfold paid
  omega

/-- A provider that keeps requests but no answers reads the last answer once more, as a part of the
next request. -/
theorem Extends.paid_of_requests (h : x.Extends came) {store : List (List α)} {i : ℕ}
    (ho : ∀ u ∈ store, ∃ j < i + 1, u <+: x.request j) (hk : x.request i ∈ store) :
    paid store (x.request (i + 1)) = (x.answer i).length + (came i).length := by
  have hp : x.request i <+: x.request (i + 1) := by
    rw [h i, exchange, List.append_assoc]
    exact List.prefix_append _ _
  have h1 := le_served hk hp
  have h2 : served store (x.request (i + 1)) ≤ (x.request i).length := by
    refine StoredPrefixes.served_le fun u hu _ => ?_
    obtain ⟨j, hj, hu⟩ := ho u hu
    refine hu.length_le.trans ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hle := (h.exchange_prefix (Nat.le_sub_one_of_lt hj)).length_le
      have hi : x.request i = x.exchange (i - 1) ++ came (i - 1) := by
        have := h (i - 1)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have : (x.request j).length ≤ (x.exchange j).length := by simp [exchange]
      rw [hi]
      simp only [List.length_append]
      omega
    · exact le_rfl
  have hl : (x.request (i + 1)).length =
      (x.request i).length + (x.answer i).length + (came i).length := by
    rw [h i, exchange]
    simp [Nat.add_assoc]
  unfold paid
  omega

/-- **An answer told in other words.** The answer `a` has to stand in the next request as it was
written. If the request has `a'` in its place, what has passed serves it no further than the two
agree, and the rest of the answer is read. -/
theorem paid_retold {store : List (List α)} {r a : List α} (h : ∀ u ∈ store, u <+: r ++ a)
    (a' c : List α) :
    a'.length + c.length - lcp a (a' ++ c) ≤ paid store (r ++ a' ++ c) := by
  have := served_le_of_lcp (r := r ++ a' ++ c) (n := r.length + lcp a (a' ++ c))
    fun u hu => ⟨r ++ a, h u hu, by rw [List.append_assoc, lcp_append_left]⟩
  unfold paid
  simp only [List.length_append]
  omega

/-- Over a whole run every item is read at full price once, and the answers never. -/
theorem Extends.total (h : x.Extends came) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), paid (x.whole i) (x.request i) +
      ∑ i ∈ Finset.range n, (x.answer i).length = (x.request n).length := by
  induction n with
  | zero => simp [paid, served, whole]
  | succ n ih =>
    have hs := h.paid_eq (x.whole_honest (n + 1)) ((x.mem_whole).mpr ⟨n, by omega, .inr rfl⟩)
    have hl : (x.request (n + 1)).length =
        (x.request n).length + (x.answer n).length + (came n).length := by
      rw [h n, exchange]
      simp [Nat.add_assoc]
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => (x.answer i).length), hs, hl]
    omega

/-! ## Requests with a tail that the next one drops -/

/-- Each request shows the conversation `conv i` and then `tail i`, which the next request drops:
the conversation goes on with the answer and what came since. -/
structure Drops (x : Run α) (conv tail came : ℕ → List α) : Prop where
  request : ∀ i, x.request i = conv i ++ tail i
  goes_on : ∀ i, conv (i + 1) = conv i ++ x.answer i ++ came i
  /-- An answer does not begin with the item the tail before it begins with. -/
  differs : ∀ i, ∃ v a t s, tail i = v :: t ∧ x.answer i = a :: s ∧ v ≠ a

variable {conv tail : ℕ → List α}

omit [DecidableEq α] in
theorem Drops.conv_goes_on (h : x.Drops conv tail came) {i j : ℕ} (hij : i < j) :
    ∃ rest, conv j = conv i ++ x.answer i ++ rest := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨came i, h.goes_on i⟩
  | succ j _ ih =>
    obtain ⟨rest, hr⟩ := ih
    exact ⟨rest ++ x.answer j ++ came j, by rw [h.goes_on j, hr]; simp⟩

omit [DecidableEq α] in
theorem Drops.conv_length_le (h : x.Drops conv tail came) {i j : ℕ} (hij : i ≤ j) :
    (conv i).length ≤ (conv j).length := by
  rcases Nat.lt_or_eq_of_le hij with hij | rfl
  · obtain ⟨rest, hr⟩ := h.conv_goes_on hij
    rw [hr]
    simp
  · exact le_rfl

/-- A later request agrees with what passed before it up to the place of the dropped tail. -/
theorem Drops.lcp_eq (h : x.Drops conv tail came) {i j : ℕ} (hij : i < j) :
    lcp (x.exchange i) (x.request j) = (conv i).length := by
  obtain ⟨rest, hr⟩ := h.conv_goes_on hij
  obtain ⟨v, a, t, s, hv, ha, hne⟩ := h.differs i
  rw [exchange, h.request i, h.request j, hr, hv, ha]
  simp only [List.append_assoc, lcp_append_left]
  simp [lcp, hne]

omit [DecidableEq α] in
theorem Drops.request_length (h : x.Drops conv tail came) (i : ℕ) :
    (x.request (i + 1)).length =
      (conv i).length + (x.answer i).length + (came i).length + (tail (i + 1)).length := by
  rw [h.request, h.goes_on]
  simp [Nat.add_assoc]

/-- **The answer is read again.** If requests end with a tail that the next one drops, every
provider reads the whole last answer once more at full price, with what came since and the new
tail. -/
theorem Drops.paid_ge (h : x.Drops conv tail came) {store : List (List α)} {i : ℕ}
    (ho : x.Honest store (i + 1)) :
    (x.answer i).length + (came i).length + (tail (i + 1)).length ≤
      paid store (x.request (i + 1)) := by
  have hs : served store (x.request (i + 1)) ≤ (conv i).length := by
    refine served_le_of_lcp fun u hu => ?_
    obtain ⟨j, hj, hp⟩ := ho u hu
    exact ⟨_, hp, (h.lcp_eq hj).le.trans (h.conv_length_le (Nat.lt_succ_iff.mp hj))⟩
  have := h.request_length i
  unfold paid
  omega

/-- A provider that was asked to keep the conversation without the tail pays no more than that. -/
theorem Drops.paid_eq (h : x.Drops conv tail came) {store : List (List α)} {i : ℕ}
    (ho : x.Honest store (i + 1)) (hk : conv i ∈ store) :
    paid store (x.request (i + 1)) =
      (x.answer i).length + (came i).length + (tail (i + 1)).length := by
  refine le_antisymm ?_ (h.paid_ge ho)
  have hp : conv i <+: x.request (i + 1) := by
    rw [h.request, h.goes_on]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  have := le_served hk hp
  have := h.request_length i
  unfold paid
  omega

/-- No request that ended with a dropped tail is the beginning of a later one, nor is the request
with its answer. -/
theorem Drops.not_prefix (h : x.Drops conv tail came) {i j : ℕ} (hij : i < j) :
    ¬ x.request i <+: x.request j ∧ ¬ x.exchange i <+: x.request j := by
  obtain ⟨v, a, t, s, hv, _, _⟩ := h.differs i
  have hlong : (conv i).length < (x.request i).length := by
    rw [h.request i, hv]
    simp
  have hr : ¬ x.request i <+: x.request j := fun hp => by
    have := length_le_lcp (List.prefix_append (x.request i) (x.answer i)) hp
    have := h.lcp_eq hij
    rw [exchange] at this
    omega
  exact ⟨hr, fun hp => hr ((List.prefix_append _ _).trans hp)⟩

/-- **Whole requests are kept in vain.** A provider that keeps nothing of a conversation but whole
requests and whole exchanges serves nothing from them. What is served comes from what it keeps
besides, such as the standing text by itself. -/
theorem Drops.served_whole (h : x.Drops conv tail came) (base : List (List α)) (i : ℕ) :
    served (x.whole i ++ base) (x.request i) = served base (x.request i) := by
  refine le_antisymm (StoredPrefixes.served_le fun u hu hp => ?_)
    (served_mono (fun u hu => List.mem_append_right _ hu) _)
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨j, hj, rfl | rfl⟩ := (x.mem_whole).mp hu
    · exact absurd hp (h.not_prefix hj).1
    · exact absurd hp (h.not_prefix hj).2
  · exact le_served hu hp

/-- With such a provider the price of a run grows with the square of its length. -/
theorem Drops.total_whole (h : x.Drops conv tail came) {c : ℕ}
    (hc : ∀ i, c ≤ (x.answer i).length + (came i).length) (n : ℕ) :
    c * ∑ i ∈ Finset.range n, i ≤ ∑ i ∈ Finset.range n, paid (x.whole i) (x.request i) := by
  have hconv : ∀ i, c * i ≤ (conv i).length := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hc i
      rw [h.goes_on i]
      simp only [List.length_append]
      rw [Nat.mul_succ]
      omega
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : served (x.whole i) (x.request i) = 0 := by
    have := h.served_whole [] i
    simpa [served] using this
  have hl : (conv i).length ≤ (x.request i).length := by rw [h.request i]; simp
  have := hconv i
  unfold paid
  omega

end Run

/-! ## Providers that keep a prefix every `q` items -/

theorem lcp_le_left : ∀ p r : List α, lcp p r ≤ p.length
  | [], r => by simp [lcp_nil_left]
  | _ :: _, [] => by simp [lcp]
  | a :: p, b :: r => by
    have := lcp_le_left p r
    simp only [lcp, List.length_cons]
    split <;> omega

/-- Two sequences agree on their longest common prefix. -/
theorem take_lcp_prefix : ∀ p r : List α, p.take (lcp p r) <+: r
  | [], r => by simp
  | _ :: _, [] => by simp [lcp]
  | a :: p, b :: r => by
    simp only [lcp]
    split
    · rename_i hab
      subst hab
      simpa using take_lcp_prefix p r
    · simp

/-- The beginnings of `p` whose length is a multiple of `q`. -/
def cuts (q : ℕ) (p : List α) : List (List α) :=
  (List.range (p.length / q + 1)).map fun k => p.take (k * q)

/-- Cuts every `q` items serve the longest common prefix up to less than `q` items. -/
theorem served_cuts {q : ℕ} (hq : 0 < q) {p : List α} {store : List (List α)}
    (hs : ∀ u ∈ cuts q p, u ∈ store) (r : List α) : lcp p r < served store r + q := by
  have hL := lcp_le_left p r
  have hk : lcp p r / q * q ≤ lcp p r := Nat.div_mul_le_self _ _
  have hmem : p.take (lcp p r / q * q) ∈ cuts q p := by
    refine List.mem_map.mpr ⟨lcp p r / q, ?_, rfl⟩
    have := Nat.div_le_div_right (c := q) hL
    simp
    omega
  have hp : p.take (lcp p r / q * q) <+: r := by
    refine List.IsPrefix.trans ?_ (take_lcp_prefix p r)
    rw [← Nat.min_eq_left hk, ← List.take_take]
    exact List.take_prefix _ _
  have := le_served (hs _ hmem) hp
  rw [List.length_take, Nat.min_eq_left (hk.trans hL)] at this
  have := Nat.lt_div_mul_add (a := lcp p r) hq
  omega

/-- With such a provider a dropped tail costs the last answer, what came since, the new tail and
less than `q` items more. So most of a long request is served, and the last answer is still read
again. -/
theorem Run.Drops.paid_lt_of_cuts {x : Run α} {conv tail came : ℕ → List α}
    (h : x.Drops conv tail came) {q : ℕ} (hq : 0 < q) {store : List (List α)} {i : ℕ}
    (hs : ∀ u ∈ cuts q (x.exchange i), u ∈ store) :
    paid store (x.request (i + 1)) <
      (x.answer i).length + (came i).length + (tail (i + 1)).length + q := by
  have h1 := served_cuts hq hs (x.request (i + 1))
  rw [h.lcp_eq (Nat.lt_succ_self i)] at h1
  have h2 := h.request_length i
  unfold paid
  omega

/-!
## A second request of each kind

Items are numbers. The standing text is `0 1`, the answer to the first request is `20 21 22`, and
what came since is `40`. The first request ends with the item `91`, which the second one drops or
not.
-/

section Examples

/-- What the provider has kept after the first step. -/
def after (r a : List ℕ) : List (List ℕ) := [r, r ++ a]

/-- Nothing dropped: the second request pays for what came since. -/
example : paid (after [0, 1, 91] [20, 21, 22]) [0, 1, 91, 20, 21, 22, 40] = 1 := by decide

/-- Nothing dropped, but another second item in the answer. The provider of whole sequences then
has the first request to serve, and reads the answer. -/
example : paid (after [0, 1, 91] [20, 21, 22]) [0, 1, 91, 20, 99, 22, 40] = 4 := by decide

/-- One dropped item: the second request pays for all of itself, -/
example : paid (after [0, 1, 91] [20, 21, 22]) [0, 1, 20, 21, 22, 40, 92] = 7 := by decide

/-- and for the answer, what came since and the new tail if the conversation without its tail was
kept as well. -/
example : paid ([0, 1] :: after [0, 1, 91] [20, 21, 22]) [0, 1, 20, 21, 22, 40, 92] = 5 := by decide

end Examples

end Mettapedia.CognitiveArchitecture.Agent.CodingAgent.StoredPrefixes
